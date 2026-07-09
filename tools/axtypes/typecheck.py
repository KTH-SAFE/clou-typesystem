"""The two-layer type system and the containment (stability) check.

Faithful to Sections V-VI of the paper.

Layer 1 -- event typing (Fig. 2), a monotone Horn-clause least fixpoint over
the value-carrying edges:

    BASE   pi_x(BaseVal(e)) = l                       => G |-x e : l
    RF     (w,r) in rf  and G |-x w : l                => G |-x r : l     (x in {A,T})
    DATA   (x,y) in data and G |-x x : l               => G |-x y : l     (x in {A,T})
    T-RFX  (w,r) in rfx and G |-T w : l                => G |-T r : l     (T only)

The least environment is  Gamma*(e) = <mu F_A (e), mu F_T (e)>, computed by
Knaster-Tarski iteration.  T-RFX is the sole target-specific rule, so it is
the only way to get lA != lT.

Layer 2 -- observation typing (Fig. 3), derived forms (D-Addr)-(D-Ctrl):

    AddrTy(m) = BaseAddr(m) |_| join_{(e,m) in addr} Eval(e)
    DataTy(w) =              join_{(e,w) in data} Eval(e)
    PredTy(b) =              join_{(e,b) in data} Eval(e)
    CtrlTy(u) =              join_{(b,u) in ctrl} PredTy(b)

where Eval(e) = Gamma*(e) by default, or the refined EvalTy(e) if refinement
facts are supplied (Section V.D).

Containment (Section VI.A):  no checked observation is <L,H>.
"""
from __future__ import annotations
from typing import Callable, Dict, Optional  # stdlib

from lattice import Ty, L, H, PUBLIC, join_all
from graph import Graph, Event, BRANCH

# ---------------------------------------------------------------------------
# Layer 1: event typing
# ---------------------------------------------------------------------------


def _component_fixpoint(g: Graph, use_rfx: bool) -> Dict[int, bool]:
    """Least fixpoint of one component (A: use_rfx=False, T: use_rfx=True).

    Returns a map event-id -> level (bool: H=True).
    """
    # seed with the BASE rule (the relevant projection of BaseVal)
    lvl: Dict[int, bool] = {}
    for e in g.events.values():
        seed = e.base.t if use_rfx else e.base.a
        lvl[e.id] = seed

    changed = True
    while changed:
        changed = False
        # RF: (w,r) in rf,  w:l  => r:l
        for (w, r) in g.rf:
            if w in lvl and r in lvl and lvl[w] and not lvl[r]:
                lvl[r] = True
                changed = True
        # DATA: (x,y) in data, x:l => y:l
        for (x, y) in g.data:
            if x in lvl and y in lvl and lvl[x] and not lvl[y]:
                lvl[y] = True
                changed = True
        # T-RFX: (w,r) in rfx, w:l => r:l   (target component only)
        if use_rfx:
            for (w, r) in g.rfx:
                if w in lvl and r in lvl and lvl[w] and not lvl[r]:
                    lvl[r] = True
                    changed = True
    return lvl


def event_typing(g: Graph) -> Dict[int, Ty]:
    """Least event typing Gamma*(e) = <mu F_A, mu F_T> for every event."""
    a = _component_fixpoint(g, use_rfx=False)
    t = _component_fixpoint(g, use_rfx=True)
    gamma: Dict[int, Ty] = {}
    for eid in g.events:
        # Ty enforces the invariant lA <= lT; well-formed seeds guarantee it
        # and the fixpoint preserves it (Lemma 1).
        gamma[eid] = Ty(a[eid], t[eid])
    return gamma


# ---------------------------------------------------------------------------
# Refinement (Section V.D)
# ---------------------------------------------------------------------------

# A refinement operator maps (observation-name, event-id, pre-refinement Ty)
# to a refined Ty.  It may ONLY lower the target component, and only when the
# supplied fact proves the target-side value collapses to a public value.
RefineOp = Callable[[str, int, Ty], Ty]


def no_refine(_obs: str, _eid: int, tau: Ty) -> Ty:
    return tau


def make_eval(g: Graph, gamma: Dict[int, Ty], refine: RefineOp = no_refine):
    """EvalTy(e) = Refine(ValObs(e), Gamma*(e)); used in place of Gamma* in
    the observation rules after refinement."""
    def eval_ty(eid: int) -> Ty:
        return refine("ValObs", eid, gamma[eid])
    return eval_ty


# ---------------------------------------------------------------------------
# Layer 2: observation typing (derived forms)
# ---------------------------------------------------------------------------


class Typing:
    """Computes and caches all observation types for a graph."""

    def __init__(self, g: Graph, refine: RefineOp = no_refine):
        self.g = g
        self.gamma = event_typing(g)
        self.refine = refine
        self.eval = make_eval(g, self.gamma, refine)

    # ValObs(e) : Eval(e)     (VAL)
    def ValObs(self, eid: int) -> Ty:
        return self.eval(eid)

    # AddrTy(m) = BaseAddr(m) |_| join_{(e,m) in addr} Eval(e)    (D-Addr)
    def AddrTy(self, m: int) -> Ty:
        base = self.g.events[m].base_addr
        tau = base.join(join_all(self.eval(e) for e in self.g.addr_sources(m)))
        return self.refine("AddrObs", m, tau)

    # DataTy(w) = join_{(e,w) in data} Eval(e)                    (D-Data)
    def DataTy(self, w: int) -> Ty:
        tau = join_all(self.eval(e) for e in self.g.data_sources(w))
        return self.refine("StoreObs", w, tau)

    # PredTy(b) = join_{(e,b) in data} Eval(e)                    (D-Pred)
    def PredTy(self, b: int) -> Ty:
        tau = join_all(self.eval(e) for e in self.g.data_sources(b))
        return self.refine("PredObs", b, tau)

    # CtrlTy(u) = join_{(b,u) in ctrl} PredTy(b)                  (D-Ctrl)
    # A ctrl predecessor that is a branch (paper convention) contributes its
    # predicate type; when branches are not reified (Clou convention, ctrl from
    # the deciding read directly) the read's value type is used instead.
    def CtrlTy(self, u: int) -> Ty:
        def contrib(c):
            return self.PredTy(c) if self.g.events[c].kind == BRANCH else self.eval(c)
        tau = join_all(contrib(c) for c in self.g.ctrl_branches(u))
        return self.refine("CtrlObs", u, tau)


# ---------------------------------------------------------------------------
# Observer interface and containment
# ---------------------------------------------------------------------------


def cache_observer_obsset(g: Graph):
    """ObsSet for the cache observer O_cache (Section VI.B):
        { AddrObs(m) | m memory event } u { CtrlObs(m) | m memory event }.
    Returns a list of (obs-name, event-id) pairs to be checked.
    """
    obs = []
    for e in g.memory_events():
        obs.append(("AddrObs", e.id))
        obs.append(("CtrlObs", e.id))
    return obs


def obs_type(ty: Typing, obs_name: str, eid: int) -> Ty:
    if obs_name == "AddrObs":
        return ty.AddrTy(eid)
    if obs_name == "CtrlObs":
        return ty.CtrlTy(eid)
    if obs_name == "ValObs":
        return ty.ValObs(eid)
    if obs_name == "StoreObs":
        return ty.DataTy(eid)
    if obs_name == "PredObs":
        return ty.PredTy(eid)
    raise ValueError(f"unknown observation {obs_name}")


class Violation:
    def __init__(self, obs_name: str, eid: int, ty: Ty, g: Graph):
        self.obs_name = obs_name
        self.eid = eid
        self.ty = ty
        self.name = g.events[eid].name

    def __repr__(self):
        loc = f"{self.name}" if self.name else f"event {self.eid}"
        return f"{self.obs_name}({self.eid}) = {self.ty}  [{loc}]"


def check_containment(g: Graph, refine: RefineOp = no_refine,
                      obsset=None):
    """Return (ok, violations).  Containment holds iff every checked
    observation is stable; each unstable (<L,H>) observation is a leak."""
    ty = Typing(g, refine)
    if obsset is None:
        obsset = cache_observer_obsset(g)
    violations = []
    for (obs_name, eid) in obsset:
        tau = obs_type(ty, obs_name, eid)
        if not tau.stable():
            violations.append(Violation(obs_name, eid, tau, g))
    return (len(violations) == 0, violations)

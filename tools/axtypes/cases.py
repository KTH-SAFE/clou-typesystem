"""The four case studies from Section VII of the paper, encoded as graphs.

Each builder returns (Graph, expected) where `expected` records the paper's
stated event and observation types (Figures 4-5) so the tests can assert an
exact match.  These are the ground truth for the calculus.
"""
from __future__ import annotations

from graph import Graph, READ, WRITE, BRANCH
from lattice import Ty, PUBLIC, LEAK, SECRET
from typecheck import Typing, no_refine


def spectre_v1():
    """Case Study 1 (Fig. 4a).  Transient 5S reads secret via rfx; the leak
    surfaces at the probe 6S's *address*, though 6S's value stays public."""
    g = Graph()
    g.add_event(0, WRITE, name="wpub", base=PUBLIC)     # public source
    g.add_event(1, WRITE, name="wsec", base=SECRET)     # secret source
    g.add_event(2, READ, name="2:R y")                  # committed
    g.add_event(3, BRANCH, name="b:branch")
    g.add_event(5, READ, name="5:R A+r2")               # committed
    g.add_event(6, READ, name="6:R B+r4")               # committed
    g.add_event(15, READ, name="5S:R A+r2", transient=True)   # transient
    g.add_event(16, READ, name="6S:R B+r4", transient=True)   # transient probe
    g.add_event(99, "special", name="EXIT", is_receiver=True)

    # committed reads-from public source
    for r in (2, 5, 6, 16):
        g.add("rf", 0, r)
    # the transient read 5S has NO rf; only rfx from the secret write
    g.add("rfx", 1, 15)
    # branch predicate depends on y (event 2)
    g.add("data", 2, 3)
    # address dependences
    g.add("addr", 2, 5)
    g.add("addr", 2, 15)
    g.add("addr", 5, 6)
    g.add("addr", 15, 16)   # 5S's secret value feeds 6S's address  <-- the leak
    # control: branch guards the whole body
    for u in (5, 6, 15, 16):
        g.add("ctrl", 3, u)

    expected = {
        "gamma": {2: PUBLIC, 5: PUBLIC, 6: PUBLIC, 15: LEAK, 16: PUBLIC},
        "PredTy_b": PUBLIC,
        "AddrTy_6S": LEAK,       # transmitter
        "AddrTy_5S": PUBLIC,     # 5S's own address is public
        "leaks": {("AddrObs", 16)},
    }
    return g, expected


def spectre_v1_slh():
    """Case Study 2 (Fig. 4b).  Same graph; SLH supplies a refinement fact
    that the masked index is provably 0 on transient paths, so AddrObs(6S)
    lowers <L,H> -> <L,L> and containment is restored."""
    g, _ = spectre_v1()

    def refine(obs, eid, tau):
        # phi_slh: masked value r4 & msf = 0 on transient paths => AddrObs(6S) public.
        if obs == "AddrObs" and eid == 16:
            return Ty(tau.a, tau.a)  # collapse target component to architectural
        return tau

    expected = {
        "gamma": {15: LEAK, 16: PUBLIC},
        "AddrTy_6S": PUBLIC,     # refined
        "leaks": set(),
    }
    return g, refine, expected


def spectre_v4():
    """Case Study 3 (Fig. 5a).  Committed load r has BOTH rf(wp,r) and
    rfx(ws,r) (store bypass): Gamma*(r) = <L,H>; the probe t inherits it as an
    address leak."""
    g = Graph()
    g.add_event(0, WRITE, name="ws:store secret", base=SECRET)
    g.add_event(1, WRITE, name="wp:store public", base=PUBLIC)
    g.add_event(2, READ, name="r:R p")          # committed load
    g.add_event(3, READ, name="t:R B+r1")       # probe
    g.add_event(99, "special", name="EXIT", is_receiver=True)

    g.add("rf", 1, 2)     # architecturally reads public wp
    g.add("rfx", 0, 2)    # microarchitecturally forwards stale secret ws
    g.add("rf", 1, 3)     # probe reads public table
    g.add("addr", 2, 3)   # r's value feeds t's address

    expected = {
        "gamma": {2: LEAK, 3: PUBLIC},
        "AddrTy_t": LEAK,
        "leaks": {("AddrObs", 3)},
    }
    return g, expected


def spectre_rsb():
    """Case Study 4 (Fig. 5b).  The return target is public, but a target-only
    gadget g1 seeded <L,H> (pair-valued base label) reads a secret; the leak
    surfaces at g2's address."""
    g = Graph()
    g.add_event(0, WRITE, name="wstk:correct target", base=PUBLIC)
    g.add_event(1, WRITE, name="wRSB:poisoned target", base=PUBLIC)
    g.add_event(2, READ, name="et:target read")
    g.add_event(3, BRANCH, name="bret:return branch")
    g.add_event(4, READ, name="g1:R secret_ptr", transient=True, base=LEAK)  # target-only secret
    g.add_event(5, READ, name="g2:R B+g1", transient=True)
    g.add_event(99, "special", name="EXIT", is_receiver=True)

    g.add("rf", 0, 2)     # correct return target (committed, public)
    g.add("rfx", 1, 2)    # poisoned RSB entry (public target)
    g.add("data", 2, 3)   # return target is the branch predicate/data
    g.add("ctrl", 3, 4)   # gadget guarded by return misprediction
    g.add("ctrl", 3, 5)
    g.add("addr", 4, 5)   # g1's secret value feeds g2's address

    expected = {
        "gamma": {2: PUBLIC, 4: LEAK, 5: PUBLIC},
        "PredTy_bret": PUBLIC,
        "AddrTy_g2": LEAK,
        "leaks": {("AddrObs", 5)},
    }
    return g, expected

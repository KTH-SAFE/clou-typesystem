"""Two-point security lattice and the pair-valued confidentiality type.

Implements the lattice from the paper "A Value-Sensitive Type System for
Axiomatic Leakage Models", Section V.A:

  - {L, H} with L <= H
  - an event type is a pair <lA, lT> in {L,H}^2 with the invariant lA <= lT
    (architectural component <= target component)
  - stable(tau) iff both components coincide
  - the single *unstable* type is <L,H>: architecturally public but
    target-secret -- the signature of a microarchitectural leak.
"""
from __future__ import annotations
from dataclasses import dataclass

# Two-point lattice.  We use bool: False = L (public), True = H (secret).
L = False
H = True


def lvl_join(a: bool, b: bool) -> bool:
    return a or b


def lvl_leq(a: bool, b: bool) -> bool:
    # a <= b  in {L<=H};  L<=anything, H<=only H
    return (not a) or b


def lvl_str(x: bool) -> str:
    return "H" if x else "L"


@dataclass(frozen=True)
class Ty:
    """Pair type <lA, lT> with the well-formedness invariant lA <= lT."""
    a: bool  # architectural component
    t: bool  # target (microarchitectural) component

    def __post_init__(self):
        # Enforce the pair-type invariant from Lemma 1: pi_A(tau) <= pi_T(tau).
        if not lvl_leq(self.a, self.t):
            raise ValueError(f"ill-formed pair type <{lvl_str(self.a)},{lvl_str(self.t)}>: "
                             "architectural component must be <= target component")

    # component-wise join
    def join(self, other: "Ty") -> "Ty":
        return Ty(lvl_join(self.a, other.a), lvl_join(self.t, other.t))

    # component-wise order
    def leq(self, other: "Ty") -> bool:
        return lvl_leq(self.a, other.a) and lvl_leq(self.t, other.t)

    def stable(self) -> bool:
        """Both components agree: <L,L> or <H,H>.  <L,H> is unstable."""
        return self.a == self.t

    def is_unstable_leak(self) -> bool:
        """Exactly <L,H>: architecturally public but target-secret."""
        return (self.a == L) and (self.t == H)

    def __str__(self) -> str:
        return f"<{lvl_str(self.a)},{lvl_str(self.t)}>"


# The three relevant elements (well-formed).
PUBLIC = Ty(L, L)   # <L,L>  public / stable
LEAK = Ty(L, H)     # <L,H>  architecturally public, target-secret (unstable)
SECRET = Ty(H, H)   # <H,H>  secret / stable

# Bottom for the least-fixpoint (start every component at L).
BOT = PUBLIC


def join_all(tys) -> Ty:
    """Join a (possibly empty) iterable of Ty; empty join = <L,L>."""
    acc = BOT
    for ty in tys:
        acc = acc.join(ty)
    return acc

"""Execution-graph data model for the value-sensitive type system.

A graph mirrors the LCM concrete graph vocabulary
    G = (E, po, rf, co, fr, addr, data, ctrl, tfo, rfx, cox, frx)
but the type system only reads a subset of relations:

    value-carrying (event typing):   rf, data, rfx
    observation-lifting:             addr, data, ctrl

Events carry:
    kind      : 'read' | 'write' | 'branch' | 'special'
    transient : True if the event is target-only (ordered by tfo but not po)
    base      : the pair-valued seed BaseVal(e)  (default <L,L>)
    base_addr : the pair-valued seed BaseAddr(m) for memory events (default <L,L>)

Relations are stored as sets of (src_id, dst_id) tuples with the paper's
orientation:
    (w, r) in rf / rfx     -- read r sources value from write w
    (x, y) in data         -- value of x flows to data/predicate of y
    (e, m) in addr         -- value of e flows to effective address of m
    (b, u) in ctrl         -- event u is guarded by branch b
"""
from __future__ import annotations
from dataclasses import dataclass, field
from typing import Dict, Set, Tuple, Optional

from lattice import Ty, PUBLIC

READ = "read"
WRITE = "write"
BRANCH = "branch"
SPECIAL = "special"  # entry / exit / observer nodes


@dataclass
class Event:
    id: int
    kind: str
    transient: bool = False
    base: Ty = PUBLIC            # BaseVal(e)
    base_addr: Ty = PUBLIC       # BaseAddr(m)
    name: str = ""
    is_receiver: bool = False    # observer node (bottom, receiver of leakage)

    def is_memory(self) -> bool:
        return self.kind in (READ, WRITE)


Rel = Set[Tuple[int, int]]


@dataclass
class Graph:
    events: Dict[int, Event] = field(default_factory=dict)
    rf: Rel = field(default_factory=set)
    rfx: Rel = field(default_factory=set)
    data: Rel = field(default_factory=set)
    addr: Rel = field(default_factory=set)
    ctrl: Rel = field(default_factory=set)
    # kept for completeness / debugging; not consumed by the typing rules
    po: Rel = field(default_factory=set)
    tfo: Rel = field(default_factory=set)

    # -- construction helpers ------------------------------------------------
    def add_event(self, id: int, kind: str, *, transient: bool = False,
                  base: Ty = PUBLIC, base_addr: Ty = PUBLIC, name: str = "",
                  is_receiver: bool = False) -> Event:
        e = Event(id, kind, transient, base, base_addr, name, is_receiver)
        self.events[id] = e
        return e

    def add(self, rel: str, src: int, dst: int) -> None:
        getattr(self, rel).add((src, dst))

    # -- queries used by the typing rules ------------------------------------
    def rf_sources(self, r: int):
        return [w for (w, rr) in self.rf if rr == r]

    def rfx_sources(self, r: int):
        return [w for (w, rr) in self.rfx if rr == r]

    def data_sources(self, y: int):
        return [x for (x, yy) in self.data if yy == y]

    def addr_sources(self, m: int):
        return [e for (e, mm) in self.addr if mm == m]

    def ctrl_branches(self, u: int):
        return [b for (b, uu) in self.ctrl if uu == u]

    def memory_events(self):
        return [e for e in self.events.values() if e.is_memory()]

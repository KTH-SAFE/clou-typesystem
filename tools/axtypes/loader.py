"""Load Clou's `cloupy_graph_*.json` exports into the axtypes Graph model, and
instantiate the paper's confidentiality policy for Clou's threat model.

Clou benchmarks have no explicit secret labels: the threat model is that a
*transient* memory access at an attacker-controlled (potentially out-of-bounds)
address may read an arbitrary secret.  We instantiate the paper's seeds
accordingly (this is the same role rfx(w_sec, 5S) plays in the Spectre-v1 case
study -- the transient access is the point where a secret enters):

    seed rule:  a transient READ event that has >= 1 incoming `addr` edge
                (its effective address is computed from another event's value,
                i.e. an array/table access that can go out of bounds) gets
                BaseVal = <L,H>.  Fixed-location transient reads (no incoming
                addr, e.g. reloading a spilled index from its own stack slot)
                stay <L,L>.

Everything committed, and every write/branch, is public <L,L>.

The JSON schema (cloupy-graph-v1): events have id/name/kind/exec_mode and edges
have kind in {po,tfo,rf,rfx,data,addr,ctrl}.  Clou maps ADDR_GEP -> "addr".
"""
from __future__ import annotations
import json

from graph import Graph, READ, WRITE, BRANCH, SPECIAL
from lattice import PUBLIC, LEAK

_KIND = {"read": READ, "write": WRITE, "branch": BRANCH,
         "special": SPECIAL, "receiver": SPECIAL, "other": "other"}


def load_clou_graph(path: str, secret_seed: bool = True) -> Graph:
    with open(path) as f:
        d = json.load(f)
    assert d.get("version") == "cloupy-graph-v1", d.get("version")
    g = Graph()
    for e in d["events"]:
        kind = _KIND.get(e["kind"], "other")
        g.add_event(e["id"], kind,
                    transient=(e.get("exec_mode") == "spec"),
                    name=e.get("name", ""),
                    is_receiver=bool(e.get("is_receiver")))
    for e in d["edges"]:
        k = e["kind"]
        if k in ("rf", "rfx", "data", "addr", "ctrl", "po", "tfo"):
            g.add(k, e["src"], e["dst"])

    if secret_seed:
        apply_clou_secret_policy(g)
    return g


def apply_clou_secret_policy(g: Graph) -> None:
    """Seed transient array-reads as <L,H> (see module docstring)."""
    has_incoming_addr = {m for (_e, m) in g.addr}
    for ev in g.events.values():
        if ev.kind == READ and ev.transient and ev.id in has_incoming_addr:
            ev.base = LEAK
        else:
            ev.base = PUBLIC

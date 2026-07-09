# axtypes — value-sensitive type system for Clou (Phase 0 prototype)

A Python implementation of the two-layer, value-sensitive information-flow type
system from *"A Value-Sensitive Type System for Axiomatic Leakage Models"*,
running over the LCM execution graphs that Clou already produces.

This is **Phase 0** of integrating the type system into Clou: a reference
implementation of the calculus, validated against the paper's four case studies
*and* against real leakage-witness graphs exported by the LLVM-18 Clou. It is
the specification the C++ port (Phases 1–3) is checked against.

## Layout
- `lattice.py`   — two-point lattice + pair type `⟨ℓA,ℓT⟩` with invariant ℓA⊑ℓT
- `graph.py`     — execution-graph model (events + rf/rfx/data/addr/ctrl)
- `typecheck.py` — event typing (BASE/RF/DATA/T-RFX least fixpoint), observation
                   typing (D-Addr/D-Data/D-Pred/D-Ctrl), refinement, containment
- `cases.py`     — the paper's 4 case studies (Spectre-v1, SLH, v4, RSB) as graphs
- `loader.py`    — load Clou `cloupy_graph_*.json` + the Clou threat-model seed policy
- `check.py`     — CLI: containment check over exported graphs
- `tests/`       — unit tests (calculus + case studies) and integration tests
                   over real Clou witness graphs (`tests/data/`)

## Run
```sh
# tests
cd tools/axtypes && PYTHONPATH=. python3 -m unittest discover -s tests -v
# check a Clou export
python3 check.py /path/to/clou-out-dir
```

## Confidentiality model on Clou benchmarks
Clou's litmus/crypto tests have no secret labels; the threat model is that a
*transient* access at an attacker-controlled (possibly OOB) address may read an
arbitrary secret. `loader.apply_clou_secret_policy` instantiates the paper's
seeds accordingly: a transient read with an incoming `addr` edge (an array/table
access that can go out of bounds) is seeded `⟨L,H⟩` — the same role
`rfx(w_sec, 5S)` plays in the Spectre-v1 case study. Containment then flags the
transmitter whose *address observation* is `⟨L,H⟩`, reproducing Clou's own
detection. Disabling the seed (`--no-seed`) makes every graph trivially
contained — confirming leaks arise only from the confidentiality seeds.

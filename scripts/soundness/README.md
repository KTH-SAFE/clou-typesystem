# Soundness test suite

Tests that the value-sensitive containment engine **does not miss leaks**
(`flagged ⊇ real leaks`). Soundness is checked separately from precision (false
positives) — the only relation these harnesses assert is a *superset* one.

Requires a built plugin at `build-clean/src/libclou.so` (or pass `--plugin`).

| harness | idea | assertion |
|---|---|---|
| `metamorphic.py` | leak-preserving transforms of the v1/v4 gadgets | every mutant stays flagged |
| `difffuzz.py` | random Spectre-shaped functions, two engines | `transmitters(containment) ⊇ transmitters(SMT)` per function; minimizes violations |
| `graph_complete.py` | over-approx graph vs SMT witnesses | every witness `rf/rfx/data/addr/ctrl` edge is in the over-approximation |

```sh
python3 scripts/soundness/metamorphic.py
python3 scripts/soundness/difffuzz.py -n 300 --seed 0
python3 scripts/soundness/graph_complete.py
```

## What they found
- `metamorphic.py`: a **pre-existing Clou gap** — `switch`-guarded gadgets are
  missed by *both* engines (Clou models only conditional-branch speculation).
  Recorded as a documented known-gap; a fix would model `SwitchInst` as a
  speculation primitive.
- `graph_complete.py`: a **real soundness bug** in the containment engine's
  alias-based `rf/rfx` pruning (dropped feasible edges). Fixed by making alias
  pruning opt-in (`CLOU_AXTYPES_ALIAS_PRUNE`), sound default OFF.

These are the layers most likely to surface missed leaks; the full strategy
(ground-truth suites, third-party differential oracles, per-run certificates
against the Isabelle calculus) is in `docs/value-sensitive-types.md`.

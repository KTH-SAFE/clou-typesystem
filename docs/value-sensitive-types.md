# Value-Sensitive Type System for Clou

Implementation of the two-layer, value-sensitive information-flow type system
from *"A Value-Sensitive Type System for Axiomatic Leakage Models"* on top of
Clou's LCM execution graphs. The type system classifies **what confidential
quantity** a graph pattern carries, adding a confidentiality dimension and a
`containment` (stability) detection criterion to Clou.

Delivered in four phases, each independently tested.

## Phase 0 — reference implementation (Python) ✅
`tools/axtypes/` — the calculus, validated against the paper and real Clou graphs.
- pair lattice `⟨ℓA,ℓT⟩` with invariant ℓA⊑ℓT (`lattice.py`)
- event typing (BASE/RF/DATA/T-RFX least fixpoint) + observation typing
  (D-Addr/D-Data/D-Pred/D-Ctrl) + refinement + containment (`typecheck.py`)
- the paper's 4 case studies (Spectre-v1, SLH, v4, RSB) reproduced with **exact**
  types (`cases.py`)
- loader + Clou threat-model secret policy for `cloupy_graph_*.json` (`loader.py`)
- **28 unit + integration tests pass** (`tests/`), incl. real witness graphs.
Run: `cd tools/axtypes && PYTHONPATH=. python3 -m unittest discover -s tests -v`

## Phase 1 — C++ type checker + diff harness ✅
`src/axtypes/` — a pure-C++ (no LLVM/Z3) mirror of the Python reference.
- `lattice.h`, `graph.h`, `typecheck.{h,cc}` — same rules, same results
- `test_axtypes.cc` — the 4 case studies + rules as a ctest (`axtypes_unit`)
- wired into `src/leakage/leakage.cc`: on every SMT leakage witness it runs the
  containment checker and logs agreement (`AXTYPES: ... agree=yes/no`).
- `scripts/axtypes-diff.sh`: **51/51 witnesses agree** with the SMT engine.

## Phase 2 — containment as the detection engine ✅ (sound)
`src/aeg/axtypes_engine.cc` — `AEG::test_axtypes()`, selected with
`CLOU_AXTYPES_ENGINE=1`. Replaces the per-transmitter **SMT non-interference
search** with a single static pass:
1. build a **model-free over-approximated** graph from the AEG (an edge is
   included if its existence predicate is not provably false; a read is possibly
   transient likewise; rf/rfx pruned by Clou's alias analysis);
2. seed confidentiality (transient array-reads → `⟨L,H⟩`);
3. `check_containment`: every unstable `⟨L,H⟩` AddrObs/CtrlObs is a transmitter.

No SMT solver in the detection loop — pure monotone dataflow, the paper's thesis.
- `scripts/axtypes-engine-cmp.sh`: **sound on all 23 litmus tests** — never
  misses a transmitter the SMT engine reports.
- **Precision:** it over-approximates (extra transmitters) because it lacks the
  attacker-control/universality filter Clou uses and, absent refinement facts,
  cannot discharge semantic mitigations (masking/bounds). This is the paper's
  expected soundness-for-precision trade; precision is recovered by Phase 3
  refinement and (future) an integrity filter.

## Phase 3 — refinement + branch handling ✅ / RSB + SMT-shrink scoped ⏳
- **Refinement client** ✅ (`AEG::test_axtypes`, `CLOU_CT_SAFE=line:col,...`):
  supplies externally-justified "address is safe" facts that lower an AddrObs to
  public — the paper's Section V.D, no rule changes. Demonstrated:
  `scripts/axtypes-refine-demo.sh` (pht1: 1 transmitter → 0 after refinement).
- **Branch events** ✅ handled *without* reifying branch nodes: `CtrlTy` unifies
  the paper convention (ctrl from a branch → `PredTy`) with Clou's (ctrl from the
  deciding read → its value type). This fixed control-flow (`mode=branch-predicate`)
  detection.
- **Spectre-RSB graph family** ⏳ the type system already handles RSB (case study
  passes), but Clou does not *construct* RSB graphs (return-target read + poisoned
  rfx + tfo gadget). That is a separate graph-construction feature, not a type
  change.
- **Removing SMT from construction** ⏳ detection no longer uses per-transmitter
  SMT; graph construction still uses alias/SMT. Coarsening that further is future
  work.

## Status of the SMT engine
Unchanged and default. `CLOU_AXTYPES_ENGINE` opts into the containment engine;
without it Clou behaves exactly as before (full litmus regression **88/88**).

## False-positive measurement (old SMT vs new containment) — HONEST RESULT

Measured on code with known ground truth. **The containment engine, as a
detection replacement, produces MORE false positives than the SMT engine, not
fewer.** It is sound (a superset of the SMT transmitters) but much less precise.

| Benchmark (ground truth) | Old Clou (SMT) | New containment (addr) | New (incl. ctrl) |
|---|---|---|---|
| tea (0 leaks) | 0 | 0 | 0 |
| litmus (23, true leaks) | 25 | 62 | — |
| **secretbox v4** (0 real; old raw=FP class §6.2.2) | **18** | **74** | **467** |

The attacker-control gate (`apply_clou_secret_policy_gated`) did **not** help on
secretbox: crypto length/pointer args are themselves attacker-controlled inputs,
so the gate still seeds the buffer accesses. Control transmitters (every event
under a secret-dependent branch) dominate the blow-up (393 of the 467).

Why: the paper's FP *reduction* presumes (a) a precise secret policy from real
labels — not our "every transient array-read is secret" over-approximation,
(b) refinement facts (bounds/masking), and (c) universal-transmitter pattern
filtering. Old Clou's own 18 are the same FP class, reduced to 0 by the manual
§6.2.2 worst-case filter. None of that is automatic here yet.

## Precision roadmap (required before this beats the SMT engine on FPs)
1. **Real secret policy** (annotate actual secrets) instead of the blanket
   transient-read seed — this is the single biggest lever.
2. **Gate/omit control transmitters** unless explicitly requested (they cause
   the 393-vs-18 blow-up); match Clou's transmitter-class parameterisation.
3. **Transmitter-pattern + universality filtering** (addr_gep.(data.rf)*.addr
   with attacker-controlled index), i.e. re-use Clou's own filter logic.
4. Refinement clients that soundly discharge index bounds / SLH masking.
5. Tighter rf/rfx admissibility (alias + window) during construction.

Conclusion: the containment mechanism is implemented, sound, and validated, but
it is **not** a drop-in precision win — reaching (let alone beating) the SMT
engine's false-positive rate needs the precision layers above.

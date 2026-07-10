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

Measured on code with known ground truth, counting **unique transmitter
instructions** (the way Clou's `transmitters.txt` counts). The containment engine
is **sound** (a superset of the SMT transmitters) and, after the precision
filters below, is **~2× noisier** than the SMT engine on crypto — more false
positives, but a modest gap, not the order-of-magnitude blow-up a naive count
suggests.

| Benchmark (ground truth) | Old Clou (SMT) | New containment |
|---|---|---|
| tea (0 leaks) | 0 | 0 |
| litmus (23, true leaks) | 25 | 53 (sound, 0 missed) |
| **secretbox v4** (0 real; §6.2.2 FP class) | **10** | **19** |

A first, **unfair** measurement reported 467 vs 18: it summed per-function
violations *with duplicates* (secretbox inlines the same code into 4 public
functions) and counted **control transmitters** that Clou's UDT/data mode never
reports. Two fixes corrected it:
- **#1 gate control transmitters** by the requested transmitter class
  (`custom_deps` / spectre-v1 branch-predicate mode) — removed the 393
  control-flow flags that dominated the blow-up;
- **#3 universal-transmitter seed** — seed a transient read `<L,H>` only when its
  index arrives via `addr_gep` from an attacker-controlled value (Clou-pht's
  universal-data-transmitter pattern).

Deduping and applying #1/#3 brought secretbox from 467 → **19** (vs SMT 10) and
litmus from 74 → **36** (vs SMT 25), with soundness preserved (0 missed on 23
litmus tests).

The residual ~2× gap is **observation-side** over-approximation: the model-free
graph includes every *possible* rf/rfx forwarding, whereas the SMT engine prunes
infeasible ones. Closing it needs feasibility pruning during construction (the
"shrink SMT in construction" item) — the type layer itself is not the bottleneck.
Old Clou's own 10 are the same §6.2.2 FP class, reduced to 0 only by a *manual*
worst-case filter; neither engine reaches 0 automatically.

## Refinement discharge procedures (paper Sec V.D)

`Refine_Phi` is an auditable discharge pipeline (`src/axtypes/refine.h`,
`src/aeg/axtypes_engine.cc`), not an oracle: the operator only lowers the target
component, only for a discharged obligation, and an **active** runtime guard
discards the refined result if any procedure ever adds a flag (so a buggy
procedure costs precision, never soundness). Every discharge is logged
(`REFINE-FACT: ...`). Registry, cheapest first:

| Procedure | Obligation | Kind | Status | Test |
|---|---|---|---|---|
| **known-bits** | `stable_T(AddrObs)` via **single-cache-line** confinement (base-aligned, bounded byte offset) | proven | **implemented** | discharges one aligned line; **refuses** `B[secret&mask]*stride` |
| **SLH** (`tfo`-based) | `stable_T(AddrObs)`: hardened index → constant on the transient path | contract fact (trusts the `__clou_slh` marker); `tfo`-gated to transient transmitters, lowers only ℓT | **implemented** | discharges hardened access; **refuses** the unhardened leak |
| **manual** allowlist (`CLOU_CT_SAFE`) | any `AddrObs` | trusted, audited | **implemented** | discharges + logs |
| **bound-domination** | `stable_T(ValObs)`: access reads in-bounds public data | proven (needs `tfo`-out-of-range check) | designed | — |
| **relational** (public table) | `stable_T(ValObs)` 2-safety | proven (self-composition + SMT) | designed | — |

Soundness note: **known-bits** is a *proof* (it gates on cache-line stability, so
it correctly refuses `secret & 0xff`, which confines to a public *range* but
still touches 256 lines — the Spectre-v1 leak). **SLH** and **manual** are
*trusted contract facts*: a wrong marker/entry is a false negative, recorded in
the audit log — exactly the status of `phi_slh` in the paper. Regression:
`scripts/axtypes-refine-test.sh` (5/5), litmus sound (0 missed), ctest 89/89.

## Soundness test suite (`scripts/soundness/`)

Soundness = **no missed leaks** (`flagged ⊇ real leaks`), tested separately from
precision:
- **`metamorphic.py`** — leak-preserving transforms of the v1/v4 gadgets must all
  stay flagged (25 v1 + 3 v4 variants). *Found* a pre-existing Clou gap: gadgets
  guarded by a `switch` are missed by both engines (Clou models only
  conditional-branch speculation); recorded as a documented known-gap.
- **`difffuzz.py`** — random Spectre-shaped functions; assert
  `transmitters(containment) ⊇ transmitters(SMT)` per function, delta-minimizing
  any violation. 650 functions / 4 seeds: 0 violations.
- **`graph_complete.py`** — every edge in an SMT witness must be in the
  over-approximated graph. *Found* a real soundness bug I had introduced: the
  alias-based `rf/rfx` pruning dropped feasible edges (Clou's `compute_alias`
  reports `NoAlias` where the SMT model still admits the edge — pointer
  parameters, transient aliasing per ISCA sec 5.2). **Fix:** alias pruning is now
  an opt-in precision heuristic (`CLOU_AXTYPES_ALIAS_PRUNE`), OFF by default; the
  sound default keeps every possible edge. Cost: litmus FP 36 -> 53 (still sound).

### Can the lost precision be recovered soundly? (SMT-feasibility pruning)
`CLOU_AXTYPES_SMT_PRUNE=1` replaces the alias heuristic with a *sound* per-edge
check: an `rf/rfx` edge is dropped only if the AEG constraints prove
`exists(kind,src,dst)` UNSAT, so no realizable edge is ever dropped
(graph-completeness still passes with it on). **Finding: it recovers no litmus
precision (53 -> 53).** The `NoAlias` `rf/rfx` edges the alias heuristic dropped
are all *satisfiable*, so a sound check keeps them — i.e. **the precision the
alias heuristic bought was unsound** (it dropped feasible edges). It also costs
~3x runtime (re-introducing the solver it was meant to avoid). Conclusion: the
sound over-approximation's extra FPs are not edge-infeasibility artifacts; the
real precision lever is at the *type* level (a discriminating secret policy,
refinement), not edge pruning.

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

#pragma once

// Refinement operator, fact database, and discharge-procedure registry
// (paper's Section V.D, made operational).
//
// The operator contract (invariants the implementation must never break):
//   Refine_Phi(o, tau) = <pi_A(tau), pi_A(tau)>   if  Phi |- stable_T(o)
//                      = tau                        otherwise
//   (1) it lowers pi_T to pi_A (never below), and never reads or writes pi_A;
//       lowering to pi_A rather than to L keeps the pair-type invariant
//       pi_A <= pi_T (paper Sec. V-D).  For a flagged <L,H> observation the two
//       agree (both give <L,L>); they differ only for a stable <H,H>, where
//       lowering pi_T to L would break the invariant, so we lower to pi_A = H.
//   (2) it fires only on a discharged obligation (no fact => identity);
//   (3) the obligation is always stable_T(o) -- the same predicate containment
//       checks.  A procedure proving anything weaker is a soundness bug.
//
// Consequence (with Proposition 1 monotonicity): an unsound discharge can only
// turn a true <L,H> into <L,L>, i.e. drop a flag -> a *false negative in this
// observation*, never a false positive elsewhere.  So a buggy discharge costs
// PRECISION, and only for the observation it (wrongly) discharged -- the rest of
// the analysis is unaffected.  This is what lets discharge procedures be added
// incrementally without endangering the soundness of the whole.
//
// NOTE on responsibility split: this header is LLVM-free.  It defines the
// bookkeeping (obligations, the fact DB, the operator).  The *discharge
// procedures* that establish stable_T(o) are LLVM/graph-aware and live on the
// Clou side (src/aeg/refine_discharge.*); they populate a FactDB, which is then
// turned into a RefineOp here.

#include <cstdio>
#include <set>
#include <string>
#include <utility>
#include <vector>

#include "lattice.h"
#include "typecheck.h"  // RefineOp

namespace axtypes {

// The obligation an observation must discharge to be lowered.  `obs` names the
// observation family (AddrObs/CtrlObs/ValObs/...) and `eid` the carrier event.
struct Obligation {
    std::string obs;
    int eid;
    bool operator<(const Obligation& o) const {
        return std::tie(obs, eid) < std::tie(o.obs, o.eid);
    }
};

// A discharged fact: the obligation, which procedure discharged it, and a
// human-readable location, so the trusted/assumed set is auditable.
struct DischargedFact {
    Obligation ob;
    std::string source;   // "manual", "known-bits", "bound", "relational"
    std::string loc;      // e.g. "14:24"
};

// The fact database Phi_G for one graph.
class FactDB {
public:
    void add(const std::string& obs, int eid, const std::string& source,
             const std::string& loc = "") {
        discharged_.insert({obs, eid});
        log_.push_back({{obs, eid}, source, loc});
    }
    bool proves_stable_T(const std::string& obs, int eid) const {
        return discharged_.count({obs, eid}) > 0;
    }
    const std::vector<DischargedFact>& log() const { return log_; }

    // Audit trail: every observation lowered on trust vs. proof.
    void dump(std::FILE *f = stderr) const {
        for (const auto& d : log_)
            std::fprintf(f, "REFINE-FACT: %s(%d) discharged by %s%s%s\n",
                         d.ob.obs.c_str(), d.ob.eid, d.source.c_str(),
                         d.loc.empty() ? "" : " @ ", d.loc.c_str());
    }

private:
    std::set<Obligation> discharged_;
    std::vector<DischargedFact> log_;
};

// Build the operator from a fact DB.  Enforces contract rules (1)-(2)
// structurally: lowers pi_T to pi_A only for discharged obligations, and
// asserts the result is <= the input (never raises).
inline RefineOp make_refine(const FactDB& db) {
    return [&db](const std::string& obs, int eid, Ty tau) -> Ty {
        if (!db.proves_stable_T(obs, eid)) { return tau; }       // rule (2)
        Ty refined(tau.a, tau.a);                                // rule (1): pi_T -> pi_A
        assert(lvl_leq(refined.t, tau.t) && "refinement must not raise pi_T");
        assert(refined.a == tau.a && "refinement must not touch pi_A");
        return refined;
    };
}

}  // namespace axtypes

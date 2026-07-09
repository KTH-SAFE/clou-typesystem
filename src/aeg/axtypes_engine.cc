// Phase 2: containment-as-detection.
//
// Builds a model-free, over-approximated concrete graph from the AEG and runs
// the value-sensitive containment (stability) check to report transmitters --
// the static replacement for the per-transmitter SMT search in AEG::test().
//
// The over-approximation is sound in the paper's sense: an edge is included if
// it is *possibly* present (its existence predicate does not simplify to
// literal false), and a read is treated as *possibly transient* likewise.
// Extra edges can only raise observation types, so no true leak is missed.

#include "aeg.h"
#include "aeg/node.h"
#include "aeg/edge.h"
#include "inst.h"
#include "util/llvm.h"

#include "axtypes/typecheck.h"
#include "axtypes/clou_policy.h"

#include <llvm/IR/Instructions.h>
#include <llvm/IR/Module.h>

#include <unordered_set>
#include <utility>
#include <vector>

namespace aeg {

namespace {

// possibly-true: the expr is not provably false (over-approximation).
bool possibly(const z3::expr& e) {
    return e.simplify().bool_value() != Z3_L_FALSE;
}

axtypes::Kind node_kind(const Node& node) {
    if (node.inst->is_entry() || node.inst->is_exit()) {
        return axtypes::Kind::Special;
    }
    // Classify by memory behaviour first: this catches library calls that Clou
    // models as memory accesses (e.g. memcmp), whose Inst::kind() is not
    // LOAD/STORE but which do read/write.
    if (node.may_read())  { return axtypes::Kind::Read; }
    if (node.may_write()) { return axtypes::Kind::Write; }
    if (const llvm::Instruction *I = node.inst->get_inst()) {
        if (llvm::isa<llvm::BranchInst>(I) || llvm::isa<llvm::SwitchInst>(I)) {
            return axtypes::Kind::Branch;
        }
    }
    return axtypes::Kind::Other;
}

}  // namespace

void AEG::test_axtypes(TransmitterOutputIt out) {
    axtypes::Graph g;

    std::vector<NodeRef> refs;
    for (const NodeRef ref : node_range()) {
        const Node& node = lookup(ref);
        // A node is possibly transient if it can be fetched under tfo (over-
        // approximate with the symbolic predicate).  Always-committed nodes
        // have trans == false and are therefore not seeded.
        const bool transient = possibly(node.trans);
        g.add_event(static_cast<int>(ref), node_kind(node), transient,
                    axtypes::PUBLIC, axtypes::PUBLIC,
                    util::to_string(*node.inst), node.inst->is_exit(),
                    /*attacker=*/static_cast<bool>(node.attacker_taint));
        refs.push_back(ref);
    }

    // Information-flow edges (addr/data/ctrl), over-approximated: include an
    // edge if it is possibly present.
    const auto collect = [&] (Edge::Kind kind, axtypes::Rel& rel) {
        for_each_edge(kind, [&] (NodeRef src, NodeRef dst, const Edge& e) {
            if (possibly(e.exists)) {
                g.add(rel, static_cast<int>(src), static_cast<int>(dst));
            }
        });
    };
    collect(Edge::ADDR, g.addr);
    collect(Edge::ADDR_GEP, g.addr);   // addr_gep is a specialisation of addr
    collect(Edge::DATA, g.data);
    collect(Edge::CTRL, g.ctrl);

    // Value-carrying rf/rfx are pseudo edges (not stored explicitly).  Include
    // every possibly-present one so store-to-load forwarding (data.rf chains,
    // e.g. a spilled OOB value reloaded before use as an address) carries the
    // confidentiality seed.  Pruned by exists_src/exists_dst as in the export.
    for (const Edge::Kind kind : {Edge::RF, Edge::RFX}) {
        axtypes::Rel& rel = (kind == Edge::RF) ? g.rf : g.rfx;
        for (const NodeRef src : refs) {
            if (!possibly(exists_src(kind, src))) { continue; }
            for (const NodeRef dst : refs) {
                if (!possibly(exists_dst(kind, dst))) { continue; }
                // Prune by alias: a read can only source from a same-address
                // write.  Dropping definitely-non-aliasing pairs removes the
                // spurious cross-array rf edges that otherwise over-approximate
                // wildly, while keeping same-slot spill forwarding (MustAlias).
                if (compute_alias(src, dst) == llvm::AliasResult::NoAlias) { continue; }
                if (possibly(exists(kind, src, dst))) {
                    g.add(rel, static_cast<int>(src), static_cast<int>(dst));
                }
            }
        }
    }

    // Phase 3: refinement client.  The paper's refinement interface lowers a
    // target observation to public when an externally-justified fact proves it
    // collapses (e.g. SLH masking, an index bound).  Facts are supplied out of
    // band: CLOU_CT_SAFE lists "line:col" locations whose address observation
    // is proven safe.  This plays exactly the role phi_slh does in Case Study 2
    // and changes no typing rule -- only the analysis input.
    std::unordered_set<std::string> ct_safe_locs;
    if (const char *env = ::getenv("CLOU_CT_SAFE")) {
        std::string s(env), tok;
        std::stringstream ss(s);
        while (std::getline(ss, tok, ',')) {
            if (!tok.empty()) { ct_safe_locs.insert(tok); }
        }
    }
    const auto loc_of = [&] (int eid) -> std::string {
        if (const llvm::Instruction *I = lookup(static_cast<NodeRef>(eid)).inst->get_inst()) {
            if (const llvm::DebugLoc& dl = I->getDebugLoc()) {
                return std::to_string(dl.getLine()) + ":" + std::to_string(dl.getCol());
            }
        }
        return {};
    };
    axtypes::RefineOp refine = [&] (const std::string& obs, int eid,
                                    axtypes::Ty tau) -> axtypes::Ty {
        if (obs == "AddrObs" && !ct_safe_locs.empty() && ct_safe_locs.count(loc_of(eid)))
            return axtypes::Ty(tau.a, tau.a);  // refined to public
        return tau;
    };

    // Confidentiality seeds for the Clou threat model, then containment.
    // Default: attacker-control-gated (universality filter).  CLOU_AXTYPES_UNGATED=1
    // uses the raw over-approximation (every transient array-read is secret).
    if (const char *u = ::getenv("CLOU_AXTYPES_UNGATED"); u && std::string(u) != "0") {
        axtypes::apply_clou_secret_policy(g);
    } else {
        axtypes::apply_clou_secret_policy_gated(g);
    }
    const auto cr = axtypes::check_containment(g, refine);

    // Each unstable observation is a transmitter: an unstable AddrObs is an
    // address (data) transmitter; an unstable CtrlObs is a control-flow
    // transmitter (its execution is guarded by a secret-dependent branch).
    unsigned n_addr = 0, n_ctrl = 0;
    for (const auto& v : cr.violations) {
        if (v.obs_name == "AddrObs") { ++n_addr; } else { ++n_ctrl; }
        const Node& node = lookup(static_cast<NodeRef>(v.eid));
        if (const llvm::Instruction *I = node.inst->get_inst()) {
            *out++ = I;
        }
    }

    llvm::errs() << "AXTYPES-ENGINE: " << function_name()
                 << " transmitters=" << cr.violations.size()
                 << " addr=" << n_addr << " ctrl=" << n_ctrl << "\n";
}

}  // namespace aeg

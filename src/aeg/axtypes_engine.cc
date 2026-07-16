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
#include "config.h"

#include "axtypes/typecheck.h"
#include "axtypes/clou_policy.h"

#include <llvm/IR/Instructions.h>
#include <llvm/IR/Module.h>
#include <llvm/Analysis/ValueTracking.h>
#include <llvm/Support/KnownBits.h>
#include <llvm/Transforms/Utils/PromoteMemToReg.h>
#include <functional>

#include "axtypes/refine.h"

#include <fstream>
#include <optional>
#include <set>
#include <sstream>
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

    // Track addr_gep edges separately (index -> access via getelementptr) for
    // the universality filter (#3): Clou-pht only treats a transient access as
    // a universal-data-transmitter source when its index is supplied through an
    // addr_gep (array indexing), not a base pointer.
    axtypes::Rel addr_gep;
    for_each_edge(Edge::ADDR_GEP, [&] (NodeRef src, NodeRef dst, const Edge& e) {
        if (possibly(e.exists)) { addr_gep.insert({static_cast<int>(src), static_cast<int>(dst)}); }
    });

    // Value-carrying rf/rfx are pseudo edges (not stored explicitly).  Include
    // every possibly-present one so store-to-load forwarding (data.rf chains,
    // e.g. a spilled OOB value reloaded before use as an address) carries the
    // confidentiality seed.  Pruned by exists_src/exists_dst as in the export.
    const bool alias_prune = [] {
        const char *p = ::getenv("CLOU_AXTYPES_ALIAS_PRUNE");
        return p && std::string(p) != "0";
    }();
    const bool smt_prune = [] {
        const char *p = ::getenv("CLOU_AXTYPES_SMT_PRUNE");
        return p && std::string(p) != "0";
    }();

    // Optional SMT-feasibility solver (sound precision recovery, OFF by
    // default).  An rf/rfx edge is dropped only if the AEG constraints prove
    // exists(kind,src,dst) UNSAT -- so every edge realizable in a concrete
    // execution (hence every witness edge) is kept, unlike the alias heuristic.
    // Replicates the DetectorJob's constraint set over the whole function.
    std::optional<z3::solver> feas;
    if (smt_prune) {
        feas.emplace(make_solver());
        NodeRefSet all;
        for (const NodeRef ref : node_range()) { all.insert(ref); }
        const AssertFunc add = [&] (const z3::expr& e, const std::string&) { feas->add(e); };
        constrain_arch(all, add);
        constrain_exec(all, add);
        constrain_tfo(all, add);
        constrain_comx(all, add);
        constrain_aliases(all, add);
        for_each_edge([&] (NodeRef, NodeRef, const Edge& e) { e.constraints.add_to(add); });
        constraints.add_to(add);
    }

    // Scalability.  The naive enumeration is O(n^3): n^2 candidate pairs, and
    // exists(rf/rfx) is itself O(n) -- rf_exists walks all prior writes to build
    // the "src is the last writer" memory array; rfx_exists scans all nodes for an
    // "intervening" xstate write.  Fully-unrolled crypto (a Salsa20 core is ~2000
    // nodes) makes this intractable.  Three points below:
    //
    //   (1) EXACT hoist: precompute the single-endpoint source/sink candidate
    //       sets once, instead of re-evaluating exists_dst per (src,dst) pair.
    //
    //   (2) SOUND over-approximation (default): the containment engine only needs
    //       an over-approximate graph.  The O(n) inner walks compute a
    //       *refinement* -- rf's "last writer", rfx's "no intervening write" --
    //       that can only ever REMOVE edges (exists = precond && refinement).
    //       Dropping it and building edges from the O(1) precondition alone
    //       (same location + correct access order) yields a sound SUPERSET: by
    //       Prop. 1 monotonicity, extra value-flow edges only raise observation
    //       types, never hide a leak.  This makes construction O(n^2).  Special
    //       (entry/exit) node pairs keep bespoke exists() handling (O(1) of them).
    //       The exact O(n^3) path is available via CLOU_AXTYPES_EXACT_COM for
    //       precision studies on small functions.
    //
    //   (3) OPT-IN alias prune (off): UNSOUND even for rf -- Clou's memory model
    //       admits aliasing (store-to-load forwarding) that compute_alias rules
    //       out, so it drops witness rf edges (stl1.c).  A/B knob only.
    const bool rf_alias_prune = [] {
        const char *p = ::getenv("CLOU_AXTYPES_RF_ALIAS_PRUNE");
        return p && std::string(p) != "0";       // OFF by default (unsound)
    }();
    const bool exact_com = [] {
        const char *p = ::getenv("CLOU_AXTYPES_EXACT_COM");
        return p && std::string(p) != "0";       // OFF by default (use O(n^2) over-approx)
    }();
    for (const Edge::Kind kind : {Edge::RF, Edge::RFX}) {
        axtypes::Rel& rel = (kind == Edge::RF) ? g.rf : g.rfx;

        // (1) Precompute the source/sink candidate sets once.  exists_src and
        // exists_dst each depend on one endpoint, so evaluating them per
        // (src,dst) pair repeated their O(n) Z3 simplifications n times over.
        std::vector<NodeRef> srcs, dsts;
        for (const NodeRef ref : refs) {
            if (possibly(exists_src(kind, ref))) { srcs.push_back(ref); }
            if (possibly(exists_dst(kind, ref))) { dsts.push_back(ref); }
        }

        for (const NodeRef src : srcs) {
            const bool src_special = lookup(src).is_special();
            for (const NodeRef dst : dsts) {
                // (2) Opt-in alias pruning, architectural rf ONLY (off by
                // default -- unsound in Clou's model, see comment above; the
                // graph-completeness test rejects it).  Never applied to rfx.
                if (kind == Edge::RF && rf_alias_prune &&
                    !src_special && !lookup(dst).is_special() &&
                    compute_alias(src, dst) == llvm::AliasResult::NoAlias) {
                    continue;
                }
                // Edge existence: exact O(n) exists() only for special-node
                // pairs (bespoke handling; O(1) of them) or when EXACT_COM is
                // requested; otherwise the O(1) sound-superset precondition.
                z3::expr ex = context.FALSE;
                if (exact_com || src_special || lookup(dst).is_special()) {
                    ex = exists(kind, src, dst);
                } else if (kind == Edge::RF) {
                    ex = com_exists_precond(src, dst, WRITE, READ);
                } else {  // RFX
                    const z3::expr pc = comx_exists_precond(src, dst, XSWRITE, XSREAD);
                    ex = pc.is_false() ? context.FALSE
                                       : (pc && Node::xsaccess_order_less(*this)(src, dst));
                }
                if (!possibly(ex)) { continue; }
                // Legacy opt-in heuristics (kept for A/B study; the sound rf
                // prune above subsumes their sound part for the rf relation):
                //  * alias_prune (UNSOUND, off): drops NoAlias rfx edges too.
                //  * smt_prune (SOUND, off): drops only AEG-infeasible edges.
                if (compute_alias(src, dst) == llvm::AliasResult::NoAlias) {
                    if (alias_prune) { continue; }
                    if (smt_prune) {
                        feas->push();
                        feas->add(ex);
                        const z3::check_result r = feas->check();
                        feas->pop();
                        if (r == z3::unsat) { continue; }
                    }
                }
                g.add(rel, static_cast<int>(src), static_cast<int>(dst));
            }
        }
    }

    // Graph-completeness harness hook: dump the over-approximated value/
    // observation edges so a test can confirm every concrete SMT-witness edge is
    // present here (a missing edge would be a missed value flow -> missed leak).
    if (const char *dd = ::getenv("CLOU_AXTYPES_DUMP_GRAPH")) {
        std::ofstream ofs(std::string(dd) + "/" + function_name() + ".overapprox");
        const auto dump = [&] (const char *k, const axtypes::Rel& r) {
            for (const auto& [s, d] : r) { ofs << k << " " << s << " " << d << "\n"; }
        };
        dump("addr", g.addr); dump("data", g.data); dump("ctrl", g.ctrl);
        dump("rf", g.rf); dump("rfx", g.rfx);
    }

    // Confidentiality seeds for the Clou threat model.
    // Default (universal-data-transmitter focus): seed a transient read <L,H>
    // iff its index arrives via addr_gep from an attacker-controlled value --
    // the array-indexing pattern an attacker can steer out of bounds (#1+#3).
    // CLOU_AXTYPES_UNGATED=1 falls back to the raw over-approximation (every
    // transient array-read is secret).
    if (const char *u = ::getenv("CLOU_AXTYPES_UNGATED"); u && std::string(u) != "0") {
        axtypes::apply_clou_secret_policy(g);
    } else {
        for (auto& [id, e] : g.events) { e.base = axtypes::PUBLIC; }
        for (const auto& [idx, acc] : addr_gep) {
            auto ae = g.events.find(acc);
            auto ie = g.events.find(idx);
            if (ae != g.events.end() && ie != g.events.end() &&
                ae->second.kind == axtypes::Kind::Read && ae->second.transient &&
                ie->second.attacker) {
                ae->second.base = axtypes::LEAK;
            }
        }
    }

    // ---- Refinement (paper Section V.D), as a discharge registry --------------
    const auto loc_of = [&] (int eid) -> std::string {
        if (const llvm::Instruction *I = lookup(static_cast<NodeRef>(eid)).inst->get_inst())
            if (const llvm::DebugLoc& dl = I->getDebugLoc())
                return std::to_string(dl.getLine()) + ":" + std::to_string(dl.getCol());
        return {};
    };

    // discharge procedure: known-bits single-cache-line confinement.
    // Discharges stable_T(AddrObs(m)) ONLY when the effective address is
    // provably confined to a single cache line (or constant).  Confining an
    // index to a public *range* is NOT enough -- B[secret & 0xff] stays within
    // [0,256) yet touches 256 cache lines, which is exactly the Spectre-v1 leak.
    // So the gate is on the byte-span of the address at cache-line granularity,
    // and it therefore *refuses* the masked-index leak.
    constexpr uint64_t CACHE_LINE = 64;
    const auto discharge_known_bits = [&] (int eid, uint64_t& maxoff_out) -> bool {
        maxoff_out = ~0ull;
        const llvm::Instruction *I = lookup(static_cast<NodeRef>(eid)).inst->get_inst();
        if (!I) { return false; }
        const llvm::Value *ptr = nullptr;
        if (const auto *L = llvm::dyn_cast<llvm::LoadInst>(I)) { ptr = L->getPointerOperand(); }
        else if (const auto *S = llvm::dyn_cast<llvm::StoreInst>(I)) { ptr = S->getPointerOperand(); }
        if (!ptr) { return false; }
        const auto *GEP = llvm::dyn_cast<llvm::GetElementPtrInst>(ptr);
        if (!GEP) { return false; }
        const llvm::DataLayout& DL = I->getModule()->getDataLayout();
        const uint64_t stride = DL.getTypeAllocSize(GEP->getResultElementType());
        // Handle a single variable index (the array-access case); bail otherwise.
        const llvm::Value *var_idx = nullptr;
        bool all_const = true;
        for (const llvm::Value *idx : GEP->indices()) {
            if (llvm::isa<llvm::ConstantInt>(idx)) { continue; }
            all_const = false;
            if (var_idx) { return false; }   // more than one variable index: bail
            var_idx = idx;
        }
        if (all_const) { maxoff_out = 0; return true; }   // constant address: stable
        llvm::KnownBits kb = llvm::computeKnownBits(var_idx, DL);
        const llvm::APInt hi = ~kb.Zero;                  // largest value consistent with known bits
        if (hi.getActiveBits() > 40) { return false; }    // unbounded -> bail
        // Largest byte offset the address can reach past the base.
        const uint64_t maxoff = (hi.getZExtValue() + 1) * stride;
        maxoff_out = maxoff;
        // Sound single-cache-line condition: the base pointer is line-aligned AND
        // every reachable offset stays within that line, so all low-equivalent
        // runs touch the SAME cache line -> AddrObs is stable.  (Confining the
        // index to a public *range* alone is NOT sufficient: B[secret&0xff]*512
        // has maxoff=131072 >> line and is correctly refused.)
        const llvm::Align base_align = GEP->getPointerOperand()->getPointerAlignment(DL);
        return base_align.value() >= CACHE_LINE && maxoff <= CACHE_LINE;
    };

    // discharge procedure: tfo-based SLH.  Speculative Load Hardening masks a
    // value with the misprediction predicate msf (= 0 on transient paths), so
    // the hardened address collapses to a constant *while speculating*.  msf is
    // dynamic, so static known-bits cannot see it; instead this recognizes the
    // hardening marker the SLH transform emits (a call to __clou_slh*, the
    // marker analogue of the paper's speculation_mask(b)) in the transmitter's
    // address slice, AND gates on the transmitter being transient -- the tfo
    // structure that makes SLH's guarantee applicable.  This lowers only the
    // target component of only the transient transmitter (the pair-type
    // asymmetry).  It is a *contract fact*: soundness rests on the marker
    // faithfully denoting SLH hardening, exactly as phi_slh is supplied in the
    // paper; every such discharge is recorded in the audit log.
    const auto uses_slh_marker = [] (const llvm::Value *root) -> bool {
        std::vector<const llvm::Value *> work{root};
        std::unordered_set<const llvm::Value *> seen;
        int budget = 256;
        while (!work.empty() && budget-- > 0) {
            const llvm::Value *v = work.back(); work.pop_back();
            if (!seen.insert(v).second) { continue; }
            if (const auto *CI = llvm::dyn_cast<llvm::CallInst>(v)) {
                if (const llvm::Function *F = CI->getCalledFunction()) {
                    if (F->getName().starts_with("__clou_slh")) { return true; }
                }
            }
            if (const auto *U = llvm::dyn_cast<llvm::User>(v)) {
                for (const llvm::Value *op : U->operands()) { work.push_back(op); }
            }
        }
        return false;
    };
    const auto discharge_slh = [&] (int eid) -> bool {
        const Node& node = lookup(static_cast<NodeRef>(eid));
        if (!possibly(node.trans)) { return false; }   // SLH masking is transient-only
        const llvm::Instruction *I = node.inst->get_inst();
        if (!I) { return false; }
        const llvm::Value *ptr = nullptr;
        if (const auto *L = llvm::dyn_cast<llvm::LoadInst>(I)) { ptr = L->getPointerOperand(); }
        else if (const auto *S = llvm::dyn_cast<llvm::StoreInst>(I)) { ptr = S->getPointerOperand(); }
        if (!ptr) { return false; }
        return uses_slh_marker(ptr);
    };

    // discharge procedure: bound-domination.  Discharges stable_T(AddrObs(m))
    // when the effective address's variable index is *provably public* -- derived
    // only from arguments (attacker-public, not secret), constants, public
    // integer arithmetic, single-def promotable scalar slots (one reaching
    // definition, so no bypassable store), and constant globals.  Such an index
    // takes the same value on every architectural and transient run, so the
    // address is secret-independent and stable even though it spans a public
    // *range* (which known-bits refuses).  A load from a mutable global or an
    // array element (e.g. secretarray[i]) is NOT public, so a probe whose index
    // reads memory is never discharged.
    //
    // LIMITATION (why this is EXPERIMENTAL/opt-in): treating an llvm::Argument as
    // public is UNSOUND inter-procedurally -- a callee's argument can carry a
    // secret (pht2/pht3 pass the OOB-read secret as a parameter), and this check
    // cannot distinguish it from an attacker-public top-level input.  A sound
    // discharge for the STL/argument class requires the per-observation
    // relational (SMT) check, not syntactic provenance.
    std::function<bool(const llvm::Value *, int)> bd_public =
        [&] (const llvm::Value *V, int budget) -> bool {
        if (budget <= 0 || !V) { return false; }
        if (llvm::isa<llvm::ConstantInt>(V)) { return true; }
        if (llvm::isa<llvm::Argument>(V)) { return true; }
        if (const auto *GV = llvm::dyn_cast<llvm::GlobalVariable>(V)) {
            return GV->isConstant();
        }
        const auto *I = llvm::dyn_cast<llvm::Instruction>(V);
        if (!I) { return false; }
        if (llvm::isa<llvm::BinaryOperator>(I) || llvm::isa<llvm::CastInst>(I)) {
            for (const llvm::Use& op : I->operands()) {
                if (!bd_public(op.get(), budget - 1)) { return false; }
            }
            return true;
        }
        if (const auto *L = llvm::dyn_cast<llvm::LoadInst>(I)) {
            // load of a constant global (immutable public value)
            if (const auto *GV = llvm::dyn_cast<llvm::GlobalVariable>(
                    L->getPointerOperand()->stripPointerCasts())) {
                if (GV->isConstant()) { return true; }
            }
            // load of a single-def promotable scalar slot with a public value
            const auto *AI = llvm::dyn_cast<llvm::AllocaInst>(L->getPointerOperand());
            if (!AI || !llvm::isAllocaPromotable(AI)) { return false; }
            const llvm::StoreInst *only = nullptr;
            for (const llvm::User *u : AI->users()) {
                if (const auto *S = llvm::dyn_cast<llvm::StoreInst>(u)) {
                    if (S->getPointerOperand() != AI || only) { return false; }
                    only = S;
                } else if (!llvm::isa<llvm::LoadInst>(u)) {
                    return false;   // address escapes / other use
                }
            }
            return only && bd_public(only->getValueOperand(), budget - 1);
        }
        return false;
    };
    const auto discharge_bound_domination = [&] (int eid) -> bool {
        const llvm::Instruction *I = lookup(static_cast<NodeRef>(eid)).inst->get_inst();
        if (!I) { return false; }
        const llvm::Value *ptr = nullptr;
        if (const auto *L = llvm::dyn_cast<llvm::LoadInst>(I)) { ptr = L->getPointerOperand(); }
        else if (const auto *S = llvm::dyn_cast<llvm::StoreInst>(I)) { ptr = S->getPointerOperand(); }
        const auto *GEP = llvm::dyn_cast_or_null<llvm::GetElementPtrInst>(ptr);
        if (!GEP) { return false; }
        // base must be a fixed public location (a global or a local slot), not a
        // secret-derived pointer; every variable index must be provably public.
        const llvm::Value *base = GEP->getPointerOperand()->stripPointerCasts();
        if (!llvm::isa<llvm::GlobalValue>(base) && !llvm::isa<llvm::AllocaInst>(base) &&
            !bd_public(base, 64)) { return false; }
        for (const llvm::Value *idx : GEP->indices()) {
            if (llvm::isa<llvm::ConstantInt>(idx)) { continue; }
            if (!bd_public(idx, 64)) { return false; }
        }
        return true;
    };

    // manual allowlist (audited, trusted -- no proof).
    std::unordered_set<std::string> ct_safe_locs;
    if (const char *env = ::getenv("CLOU_CT_SAFE")) {
        std::string s(env), tok; std::stringstream ss(s);
        while (std::getline(ss, tok, ',')) { if (!tok.empty()) { ct_safe_locs.insert(tok); } }
    }

    // 1) flag without refinement; 2) run the registry per flagged obligation
    //    (cheapest first); 3) re-check with the refined types.
    const auto cr0 = axtypes::check_containment(g);
    axtypes::FactDB db;
    for (const auto& v : cr0.violations) {
        if (v.obs_name != "AddrObs") { continue; }   // only address obligations handled so far
        uint64_t span = 0;
        if (discharge_known_bits(v.eid, span)) {
            db.add(v.obs_name, v.eid, "known-bits", loc_of(v.eid));
        } else if (::getenv("CLOU_BOUND_DOM") && discharge_bound_domination(v.eid)) {
            // EXPERIMENTAL, OFF by default: the syntactic bound-domination check
            // is UNSOUND inter-procedurally -- an argument is attacker-public for
            // a top-level victim but secret-carrying for a callee (cf. pht2/pht3,
            // which pass the OOB-read secret as a parameter), and gamma cannot
            // tell a spurious rfx-poisoned index from a real secret argument
            // (both are <L,H>).  A sound discharge for this class needs the
            // per-observation relational (SMT) check.  Opt in with CLOU_BOUND_DOM=1.
            db.add(v.obs_name, v.eid, "bound-domination", loc_of(v.eid));
        } else if (discharge_slh(v.eid)) {
            db.add(v.obs_name, v.eid, "slh", loc_of(v.eid));
        } else if (ct_safe_locs.count(loc_of(v.eid))) {
            db.add(v.obs_name, v.eid, "manual", loc_of(v.eid));
        }
    }
    auto cr = axtypes::check_containment(g, axtypes::make_refine(db));

    // Section-VII soundness invariant: refinement may only REMOVE flags.  This
    // is an ACTIVE guard (not a debug assert -- release builds define NDEBUG):
    // if a discharge procedure ever raised a type, we discard the refined result
    // and fall back to the unrefined one, so a buggy procedure can never cost
    // soundness, only precision.
    {
        std::set<std::pair<std::string,int>> before;
        for (const auto& v : cr0.violations) { before.insert({v.obs_name, v.eid}); }
        bool violated = false;
        for (const auto& v : cr.violations) {
            if (!before.count({v.obs_name, v.eid})) { violated = true; break; }
        }
        if (violated) {
            llvm::errs() << "AXTYPES-REFINE: WARNING: refinement added a flag "
                            "(rule-1 violation); discarding refined result\n";
            cr = cr0;   // fail safe: fall back to the sound, unrefined verdict
        }
    }
    if (!db.log().empty()) { db.dump(); }

    // Debug: explain each address violation -- print its addr-predecessors and
    // their inferred event types Gamma*, so a spurious <L,H> can be traced.
    if (::getenv("CLOU_AXTYPES_TRACE")) {
        axtypes::Typing typing(g);
        std::map<int, std::vector<int>> addr_pred, data_pred, rf_pred;
        for (const auto& [s, d] : g.addr) { addr_pred[d].push_back(s); }
        for (const auto& [s, d] : g.data) { data_pred[d].push_back(s); }
        for (const auto& [s, d] : g.rf)   { rf_pred[d].push_back(s); }
        for (const auto& v : cr.violations) {
            if (v.obs_name != "AddrObs") { continue; }
            llvm::errs() << "TRACE AddrObs(" << v.eid << ")=" << v.ty.str()
                         << "  gamma=" << typing.gamma().at(v.eid).str()
                         << "  base=" << g.events.at(v.eid).base.str()
                         << "  @" << loc_of(v.eid) << "\n";
            for (int p : addr_pred[v.eid]) {
                const auto& pe = g.events.at(p);
                llvm::errs() << "    addr-pred " << p << " gamma="
                             << typing.gamma().at(p).str() << " base=" << pe.base.str()
                             << " kind=" << (int)pe.kind << " trans=" << pe.transient
                             << " atk=" << pe.attacker << " @" << loc_of(p) << "\n";
                // if the index type was raised above its seed, show the culprit
                // value-flow sources (rf/rfx/data) and their types.
                if (pe.base != typing.gamma().at(p)) {
                    const auto show = [&] (const char *k, const std::vector<int>& srcs) {
                        for (int s : srcs) {
                            llvm::errs() << "        " << k << "-src " << s << " gamma="
                                         << typing.gamma().at(s).str() << " base="
                                         << g.events.at(s).base.str() << " kind="
                                         << (int)g.events.at(s).kind << " @" << loc_of(s) << "\n";
                        }
                    };
                    std::vector<int> rfx_s, data_s;
                    for (const auto& [s, d] : g.rfx)  { if (d == p) rfx_s.push_back(s); }
                    for (const auto& [s, d] : g.data) { if (d == p) data_s.push_back(s); }
                    show("rf", rf_pred[p]); show("rfx", rfx_s); show("data", data_s);
                }
            }
        }
    }

    // Report transmitters matching the requested transmitter class (#1): Clou's
    // data/address modes (--deps=...,addr[_gep]) report address transmitters;
    // control modes (--deps=...,ctrl or spectre-v1 branch-predicate mode) report
    // control-flow transmitters.  Emitting every CtrlObs unconditionally caused
    // the control-transmitter blow-up (393 vs 18 on secretbox).
    bool want_addr = custom_deps.empty();
    bool want_ctrl = (spectre_v1_mode.mode == SpectreV1Mode::BRANCH_PREDICATE);
    for (const auto& [kind, mode] : custom_deps) {
        if (kind == Edge::ADDR || kind == Edge::ADDR_GEP) { want_addr = true; }
        if (kind == Edge::CTRL) { want_ctrl = true; }
    }

    unsigned n_addr = 0, n_ctrl = 0;
    for (const auto& v : cr.violations) {
        const bool is_addr = (v.obs_name == "AddrObs");
        if (is_addr ? !want_addr : !want_ctrl) { continue; }
        if (is_addr) { ++n_addr; } else { ++n_ctrl; }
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

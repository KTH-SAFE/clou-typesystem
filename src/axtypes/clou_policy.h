#pragma once

// Clou threat-model instantiation of the paper's confidentiality seeds
// (mirror of tools/axtypes/loader.py apply_clou_secret_policy).
//
// Clou benchmarks have no explicit secret labels; the threat model is that a
// transient access at an attacker-controlled (possibly OOB) address may read an
// arbitrary secret.  A transient READ with an incoming `addr` edge (an
// array/table access that can go out of bounds) is therefore seeded <L,H> --
// the same role rfx(w_sec, 5S) plays in the Spectre-v1 case study.

#include <string>

#include "graph.h"

namespace axtypes {

inline Kind kind_from_cloupy(const std::string& s) {
    if (s == "read") return Kind::Read;
    if (s == "write") return Kind::Write;
    if (s == "branch") return Kind::Branch;
    if (s == "special" || s == "receiver") return Kind::Special;
    return Kind::Other;
}

inline void apply_clou_secret_policy(Graph& g) {
    std::set<int> has_incoming_addr;
    for (const auto& [s, d] : g.addr) has_incoming_addr.insert(d);
    for (auto& [id, e] : g.events) {
        if (e.kind == Kind::Read && e.transient && has_incoming_addr.count(id))
            e.base = LEAK;
        else
            e.base = PUBLIC;
    }
}

// Attacker-control-gated variant (integrity filter for universality).  A
// transient array-read only reads an *arbitrary* secret if an attacker can
// steer its address out of bounds, i.e. some addr-predecessor (the index) is
// attacker-controlled.  This drops benign length/bounded accesses (e.g. crypto
// buffer loops) that the ungated policy over-approximates as leaks, matching
// Clou's universal-transmitter focus.
inline void apply_clou_secret_policy_gated(Graph& g) {
    // addr-predecessors per event
    std::map<int, std::vector<int>> addr_preds;
    for (const auto& [s, d] : g.addr) addr_preds[d].push_back(s);
    for (auto& [id, e] : g.events) {
        bool seed = false;
        if (e.kind == Kind::Read && e.transient) {
            auto it = addr_preds.find(id);
            if (it != addr_preds.end()) {
                for (int p : it->second) {
                    auto pe = g.events.find(p);
                    if (pe != g.events.end() && pe->second.attacker) { seed = true; break; }
                }
            }
        }
        e.base = seed ? LEAK : PUBLIC;
    }
}

}  // namespace axtypes

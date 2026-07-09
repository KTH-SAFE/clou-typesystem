#pragma once

// Two-layer type system + containment check (C++ mirror of
// tools/axtypes/typecheck.py).  See that file and the paper (Sections V-VI) for
// the rules.

#include <functional>
#include <map>
#include <string>
#include <vector>

#include "graph.h"
#include "lattice.h"

namespace axtypes {

// Least event typing Gamma*(e) = <mu F_A, mu F_T> for every event.
std::map<int, Ty> event_typing(const Graph& g);

// A refinement operator (Section V.D): (observation-name, event-id, pre-type)
// -> refined type.  May only lower the target component.  Default = identity.
using RefineOp = std::function<Ty(const std::string&, int, Ty)>;
inline Ty no_refine(const std::string&, int, Ty tau) { return tau; }

// Observation typing (Fig. 3 derived forms), computed on top of event typing.
class Typing {
public:
    explicit Typing(const Graph& g, RefineOp refine = no_refine);

    Ty ValObs(int eid) const;   // VAL
    Ty AddrTy(int m) const;     // D-Addr
    Ty DataTy(int w) const;     // D-Data
    Ty PredTy(int b) const;     // D-Pred
    Ty CtrlTy(int u) const;     // D-Ctrl

    const std::map<int, Ty>& gamma() const { return gamma_; }

private:
    const Graph& g_;
    std::map<int, Ty> gamma_;
    RefineOp refine_;
    Ty eval(int eid) const;     // EvalTy(e)
};

struct Violation {
    std::string obs_name;
    int eid;
    Ty ty;
    std::string name;
};

// Cache observer O_cache checked set: AddrObs(m) and CtrlObs(m) for memory m.
std::vector<std::pair<std::string, int>> cache_observer_obsset(const Graph& g);

// Containment (Section VI.A): ok iff every checked observation is stable.
// Returns violations (each unstable <L,H> observation is a leak).
struct ContainResult {
    bool ok;
    std::vector<Violation> violations;
};
ContainResult check_containment(const Graph& g, RefineOp refine = no_refine);

}  // namespace axtypes

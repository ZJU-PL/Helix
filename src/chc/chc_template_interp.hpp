#pragma once

#include "chc/chc_abstraction.hpp"
#include "chc/chc_clause.hpp"
#include "chc/chc_tree_interp.hpp"
#include "util/timeout.hpp"

#include <string>
#include <vector>

namespace helix::chc {

// Cost-guided template interpolation over counterexample derivation trees.
// Prefers relational/octagon and unchanged-variable templates on cyclic (loop) relations
// to prevent counting-loop divergence, falling back cleanly to ordinary Craig tree interpolation
// whenever disjunctive, modular, array, or ADT interpolants are required.
class TemplateInterpolator {
public:
    TemplateInterpolator(const ChcProblem& prob,
                         const std::vector<RelLoopInfo>& loop_info,
                         const std::vector<RelTemplates>& templates,
                         std::string sat_solver = "auto");

    TreeInterpResult interpolate(const CexDag& dag,
                                 const TimeoutHandler* timeout = nullptr) const;

    TreeInterpResult interpolate_tree(const ExpandedCexTree& tree,
                                      const TimeoutHandler* timeout = nullptr) const;

private:
    Term* compute_template_cut(uint32_t rel_id,
                               Term* formula_a,
                               Term* formula_b,
                               const std::vector<TermVariable*>& iface,
                               const TimeoutHandler* timeout) const;

    const ChcProblem& prob_;
    const std::vector<RelLoopInfo>& loop_info_;
    const std::vector<RelTemplates>& templates_;
    std::string sat_solver_;
};

} // namespace helix::chc

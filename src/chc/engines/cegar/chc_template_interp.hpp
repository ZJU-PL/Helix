#pragma once

#include "chc/engines/cegar/chc_loop_templates.hpp"
#include "chc/chc_clause.hpp"
#include "chc/analysis/chc_tree_interp.hpp"
#include "util/timeout.hpp"

#include <cstdint>
#include <string>
#include <vector>

namespace helix::chc {

struct TemplateInterpStats {
    uint32_t joint_tree_attempts = 0;
    uint32_t joint_tree_successes = 0;
    uint32_t joint_maxsmt_rounds = 0;
    uint32_t conditional_preds_generated = 0;
    uint32_t hybrid_fallbacks = 0;
    uint32_t plain_tree_fallbacks = 0;
};

// Whole-CEX-tree joint cost-guided template interpolation abstraction.
// Performs bottom-up template saturation (numeric box bounds via OptContext, Boolean/equality
// templates, and suffix-guarded conditional templates) over the full expanded counterexample
// tree, then selects a globally minimum-cost tree-inductive cover via OptContext Weighted MaxSMT
// (with shared per-relation template consistency weights and tiered core backup).
// Falls back cleanly to hybrid active-forest template/Craig interpolation and plain tree
// interpolation whenever disjunctive, array, ADT, or non-template interpolants are required.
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

    // Directly run whole-CEX-tree joint template interpolation (without requiring a cyclic node),
    // returning TreeInterpStatus::Failed if templates alone cannot refute the full tree.
    TreeInterpResult interpolate_tree_joint(const ExpandedCexTree& tree,
                                            const TimeoutHandler* timeout = nullptr,
                                            TemplateInterpStats* out_stats = nullptr) const;

    const TemplateInterpStats& stats() const noexcept { return stats_; }

private:
    struct CandPred {
        Term* pred = nullptr;       // Over node.interface_vars
        Term* canon_pred = nullptr; // Over prob_.rels[rel_id].canonical_params
        uint32_t cost = 1;
    };

    struct NodeCandSet {
        bool unsat_a = false;
        std::vector<CandPred> cands;
    };

    NodeCandSet collect_node_candidates(uint32_t rel_id,
                                        Term* formula_a,
                                        Term* formula_b_opt,
                                        const std::vector<TermVariable*>& iface,
                                        const TimeoutHandler* timeout,
                                        TemplateInterpStats* st) const;

    Term* compute_template_cut(uint32_t rel_id,
                               Term* formula_a,
                               Term* formula_b,
                               const std::vector<TermVariable*>& iface,
                               const TimeoutHandler* timeout) const;

    const ChcProblem& prob_;
    const std::vector<RelLoopInfo>& loop_info_;
    const std::vector<RelTemplates>& templates_;
    std::string sat_solver_;
    mutable TemplateInterpStats stats_;
};

} // namespace helix::chc

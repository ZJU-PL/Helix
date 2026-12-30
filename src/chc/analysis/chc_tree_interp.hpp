#pragma once

#include "chc/chc_clause.hpp"
#include "util/timeout.hpp"

#include <cstdint>
#include <optional>
#include <span>
#include <string>
#include <unordered_map>
#include <utility>
#include <vector>

namespace helix::chc {

struct CexDagNode {
    uint32_t clause_id = 0;
    std::vector<uint32_t> children; // indices into CexDag::nodes
};

struct CexDag {
    uint32_t root = 0;
    std::vector<CexDagNode> nodes;
};

struct ExpandedTreeNode {
    uint32_t post_idx = 0;
    uint32_t clause_id = 0;
    std::optional<uint32_t> head_rel_id;
    int start_of_subtree = 0;
    std::vector<uint32_t> child_post_indices;
    std::vector<TermVariable*> interface_vars; // head args shared with parent
    std::unordered_map<TermVariable*, Term*> var_rename;
    Term* formula = nullptr;
};

struct ExpandedCexTree {
    std::vector<ExpandedTreeNode> nodes; // post-order, root is nodes.back()
    std::vector<int> start_of_subtree;
};

enum class TreeInterpStatus : uint8_t {
    Interpolated = 0, // Spurious CEX: valid interpolants extracted
    RealCex = 1,      // Genuine SAT counterexample found
    Failed = 2,       // Timeout or interpolation could not complete
};

struct TreeInterpResult {
    TreeInterpStatus status = TreeInterpStatus::Failed;
    // Per post-order node i in [0 .. N-2]: (rel_id, interpolant over rel.canonical_params)
    std::vector<std::pair<uint32_t, Term*>> node_interpolants;
    ChcCounterexample cex;
    std::string error;
};

struct MultiCexInterpResult {
    TreeInterpStatus status = TreeInterpStatus::Failed;
    // Joint shared-relation interpolants computed simultaneously across multiple CEX trees
    std::vector<std::pair<uint32_t, Term*>> joint_interpolants;
    // Combined interpolants (joint + per-tree inductive interpolants) over canonical_params
    std::vector<std::pair<uint32_t, Term*>> rel_interpolants;
    ChcCounterexample cex;
    std::string error;
};

class ChcTreeInterpolator {
public:
    // Expand a counterexample DAG into a post-order tree with fresh local variables and
    // clean interface variables on every edge.
    static bool cex_guided_expansion(const ChcProblem& prob,
                                     const CexDag& dag,
                                     ExpandedCexTree& out_tree,
                                     uint32_t max_nodes = 2048);

    // Check feasibility of an expanded CEX tree and compute tree interpolants if UNSAT.
    static TreeInterpResult interpolate_tree(const ChcProblem& prob,
                                             const ExpandedCexTree& tree,
                                             const TimeoutHandler* timeout = nullptr,
                                             const std::string& sat_solver = "auto");

    // Convenience: expand DAG and interpolate in one call.
    static TreeInterpResult interpolate(const ChcProblem& prob,
                                        const CexDag& dag,
                                        const TimeoutHandler* timeout = nullptr,
                                        const std::string& sat_solver = "auto");

    // Multi-CEX joint refinement: jointly interpolates across multiple counterexample DAGs
    // (producing shared-relation disjunctive/joint predicates that prevent alternating-path
    // oscillation, and detecting genuine cross-spliced counterexamples when prefixes and
    // suffixes across distinct DAGs are mutually satisfiable).
    static MultiCexInterpResult interpolate_multi(const ChcProblem& prob,
                                                  std::span<const CexDag> dags,
                                                  const TimeoutHandler* timeout = nullptr,
                                                  const std::string& sat_solver = "auto",
                                                  uint32_t max_nodes_per_tree = 2048);

    // Helper: check if `itp` contains only free variables from `allowed_vars`.
    static bool is_pure_over(const Term* itp,
                             const std::unordered_set<TermVariable*>& allowed_vars);

    // Helper: map an interpolant over `node.interface_vars` to `rel.canonical_params`.
    static Term* map_to_canonical_params(const ChcProblem& prob,
                                         const ExpandedTreeNode& node,
                                         Term* itp);

    // Helper: extract a genuine ChcCounterexample from a SAT worker over `tree`.
    static ChcCounterexample extract_cex_from_sat_worker(const ChcProblem& prob,
                                                         const ExpandedCexTree& tree,
                                                         ChcWorkerSolver& worker);

    // Pure fallback for a single binary cut (A, B) with interface vars `iface`.
    static Term* compute_binary_cut_interpolant(Theory& th,
                                                Term* formula_a,
                                                Term* formula_b,
                                                const std::vector<TermVariable*>& iface,
                                                const TimeoutHandler* timeout = nullptr,
                                                const std::string& sat_solver = "auto");

    // Extract a disjunctive / DNF-split binary cut interpolant for (A, B) over `iface`
    // (handles disjunctive prefixes A = A_1 \/ ... \/ A_k and suffixes B = B_1 \/ ... \/ B_m,
    // plus MBP disjunctive cube covering when Cartesian conjunction cannot separate A from B).
    static Term* compute_disjunctive_cut_interpolant(Theory& th,
                                                     Term* formula_a,
                                                     Term* formula_b,
                                                     const std::vector<TermVariable*>& iface,
                                                     const TimeoutHandler* timeout = nullptr,
                                                     const std::string& sat_solver = "auto");
};

} // namespace helix::chc

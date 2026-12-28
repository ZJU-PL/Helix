#pragma once

#include "logic/function_symbol.hpp"
#include "logic/sort.hpp"
#include "logic/term.hpp"

#include <cstdint>
#include <string>
#include <vector>

namespace helix::fmb {

using SortId = uint32_t;
using FunId = uint32_t;
using PredId = uint32_t;
using VarId = uint32_t;

constexpr SortId kInvalidSort = 0xFFFFFFFFu;
constexpr FunId kInvalidFun = 0xFFFFFFFFu;

struct FmbConfig {
    uint32_t max_total_domain_sum = 64;     // Upper cap on sum of active domain sizes
    uint32_t max_single_sort_size = 16;     // Max cardinality per sort
    uint64_t max_ground_clauses = 600000;   // Per-tuple grounding cap before moving to next tuple
    uint64_t max_verify_tuples = 5000000;   // Exhaustive original-assertion verification work cap
    bool enable_sort_inference = true;      // Vampire FMB/SortInference subsort splitting
    bool enable_monotonicity = true;        // Claessen SAT-based sort monotonicity collapse
    bool enable_symmetry_breaking = true;   // Clique-first Paradox + endofunction symmetry breaking
};

struct FmbStats {
    uint32_t orig_sorts = 0;
    uint32_t inferred_sorts = 0;
    uint32_t monotonic_sorts = 0;
    uint32_t tuples_tried = 0;
    uint32_t core_pruned_tuples = 0;
    uint64_t ground_clauses_emitted = 0;
    bool sat_found = false;
    bool model_verified = false;
};

struct FmbSortInfo {
    Sort* orig_sort = nullptr; // Original Helix uninterpreted/Bool/enum Sort
    std::string name;
    uint32_t fixed_card = 0;   // > 0 if fixed cardinality (e.g., 2 for Bool proxy)
    bool is_bool_proxy = false;
    bool used_in_clauses = false;
};

struct FmbFunInfo {
    FunctionSymbol* orig_sym = nullptr; // nullptr for Skolem/Bool-proxy functions
    std::string name;
    std::vector<SortId> arg_sorts;
    SortId ret_sort = 0;
    bool is_skolem = false;
    int8_t pinned_bool_val = -1; // 0 = false, 1 = true, -1 = normal
};

struct FmbPredInfo {
    FunctionSymbol* orig_sym = nullptr; // nullptr for Tseitin definitions
    std::string name;
    std::vector<SortId> arg_sorts;
    bool is_aux = false;
};

// Flat FO literal (Vampire FMB/ClauseFlattening normal form):
//   - EqVar:  v1 = v2  (or !=)
//   - EqFun:  f(v1, ..., vk) = ret_var  (or !=); includes 0-ary constants c() = ret_var
//   - Pred:   p(v1, ..., vk)  (or ¬p(...)); includes 0-ary propositions p()
struct FmbFlatLit {
    enum class Kind : uint8_t {
        EqVar = 0,
        EqFun = 1,
        Pred = 2,
    };
    Kind kind = Kind::EqVar;
    bool positive = true;
    uint32_t sym = 0;          // FunId (EqFun), PredId (Pred), or SortId (EqVar)
    VarId lhs = 0;             // EqVar lhs, or EqFun result variable
    VarId rhs = 0;             // EqVar rhs
    std::vector<VarId> args;   // EqFun / Pred variable arguments
};

struct FmbFlatClause {
    std::vector<SortId> var_sorts; // var_id -> original SortId
    std::vector<FmbFlatLit> lits;
};

// Output of SortInference + Monotonicity analysis.
struct FmbSignature {
    uint32_t num_subsorts = 0;
    // subsort -> original SortId
    std::vector<SortId> sub_to_orig;
    // For each function: arg subsorts + ret subsort
    std::vector<std::vector<SortId>> fun_arg_subs;
    std::vector<SortId> fun_ret_sub;
    // For each predicate: arg subsorts
    std::vector<std::vector<SortId>> pred_arg_subs;
    // For each clause: var -> subsort
    std::vector<std::vector<SortId>> clause_var_subs;
    // Per-subsort lower bound (from constant disequality cliques or fixed card)
    std::vector<uint32_t> min_size;
    // Per-subsort upper bound (0 = unbounded, >0 = fixed/max)
    std::vector<uint32_t> max_size;
    // Whether subsort is monotonic (Claessen check)
    std::vector<bool> is_monotonic;
    // Extension policy per (subsort, pred): -1 = false-ext, 0 = copy-ext, +1 = true-ext
    std::vector<std::vector<int8_t>> pred_ext_policy;
    // Distinct search dimensions
    uint32_t num_dims = 0;
    std::vector<uint32_t> sub_to_dim;
    std::vector<uint32_t> dim_min_size;
    std::vector<uint32_t> dim_max_size;
    std::vector<bool> dim_is_monotonic;
    // Safety constraints `size(first) <= size(second)` (e.g., monotonic subsort of same original sort as non-monotonic dim)
    std::vector<std::pair<uint32_t, uint32_t>> dim_le_constraints;
    // Constants (0-ary functions) grouped per subsort, ordered with maximal clique FIRST.
    std::vector<std::vector<FunId>> sub_constants;
    // Number of leading constants in `sub_constants[sub]` forming a pairwise-distinct clique.
    std::vector<uint32_t> sub_clique_size;
    // Optional unary endofunction `f: sub -> sub` for zero-constant symmetry breaking.
    std::vector<FunId> sub_unary_endo;
};

} // namespace helix::fmb

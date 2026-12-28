#pragma once

#include "fo/fo_clause.hpp"
#include "fo/fo_term.hpp"
#include "sat/cadical_solver.hpp"
#include "util/timeout.hpp"

#include <cstdint>
#include <unordered_map>
#include <unordered_set>
#include <vector>

namespace helix::fo {

// AVATAR propositional splitting engine backed by Helix's CadicalSolver
// (inspired by Vampire Saturation/Splitter).
//
// Component ID encoding:
//   comp_id = (sat_var << 1) | is_neg_ground
//   sat_lit(comp_id) = (comp_id & 1) ? -int32_t(comp_id >> 1) : int32_t(comp_id >> 1)
// Ground positive and negative twins share the same SAT variable with opposite signs!
class FoAvatar {
public:
    FoAvatar() = default;

    void set_timeout(TimeoutHandler* timeout);

    // Split a clause `lits ← splits` into variable-disjoint components if it has >= 2 components.
    // Returns:
    //   - `did_split == false`: clause is indecomposable (1 component), caller keeps it as-is.
    //   - `did_split == true`: clause was split and its SAT clause asserted into CaDiCaL.
    //     Any newly created component clauses active in the current SAT model are appended to `out_active_new`.
    //   - `sat_unsat == true`: CaDiCaL derived UNSAT -> problem is immediately UNSAT!
    struct SplitOutcome {
        bool did_split = false;
        bool sat_unsat = false;
        bool model_changed = false;
        std::vector<uint32_t> added_comps;
        std::vector<uint32_t> removed_comps;
    };

    SplitOutcome try_split(FoTermArena& arena,
                           const std::vector<FoLit>& lits,
                           const std::vector<uint32_t>& parent_splits);

    // Feed a derived unit ground literal `lit ← parent_splits` into CaDiCaL if its atom is
    // already tracked as an AVATAR ground component (instant propositional propagation!),
    // AND remember unconditional (`parent_splits.empty()`) unit ground facts so future splits
    // involving that atom inherit it at SAT decision level 0!
    SplitOutcome propagate_unit_ground(FoTermArena& arena,
                                       const FoLit& lit,
                                       const std::vector<uint32_t>& parent_splits);

    // Assert empty-clause conflict `⊥ ← splits` into CaDiCaL and sync model.
    // Returns `sat_unsat == true` if CaDiCaL proves propositional UNSAT!
    SplitOutcome handle_empty_clause(const std::vector<uint32_t>& splits);

    // Query whether all component IDs in `splits` are currently active (true in SAT model).
    bool all_active(const std::vector<uint32_t>& splits) const noexcept;
    bool is_comp_active(uint32_t comp_id) const noexcept;

    // Return the canonical FO literals for a component ID.
    const std::vector<FoLit>& comp_lits(uint32_t comp_id) const noexcept {
        return comp_lits_.at(comp_id);
    }

    uint64_t num_splits() const noexcept { return num_splits_; }
    uint64_t num_sat_conflicts() const noexcept { return num_sat_conflicts_; }

private:
    static int32_t comp_to_sat_lit(uint32_t comp_id) noexcept {
        int32_t v = static_cast<int32_t>(comp_id >> 1);
        return (comp_id & 1u) ? -v : v;
    }

    // Canonicalize a component and return its component ID (allocating a SAT var if new).
    uint32_t intern_component(FoTermArena& arena, std::vector<FoLit> comp_lits);

    // Re-solve CaDiCaL and compute `added_comps` / `removed_comps` diff against `active_vars_`.
    bool sync_sat_model(SplitOutcome& out);

    CadicalSolver sat_;
    // Canonical string key -> SAT variable (1-indexed)
    std::unordered_map<std::string, int32_t> comp_key_to_var_;
    // Remembered unconditional unit ground facts (key -> +1 true / -1 false) for future splits
    std::unordered_map<std::string, int8_t> unit_ground_facts_;
    // comp_id -> canonical literals
    std::unordered_map<uint32_t, std::vector<FoLit>> comp_lits_;
    // Track which comp_ids actually have clauses associated (positive & negative ground twins)
    std::vector<uint32_t> known_comps_;
    // Exact set of comp_ids currently materialized as active in the saturation solver
    std::unordered_set<uint32_t> active_comps_;
    // Current SAT assignment per 1-indexed var: 0 = unset, +1 = true, -1 = false
    std::vector<int8_t> var_val_;
    bool model_initialized_ = false;
    uint64_t num_splits_ = 0;
    uint64_t num_sat_conflicts_ = 0;
};

} // namespace helix::fo

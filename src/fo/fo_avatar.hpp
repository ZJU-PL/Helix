#pragma once

#include "fo/fo_clause.hpp"
#include "fo/fo_term.hpp"
#include "sat/cadical_solver.hpp"
#include "util/timeout.hpp"

#include <cstdint>
#include <memory>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <vector>

namespace helix::fo {

// AVATAR propositional splitting engine backed by Helix's CadicalSolver
// (inspired by Vampire Saturation/Splitter), with optional AVATAR-modulo-Helix
// ground theory consistency checking (zero overhead on pure UF/UFDT) and
// exact UNSAT-core origin extraction.
//
// Component ID encoding:
//   comp_id = (sat_var << 1) | is_neg_ground
//   sat_lit(comp_id) = (comp_id & 1) ? -int32_t(comp_id >> 1) : int32_t(comp_id >> 1)
// Ground positive and negative twins share the same SAT variable with opposite signs!
class FoAvatar {
public:
    FoAvatar();
    ~FoAvatar();
    FoAvatar(const FoAvatar&) = delete;
    FoAvatar& operator=(const FoAvatar&) = delete;

    void set_timeout(TimeoutHandler* timeout);

    // Attach optional theory context for AVATAR-modulo-Helix (pass nullptr or !has_theory for pure UF/UFDT).
    void set_theory_context(const FoTermArena* arena, const FoTheoryContext* tctx);

    // Defer theory checks during initial batch ingestion; call `check_theory_model()` once after init.
    void set_defer_theory_check(bool defer) noexcept { defer_theory_check_ = defer; }

    struct SplitOutcome {
        bool did_split = false;
        bool sat_unsat = false;
        bool model_changed = false;
        std::vector<uint32_t> added_comps;
        std::vector<uint32_t> removed_comps;
        // Populated iff `sat_unsat` is true: sorted unique input assertion indices.
        std::vector<uint32_t> unsat_origins;
    };

    // Split a clause `lits ← parent_splits` into variable-disjoint components if it has >= 2 components.
    SplitOutcome try_split(FoTermArena& arena,
                           const std::vector<FoLit>& lits,
                           const std::vector<uint32_t>& parent_splits,
                           const std::vector<uint32_t>& clause_origins);

    // Feed a derived unit ground literal `lit ← parent_splits` into CaDiCaL if its atom is
    // already tracked as an AVATAR ground component (or when `intern_if_theory` is true and
    // theory checking is active), AND remember unconditional (`parent_splits.empty()`) unit
    // ground facts so future splits involving that atom inherit it at SAT decision level 0!
    SplitOutcome propagate_unit_ground(FoTermArena& arena,
                                       const FoLit& lit,
                                       const std::vector<uint32_t>& parent_splits,
                                       const std::vector<uint32_t>& clause_origins,
                                       bool intern_if_theory = false);

    // Assert empty-clause conflict `⊥ ← splits` into CaDiCaL and sync model.
    SplitOutcome handle_empty_clause(const std::vector<uint32_t>& splits,
                                     const std::vector<uint32_t>& clause_origins);

    // Explicitly run the AVATAR-modulo-Helix check on the current SAT model (e.g. after batch init).
    SplitOutcome check_theory_model();

    // Query whether all component IDs in `splits` are currently active (true in SAT model).
    bool all_active(const std::vector<uint32_t>& splits) const noexcept;
    bool is_comp_active(uint32_t comp_id) const noexcept;

    // Return the canonical FO literals for a component ID.
    const std::vector<FoLit>& comp_lits(uint32_t comp_id) const noexcept {
        return comp_lits_.at(comp_id);
    }

    uint64_t num_splits() const noexcept { return num_splits_; }
    uint64_t num_sat_conflicts() const noexcept { return num_sat_conflicts_; }
    uint64_t num_theory_conflicts() const noexcept { return num_theory_conflicts_; }

private:
    struct SatClauseRec {
        std::vector<int32_t> lits;
        std::vector<uint32_t> origins;
    };
    struct UnitFactRec {
        int8_t sign = 0;
        std::vector<uint32_t> origins;
    };
    struct TheoryOracle;

    static int32_t comp_to_sat_lit(uint32_t comp_id) noexcept {
        int32_t v = static_cast<int32_t>(comp_id >> 1);
        return (comp_id & 1u) ? -v : v;
    }

    void add_sat_clause(std::vector<int32_t> lits, const std::vector<uint32_t>& origins);
    std::vector<uint32_t> extract_sat_unsat_origins() const;

    // Canonicalize a component and return its component ID (allocating a SAT var if new).
    uint32_t intern_component(FoTermArena& arena, std::vector<FoLit> comp_lits);

    // Re-solve CaDiCaL (with optional AVATAR-modulo-Helix theory conflict loop) and sync model diff.
    bool sync_sat_model(SplitOutcome& out);

    // Check whether a ground literal can be tracked by TheoryOracle (no `@fo_def_k` aux preds).
    bool is_reconstructible_ground(const FoTermArena& arena, const FoLit& lit) const noexcept;
    bool lit_is_theory_relevant(const FoTermArena& arena, const FoLit& lit) const noexcept;

    CadicalSolver sat_;
    TimeoutHandler* timeout_ = nullptr;
    const FoTermArena* arena_ = nullptr;
    const FoTheoryContext* tctx_ = nullptr;
    std::unique_ptr<TheoryOracle> theory_oracle_;
    bool defer_theory_check_ = false;

    // Exact mirror of every clause added to `sat_` (for UNSAT-core extraction).
    std::vector<SatClauseRec> sat_clauses_;
    // Canonical string key -> SAT variable (1-indexed)
    std::unordered_map<std::string, int32_t> comp_key_to_var_;
    // Remembered unconditional unit ground facts (key -> sign & origins) for future splits
    std::unordered_map<std::string, UnitFactRec> unit_ground_facts_;
    // comp_id -> canonical literals
    std::unordered_map<uint32_t, std::vector<FoLit>> comp_lits_;
    // Track which comp_ids actually have clauses associated (positive & negative ground twins)
    std::vector<uint32_t> known_comps_;
    // Track ground SAT variables for AVATAR-modulo-Helix (populated ONLY when `tctx_->has_theory`)
    std::vector<int32_t> ground_vars_;
    std::unordered_map<int32_t, FoLit> ground_var_atom_;
    std::unordered_map<int32_t, uint8_t> ground_var_is_theory_;
    // Exact set of comp_ids currently materialized as active in the saturation solver
    std::unordered_set<uint32_t> active_comps_;
    // Current SAT assignment per 1-indexed var: 0 = unset, +1 = true, -1 = false
    std::vector<int8_t> var_val_;
    bool model_initialized_ = false;
    uint64_t num_splits_ = 0;
    uint64_t num_sat_conflicts_ = 0;
    uint64_t num_theory_conflicts_ = 0;
};

} // namespace helix::fo

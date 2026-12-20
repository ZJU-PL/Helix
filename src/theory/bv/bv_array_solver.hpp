#pragma once

#include "logic/term.hpp"
#include "theory/bv/bv_val_key.hpp"

#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

namespace helix::bv {

// Standalone Array theory solver (modeled on Bitwuzla's src/solver/array/array_solver.{h,cpp}).
// Uses representative-indexed maps, zero-string-allocation BvValKey indexing, store-chain
// jumping, Step-6b store-class equality consistency (even with zero user `select`s), and
// indexed extensionality witnessing (safe against opaque_eq_list_ reallocation).
class BvArraySolver {
public:
    struct SelectEntry {
        Term* sel_term;
        Term* arr_term;
        Term* idx_term;
    };
    struct StoreEntry {
        Term* store_term;
        Term* base_term;
        Term* idx_term;
        Term* val_term;
    };
    struct ConstEntry {
        Term* const_term;
        Term* val_term;
    };

    void clear();
    void register_select(Term* sel_t, Term* arr_t, Term* idx_t);
    void register_store(Term* store_t, Term* base_t, Term* idx_t, Term* val_t);
    void register_const(Term* const_t, Term* val_t);

    size_t num_selects() const noexcept { return select_apps_.size(); }
    const std::vector<SelectEntry>& selects() const noexcept { return select_apps_; }
    const std::vector<StoreEntry>& stores() const noexcept { return store_apps_; }
    const std::vector<ConstEntry>& consts() const noexcept { return const_apps_; }

    // Check const-array, select-over-store (with chain jump), store-class equality,
    // read congruence, and extensionality axioms against current SAT model.
    void check(BvRefinementCtx& ctx);

private:
    std::vector<SelectEntry> select_apps_;
    std::unordered_set<Term*, TermPtrHash, TermPtrEq> select_seen_;
    std::vector<StoreEntry> store_apps_;
    std::unordered_set<Term*, TermPtrHash, TermPtrEq> store_seen_;
    std::vector<ConstEntry> const_apps_;
    std::unordered_set<Term*, TermPtrHash, TermPtrEq> const_seen_;
    std::unordered_set<TermPairKey, TermPairHash> ext_witness_done_;
};

} // namespace helix::bv

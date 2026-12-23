#pragma once

#include "logic/term.hpp"
#include "theory/bv/bv_val_key.hpp"

#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

namespace helix::bv {

// Standalone Array theory solver (modeled on Bitwuzla's src/solver/array/array_solver.{h,cpp}).
// Uses linear model-active graph propagation over existing selects, stores, ITEs, and active
// array equalities, collecting minimal path conditions via BFS only on actual model conflicts
// (avoiding eager quadratic select-over-store axioms and unnecessary AIG/select blowup).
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
    struct IteEntry {
        Term* ite_term;
        AigLit cond_lit;
        Term* then_term;
        Term* else_term;
    };
    struct ModelRead {
        Term* arr_term;
        Term* idx_term;
        Term* elem_term;
    };

    void clear();
    void register_select(Term* sel_t, Term* arr_t, Term* idx_t);
    void register_store(Term* store_t, Term* base_t, Term* idx_t, Term* val_t);
    void register_const(Term* const_t, Term* val_t);
    void register_ite(Term* ite_t, AigLit cond_lit, Term* then_t, Term* else_t);

    size_t num_selects() const noexcept { return select_apps_.size(); }
    const std::vector<SelectEntry>& selects() const noexcept { return select_apps_; }
    const std::vector<StoreEntry>& stores() const noexcept { return store_apps_; }
    const std::vector<ConstEntry>& consts() const noexcept { return const_apps_; }
    const std::vector<ModelRead>& last_model_reads() const noexcept { return last_model_reads_; }

    // Check const-array, select-over-store, read congruence, and extensionality axioms
    // against the current SAT model.
    void check(BvRefinementCtx& ctx);

private:
    std::vector<SelectEntry> select_apps_;
    std::unordered_set<Term*, TermPtrHash, TermPtrEq> select_seen_;
    std::vector<StoreEntry> store_apps_;
    std::unordered_map<Term*, size_t, TermPtrHash, TermPtrEq> store_map_;
    std::vector<ConstEntry> const_apps_;
    std::unordered_map<Term*, size_t, TermPtrHash, TermPtrEq> const_map_;
    std::vector<IteEntry> ite_apps_;
    std::unordered_map<Term*, size_t, TermPtrHash, TermPtrEq> ite_map_;
    std::vector<ModelRead> last_model_reads_;
    std::unordered_set<TermPairKey, TermPairHash> ext_witness_done_;
    std::unordered_map<Term*, uint32_t, TermPtrHash, TermPtrEq> checked_gen_;
    uint32_t check_gen_ = 1;
};

} // namespace helix::bv

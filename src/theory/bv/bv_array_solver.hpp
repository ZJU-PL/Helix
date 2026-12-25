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
    struct LambdaEntry {
        Term* lam_term;
        TermVariable* var;
        Term* body;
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
    void register_lambda(Term* lam_t, TermVariable* var, Term* body);
    void register_ite(Term* ite_t, AigLit cond_lit, Term* then_t, Term* else_t);

    size_t num_selects() const noexcept { return select_apps_.size(); }
    const std::vector<SelectEntry>& selects() const noexcept { return select_apps_; }
    const std::vector<StoreEntry>& stores() const noexcept { return store_apps_; }
    const std::vector<ConstEntry>& consts() const noexcept { return const_apps_; }
    const std::vector<LambdaEntry>& lambdas() const noexcept { return lambda_apps_; }
    const std::vector<ModelRead>& last_model_reads() const noexcept { return last_model_reads_; }
    bool has_unverified_lambda_eq() const noexcept { return saw_unverified_lambda_eq_; }

    // Check const-array, lambda-array, select-over-store, read congruence, and extensionality axioms
    // against the current SAT model.
    void check(BvRefinementCtx& ctx);

private:
    struct TermTripleKey {
        Term* a;
        Term* b;
        Term* c;
        bool operator==(const TermTripleKey& o) const noexcept { return a == o.a && b == o.b && c == o.c; }
    };
    struct TermTripleHash {
        size_t operator()(const TermTripleKey& k) const noexcept {
            size_t h = static_cast<size_t>(k.a->id()) * 0x9e3779b97f4a7c15ULL;
            h ^= static_cast<size_t>(k.b->id()) + 0x9e3779b97f4a7c15ULL + (h << 6) + (h >> 2);
            h ^= static_cast<size_t>(k.c->id()) + 0x9e3779b97f4a7c15ULL + (h << 6) + (h >> 2);
            return h;
        }
    };

    std::vector<SelectEntry> select_apps_;
    std::unordered_set<Term*, TermPtrHash, TermPtrEq> select_seen_;
    std::vector<StoreEntry> store_apps_;
    std::unordered_map<Term*, size_t, TermPtrHash, TermPtrEq> store_map_;
    std::vector<ConstEntry> const_apps_;
    std::unordered_map<Term*, size_t, TermPtrHash, TermPtrEq> const_map_;
    std::vector<LambdaEntry> lambda_apps_;
    std::unordered_map<Term*, size_t, TermPtrHash, TermPtrEq> lambda_map_;
    std::unordered_set<TermTripleKey, TermTripleHash> lambda_inst_done_;
    std::vector<IteEntry> ite_apps_;
    std::unordered_map<Term*, size_t, TermPtrHash, TermPtrEq> ite_map_;
    std::vector<ModelRead> last_model_reads_;
    std::unordered_set<TermPairKey, TermPairHash> ext_witness_done_;
    std::unordered_map<Term*, uint32_t, TermPtrHash, TermPtrEq> checked_gen_;
    uint32_t check_gen_ = 1;
    bool saw_unverified_lambda_eq_ = false;
};

} // namespace helix::bv

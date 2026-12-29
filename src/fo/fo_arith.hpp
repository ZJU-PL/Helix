#pragma once

#include "fo/fo_clause.hpp"
#include "fo/fo_term.hpp"
#include "logic/rational.hpp"

#include <cstdint>
#include <unordered_map>
#include <utility>
#include <vector>

namespace helix {
class Theory;
class Sort;
} // namespace helix

namespace helix::fo {

enum class ArithSimpResult : uint8_t {
    Unchanged = 0,
    Modified = 1,
    Tautology = 2,
};

// Lightweight non-ground linear Int/Real arithmetic helper for FoSolver:
//   1. Constant folding, unary/binary minus normalization, scalar multiplication distribution
//   2. Additive cancellation & constant comparison folding across `=`, `<`, `<=`, `>`, `>=`
//      (including exact Int GCD divisibility/floor reduction and Real denominator clearing)
//   3. Gaussian Variable Elimination (GVE): eliminates `c*X + t != s` for `|c| == 1` over Int
//      (NEVER divides Int by `|c| > 1`!) and any nonzero rational `c` over Real, with strict
//      sort check and occurs check
//   4. Bounded Subterm Abstraction: abstracts non-ground arithmetic subterms inside
//      uninterpreted functions/predicates on mixed UF + Arith problems
class FoArithContext {
public:
    static constexpr FoSortId kNoSort = 0xFFFFu;
    static constexpr FoSymId kNoSym = 0xFFFFFFFFu;

    void init(Theory& th, FoTermArena& arena, FoTheoryContext& tctx);

    bool has_arith() const noexcept {
        return int_ops_.sort_id != kNoSort || real_ops_.sort_id != kNoSort;
    }
    bool has_uf_and_arith() const noexcept { return has_arith() && has_uf_; }

    bool is_arith_sort(FoSortId s) const noexcept {
        return (s != kNoSort) && (s == int_ops_.sort_id || s == real_ops_.sort_id);
    }
    bool is_real_sort(FoSortId s) const noexcept {
        return s != kNoSort && s == real_ops_.sort_id;
    }
    bool is_int_sort(FoSortId s) const noexcept {
        return s != kNoSort && s == int_ops_.sort_id;
    }

    // Returns true iff `sym` is a recognized linear arithmetic operator (`+`, `-`, `*`, Real `/`).
    bool is_arith_op_sym(FoSymId sym) const noexcept;

    // Returns true iff `sym` is a recognized numeric constant (writes its value into `out_val`).
    bool get_const_val(FoSymId sym, Rational& out_val) const noexcept;

    // Returns true iff literal `lit_idx` in `lits` is a shielded subterm-abstraction guard
    // `v != t_arith` (where `v` occurs ONLY inside uninterpreted UF args in the rest of `lits`
    // and `t_arith` is a non-ground compound arithmetic term).
    bool is_shielded_abstraction_lit(const FoTermArena& arena,
                                     const std::vector<FoLit>& lits,
                                     size_t lit_idx) const noexcept;

    // Constant folding, minus normalization, cancellation across `=`/`<`/`<=`/`>`/`>=`,
    // and constant comparison simplification across all literals in `lits`.
    ArithSimpResult simplify_clause_arith(FoTermArena& arena,
                                          std::vector<FoLit>& lits,
                                          uint64_t* out_steps = nullptr);

    // Gaussian Variable Elimination on negative linear equalities `c*X + R != 0`.
    // Preserves sort compatibility, occurs check, and exact Int integrality (`|c| == 1` only!).
    ArithSimpResult apply_gve(FoTermArena& arena,
                              std::vector<FoLit>& lits,
                              bool shield_abstraction,
                              uint64_t* out_elims = nullptr);

    // Bounded Linear Inequality Elimination (INE / lightweight Fourier-Motzkin) on universal clauses:
    // Eliminates variables occurring ONLY in linear `<`/`<=`/`>`/`>=` literals (`|c| == 1` over Int,
    // any nonzero rational `c` over Real; strict occurs check & sort check; bounded `|L|*|U| <= max_pairs`).
    ArithSimpResult apply_ine(FoTermArena& arena,
                              std::vector<FoLit>& lits,
                              uint32_t max_pairs = 4,
                              uint64_t* out_elims = nullptr);

    // Bounded Subterm Abstraction on mixed UF + Arith clauses:
    // selectively abstracts `f(t_arith)` -> `v != t_arith ∨ f(v)` for non-ground `+`/`-`/`*`.
    bool abstract_clause_subterms(FoTermArena& arena,
                                  std::vector<FoLit>& lits,
                                  uint32_t max_abs_per_clause = 2,
                                  uint32_t max_clause_lits = 6,
                                  uint64_t* out_abs = nullptr);

    // Re-scan arena symbols (e.g. if new UF or arithmetic symbols were registered after init).
    void refresh(FoTermArena& arena, FoTheoryContext& tctx);

private:
    struct SortOps {
        FoSortId sort_id = kNoSort;
        Sort* helix_sort = nullptr;
        bool is_real = false;
        FoSymId plus_sym = kNoSym;
        FoSymId minus_bin_sym = kNoSym;
        FoSymId minus_un_sym = kNoSym;
        FoSymId mul_sym = kNoSym;
        FoSymId div_sym = kNoSym;
        FoSymId lt_sym = kNoSym;
        FoSymId leq_sym = kNoSym;
        FoSymId gt_sym = kNoSym;
        FoSymId geq_sym = kNoSym;
    };

    struct AffineExpr {
        FoSortId sort_id = kNoSort;
        bool is_real = false;
        Rational constant;
        std::vector<std::pair<FoTermId, Rational>> terms;

        void add_term(FoTermId t, const Rational& coeff);
        void scale(const Rational& factor);
        void add_affine(const AffineExpr& o, const Rational& mult);
    };

    struct ConstKey {
        FoSortId sort_id = kNoSort;
        Rational val;
        bool operator==(const ConstKey& o) const noexcept {
            return sort_id == o.sort_id && val == o.val;
        }
    };
    struct ConstKeyHash {
        size_t operator()(const ConstKey& k) const noexcept {
            return static_cast<size_t>(k.val.hash_code()) ^
                   (static_cast<size_t>(k.sort_id) * 0x9e3779b9u);
        }
    };

    SortOps* ops_for_sort(FoSortId s) noexcept;
    const SortOps* ops_for_sort(FoSortId s) const noexcept;
    const SortOps* ops_for_cmp_sym(FoSymId sym, int& out_kind) const noexcept;

    FoSymId ensure_const_sym(FoTermArena& arena, SortOps& ops, const Rational& val);
    FoTermId mk_const_term(FoTermArena& arena, SortOps& ops, const Rational& val);
    FoSymId ensure_bin_op(FoTermArena& arena, SortOps& ops, FoSymId& slot, const char* name);
    FoSymId ensure_unary_minus(FoTermArena& arena, SortOps& ops);
    FoSymId ensure_lt_pred(FoTermArena& arena, SortOps& ops);

    FoTermId normalize_term(FoTermArena& arena, FoTermId t, uint32_t depth, bool& changed);
    bool extract_affine(FoTermArena& arena, FoTermId t, const SortOps& ops,
                        const Rational& scale, AffineExpr& out, uint32_t depth);
    bool rebuild_affine(FoTermArena& arena, SortOps& ops, const AffineExpr& aff, FoTermId& out);

    // Returns: 0 = unchanged, 1 = modified, 2 = literal is TRUE (clause tautology), 3 = literal is FALSE (drop).
    int simplify_lit(FoTermArena& arena, FoLit& lit);

    static bool is_uf_sym(const FoTermArena& arena, FoSymId sym) noexcept;
    static void check_var_usage_in_term(const FoTermArena& arena, FoTermId v, FoTermId t,
                                        bool inside_uf, bool& seen_in_uf, bool& seen_outside_uf) noexcept;

    Theory* th_ = nullptr;
    FoTheoryContext* tctx_ = nullptr;
    SortOps int_ops_;
    SortOps real_ops_;
    bool has_uf_ = false;
    std::unordered_map<ConstKey, FoSymId, ConstKeyHash> const_to_sym_;
    std::unordered_map<FoSymId, Rational> sym_to_const_;
};

} // namespace helix::fo

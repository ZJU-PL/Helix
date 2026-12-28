#pragma once

#include "convert/smt_affine_term.hpp"
#include "dpll/dpll_engine.hpp"
#include "logic/term.hpp"
#include "logic/theory.hpp"

#include <string>
#include <unordered_set>
#include <vector>

namespace helix {

class LinArSolve;

// Incremental Linearization solver for nonlinear arithmetic (QF_NIA / QF_NRA / NIA / NRA).
// Integrated with LinArSolve::final_check():
//   - Verifies exact GMP values of all nonlinear products, div/mod, and non-const division.
//   - Emits sound linear lemmas (zero-product, sign table, square non-negativity/tangent/roots,
//     point evaluation, monotonicity, McCormick envelopes, integer divisor splits, midpoint splits).
//   - Reports `all_satisfied()` so verified models can return `sat` soundly.
class NonlinearSolve {
public:
    NonlinearSolve(DPLLEngine& engine, LinArSolve& linar);

    void register_mul(Term* prod_term, const std::vector<Term*>& factors);
    void register_divmod(Term* a, Term* b, Term* div_term, Term* mod_term);
    void register_divide(Term* a, Term* b, Term* q_term);

    bool has_constraints() const noexcept {
        return !products_.empty() || !divmods_.empty() || !divides_.empty();
    }
    bool all_satisfied() const noexcept { return all_satisfied_; }
    void collect_nl_terms(std::unordered_set<Term*, TermPtrHash, TermPtrEq>& out) const;
    const std::unordered_set<Term*, TermPtrHash, TermPtrEq>& cached_nl_terms() const;

    // Called from LinArSolve::final_check() after Simplex + diseq + Int + Nelson-Oppen succeed.
    // Returns a conflict clause if an immediate contradiction is derived, or nullptr otherwise.
    Clause* check_and_refine();

    void push();
    void pop();
    void reset();
    void clear_round_state();

private:
    struct Product {
        Term* prod;
        Term* x;
        Term* y;
        bool is_int;
    };
    struct DivMod {
        Term* a;
        Term* b;
        Term* div_t;
        Term* mod_t; // may be nullptr if only div appears
    };
    struct Divide {
        Term* a;
        Term* b;
        Term* q_t;
    };

    Literal mk_le(const SMTAffineTerm& lhs, const Rational& rhs, bool strict, bool is_int);
    Literal mk_ge(const SMTAffineTerm& lhs, const Rational& rhs, bool strict, bool is_int);
    Literal mk_eq(const SMTAffineTerm& lhs, const Rational& rhs, bool is_int);
    Literal mk_var_le(Term* t, const Rational& rhs, bool strict, bool is_int);
    Literal mk_var_ge(Term* t, const Rational& rhs, bool strict, bool is_int);
    Literal mk_var_eq(Term* t, const Rational& rhs, bool is_int);

    // Emit clause if valid (no null literals) and not already satisfied in current assignment.
    // Returns true if clause was actually added (or conflict returned via out_conflict).
    bool emit_clause(std::vector<Literal> lits, const std::string& dedup_key,
                     int& budget, Clause*& out_conflict);

    bool refine_product(const Product& p, int& budget, Clause*& out_conflict);
    bool refine_divmod(const DivMod& dm, int& budget, Clause*& out_conflict);
    bool refine_divide(const Divide& dv, int& budget, Clause*& out_conflict);
    bool try_patch_monomials();
    bool try_patch_divides();
    bool check_common_factors(int& budget, Clause*& out_conflict);
    bool run_icp(int& budget, Clause*& out_conflict);
    bool run_candidate_icp(int& budget, Clause*& out_conflict);
    bool check_modular_unsat(int& budget, Clause*& out_conflict);
    bool check_hyperbolic_factoring(int& budget, Clause*& out_conflict);
    bool check_univariate_sturm(int& budget, Clause*& out_conflict);

    void get_var_bounds(Term* t, bool& has_lo, Rational& lo, bool& lo_strict,
                        bool& has_hi, Rational& hi, bool& hi_strict);

    DPLLEngine& engine_;
    LinArSolve& linar_;
    Theory& th_;

    std::vector<Product> products_;
    std::vector<DivMod> divmods_;
    std::vector<Divide> divides_;
    std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen_products_;
    std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen_divmods_;
    std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen_divides_;

    std::vector<size_t> prod_marks_;
    std::vector<size_t> divmod_marks_;
    std::vector<size_t> divide_marks_;

    std::unordered_set<std::string> emitted_keys_;
    mutable std::unordered_set<Term*, TermPtrHash, TermPtrEq> nl_terms_cache_;
    mutable bool nl_terms_dirty_ = true;
    struct ProdVal { Rational mv, xv, yv; bool violated = false; };
    std::vector<ProdVal> prod_vals_buf_;
    size_t slack_index_var_count_ = 0;
    std::vector<std::vector<uint32_t>> var_two_slacks_;
    int rounds_ = 0;
    int total_lemmas_ = 0;
    bool all_satisfied_ = true;

    static constexpr int MAX_ROUNDS = 240;
    static constexpr int MAX_TOTAL_LEMMAS = 1200;
    static constexpr int MAX_LEMMAS_PER_CALL = 32;
};

} // namespace helix

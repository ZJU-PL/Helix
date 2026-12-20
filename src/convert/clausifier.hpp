#pragma once

#include "convert/bv_to_int.hpp"
#include "convert/smt_affine_term.hpp"
#include "dpll/dpll_engine.hpp"
#include "theory/cclosure/array_theory.hpp"
#include "theory/cclosure/cclosure.hpp"
#include "theory/cclosure/datatype_theory.hpp"
#include "theory/linar/linar_solve.hpp"

#include <unordered_map>
#include <unordered_set>
#include <vector>

namespace helix {

class QuantifierTheory;

// Converts arbitrary SMT-LIB 2 formulas into CNF clauses + theory atoms,
// registering EUF, Array, Datatype, Linear Arithmetic, BV-to-Int, and Quantifier hooks.
class Clausifier {
public:
    Clausifier(DPLLEngine& engine, CClosure& cc, ArrayTheory& arr,
               DataTypeTheory& dt, LinArSolve& linar);

    void set_quantifier_theory(QuantifierTheory* qt) noexcept { quant_ = qt; }
    void set_pattern_map(const std::unordered_map<Term*, std::vector<std::vector<Term*>>>* pm) noexcept {
        pattern_map_ = pm;
    }
    void set_ite_flattening(bool enabled) noexcept { ite_flattening_ = enabled; }
    void set_shared_terms(const std::unordered_set<Term*, TermPtrHash, TermPtrEq>* shared) noexcept {
        shared_terms_ = shared;
    }

    // Assert a closed SMT-LIB formula with optional SourceAnnotation (for unsat core / interpolation)
    void add_formula(Term* formula, const SourceAnnotation* source = nullptr);

    // Convert a formula into a single DPLL Literal (for check-sat-assuming / check-allsat / get-value)
    Literal to_literal(Term* formula, const SourceAnnotation* source = nullptr);

    // Preprocess (expand define-fun, unlet, lower match, strip annots, lower BV)
    Term* preprocess(Term* t);

    // Convert a ground term into a CCTerm (creating proxies for ITE/arith/bool if needed)
    CCTerm* create_cc_term(Term* t, const SourceAnnotation* source = nullptr);

    // Push/pop scoping
    void push();
    void pop();
    void reset();

    // Check if any nonlinear arithmetic / unsupported construct was encountered
    bool saw_incomplete() const noexcept { return saw_incomplete_; }
    bool saw_nonquant_incomplete() const noexcept { return saw_nonquant_incomplete_; }
    void clear_incomplete() noexcept { saw_incomplete_ = false; saw_nonquant_incomplete_ = false; }

    // Lookup literal for a term if already encoded (useful for get-assignment / model)
    Literal find_literal(Term* t) const;
    const std::unordered_map<Term*, Literal, TermPtrHash, TermPtrEq>& lit_cache() const noexcept {
        return lit_cache_;
    }

private:
    Term* lower_match(Term* t);
    Term* lift_term_ites_and_aux(Term* t, const SourceAnnotation* source);
    Term* normalize_term_for_arith(Term* t, const SourceAnnotation* source);

    void assert_pos(Term* f, const SourceAnnotation* source);
    void assert_neg(Term* f, const SourceAnnotation* source);
    void add_clause(std::vector<Literal> lits, const SourceAnnotation* source, Term* orig = nullptr);

    // Returns a Literal representing `f` (and emits Tseitin defs with appropriate polarity)
    Literal get_literal(Term* f, bool need_pos, bool need_neg, const SourceAnnotation* source);
    Literal get_or_create_proxy(Term* f);
    Literal make_bool_const(bool val);

    // Theory-specific atom creation
    Literal encode_eq(Term* a, Term* b, const SourceAnnotation* source);
    Literal encode_ineq(std::string_view cmp, Term* a, Term* b, const SourceAnnotation* source);
    Literal encode_divisible(const std::string& k_str, Term* a, const SourceAnnotation* source);
    Literal encode_is_tester(Term* app, const SourceAnnotation* source);
    Literal encode_predicate_app(Term* app, const SourceAnnotation* source);

    // Skolemization for exists+ / forall-
    Term* skolemize(QuantifiedFormula* q, bool positive, const SourceAnnotation* source);

    // Check if a term is purely numeric/affine (vs uninterpreted/shared)
    bool is_pure_arith_app(const Term* t) const noexcept;
    void register_arith_shared_terms(const SMTAffineTerm& aff, const SourceAnnotation* source);

    // Emit Tseitin definition clauses for proxy
    void define_proxy(Literal p, Term* f, bool need_pos, bool need_neg, const SourceAnnotation* source);

    DPLLEngine& engine_;
    Theory& th_;
    CClosure& cc_;
    ArrayTheory& arr_;
    DataTypeTheory& dt_;
    LinArSolve& linar_;
    QuantifierTheory* quant_ = nullptr;
    BvToIntUtils bv2int_;
    const std::unordered_map<Term*, std::vector<std::vector<Term*>>>* pattern_map_ = nullptr;

    BooleanVarAtom* true_atom_ = nullptr;
    Literal true_lit_;
    Literal false_lit_;

    bool saw_incomplete_ = false;
    bool saw_nonquant_incomplete_ = false;
    bool ite_flattening_ = true;
    const std::unordered_set<Term*, TermPtrHash, TermPtrEq>* shared_terms_ = nullptr;
    uint32_t skolem_ctr_ = 0;
    uint32_t ite_ctr_ = 0;
    uint32_t aux_ctr_ = 0;

    // Caches (scoped via push/pop marks!)
    std::unordered_map<Term*, Literal, TermPtrHash, TermPtrEq> lit_cache_;
    std::vector<Term*> lit_cache_order_;
    std::vector<size_t> lit_cache_marks_;

    std::unordered_map<Term*, uint8_t, TermPtrHash, TermPtrEq> def_flags_; // bit 0=pos def emitted, bit 1=neg def emitted
    std::vector<std::pair<Term*, uint8_t>> def_flags_undo_;
    std::vector<size_t> def_flags_marks_;
    std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> ite_proxy_map_;
    std::vector<Term*> ite_proxy_order_;
    std::vector<size_t> ite_proxy_marks_;

    std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> arith_aux_map_;
    std::vector<Term*> arith_aux_order_;
    std::vector<size_t> arith_aux_marks_;

    struct DivEntry {
        Term* term;
        BigInt k;
        Literal lit;
    };
    std::unordered_map<Term*, std::vector<std::pair<BigInt, Literal>>, TermPtrHash, TermPtrEq> div_atoms_;
    std::vector<DivEntry> div_order_;
    std::vector<size_t> div_marks_;

    std::unordered_set<Term*, TermPtrHash, TermPtrEq> quant_registered_;
};

} // namespace helix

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
namespace strings { class StringTheory; }
namespace specrels { class SpecialRelationsTheory; }
enum class ResoluteRule : uint8_t;

// Converts arbitrary SMT-LIB 2 formulas into CNF clauses + theory atoms,
// registering EUF, Array, Datatype, Linear Arithmetic, BV-to-Int, and Quantifier hooks.
class Clausifier {
public:
    Clausifier(DPLLEngine& engine, CClosure& cc, ArrayTheory& arr,
               DataTypeTheory& dt, LinArSolve& linar);

    void set_quantifier_theory(QuantifierTheory* qt) noexcept { quant_ = qt; }
    void set_string_theory(strings::StringTheory* st) noexcept { strings_ = st; }
    strings::StringTheory* string_theory() const noexcept { return strings_; }
    void set_special_relations_theory(specrels::SpecialRelationsTheory* sr) noexcept { specrels_ = sr; }
    specrels::SpecialRelationsTheory* special_relations_theory() const noexcept { return specrels_; }
    void set_skip_string_rewrite(bool skip) noexcept { skip_string_rewrite_ = skip; }
    bool skip_string_rewrite() const noexcept { return skip_string_rewrite_; }
    void set_pattern_map(const std::unordered_map<Term*, std::vector<std::vector<Term*>>>* pm) noexcept {
        pattern_map_ = pm;
    }
    void set_ite_flattening(bool enabled) noexcept { ite_flattening_ = enabled; }
    void set_shared_terms(const std::unordered_set<Term*, TermPtrHash, TermPtrEq>* shared) noexcept {
        shared_terms_ = shared;
    }

    // Assert a closed SMT-LIB formula with optional SourceAnnotation (for unsat core / interpolation)
    void add_formula(Term* formula, const SourceAnnotation* source = nullptr);

    // Assert a solver-derived formula (e.g. quantifier instantiation lemma) tagged with an explicit
    // Resolute proof rule instead of claiming it was asserted by the user (`assume`).
    void add_derived_formula(Term* formula, const SourceAnnotation* source,
                             ResoluteRule rule, std::string_view param = {});

    // Assert a native quantifier instantiation lemma using `:forall-` (when `positive`)
    // or `:exists+` (when `!positive`).
    void add_quant_inst(Literal guard_lit, QuantifiedFormula* q, bool positive,
                        Term* raw_pos_inst, const SourceAnnotation* source,
                        Term* guard_pf = nullptr);

    // Convert a formula into a single DPLL Literal (for check-sat-assuming / check-allsat / get-value)
    Literal to_literal(Term* formula, const SourceAnnotation* source = nullptr);

    // Convert a `(check-sat-assuming ...)` term into a DPLL Literal while preserving provenance:
    // when proof generation is enabled and `raw_assumption` simplifies/lifts, emits a Resolute bridge
    // clause `(not raw_assumption) \/ lifted_lit` and returns a fresh literal for `raw_assumption`.
    Literal to_assumption_literal(Term* raw_assumption);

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
    Term* find_arith_aux(Term* t) const {
        auto it = arith_aux_map_.find(t);
        return it == arith_aux_map_.end() ? nullptr : it->second;
    }
    const std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq>& arith_aux_map() const noexcept {
        return arith_aux_map_;
    }
    // Returns `(proxy_const, original_term)` definitions for `@ite.*`, `@to_int.*`, and `@div.*`
    // symbols currently in scope (for Alethe `(define-fun ...)` headers).
    std::vector<std::pair<Term*, Term*>> aux_definitions() const;
    const std::unordered_map<Term*, Literal, TermPtrHash, TermPtrEq>& lit_cache() const noexcept {
        return lit_cache_;
    }
    const BvToIntUtils& bv_to_int() const noexcept { return bv2int_; }
    uint64_t gate_cache_hits() const noexcept { return gate_cache_hits_; }

private:
    Term* lower_match(Term* t);
    Term* lift_term_ites_and_aux(Term* t, const SourceAnnotation* source);
    Term* normalize_term_for_arith(Term* t, const SourceAnnotation* source);

    void assert_pos(Term* f, const SourceAnnotation* source, Term* pf = nullptr);
    void assert_neg(Term* f, const SourceAnnotation* source, Term* pf = nullptr);
    void assert_worklist(Term* root, bool root_pos, const SourceAnnotation* source, Term* root_pf);
    void add_clause(std::vector<Literal> lits, const SourceAnnotation* source, Term* orig = nullptr,
                    Term* pf = nullptr, std::span<Term* const> raw_lits = {});
    void add_taut_clause(std::vector<Literal> lits, const SourceAnnotation* source, Term* orig, std::string_view rule,
                         Term* pf = nullptr, std::span<Term* const> raw_lits = {});

    // Frontend Resolute proof builders (only called when engine_.is_proof_generation_enabled())
    Term* mk_raw_not(Term* t);
    Term* mk_raw_eq(Term* a, Term* b);
    Term* mk_res_assume(Term* f);
    Term* mk_res_axiom(ResoluteRule rule, const std::vector<Term*>& lits, std::string_view param = {});
    Term* mk_res_step(Term* piv, Term* p1, Term* p2);
    Term* try_bridge_clause_proof(Term* pf, std::span<Term* const> raw_lits,
                                  const std::vector<Literal>& filtered);

    // Returns a Literal representing `f` (and emits Tseitin defs with appropriate polarity)
    Literal get_literal(Term* f, bool need_pos, bool need_neg, const SourceAnnotation* source);
    Literal get_or_create_proxy(Term* f);
    Literal make_bool_const(bool val);

    // Theory-specific atom creation
    Literal encode_eq(Term* a, Term* b, const SourceAnnotation* source);
    Literal encode_ineq(std::string_view cmp, Term* a, Term* b, const SourceAnnotation* source);
    Literal encode_divisible(const std::string& k_str, Term* a, const SourceAnnotation* source);
    Literal encode_pb(Term* f, const SourceAnnotation* source);
    Literal encode_is_tester(Term* app, const SourceAnnotation* source);
    Literal encode_predicate_app(Term* app, const SourceAnnotation* source);

    // Skolemization for exists+ / forall-
    Term* skolemize(QuantifiedFormula* q, bool positive, const SourceAnnotation* source);

    // Check if a term is purely numeric/affine (vs uninterpreted/shared)
    bool is_pure_arith_app(const Term* t) const noexcept;
    void register_arith_shared_terms(const SMTAffineTerm& aff, const SourceAnnotation* source);

    // Emit Tseitin definition clauses for proxy
    void define_proxy(Literal p, Term* f, bool need_pos, bool need_neg, const SourceAnnotation* source);

    enum class GateOp : uint8_t { AND = 0, XOR2 = 1, ITE = 2 };
    struct GateKey {
        GateOp op = GateOp::AND;
        std::vector<uintptr_t> lits;
        bool operator==(const GateKey& o) const noexcept { return op == o.op && lits == o.lits; }
    };
    struct GateKeyHash {
        size_t operator()(const GateKey& k) const noexcept {
            size_t h = static_cast<size_t>(k.op) * 0x9e3779b97f4a7c15ULL;
            for (uintptr_t v : k.lits) {
                h ^= static_cast<size_t>(v) + 0x9e3779b97f4a7c15ULL + (h << 6) + (h >> 2);
            }
            return h;
        }
    };
    struct GateEntry {
        Literal lit;
        uint8_t flags = 0; // bit 0 = pos def emitted, bit 1 = neg def emitted
    };
    bool try_encode_cached_gate(Term* f, bool need_pos, bool need_neg,
                                const SourceAnnotation* source, Literal& out_lit);
    Literal lookup_or_emit_gate(Term* orig, GateOp op, std::vector<Literal> norm_lits,
                                bool flip, bool need_pos, bool need_neg,
                                const SourceAnnotation* source);

    void assert_pending_lambda_axioms(const SourceAnnotation* source);

    DPLLEngine& engine_;
    Theory& th_;
    CClosure& cc_;
    ArrayTheory& arr_;
    DataTypeTheory& dt_;
    LinArSolve& linar_;
    QuantifierTheory* quant_ = nullptr;
    strings::StringTheory* strings_ = nullptr;
    specrels::SpecialRelationsTheory* specrels_ = nullptr;
    BvToIntUtils bv2int_;
    std::vector<Term*> lambda_axioms_;
    const std::unordered_map<Term*, std::vector<std::vector<Term*>>>* pattern_map_ = nullptr;

    BooleanVarAtom* true_atom_ = nullptr;
    Literal true_lit_;
    Literal false_lit_;

    bool saw_incomplete_ = false;
    bool saw_nonquant_incomplete_ = false;
    std::vector<std::pair<bool, bool>> incomplete_marks_;
    bool ite_flattening_ = true;
    bool skip_string_rewrite_ = false;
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

    std::unordered_map<GateKey, GateEntry, GateKeyHash> gate_cache_;
    std::vector<std::pair<GateKey, uint8_t>> gate_cache_undo_; // old_flags = 0xFF => newly inserted
    std::vector<size_t> gate_cache_marks_;
    uint64_t gate_cache_hits_ = 0;
    std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> ite_proxy_map_;
    std::vector<Term*> ite_proxy_order_;
    std::vector<size_t> ite_proxy_marks_;

    std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> arith_aux_map_;
    std::vector<Term*> arith_aux_order_;
    std::vector<size_t> arith_aux_marks_;

    std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> lift_cache_;
    std::vector<Term*> lift_cache_order_;
    std::vector<size_t> lift_cache_marks_;

    struct DivEntry {
        Term* term;
        BigInt k;
        Literal lit;
    };
    std::unordered_map<Term*, std::vector<std::pair<BigInt, Literal>>, TermPtrHash, TermPtrEq> div_atoms_;
    std::vector<DivEntry> div_order_;
    std::vector<size_t> div_marks_;

    std::unordered_set<Term*, TermPtrHash, TermPtrEq> quant_registered_;
    FunctionSymbol* res_assume_fn_ = nullptr;
    FunctionSymbol* res_axiom_fn_ = nullptr;
    FunctionSymbol* res_res_fn_ = nullptr;
};

} // namespace helix

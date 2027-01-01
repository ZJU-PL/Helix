#pragma once

#include "convert/clausifier.hpp"
#include "convert/core_preproc.hpp"
#include "dpll/dpll_engine.hpp"
#include "logic/term.hpp"
#include "logic/theory.hpp"
#include "theory/cclosure/cclosure.hpp"
#include "theory/linar/linar_solve.hpp"
#include "theory/specrels/special_relations_theory.hpp"

#include <string>
#include <unordered_map>
#include <unordered_set>
#include <vector>

namespace helix {

namespace strings { class StringTheory; }

// Builds satisfying models from DPLLEngine + CClosure + LinArSolve + Arrays + Datatypes + Strings
// and provides exact recursive term evaluation (for get-value, get-model, model-check-mode).
class ModelBuilder {
public:
    ModelBuilder(Theory& theory, DPLLEngine& engine, CClosure& cc,
                 LinArSolve& linar, Clausifier& clausifier, bool partial = false);

    // Assign concrete representative values to every equivalence class in CClosure.
    void build();

    // Register variables eliminated by level-0 preprocessing so evaluate()/format_model() recover them.
    void set_elim_defs(const std::vector<std::pair<Term*, Term*>>& defs) { elim_defs_ = defs; }
    void set_unc_model_steps(const std::vector<UnconstrainedModelStep>& steps) { unc_model_steps_ = steps; }
    void set_string_theory(strings::StringTheory* st) noexcept { strings_ = st; }
    void set_special_relations_theory(specrels::SpecialRelationsTheory* sr) noexcept { specrels_ = sr; }
    void set_fun_default_overrides(const std::unordered_map<FunctionSymbol*, Term*>& overrides) {
        fun_default_overrides_ = overrides;
    }

    // Look up the concrete value assigned to a CC equivalence class during build() (nullptr if absent).
    Term* class_value_of(CCTerm* term) const noexcept {
        if (!term) return nullptr;
        auto it = class_vals_.find(term->rep());
        return it == class_vals_.end() ? nullptr : it->second;
    }

    // Evaluate an arbitrary ground SMT-LIB term in the built model.
    Term* evaluate(Term* term);

    // Returns true iff `term` is concretely verified true (without defaulting
    // unevaluated quantifiers/lambdas/matches to false and flipping under negation).
    bool is_verified_true(Term* term);

    // Format complete SMT-LIB 2 (model ...) / (define-fun ...) string.
    std::string format_model();

    // Verify a list of asserted formulas evaluate to true in this model.
    bool check_assertions(const std::vector<Term*>& assertions, std::string& out_error);

    // Normalize a constant/ground value term.
    static Term* normalize_constant(Theory& th, Term* term);

    // Evaluate BV operations, BV comparisons, overflow predicates, and BV<->Int conversions
    // given a callback evaluating child terms. Returns nullptr if `app` is not a handled BV op.
    static Term* eval_bv_app(Theory& th, ApplicationTerm* app,
                             const std::function<Term*(Term*)>& eval_child);

    struct FpPartialEntry {
        enum class Op : uint8_t { Min, Max, ToSbv, ToUbv };
        Op op = Op::Min;
        uint32_t eb = 0;
        uint32_t sb = 0;
        uint32_t bv_width = 0;
        BigInt arg0;
        BigInt arg1;
        BigInt result;
    };

    // Evaluate FloatingPoint operations, comparisons, predicates, and conversions
    // given a callback evaluating child terms. Returns nullptr if `app` is not a handled FP op
    // or if an operand does not evaluate to a concrete constant (or an unspecified partial op
    // is encountered without a matching `fp_partials` entry and `default_on_unspecified == false`).
    static Term* eval_fp_app(Theory& th, ApplicationTerm* app,
                             const std::function<Term*(Term*)>& eval_child,
                             bool default_on_unspecified = true,
                             const std::vector<FpPartialEntry>* fp_partials = nullptr);

    // Evaluate SMT-LIB 2.6 String & RegLan operations given a child evaluator and optional regex matcher.
    static Term* eval_string_app(Theory& th, ApplicationTerm* app,
                                 const std::function<Term*(Term*)>& eval_child,
                                 const std::function<std::optional<bool>(std::string_view, Term*)>& re_match = nullptr);

    // Evaluate FiniteField operations (ff.add, ff.sub, ff.neg, ff.mul, ff.bitsum).
    static Term* eval_ff_app(Theory& th, ApplicationTerm* app,
                             const std::function<Term*(Term*)>& eval_child);

    // Build a compact Resolute model-proof term certifying assertions via ModelProver.
    Term* build_model_proof(const std::vector<Term*>& assertions);

    // Read-only model introspection for C/C++ API (func_interp, func_entry, sort_universe).
    struct FunEntry {
        std::vector<Term*> args;
        Term* ret;
    };
    struct FuncInterpData {
        FunctionSymbol* fun = nullptr;
        std::vector<FunEntry> entries;
        Term* else_val = nullptr;
    };
    struct DivZeroEntry {
        std::string op;
        Rational dividend;
        Term* value = nullptr;
    };
    std::vector<FuncInterpData> get_func_interps();
    std::vector<std::pair<Sort*, std::vector<Term*>>> get_sort_universes();
    std::vector<specrels::SpecialRelationsTheory::RelModelData> get_specrel_models() const {
        return specrels_ ? specrels_->export_model_data()
                         : std::vector<specrels::SpecialRelationsTheory::RelModelData>{};
    }
    const std::vector<DivZeroEntry>& div_zero_table() const noexcept { return div_zero_table_; }
    const std::unordered_set<FunctionSymbol*>& unmaterialized_string_funs() const noexcept {
        return unmaterialized_string_funs_;
    }

private:
    Term* get_class_value(CCTerm* rep);
    Term* get_default_value(Sort* sort);
    Term* get_default_value(Sort* sort, std::unordered_set<Sort*>& visiting);
    Term* build_dt_value(CCTerm* rep, std::unordered_set<CCTerm*>& visiting);
    Term* build_reglan_value(CCTerm* rep,
                             std::unordered_set<CCTerm*>& visiting,
                             std::vector<Term*>& used_reglans);
    Term* make_reglan_candidate(uint64_t idx, Sort* rs);
    Term* build_array_value(CCTerm* rep);
    void build_arrays_bottom_up();
    Term* canonical_store(Term* base, Term* idx, Term* val);
    Term* pick_fresh_value(Sort* sort, const std::unordered_set<Term*>& forbidden);
    Term* pick_distinct_value(Sort* sort, Term* avoid);
    Term* evaluate_uncached(Term* term);
    Term* eval_app(ApplicationTerm* app);
    Term* eval_uf(FunctionSymbol* fn, const std::vector<Term*>& arg_vals);
    Term* eval_checked(Term* term, bool& verifiable);
    bool model_values_equal_checked(Term* a, Term* b, bool& verifiable);
    bool model_values_equal(Term* a, Term* b);
    bool term_has_unmaterialized_string(Term* t) const;
    Term* lookup_div_zero_value(ApplicationTerm* app, Sort* rs);
    Term* mk_bv_const(const BigInt& val, uint32_t width);
    Term* eval_lowered_int_term(Term* int_term);
    Term* lift_model_val_to_sort(Term* val, Sort* target_sort);
    void build_bv_models();

    Theory& th_;
    DPLLEngine& engine_;
    CClosure& cc_;
    LinArSolve& linar_;
    Clausifier& clausifier_;
    strings::StringTheory* strings_ = nullptr;
    specrels::SpecialRelationsTheory* specrels_ = nullptr;
    [[maybe_unused]] bool partial_;

    uint32_t fresh_val_ctr_ = 0;
    int64_t fresh_int_ctr_ = 0;
    int64_t fresh_real_ctr_ = 0;
    std::unordered_set<Rational, RationalHash> used_int_vals_;
    std::unordered_set<Rational, RationalHash> used_real_vals_;
    std::unordered_map<Sort*, std::unordered_set<Term*>> used_arr_vals_by_sort_;
    std::unordered_set<Term*, TermPtrHash, TermPtrEq> nl_terms_;
    std::unordered_map<CCTerm*, Term*> class_vals_;
    // Function table: fun_sym -> vector of (arg_vals, ret_val)
    std::unordered_map<FunctionSymbol*, std::vector<FunEntry>> fun_tables_;
    std::unordered_map<FunctionSymbol*, Term*> fun_defaults_;
    std::unordered_map<FunctionSymbol*, Term*> fun_default_overrides_;
    std::vector<std::pair<Term*, Term*>> elim_defs_;
    std::vector<UnconstrainedModelStep> unc_model_steps_;
    std::unordered_map<Term*, Term*> elim_map_;
    std::unordered_map<Term*, Term*> eval_memo_;
    std::vector<DivZeroEntry> div_zero_table_;
    std::unordered_set<FunctionSymbol*> unmaterialized_string_funs_;
};

} // namespace helix

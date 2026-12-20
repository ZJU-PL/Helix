#pragma once

#include "convert/clausifier.hpp"
#include "dpll/dpll_engine.hpp"
#include "logic/term.hpp"
#include "logic/theory.hpp"
#include "theory/cclosure/cclosure.hpp"
#include "theory/linar/linar_solve.hpp"

#include <string>
#include <unordered_map>
#include <unordered_set>
#include <vector>

namespace helix {

// Builds satisfying models from DPLLEngine + CClosure + LinArSolve + Arrays + Datatypes
// and provides exact recursive term evaluation (for get-value, get-model, model-check-mode).
class ModelBuilder {
public:
    ModelBuilder(Theory& theory, DPLLEngine& engine, CClosure& cc,
                 LinArSolve& linar, Clausifier& clausifier, bool partial = false);

    // Assign concrete representative values to every equivalence class in CClosure.
    void build();

    // Register variables eliminated by level-0 preprocessing so evaluate()/format_model() recover them.
    void set_elim_defs(const std::vector<std::pair<Term*, Term*>>& defs) { elim_defs_ = defs; }

    // Evaluate an arbitrary ground SMT-LIB term in the built model.
    Term* evaluate(Term* term);

    // Format complete SMT-LIB 2 (model ...) / (define-fun ...) string.
    std::string format_model();

    // Verify a list of asserted formulas evaluate to true in this model.
    bool check_assertions(const std::vector<Term*>& assertions, std::string& out_error);

    // Normalize a constant/ground value term (ConstantTermNormalizer.java).
    static Term* normalize_constant(Theory& th, Term* term);

    // Build a compact Resolute model-proof term certifying assertions via ModelProver.
    Term* build_model_proof(const std::vector<Term*>& assertions);

private:
    Term* get_class_value(CCTerm* rep);
    Term* get_default_value(Sort* sort);
    Term* build_dt_value(CCTerm* rep, std::unordered_set<CCTerm*>& visiting);
    Term* build_array_value(CCTerm* rep);
    void build_arrays_bottom_up();
    Term* canonical_store(Term* base, Term* idx, Term* val);
    Term* pick_fresh_value(Sort* sort, const std::unordered_set<Term*>& forbidden);
    Term* pick_distinct_value(Sort* sort, Term* avoid);
    Term* eval_app(ApplicationTerm* app);
    Term* eval_uf(FunctionSymbol* fn, const std::vector<Term*>& arg_vals);
    Term* eval_checked(Term* term, bool& verifiable);
    Term* lookup_div_zero_value(ApplicationTerm* app, Sort* rs);

    Theory& th_;
    DPLLEngine& engine_;
    CClosure& cc_;
    LinArSolve& linar_;
    Clausifier& clausifier_;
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
    struct FunEntry {
        std::vector<Term*> args;
        Term* ret;
    };
    std::unordered_map<FunctionSymbol*, std::vector<FunEntry>> fun_tables_;
    std::unordered_map<FunctionSymbol*, Term*> fun_defaults_;
    std::vector<std::pair<Term*, Term*>> elim_defs_;
    std::unordered_map<Term*, Term*> elim_map_;
};

} // namespace helix

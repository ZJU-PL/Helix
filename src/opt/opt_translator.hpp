#pragma once

#include "logic/logics.hpp"
#include "logic/term.hpp"
#include "logic/theory.hpp"
#include "opt/maxsmt.hpp"
#include "opt/opt_context.hpp"
#include "opt/opt_value.hpp"
#include "smtlib2/helix_solver.hpp"

#include <cstddef>
#include <optional>
#include <string>
#include <unordered_map>
#include <vector>

namespace helix::opt {

// Scope-aware memoized deep translator between two independent Theory arenas (used
// internally by OptContext to isolate each worker HelixSolver without depending on
// helix_api). `push()`/`pop()` stay in lockstep with `dst_.push()`/`dst_.pop()` so
// scoped declarations rolled back in `dst_` never leave stale entries in the caches.
class OptTranslator {
public:
    OptTranslator(Theory& src, Theory& dst) : src_(src), dst_(dst) {}

    void push();
    void pop();
    Sort* translate_sort(Sort* s);
    FunctionSymbol* translate_fun(FunctionSymbol* f);
    Term* translate_term(Term* t);
    bool sort_supported_in_dst(Sort* s) const;
    bool clone_declarations();

private:
    struct ScopeMark {
        size_t sort_u = 0;
        size_t sort_sym_u = 0;
        size_t fun_u = 0;
        size_t term_u = 0;
    };

    Sort* cache_sort(Sort* src, Sort* dst);
    SortSymbol* cache_sort_sym(SortSymbol* src, SortSymbol* dst);
    FunctionSymbol* cache_fun(FunctionSymbol* src, FunctionSymbol* dst);
    Term* cache_term(Term* src, Term* dst);
    bool ensure_datatype(SortSymbol* ss);

    Theory& src_;
    Theory& dst_;
    std::unordered_map<Sort*, Sort*> sort_map_;
    std::unordered_map<SortSymbol*, SortSymbol*> sort_sym_map_;
    std::unordered_map<SortSymbol*, Sort*> sort_var_map_;
    std::unordered_map<FunctionSymbol*, FunctionSymbol*> fun_map_;
    std::unordered_map<Term*, Term*> term_map_;
    std::unordered_map<TermVariable*, TermVariable*> var_map_;
    std::vector<Sort*> sort_undo_;
    std::vector<SortSymbol*> sort_sym_undo_;
    std::vector<FunctionSymbol*> fun_undo_;
    std::vector<Term*> term_undo_;
    std::vector<ScopeMark> scope_marks_;
};

inline bool is_opt_internal_aux(const FunctionSymbol* fn) noexcept {
    if (!fn || fn->is_intern()) return true;
    const std::string_view nm = fn->name();
    return nm.rfind("@opt_", 0) == 0 ||
           nm.rfind("@maxcore_", 0) == 0 ||
           nm.rfind("@tot_", 0) == 0 ||
           nm.rfind("@lex_unb_", 0) == 0;
}

bool logic_subsumes(const Logics& have, const Logics& need) noexcept;
bool contains_quantifier(const Term* root);
Term* apply_lra_qe_if_needed(Theory& th, Term* f, bool enabled);
std::string reason_str(ReasonUnknown r);
Term* build_soft_cost_term(Theory& th, const std::vector<SoftConstraint>& softs);
Term* mk_strict_better(Theory& th, const OptContext::Objective& obj, const OptValue& ref,
                       bool use_bv_cost = false);
Term* mk_no_worse(Theory& th, const OptContext::Objective& obj, const OptValue& ref,
                  bool use_bv_cost = false);
std::optional<OptValue> eval_objective_val(HelixSolver& w, const OptContext::Objective& obj);
OptModelSnapshot snapshot_from_maxsmt_res(const MaxSmtResult& mr);

} // namespace helix::opt

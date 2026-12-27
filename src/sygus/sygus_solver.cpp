#include "sygus/sygus_solver.hpp"

#include "chc/chc_clause.hpp"
#include "chc/chc_solver.hpp"
#include "logic/exceptions.hpp"
#include "logic/smtlib_constants.hpp"
#include "logic/term_utils.hpp"
#include "sygus/sygus_grammar_cons.hpp"
#include "sygus/sygus_rewriter.hpp"

#include <algorithm>
#include <functional>
#include <unordered_set>

namespace helix::sygus {

namespace {

RewriteLevel to_rewrite_level(SygusRewriterMode mode) noexcept {
    switch (mode) {
        case SygusRewriterMode::NONE:     return RewriteLevel::NONE;
        case SygusRewriterMode::BASIC:    return RewriteLevel::BASIC;
        case SygusRewriterMode::EXTENDED: return RewriteLevel::EXTENDED;
    }
    return RewriteLevel::EXTENDED;
}

void collect_conjecture_info(std::span<Term* const> terms,
                             std::vector<Term*>& out_consts,
                             std::unordered_set<Term*, TermPtrHash, TermPtrEq>& seen_consts,
                             bool& out_has_nonlinear,
                             bool& out_has_div_mod) {
    std::unordered_set<const Term*> vis;
    std::vector<Term*> stk(terms.begin(), terms.end());
    while (!stk.empty()) {
        Term* t = stk.back();
        stk.pop_back();
        if (!t || !vis.insert(t).second) continue;
        if (t->is_constant()) {
            if (seen_consts.insert(t).second) out_consts.push_back(t);
            continue;
        }
        if (t->is_annotated()) {
            stk.push_back(t->as_annot()->subterm());
            continue;
        }
        if (t->is_application()) {
            auto* app = t->as_app();
            FunctionSymbol* fn = app->function();
            std::string_view nm = fn->name();
            if (fn->is_intern()) {
                // Keep negative numeric constant literals like `(- 5)`.
                if (nm == smtlib::MINUS && app->num_params() == 1 && app->param(0)->is_constant()) {
                    if (seen_consts.insert(t).second) out_consts.push_back(t);
                }
                if (nm == smtlib::MUL && t->sort()->real_sort()->is_numeric_sort()) {
                    out_has_nonlinear = true;
                }
                if (nm == smtlib::DIV || nm == smtlib::MOD || nm == smtlib::ABS) {
                    out_has_div_mod = true;
                }
            }
            for (Term* p : app->parameters()) stk.push_back(p);
        } else if (t->is_let()) {
            for (Term* v : t->as_let()->values()) stk.push_back(v);
            stk.push_back(t->as_let()->subterm());
        } else if (t->is_quantified()) {
            stk.push_back(t->as_quant()->subformula());
        } else if (t->is_lambda()) {
            stk.push_back(t->as_lambda()->subterm());
        } else if (t->is_match()) {
            stk.push_back(t->as_match()->data_term());
            for (const auto& c : t->as_match()->cases()) stk.push_back(c.body);
        }
    }
}

bool is_concrete_const_term(const Term* t) {
    if (!t) return false;
    while (t->is_annotated()) t = t->as_annot()->subterm();
    if (t->is_constant()) return true;
    if (t->is_application()) {
        const auto* app = t->as_app();
        FunctionSymbol* fn = app->function();
        std::string_view nm = fn->name();
        if (fn->is_intern() && app->num_params() == 0 &&
            (nm == smtlib::TRUE_SYM || nm == smtlib::FALSE_SYM || Theory::is_rm_const(t))) {
            return true;
        }
        if (fn->is_intern() && nm == smtlib::MINUS && app->num_params() == 1 &&
            app->param(0)->is_constant()) {
            return true;
        }
        if (fn->is_intern() && nm == smtlib::DIVIDE && app->num_params() == 2 &&
            is_concrete_const_term(app->param(0)) && is_concrete_const_term(app->param(1))) {
            return true;
        }
    }
    return false;
}

// Structural template pattern matcher: aligns `pattern` against `target`, binding each
// slot variable in `slot_to_idx` to the matched subterm in `slot_bindings`.
bool match_template_rec(const Term* pattern,
                        Term* target,
                        const std::unordered_map<const TermVariable*, size_t>& slot_to_idx,
                        std::vector<Term*>& slot_bindings) {
    if (!pattern || !target) return false;
    while (pattern->is_annotated()) pattern = pattern->as_annot()->subterm();
    while (target->is_annotated()) target = target->as_annot()->subterm();

    if (pattern->is_variable()) {
        auto it = slot_to_idx.find(pattern->as_var());
        if (it != slot_to_idx.end()) {
            size_t idx = it->second;
            if (!slot_bindings[idx]) {
                slot_bindings[idx] = target;
                return true;
            }
            return slot_bindings[idx] == target;
        }
        return pattern == target;
    }
    if (pattern == target) return true;
    if (pattern->kind() != target->kind()) return false;
    if (pattern->is_application()) {
        const auto* pa = pattern->as_app();
        auto* ta = target->as_app();
        if (pa->function()->name() != ta->function()->name() ||
            pa->function()->indices().size() != ta->function()->indices().size() ||
            pa->num_params() != ta->num_params()) {
            return false;
        }
        for (size_t i = 0; i < pa->function()->indices().size(); ++i) {
            if (pa->function()->indices()[i] != ta->function()->indices()[i]) return false;
        }
        for (size_t i = 0; i < pa->num_params(); ++i) {
            if (!match_template_rec(pa->param(i), ta->param(i), slot_to_idx, slot_bindings)) {
                return false;
            }
        }
        return true;
    }
    return false;
}

} // namespace

// =========================================================================
// SygusSolver
// =========================================================================

SygusSolver::SygusSolver(Theory& th, const OptionMap& opts, const TimeoutHandler* timeout)
    : th_(th), opts_(opts), timeout_(timeout) {
    features_[":grammars"] = true;
    features_[":weights"] = true;
}

FunctionSymbol* SygusSolver::synth_fun(std::string_view name,
                                       std::span<TermVariable* const> params,
                                       Sort* ret_sort,
                                       const SygusGrammar* grammar) {
    if (!ret_sort) {
        throw SMTLIBException("synth-fun '" + std::string(name) + "' has null return sort");
    }
    if (name_to_idx_.count(std::string(name))) {
        throw SMTLIBException("synth-fun '" + std::string(name) + "' already declared");
    }

    std::vector<Sort*> psorts;
    psorts.reserve(params.size());
    for (TermVariable* p : params) {
        psorts.push_back(p->sort()->real_sort());
    }

    // Declare directly on Theory so non-UF logics allow synth-fun declarations.
    FunctionSymbol* fn = th_.lookup_declared_fun(name);
    if (!fn) {
        fn = th_.declare_fun(name, psorts, ret_sort->real_sort());
    }

    SynthFunDecl decl;
    decl.name = std::string(name);
    decl.fn = fn;
    decl.params.assign(params.begin(), params.end());
    decl.ret_sort = ret_sort->real_sort();
    decl.is_inv = false;
    if (grammar) {
        decl.has_user_grammar = true;
        decl.grammar = *grammar;
        if (decl.grammar.formal_params.empty() && !params.empty()) {
            decl.grammar.formal_params.assign(params.begin(), params.end());
        }
    }

    size_t idx = synth_funs_.size();
    name_to_idx_[decl.name] = idx;
    fn_to_idx_[fn] = idx;
    synth_funs_.push_back(std::move(decl));
    prev_solution_bodies_.clear();
    return fn;
}

FunctionSymbol* SygusSolver::synth_inv(std::string_view name,
                                       std::span<TermVariable* const> params,
                                       const SygusGrammar* grammar) {
    FunctionSymbol* fn = synth_fun(name, params, th_.bool_sort(), grammar);
    synth_funs_.back().is_inv = true;
    return fn;
}

void SygusSolver::declare_sygus_var(TermVariable* var) {
    if (!var) return;
    if (sygus_var_set_.insert(var).second) {
        sygus_vars_.push_back(var);
    }
}

TermVariable* SygusSolver::declare_sygus_var(std::string_view name, Sort* sort) {
    if (!sort) {
        throw SMTLIBException("declare-var '" + std::string(name) + "' has null sort");
    }
    TermVariable* tv = th_.create_term_variable(name, sort->real_sort());
    declare_sygus_var(tv);
    return tv;
}

void SygusSolver::add_constraint(Term* constraint) {
    if (!constraint) return;
    if (!constraint->sort()->real_sort()->is_bool_sort()) {
        throw SMTLIBException("SyGuS constraint must have sort Bool");
    }
    constraints_.push_back(constraint);
    prev_solution_bodies_.clear();
}

void SygusSolver::add_assume(Term* assumption) {
    if (!assumption) return;
    if (!assumption->sort()->real_sort()->is_bool_sort()) {
        throw SMTLIBException("SyGuS assume must have sort Bool");
    }
    assumes_.push_back(assumption);
    prev_solution_bodies_.clear();
}

void SygusSolver::add_inv_constraint(FunctionSymbol* inv,
                                     FunctionSymbol* pre,
                                     FunctionSymbol* trans,
                                     FunctionSymbol* post) {
    if (!inv || !pre || !trans || !post) {
        throw SMTLIBException("inv-constraint requires four valid function symbols");
    }
    if (!fn_to_idx_.count(inv)) {
        throw SMTLIBException("inv-constraint target '" + std::string(inv->name()) +
                              "' is not a declared synth-fun/synth-inv");
    }
    const uint32_t n = inv->num_params();
    if (pre->num_params() != n || post->num_params() != n || trans->num_params() != 2 * n) {
        throw SMTLIBException("inv-constraint arity mismatch for '" + std::string(inv->name()) + "'");
    }
    inv_constraints_.push_back(InvConstraintDecl{inv, pre, trans, post});
    prev_solution_bodies_.clear();
}

void SygusSolver::add_inv_constraint(std::string_view inv_name,
                                     std::string_view pre_name,
                                     std::string_view trans_name,
                                     std::string_view post_name) {
    FunctionSymbol* inv = th_.lookup_declared_fun(inv_name);
    FunctionSymbol* pre = th_.lookup_declared_fun(pre_name);
    FunctionSymbol* trans = th_.lookup_declared_fun(trans_name);
    FunctionSymbol* post = th_.lookup_declared_fun(post_name);
    add_inv_constraint(inv, pre, trans, post);
}

bool SygusSolver::set_feature(std::string_view feature, bool enabled) {
    if (feature == ":grammars" || feature == ":weights" || feature == ":fwd-decls") {
        features_[std::string(feature)] = enabled;
        return true;
    }
    return false;
}

bool SygusSolver::is_feature_enabled(std::string_view feature) const noexcept {
    auto it = features_.find(std::string(feature));
    return it != features_.end() && it->second;
}

void SygusSolver::set_rec_fun_axioms(std::span<Term* const> axioms) {
    rec_fun_axioms_.assign(axioms.begin(), axioms.end());
}

void SygusSolver::push(uint32_t levels) {
    for (uint32_t i = 0; i < levels; ++i) {
        scope_marks_.push_back(ScopeMark{
            synth_funs_.size(),
            sygus_vars_.size(),
            constraints_.size(),
            assumes_.size(),
            inv_constraints_.size(),
        });
    }
}

void SygusSolver::pop(uint32_t levels) {
    if (levels > scope_marks_.size()) {
        throw SMTLIBException("SygusSolver::pop exceeded stack depth");
    }
    for (uint32_t i = 0; i < levels; ++i) {
        ScopeMark m = scope_marks_.back();
        scope_marks_.pop_back();
        while (synth_funs_.size() > m.synth_funs_size) {
            name_to_idx_.erase(synth_funs_.back().name);
            fn_to_idx_.erase(synth_funs_.back().fn);
            synth_funs_.pop_back();
        }
        while (sygus_vars_.size() > m.sygus_vars_size) {
            sygus_var_set_.erase(sygus_vars_.back());
            sygus_vars_.pop_back();
        }
        constraints_.resize(m.constraints_size);
        assumes_.resize(m.assumes_size);
        inv_constraints_.resize(m.inv_constraints_size);
    }
    prev_solution_bodies_.clear();
}

void SygusSolver::reset() {
    synth_funs_.clear();
    name_to_idx_.clear();
    fn_to_idx_.clear();
    sygus_vars_.clear();
    sygus_var_set_.clear();
    constraints_.clear();
    assumes_.clear();
    inv_constraints_.clear();
    rec_fun_axioms_.clear();
    prev_solution_bodies_.clear();
    scope_marks_.clear();
    last_result_ = SynthResult{};
    last_cegis_stats_ = CegisStats{};
    last_smart_enum_stats_ = SmartEnumStats{};
    last_unif_stats_ = UnifStats{};
    last_si_stats_ = SingleInvStats{};
}

Term* SygusSolver::expand_fun_call(FunctionSymbol* fn, std::span<Term* const> args) const {
    if (fn->is_defined() && fn->definition() && fn->definition_vars().size() == args.size()) {
        std::unordered_map<TermVariable*, Term*> subst;
        auto dvars = fn->definition_vars();
        for (size_t i = 0; i < dvars.size(); ++i) subst[dvars[i]] = args[i];
        Term* inst = substitute_term(th_, fn->definition(), subst);
        inst = formula_unlet(strip_annotations(inst));
        if (th_.has_defined_funs()) {
            inst = expand_definitions(th_, inst);
        }
        return inst;
    }
    return th_.term(fn, args);
}

bool SygusSolver::term_matches_grammar(Theory& th, const SygusGrammar& grammar, Term* t) {
    if (!t || grammar.empty()) return false;
    std::unordered_map<uint64_t, bool> memo;
    std::unordered_set<uint64_t> active;

    std::function<bool(NtId, Term*)> match_nt = [&](NtId nt, Term* cur) -> bool {
        if (nt >= grammar.num_nonterminals() || !cur) return false;
        while (cur->is_annotated()) cur = cur->as_annot()->subterm();
        const uint64_t key = (static_cast<uint64_t>(nt) << 32) | static_cast<uint64_t>(cur->id());
        if (auto it = memo.find(key); it != memo.end()) return it->second;
        if (!active.insert(key).second) return false;

        bool matched = false;
        const auto& rules = grammar.nt(nt).rules;
        for (const auto& rule : rules) {
            if (rule.kind == GrammarRule::Kind::CONSTANT || rule.kind == GrammarRule::Kind::VAR) {
                if (rule.payload == cur) { matched = true; break; }
            } else if (rule.kind == GrammarRule::Kind::ANY_CONSTANT) {
                if (is_concrete_const_term(cur) &&
                    cur->sort()->equals_sort(grammar.nt(nt).sort)) {
                    matched = true;
                    break;
                }
            } else if (rule.kind == GrammarRule::Kind::OP_APP) {
                if (!cur->is_application()) continue;
                auto* app = cur->as_app();
                FunctionSymbol* fn = app->function();
                std::string_view op = rule.effective_op_name();
                if (fn->name() != op) continue;
                if (!rule.op_indices.empty()) {
                    if (fn->indices().size() != rule.op_indices.size()) continue;
                    bool idx_ok = true;
                    for (size_t i = 0; i < rule.op_indices.size(); ++i) {
                        if (fn->indices()[i] != rule.op_indices[i]) { idx_ok = false; break; }
                    }
                    if (!idx_ok) continue;
                }
                // Handle both exact arity and binary left-assoc n-ary ops (e.g., (+ a b c)).
                if (app->num_params() == rule.arg_nts.size()) {
                    bool all_ok = true;
                    for (size_t i = 0; i < rule.arg_nts.size(); ++i) {
                        if (!match_nt(rule.arg_nts[i], app->param(i))) { all_ok = false; break; }
                    }
                    if (all_ok) { matched = true; break; }
                } else if (rule.arg_nts.size() == 2 && app->num_params() > 2 &&
                           rule.arg_nts[0] == nt && rule.arg_nts[1] == nt &&
                           (fn->is_left_assoc() || fn->is_right_assoc())) {
                    bool all_ok = true;
                    for (Term* p : app->parameters()) {
                        if (!match_nt(nt, p)) { all_ok = false; break; }
                    }
                    if (all_ok) { matched = true; break; }
                }
            } else if (rule.kind == GrammarRule::Kind::TEMPLATE_TERM && rule.payload) {
                std::unordered_map<const TermVariable*, size_t> slot_to_idx;
                for (size_t i = 0; i < rule.template_slots.size(); ++i) {
                    slot_to_idx[rule.template_slots[i]] = i;
                }
                std::vector<Term*> bindings(rule.template_slots.size(), nullptr);
                if (match_template_rec(rule.payload, cur, slot_to_idx, bindings)) {
                    bool all_ok = true;
                    for (size_t i = 0; i < rule.arg_nts.size() && i < bindings.size(); ++i) {
                        if (!bindings[i] || !match_nt(rule.arg_nts[i], bindings[i])) {
                            all_ok = false;
                            break;
                        }
                    }
                    if (all_ok) { matched = true; break; }
                }
            }
        }

        active.erase(key);
        memo[key] = matched;
        (void)th;
        return matched;
    };

    return match_nt(grammar.start_nt, t);
}

SynthConjecture SygusSolver::build_conjecture() const {
    SynthConjecture conj;
    conj.synth_funs = synth_funs_;
    conj.assumes = assumes_;
    conj.constraints = constraints_;
    conj.rec_fun_axioms = rec_fun_axioms_;

    // Expand each (inv-constraint inv pre trans post) into 3 standard SyGuS constraints.
    for (size_t idx = 0; idx < inv_constraints_.size(); ++idx) {
        const auto& ic = inv_constraints_[idx];
        auto psorts = ic.inv->param_sorts();
        std::vector<Term*> xs;
        std::vector<Term*> xps;
        std::vector<Term*> xs_and_xps;
        xs.reserve(psorts.size());
        xps.reserve(psorts.size());
        xs_and_xps.reserve(psorts.size() * 2);

        for (size_t i = 0; i < psorts.size(); ++i) {
            TermVariable* xv = th_.create_fresh_term_variable(
                "__inv_x_" + std::to_string(idx) + "_" + std::to_string(i), psorts[i]);
            TermVariable* xpv = th_.create_fresh_term_variable(
                "__inv_xp_" + std::to_string(idx) + "_" + std::to_string(i), psorts[i]);
            xs.push_back(xv);
            xps.push_back(xpv);
        }
        xs_and_xps.insert(xs_and_xps.end(), xs.begin(), xs.end());
        xs_and_xps.insert(xs_and_xps.end(), xps.begin(), xps.end());

        Term* pre_x = expand_fun_call(ic.pre, xs);
        Term* inv_x = th_.term(ic.inv, xs);
        Term* trans_xxp = expand_fun_call(ic.trans, xs_and_xps);
        Term* inv_xp = th_.term(ic.inv, xps);
        Term* post_x = expand_fun_call(ic.post, xs);

        conj.constraints.push_back(th_.mk_implies(pre_x, inv_x));
        conj.constraints.push_back(th_.mk_implies(th_.mk_and(inv_x, trans_xxp), inv_xp));
        conj.constraints.push_back(th_.mk_implies(inv_x, post_x));
    }

    // Collect universal conjecture variables: declared sygus_vars_ first, then any free vars.
    std::unordered_set<TermVariable*> var_seen;
    for (TermVariable* v : sygus_vars_) {
        if (v && var_seen.insert(v).second) conj.vars.push_back(v);
    }
    auto collect_fvs = [&](Term* t) {
        if (!t) return;
        for (TermVariable* fv : t->free_vars()) {
            if (var_seen.insert(fv).second) conj.vars.push_back(fv);
        }
    };
    for (Term* a : conj.assumes) collect_fvs(a);
    for (Term* c : conj.constraints) collect_fvs(c);

    // Collect conjecture constants and operator hints for default grammars.
    std::vector<Term*> extra_consts;
    std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen_consts;
    bool has_nonlinear = false;
    bool has_div_mod = false;
    if (opts_.sygus_add_const_grammar()) {
        collect_conjecture_info(conj.assumes, extra_consts, seen_consts, has_nonlinear, has_div_mod);
        collect_conjecture_info(conj.constraints, extra_consts, seen_consts, has_nonlinear, has_div_mod);
    } else {
        std::vector<Term*> ignored;
        std::unordered_set<Term*, TermPtrHash, TermPtrEq> ignored_seen;
        collect_conjecture_info(conj.assumes, ignored, ignored_seen, has_nonlinear, has_div_mod);
        collect_conjecture_info(conj.constraints, ignored, ignored_seen, has_nonlinear, has_div_mod);
    }

    // Construct default grammars for any synth-fun without a user-supplied grammar.
    for (auto& sf : conj.synth_funs) {
        if (sf.has_user_grammar) continue;
        GrammarConsOptions gopts;
        gopts.mode = opts_.sygus_repair_const() ? GrammarConsMode::ANY_CONST : GrammarConsMode::SIMPLE;
        gopts.extra_terms = extra_consts;
        gopts.use_disj = opts_.sygus_grammar_use_disj();
        gopts.include_ite = opts_.sygus_grammar_use_disj();
        gopts.include_nonlinear = has_nonlinear;
        gopts.include_div_mod = has_div_mod;
        sf.grammar = SygusGrammarCons::mk_default_grammar(th_, sf.ret_sort, sf.params, gopts);

        // Give ANY_CONSTANT slightly higher weight (2) on default grammars so concrete leaves
        // and conjecture constants are enumerated before hole templates.
        if (gopts.mode == GrammarConsMode::ANY_CONST) {
            for (auto& nt : sf.grammar.nonterminals) {
                for (auto& rule : nt.rules) {
                    if (rule.kind == GrammarRule::Kind::ANY_CONSTANT && rule.weight < 2) {
                        rule.weight = 2;
                    }
                }
            }
        }
    }

    return conj;
}

std::optional<SynthResult> SygusSolver::try_solve_inv_via_chc(const SynthConjecture& full_conj) {
    if (inv_constraints_.empty() || !opts_.sygus_inv_chc() || !rec_fun_axioms_.empty()) {
        return std::nullopt;
    }
    if (timeout_ && timeout_->is_termination_requested()) {
        return std::nullopt;
    }

    // Build 3-clause CHC problem from inv-constraints.
    chc::ChcProblem prob(th_);
    std::unordered_set<FunctionSymbol*> covered_invs;
    for (size_t idx = 0; idx < inv_constraints_.size(); ++idx) {
        const auto& ic = inv_constraints_[idx];
        uint32_t rel_id = prob.add_rel(ic.inv);
        covered_invs.insert(ic.inv);

        auto psorts = ic.inv->param_sorts();
        std::vector<Term*> xs;
        std::vector<Term*> xps;
        std::vector<Term*> xs_and_xps;
        xs.reserve(psorts.size());
        xps.reserve(psorts.size());
        xs_and_xps.reserve(psorts.size() * 2);

        for (size_t i = 0; i < psorts.size(); ++i) {
            xs.push_back(th_.create_fresh_term_variable(
                "__chc_x_" + std::to_string(idx) + "_" + std::to_string(i), psorts[i]));
            xps.push_back(th_.create_fresh_term_variable(
                "__chc_xp_" + std::to_string(idx) + "_" + std::to_string(i), psorts[i]));
        }
        xs_and_xps.insert(xs_and_xps.end(), xs.begin(), xs.end());
        xs_and_xps.insert(xs_and_xps.end(), xps.begin(), xps.end());

        // Clause 1 (Initiation): pre(x) => inv(x)
        chc::HornClause init_c;
        init_c.head = chc::RelApp{rel_id, xs};
        init_c.constraint = expand_fun_call(ic.pre, xs);
        init_c.name = "inv_init_" + std::to_string(idx);
        prob.add_clause(std::move(init_c));

        // Clause 2 (Consecution): inv(x) /\ trans(x, x') => inv(x')
        chc::HornClause step_c;
        step_c.body.push_back(chc::RelApp{rel_id, xs});
        step_c.head = chc::RelApp{rel_id, xps};
        step_c.constraint = expand_fun_call(ic.trans, xs_and_xps);
        step_c.name = "inv_trans_" + std::to_string(idx);
        prob.add_clause(std::move(step_c));

        // Clause 3 (Safety): inv(x) /\ ~post(x) => false
        chc::HornClause safe_c;
        safe_c.body.push_back(chc::RelApp{rel_id, xs});
        safe_c.head = std::nullopt;
        safe_c.constraint = th_.mk_not(expand_fun_call(ic.post, xs));
        safe_c.name = "inv_post_" + std::to_string(idx);
        prob.add_clause(std::move(safe_c));
    }

    bool all_synth_funs_covered = true;
    bool all_unrestricted = true;
    for (const auto& sf : synth_funs_) {
        if (!covered_invs.count(sf.fn)) all_synth_funs_covered = false;
        if (sf.has_user_grammar) all_unrestricted = false;
    }
    bool all_covered = all_synth_funs_covered && constraints_.empty() && assumes_.empty();

    chc::ChcSolver chc_solver(th_);
    chc_solver.params() = chc::ChcParams::from_option_map(opts_);
    chc_solver.params().verify_solution = true;

    TimeoutHandler local_to;
    const TimeoutHandler* eff_to = timeout_;
    if (!all_unrestricted || !all_covered) {
        // Short-timeout CHC check for early infeasibility & grammar-hit fast path.
        int64_t budget_ms = 1500;
        if (timeout_ && timeout_->has_timeout()) {
            budget_ms = std::min<int64_t>(budget_ms, timeout_->remaining_ms());
        }
        local_to.set_timeout_ms(budget_ms);
        eff_to = &local_to;
    }

    chc::ChcSolveResult chc_res = chc_solver.solve_problem(prob, eff_to);

    // If CHC proved UNSAT (counterexample trace exists), no invariant can satisfy inv-constraint
    // provided there are no assumptions, no recursive-function axioms (guarded above), and every
    // synth-fun is covered by the CHC system (so no existential synth-fun is treated as UF).
    if (chc_res.status == LBool::UNSAT) {
        if (assumes_.empty() && all_synth_funs_covered) {
            return SynthResult{SynthStatus::NO_SOLUTION, {}};
        }
        return std::nullopt;
    }

    if (chc_res.status != LBool::SAT || !all_covered) {
        return std::nullopt;
    }

    // Extract invariant body for each synth-fun and remap parameters to sf.params.
    SygusRewriter rw(th_, to_rewrite_level(opts_.sygus_rewriter()));
    std::vector<Term*> bodies;
    bodies.reserve(synth_funs_.size());
    for (const auto& sf : synth_funs_) {
        const chc::RelInvariant* inv = chc_res.solution.find_by_fn(sf.fn);
        if (!inv || !inv->body || inv->params.size() != sf.params.size()) {
            return std::nullopt;
        }
        std::unordered_map<TermVariable*, Term*> subst;
        for (size_t i = 0; i < sf.params.size(); ++i) {
            subst[inv->params[i]] = sf.params[i];
        }
        Term* body = subst.empty() ? inv->body : substitute_term(th_, inv->body, subst);
        Term* rw_body = rw.rewrite(body);

        if (sf.has_user_grammar) {
            // Check raw and rewritten invariant against user's restricted grammar.
            if (term_matches_grammar(th_, sf.grammar, body)) {
                bodies.push_back(body);
            } else if (term_matches_grammar(th_, sf.grammar, rw_body)) {
                bodies.push_back(rw_body);
            } else {
                return std::nullopt; // Does not fit user's restricted grammar -> fall back to CEGIS
            }
        } else {
            bodies.push_back(rw_body ? rw_body : body);
        }
    }

    // Independent verification when --check-synth-sol is enabled (or when matching a restricted grammar).
    if (opts_.check_synth_sol() || !all_unrestricted) {
        std::string err;
        if (!SynthVerifier::verify_solution_strict(
                th_, full_conj, bodies, err, timeout_, opts_.sat_solver())) {
            if (opts_.check_synth_sol() && all_unrestricted) {
                throw SMTLIBException("check-synth-sol failed on CHC invariant: " + err);
            }
            return std::nullopt;
        }
    }

    SynthResult out;
    out.status = SynthStatus::SOLUTION;
    out.solutions.reserve(synth_funs_.size());
    for (size_t i = 0; i < synth_funs_.size(); ++i) {
        const auto& sf = synth_funs_[i];
        out.solutions.push_back(SynthFunSolution{sf.name, sf.params, sf.ret_sort, bodies[i]});
    }
    return out;
}

SynthResult SygusSolver::run_synthesis(bool is_next) {
    if (synth_funs_.empty()) {
        last_result_ = SynthResult{is_next ? SynthStatus::NO_SOLUTION : SynthStatus::SOLUTION, {}};
        return last_result_;
    }

    SynthConjecture conj = build_conjecture();
    last_unif_stats_ = UnifStats{};
    last_si_stats_ = SingleInvStats{};
    last_smart_enum_stats_ = SmartEnumStats{};

    auto record_solution = [&](SynthResult res) -> SynthResult {
        last_result_ = std::move(res);
        if (last_result_.status == SynthStatus::SOLUTION) {
            std::vector<Term*> bodies;
            bodies.reserve(last_result_.solutions.size());
            for (const auto& s : last_result_.solutions) bodies.push_back(s.body);
            prev_solution_bodies_.push_back(std::move(bodies));
        }
        return last_result_;
    };

    const uint32_t max_sz =
        opts_.sygus_max_size() > 0 ? static_cast<uint32_t>(opts_.sygus_max_size()) : 0u;
    const SygusEnumMode enum_mode = opts_.sygus_enum();
    const std::vector<std::vector<Term*>>& blocked =
        is_next ? prev_solution_bodies_ : std::vector<std::vector<Term*>>{};

    // Explicit `:sygus-enum smart`: route directly to SmartAstEnumerator, falling back to
    // CegisEngine only if SmartAstEnumerator reports the conjecture unsupported.
    if (enum_mode == SygusEnumMode::SMART) {
        SmartEnumOptions sopts;
        sopts.rewrite_level = to_rewrite_level(opts_.sygus_rewriter());
        sopts.minimize_grammar = opts_.sygus_min_grammar();
        sopts.check_synth_sol = opts_.check_synth_sol();
        sopts.max_size = max_sz;
        sopts.sat_solver = opts_.sat_solver();

        SmartAstEnumerator smart(th_, conj, std::move(sopts), timeout_);
        auto sres = smart.solve(blocked);
        last_smart_enum_stats_ = smart.stats();
        if (sres.has_value()) {
            return record_solution(std::move(*sres));
        }
    } else {
        // Fast path 1: Thin CHC Invariant Bridge for `inv-constraint` / `synth-inv`.
        if (!is_next && !inv_constraints_.empty()) {
            if (auto chc_sol = try_solve_inv_via_chc(conj); chc_sol.has_value()) {
                return record_solution(std::move(*chc_sol));
            }
        }

        // Fast path 1b: Single-Invocation synthesis (`SingleInvSolver` + `SygusReconstruct`).
        // Skipped on `check-synth-next`, streaming mode, or size-bounded runs (`max_sz > 0`).
        if (!is_next && opts_.sygus_si() && max_sz == 0 && !opts_.sygus_stream() &&
            conj.synth_funs.size() == 1 && conj.rec_fun_axioms.empty()) {
            SingleInvOptions si_opts;
            si_opts.rewrite_level = to_rewrite_level(opts_.sygus_rewriter());
            si_opts.minimize_grammar = opts_.sygus_min_grammar();
            si_opts.check_synth_sol = opts_.check_synth_sol();
            si_opts.sat_solver = opts_.sat_solver();
            si_opts.timeout = timeout_;

            SingleInvSolver si_solver(th_, std::move(si_opts));
            auto si_res = si_solver.solve(conj);
            last_si_stats_ = si_solver.stats();
            if (si_res.has_value() &&
                (si_res->status == SynthStatus::SOLUTION ||
                 si_res->status == SynthStatus::NO_SOLUTION)) {
                return record_solution(std::move(*si_res));
            }
        }

        // Fast path 2: Programming-By-Example (SygusPbe + SygusUnifIo).
        // Note: on check-synth-next (`is_next == true`), skip to CegisEngine so distinct next
        // solutions are enumerated cleanly while still catching immediate I/O contradictions.
        if (opts_.sygus_pbe() && max_sz == 0) {
            if (!is_next) {
                UnifOptions uopts;
                uopts.rewrite_level = to_rewrite_level(opts_.sygus_rewriter());
                uopts.minimize_grammar = opts_.sygus_min_grammar();
                uopts.check_synth_sol = opts_.check_synth_sol();
                uopts.sat_solver = opts_.sat_solver();

                SygusPbeSolver pbe(th_, conj, std::move(uopts), timeout_);
                if (auto pbe_sol = pbe.solve(); pbe_sol.has_value()) {
                    last_unif_stats_ = pbe.stats();
                    return record_solution(std::move(*pbe_sol));
                }
                last_unif_stats_ = pbe.stats();
            } else {
                ExampleInferResult inf = ExampleInfer::analyze(th_, conj);
                if (inf.has_contradiction && conj.assumes.empty()) {
                    return record_solution(SynthResult{SynthStatus::NO_SOLUTION, {}});
                }
            }
        }

        // Fast path 3: Divide-and-Conquer Unification for non-PBE CEGIS refinement lemmas (CegisUnif).
        if (!is_next && opts_.sygus_unif() && max_sz == 0 && conj.synth_funs.size() == 1 &&
            SygusUnifStrategy::analyze(conj.synth_funs[0].grammar).has_ite) {
            UnifOptions uopts;
            uopts.rewrite_level = to_rewrite_level(opts_.sygus_rewriter());
            uopts.minimize_grammar = opts_.sygus_min_grammar();
            uopts.check_synth_sol = opts_.check_synth_sol();
            uopts.sat_solver = opts_.sat_solver();
            uopts.time_budget_ms = 2500;

            SynthVerifier unif_verifier(th_, conj, timeout_, opts_.sat_solver());
            CegisUnif unif_engine(th_, conj, std::move(uopts), timeout_);
            if (auto unif_sol = unif_engine.solve(unif_verifier); unif_sol.has_value()) {
                last_unif_stats_ = unif_engine.stats();
                return record_solution(std::move(*unif_sol));
            }
            last_unif_stats_ = unif_engine.stats();
        }

        // Fast path 4 (`:sygus-enum auto`): bounded SmartAstEnumerator for coupled multi-function
        // conjectures before falling back to bottom-up Cartesian CEGIS.
        bool tried_auto_smart = false;
        if (enum_mode == SygusEnumMode::AUTO &&
            SmartAstEnumerator::is_coupled_multi_fun(conj) &&
            SmartAstEnumerator::is_supported(conj)) {
            tried_auto_smart = true;
            SmartEnumOptions sopts;
            sopts.rewrite_level = to_rewrite_level(opts_.sygus_rewriter());
            sopts.minimize_grammar = opts_.sygus_min_grammar();
            sopts.check_synth_sol = opts_.check_synth_sol();
            sopts.max_size = max_sz;
            sopts.max_total_size =
                std::max<uint32_t>(8u, static_cast<uint32_t>(conj.synth_funs.size() * 4));
            sopts.time_budget_ms = 2500;
            sopts.sat_solver = opts_.sat_solver();

            SmartAstEnumerator smart(th_, conj, std::move(sopts), timeout_);
            auto sres = smart.solve(blocked);
            last_smart_enum_stats_ = smart.stats();
            if (sres.has_value() &&
                (sres->status == SynthStatus::SOLUTION ||
                 sres->status == SynthStatus::NO_SOLUTION)) {
                return record_solution(std::move(*sres));
            }
        }

        // General CEGIS synthesis engine (and check-synth-next fallback).
        CegisOptions copts;
        copts.rewrite_level = to_rewrite_level(opts_.sygus_rewriter());
        copts.repair_const = opts_.sygus_repair_const();
        copts.minimize_grammar = opts_.sygus_min_grammar();
        copts.check_synth_sol = opts_.check_synth_sol();
        copts.max_size = max_sz;
        copts.sat_solver = opts_.sat_solver();

        CegisEngine engine(th_, conj, std::move(copts), timeout_);
        SynthResult res = engine.solve(blocked);
        last_cegis_stats_ = engine.stats();

        // Post-CEGIS fallback (`:sygus-enum auto`): if CegisEngine returns UNKNOWN on a conjecture
        // with AnyConstant holes (e.g., >3 holes skipped by repair_const), try SmartAstEnumerator.
        if (res.status == SynthStatus::UNKNOWN && enum_mode == SygusEnumMode::AUTO &&
            !tried_auto_smart && SmartAstEnumerator::has_any_constant_grammar(conj) &&
            SmartAstEnumerator::is_supported(conj)) {
            SmartEnumOptions sopts;
            sopts.rewrite_level = to_rewrite_level(opts_.sygus_rewriter());
            sopts.minimize_grammar = opts_.sygus_min_grammar();
            sopts.check_synth_sol = opts_.check_synth_sol();
            sopts.max_size = max_sz;
            sopts.max_total_size = 11u;
            sopts.time_budget_ms = 2000;
            sopts.sat_solver = opts_.sat_solver();

            SmartAstEnumerator smart(th_, conj, std::move(sopts), timeout_);
            auto sres = smart.solve(blocked);
            last_smart_enum_stats_ = smart.stats();
            if (sres.has_value() &&
                (sres->status == SynthStatus::SOLUTION ||
                 sres->status == SynthStatus::NO_SOLUTION)) {
                return record_solution(std::move(*sres));
            }
        }
        return record_solution(std::move(res));
    }

    // Fallback when explicit `:sygus-enum smart` reports the conjecture unsupported.
    CegisOptions copts;
    copts.rewrite_level = to_rewrite_level(opts_.sygus_rewriter());
    copts.repair_const = opts_.sygus_repair_const();
    copts.minimize_grammar = opts_.sygus_min_grammar();
    copts.check_synth_sol = opts_.check_synth_sol();
    copts.max_size = max_sz;
    copts.sat_solver = opts_.sat_solver();

    CegisEngine engine(th_, std::move(conj), std::move(copts), timeout_);
    SynthResult res = engine.solve(blocked);
    last_cegis_stats_ = engine.stats();
    return record_solution(std::move(res));
}

SynthResult SygusSolver::check_synth() {
    prev_solution_bodies_.clear();
    return run_synthesis(/*is_next=*/false);
}

SynthResult SygusSolver::check_synth_next() {
    return run_synthesis(/*is_next=*/true);
}

} // namespace helix::sygus

#include "theory/quant/quantifier_theory.hpp"
#include "convert/clausifier.hpp"
#include "theory/cclosure/cc_triggers.hpp"
#include "theory/quant/sygus_inst.hpp"
#include "logic/print_term.hpp"
#include "logic/smtlib_constants.hpp"
#include "logic/term_utils.hpp"
#include "proof/resolute_rules.hpp"
#include "smtlib2/helix_solver.hpp"
#include "smtlib2/smtlib2_parser.hpp"
#include "util/logger.hpp"

#include <algorithm>
#include <functional>

namespace helix {

QuantifierTheory::QuantifierTheory(DPLLEngine& engine, CClosure& cc,
                                   LinArSolve& linar, Clausifier& clausifier)
    : engine_(engine),
      th_(engine.smt_theory()),
      cc_(cc),
      linar_(linar),
      clausifier_(clausifier),
      sygus_inst_(std::make_unique<SygusInstEngine>(*this, engine, cc, linar, clausifier)) {
    clausifier_.set_quantifier_theory(this);
    // Wire quantifier activation to CClosure's two-level lazy CCTriggerNetwork
    // (FindTrigger / MasterReverseTrigger / ReverseTrigger / DTReverseTrigger / CompareTrigger / CongruenceTrigger).
    // Keep a lightweight merge listener only for multi-pattern & repeated-variable (COMPARE) quantifiers.
    cc_.add_merge_listener([this](CCTerm* /*old_rep*/, CCTerm* /*new_rep*/, Literal) {
        for (size_t qi : compare_trigger_quants_) {
            if (qi < quants_.size()) dirty_quants_.insert(qi);
        }
        for (size_t qi : multi_pattern_quants_) {
            if (qi < quants_.size()) dirty_quants_.insert(qi);
        }
    });
}

QuantifierTheory::~QuantifierTheory() = default;

void QuantifierTheory::invalidate_mbqi() noexcept {
    mbqi_verified_ = false;
    mbqi_rounds_ = 0;
    mbqi_verified_epoch_ = UINT64_MAX;
    if (sygus_inst_) sygus_inst_->invalidate_verified();
}

void QuantifierTheory::set_sygus_inst_setting(SygusInstSetting setting) {
    if (sygus_inst_) {
        sygus_inst_->config().setting = setting;
        sygus_inst_->config().only = (setting == SygusInstSetting::ONLY);
    }
}

void QuantifierTheory::set_sygus_inst_mode(SygusInstMode mode) {
    if (sygus_inst_) sygus_inst_->config().mode = mode;
}

void QuantifierTheory::set_sygus_inst_scope(SygusInstScope scope) {
    if (sygus_inst_) sygus_inst_->config().scope = scope;
}

void QuantifierTheory::set_sygus_inst_term_sel(SygusInstTermSel sel) {
    if (sygus_inst_) sygus_inst_->config().term_sel = sel;
}

void QuantifierTheory::set_sygus_inst_active(bool active) {
    if (sygus_inst_) sygus_inst_->config().active = active;
}

void QuantifierTheory::set_sygus_inst_only(bool only) {
    if (sygus_inst_) sygus_inst_->config().only = only;
}

bool QuantifierTheory::is_sygus_inst_active() const noexcept {
    return sygus_inst_ && sygus_inst_->is_active();
}

bool QuantifierTheory::is_sygus_inst_only() const noexcept {
    return sygus_inst_ && sygus_inst_->is_only();
}

bool QuantifierTheory::is_sygus_inst_verified() const noexcept {
    return sygus_inst_ && sygus_inst_->is_verified();
}

bool QuantifierTheory::is_sygus_inst_skolem(const FunctionSymbol* fn) const noexcept {
    return sygus_inst_ && sygus_inst_->is_sygus_inst_skolem(fn);
}

bool QuantifierTheory::term_contains_sygus_inst_skolem(const Term* t) const {
    return sygus_inst_ && sygus_inst_->term_contains_sygus_inst_skolem(t);
}

Literal QuantifierTheory::get_suggestion() {
    return sygus_inst_ ? sygus_inst_->get_suggestion() : Literal();
}

void QuantifierTheory::mark_func_dirty(FunctionSymbol* fn) {
    if (auto tit = func_trigger_indices_.find(fn); tit != func_trigger_indices_.end()) {
        for (size_t tidx : tit->second) {
            if (tidx < triggers_.size() && triggers_[tidx].qidx < quants_.size()) {
                dirty_quants_.insert(triggers_[tidx].qidx);
            }
        }
    }
    auto it = trigger_watchers_.find(fn);
    if (it == trigger_watchers_.end()) return;
    for (size_t qidx : it->second) {
        if (qidx < quants_.size()) dirty_quants_.insert(qidx);
    }
}

void QuantifierTheory::index_trigger_watchers(size_t qidx, bool register_in_net) {
    if (qidx >= quants_.size()) return;
    auto mark_dirty = [this, qidx]() {
        if (qidx < quants_.size()) dirty_quants_.insert(qidx);
    };
    auto mark_dirty_app = [mark_dirty](CCAppTerm*) { mark_dirty(); };
    CCTriggerNetwork* tn = register_in_net ? &cc_.trigger_network() : nullptr;

    std::unordered_set<FunctionSymbol*> seen;
    std::unordered_set<FunctionSymbol*> find_registered;
    auto watch_pat = [&](Term* root) {
        std::unordered_set<TermVariable*> seen_vars;
        std::vector<std::pair<Term*, int>> st{{root, 0}};
        while (!st.empty()) {
            auto [t, depth] = st.back(); st.pop_back();
            if (!t) continue;
            if (t->is_annotated()) t = t->as_annot()->subterm();
            if (t->is_variable()) {
                if (!seen_vars.insert(t->as_var()).second) {
                    triggers_.push_back({CCTrigger::Kind::COMPARE, nullptr, qidx});
                    compare_trigger_quants_.insert(qidx);
                }
                continue;
            }
            if (!t->is_application()) continue;
            auto* app = t->as_app();
            FunctionSymbol* fn = app->function();
            bool is_dt = fn->is_constructor() || fn->is_selector() || fn->is_tester();
            bool installed_rev = false;
            std::vector<CCTerm*> all_ground_args;
            bool all_ground = (app->num_params() > 0);

            if (tn) {
                for (uint32_t pi = 0; pi < app->num_params(); ++pi) {
                    Term* pt = app->param(pi);
                    while (pt && pt->is_annotated()) pt = pt->as_annot()->subterm();
                    CCTerm* gt = (pt && pt->free_vars().empty()) ? cc_.get_cc_term(pt) : nullptr;
                    if (gt) {
                        all_ground_args.push_back(gt);
                        if (is_dt) {
                            tn->add_dt_reverse_trigger(fn, pi, gt, mark_dirty_app);
                        } else {
                            tn->add_reverse_trigger(fn, pi, gt, Rational::zero(), mark_dirty_app);
                        }
                        installed_rev = true;
                    } else {
                        all_ground = false;
                        // Chained FindTrigger -> MasterReverseTrigger -> ReverseTriggerTrigger
                        // for nested patterns f(..., g(...), ...) (exact Hoenicke lazy trigger chaining!).
                        if (pt && pt->is_application()) {
                            FunctionSymbol* gfn = pt->as_app()->function();
                            if (gfn->is_uninterpreted() || gfn->is_constructor() || gfn->is_selector() || gfn->is_tester()) {
                                tn->add_find_trigger(gfn, [this, qidx, fn, pi, mark_dirty_app](CCAppTerm* g_app) {
                                    if (!g_app || qidx >= quants_.size() || engine_.is_termination_requested()) return;
                                    uint64_t grp = (static_cast<uint64_t>(qidx) << 24) ^
                                                   (reinterpret_cast<uintptr_t>(fn) & 0xfffffULL) ^
                                                   (static_cast<uint64_t>(pi) << 20);
                                    uint32_t& cnt = dyn_rev_counts_[grp];
                                    constexpr uint32_t kMaxDynRevPerSlot = 16;
                                    if (cnt > kMaxDynRevPerSlot) return;
                                    uint32_t rep_id = g_app->rep() ? g_app->rep()->id() : g_app->id();
                                    uint64_t dk = (static_cast<uint64_t>(qidx) << 40) ^
                                                  (static_cast<uint64_t>(rep_id) << 12) ^
                                                  (reinterpret_cast<uintptr_t>(fn) & 0xfffULL) ^
                                                  (static_cast<uint64_t>(pi) << 4);
                                    if (!dyn_rev_seen_.insert(dk).second) return;
                                    if (++cnt > kMaxDynRevPerSlot) {
                                        // Upgrade to a single FindTrigger(fn) (exact superset for mark_dirty_app)
                                        // to avoid quadratic ReverseTrigger bucket blowup on large CC merges.
                                        cc_.trigger_network().add_find_trigger(fn, mark_dirty_app);
                                        return;
                                    }
                                    cc_.trigger_network().add_reverse_trigger(fn, pi, g_app, Rational::zero(), mark_dirty_app);
                                });
                            }
                        }
                    }
                }
                if (all_ground && all_ground_args.size() == app->num_params()) {
                    tn->add_congruence_trigger(fn, std::move(all_ground_args), mark_dirty_app);
                }
            }
            if (seen.insert(fn).second) {
                trigger_watchers_[fn].push_back(qidx);
                CCTrigger::Kind kind = CCTrigger::Kind::SIGNATURE;
                if (is_dt) {
                    kind = CCTrigger::Kind::DT_REVERSE;
                } else if (depth > 0) {
                    kind = CCTrigger::Kind::CONGRUENCE;
                }
                func_trigger_indices_[fn].push_back(triggers_.size());
                triggers_.push_back({kind, fn, qidx});
            }
            if (tn && !installed_rev && find_registered.insert(fn).second) {
                tn->add_find_trigger(fn, mark_dirty_app);
            }
            for (Term* p : app->parameters()) st.push_back({p, depth + 1});
        }
    };
    for (const auto& mp : quants_[qidx].patterns) {
        if (mp.size() > 1) multi_pattern_quants_.insert(qidx);
        for (Term* p : mp) watch_pat(p);
    }
    if (tn) {
        // Install CompareTriggers for ground equality premises mentioning existing CC terms
        for (const auto& qe : quants_[qidx].quant_equalities) {
            if (!qe.lhs || !qe.rhs) continue;
            if (!qe.lhs->free_vars().empty() || !qe.rhs->free_vars().empty()) continue;
            CCTerm* c1 = cc_.get_cc_term(qe.lhs);
            CCTerm* c2 = cc_.get_cc_term(qe.rhs);
            if (c1 && c2) tn->add_compare_trigger(c1, c2, mark_dirty);
        }
    }
    dirty_quants_.insert(qidx);
}

void QuantifierTheory::extract_quant_equalities(QuantEntry& qe) {
    // Extract (not (= lhs rhs)) / (= lhs rhs) literals mentioning quantified variables.
    std::unordered_set<TermVariable*> qvars(qe.vars.begin(), qe.vars.end());
    std::vector<Term*> lits;
    std::function<void(Term*)> flatten = [&](Term* t) {
        if (!t) return;
        while (t->is_annotated()) t = t->as_annot()->subterm();
        if (t->is_application() && t->as_app()->function()->name() == smtlib::OR) {
            for (Term* p : t->as_app()->parameters()) flatten(p);
        } else {
            lits.push_back(t);
        }
    };
    flatten(qe.body);
    for (Term* l : lits) {
        bool pos = true;
        Term* atom = l;
        if (atom->is_application() && atom->as_app()->function()->name() == smtlib::NOT &&
            atom->as_app()->num_params() == 1) {
            pos = false;
            atom = atom->as_app()->param(0);
        }
        if (!atom->is_application() || atom->as_app()->function()->name() != smtlib::EQUALS ||
            atom->as_app()->num_params() != 2) continue;
        Term* lhs = atom->as_app()->param(0);
        Term* rhs = atom->as_app()->param(1);
        bool touches_qv = false;
        for (TermVariable* fv : lhs->free_vars()) if (qvars.count(fv)) touches_qv = true;
        for (TermVariable* fv : rhs->free_vars()) if (qvars.count(fv)) touches_qv = true;
        if (!touches_qv) continue;
        bool is_aux = (!lhs->is_variable() && lhs->is_application() && !lhs->as_app()->function()->is_uninterpreted()) ||
                      (!rhs->is_variable() && rhs->is_application() && !rhs->as_app()->function()->is_uninterpreted());
        qe.quant_equalities.push_back({lhs, rhs, pos, is_aux});
        if (qe.quant_equalities.size() >= 16) break;
    }
}

Clause* QuantifierTheory::start_check() {
    if (sygus_inst_) sygus_inst_->start_check();
    return nullptr;
}

Clause* QuantifierTheory::checkpoint() {
    if (is_sygus_inst_only()) return nullptr;
    if (inst_method_ != INST_EMATCHING_EAGER || quants_.empty()) return nullptr;
    if (rounds_ >= max_rounds_) return nullptr;
    uint64_t cur_epoch = cc_.merge_epoch();
    for (size_t i = 0; i < quants_.size(); ++i) {
        if (quants_[i].evaluated_once && quants_[i].dawg_epoch == cur_epoch && !dirty_quants_.count(i)) continue;
        dirty_quants_.erase(i);
        quants_[i].evaluated_once = true;
        if (instantiate_entry(i)) {
            ++rounds_;
            break;
        }
    }
    return nullptr;
}

void QuantifierTheory::extract_bound_constraints(QuantEntry& qe) {
    std::unordered_set<TermVariable*> qvars(qe.vars.begin(), qe.vars.end());
    std::unordered_set<Term*, TermPtrHash, TermPtrEq> vis;
    std::vector<std::pair<Term*, bool>> st{{qe.body, false}};
    while (!st.empty()) {
        auto [t, neg] = st.back(); st.pop_back();
        if (!t) continue;
        if (t->is_annotated()) { st.push_back({t->as_annot()->subterm(), neg}); continue; }
        if (t->is_quantified()) continue;
        if (!neg && !vis.insert(t).second) continue;
        if (!t->is_application()) continue;
        auto* app = t->as_app();
        std::string_view fn = app->function()->name();
        if (fn == smtlib::NOT && app->num_params() == 1) {
            st.push_back({app->param(0), !neg});
            continue;
        }
        if ((fn == smtlib::AND || fn == smtlib::OR) && app->num_params() > 0) {
            for (Term* p : app->parameters()) st.push_back({p, neg});
            continue;
        }
        if (fn == smtlib::IMPLIES && app->num_params() == 2) {
            st.push_back({app->param(0), !neg});
            st.push_back({app->param(1), neg});
            continue;
        }
        if (app->num_params() != 2) continue;
        bool is_cmp = (fn == smtlib::LEQ || fn == smtlib::LT || fn == smtlib::GEQ || fn == smtlib::GT);
        if (!is_cmp) continue;
        Term* lhs = app->param(0);
        Term* rhs = app->param(1);
        if (!lhs->sort()->is_numeric_sort() || !rhs->sort()->is_numeric_sort()) continue;
        bool strict = (fn == smtlib::LT || fn == smtlib::GT);
        SMTAffineTerm diff;
        if (fn == smtlib::LEQ || fn == smtlib::LT) {
            diff = SMTAffineTerm::from_term(lhs);
            diff.add(Rational::mone(), SMTAffineTerm::from_term(rhs));
        } else {
            diff = SMTAffineTerm::from_term(rhs);
            diff.add(Rational::mone(), SMTAffineTerm::from_term(lhs));
        }
        if (neg) {
            diff.negate();
            strict = !strict;
        }
        // Keep only constraints containing exactly ONE quantified variable linearly
        TermVariable* target = nullptr;
        Rational coeff;
        int qcount = 0;
        bool bad = false;
        SMTAffineTerm rest;
        rest.add(diff.constant());
        for (const auto& se : diff.summands()) {
            bool has_q = false;
            if (se.key->is_variable() && qvars.count(se.key->as_var())) {
                ++qcount;
                target = se.key->as_var();
                coeff = se.value;
            } else {
                for (TermVariable* fv : se.key->free_vars()) {
                    if (qvars.count(fv)) { has_q = true; break; }
                }
                if (has_q) { bad = true; break; }
                rest.add(se.value, se.key);
            }
        }
        if (bad || qcount != 1 || !target || coeff.is_zero()) continue;
        // coeff * target + rest <= 0  ==>  target <= -rest/coeff (if coeff > 0) or >= (if coeff < 0)
        bool is_lower = (coeff.signum() < 0);
        rest.mul(coeff.negate().inverse());
        bool is_int = target->sort()->is_int_sort();
        if (is_int) {
            if (!rest.is_integral()) continue;
            bool all_int_terms = true;
            for (const auto& se : rest.summands()) {
                if (!se.key->sort()->is_int_sort()) {
                    all_int_terms = false;
                    break;
                }
            }
            if (!all_int_terms) continue;
        }
        Term* bt = rest.to_term(th_, target->sort());
        qe.bound_constraints.push_back({target, std::move(diff), strict, is_int, is_lower, bt});
        if (qe.bound_constraints.size() >= 16) break;
    }
}

void QuantifierTheory::register_quantified(Literal guard_lit, QuantifiedFormula* q, bool positive,
                                           const std::vector<std::vector<Term*>>& user_patterns,
                                           const SourceAnnotation* source,
                                           Term* guard_pf) {
    engine_.set_has_quantifiers();
    QuantEntry qe;
    qe.guard_lit = guard_lit;
    qe.formula = q;
    qe.positive = positive;
    qe.guard_pf = guard_pf;
    qe.body = positive ? q->subformula() : th_.mk_not(q->subformula());
    qe.vars.assign(q->variables().begin(), q->variables().end());
    qe.patterns = user_patterns;
    qe.source = source;

    // Register ground non-Bool subterms inside qe.body into CClosure so E-matching sees them
    // (e.g., (f a) in quant002, (q b) in quant003)
    {
        std::unordered_set<TermVariable*> qvars(qe.vars.begin(), qe.vars.end());
        std::unordered_set<Term*> visited;
        std::vector<Term*> st{qe.body};
        while (!st.empty()) {
            Term* t = st.back();
            st.pop_back();
            if (!t || !visited.insert(t).second) continue;
            if (t->is_quantified()) continue;
            if (t->is_let()) { st.push_back(formula_unlet(t)); continue; }
            if (t->is_annotated()) { st.push_back(t->as_annot()->subterm()); continue; }
            bool has_qvar = false;
            for (TermVariable* fv : t->free_vars()) {
                if (qvars.count(fv)) { has_qvar = true; break; }
            }
            if (!has_qvar && !t->sort()->is_bool_sort() && !t->is_variable()) {
                if (t->is_application()) {
                    auto* app = t->as_app();
                    FunctionSymbol* fn = app->function();
                    if (fn->is_uninterpreted() || fn->name() == "select" || fn->name() == "store" ||
                        fn->name() == "const" || fn->is_constructor() || fn->is_selector()) {
                        clausifier_.create_cc_term(t, source);
                        continue;
                    }
                }
            }
            if (t->is_application()) {
                for (Term* p : t->as_app()->parameters()) st.push_back(p);
            }
        }
    }

    // Fixed-point Destructive Equality Reasoning (DER): repeatedly eliminate (not (= x t)) or
    // antecedent (= x t) one variable at a time so chains like x != y \/ y != z \/ z != t \/ P(x,y,z)
    // collapse completely to P(t,t,t) (quanttest002.smt2).
    if (qe.patterns.empty()) {
        std::unordered_set<TermVariable*> qvars(qe.vars.begin(), qe.vars.end());
        size_t max_der = qe.vars.size();
        for (size_t iter = 0; iter < max_der && !qvars.empty(); ++iter) {
            std::vector<Term*> neg_eq_lits;
            std::vector<Term*> dst{qe.body};
            while (!dst.empty()) {
                Term* cur = dst.back(); dst.pop_back();
                if (!cur->is_application()) continue;
                auto* a = cur->as_app();
                if (a->function()->name() == "or") {
                    for (Term* p : a->parameters()) dst.push_back(p);
                } else if (a->function()->name() == "=>" && a->num_params() == 2) {
                    dst.push_back(a->param(1));
                    std::vector<Term*> ast{a->param(0)};
                    while (!ast.empty()) {
                        Term* ac = ast.back(); ast.pop_back();
                        if (ac->is_application() && ac->as_app()->function()->name() == "and") {
                            for (Term* p : ac->as_app()->parameters()) ast.push_back(p);
                        } else {
                            neg_eq_lits.push_back(ac);
                        }
                    }
                } else if (a->function()->name() == "not" && a->num_params() == 1) {
                    neg_eq_lits.push_back(a->param(0));
                }
            }
            TermVariable* elim_tv = nullptr;
            Term* elim_repl = nullptr;
            for (Term* eq : neg_eq_lits) {
                if (!eq->is_application() || eq->as_app()->function()->name() != "=" ||
                    eq->as_app()->num_params() != 2) continue;
                Term* lhs = eq->as_app()->param(0);
                Term* rhs = eq->as_app()->param(1);
                if (lhs == rhs) continue;
                // Prefer eliminating a qvar in favor of a non-qvar term first
                auto try_pair = [&](Term* a, Term* b) -> bool {
                    if (!a->is_variable() || !qvars.count(a->as_var())) return false;
                    TermVariable* tv = a->as_var();
                    if (!tv->sort()->equals_sort(b->sort())) return false;
                    for (TermVariable* fv : b->free_vars()) if (fv == tv) return false;
                    elim_tv = tv;
                    elim_repl = b;
                    return true;
                };
                if ((lhs->is_variable() && !rhs->is_variable() && try_pair(lhs, rhs)) ||
                    (rhs->is_variable() && !lhs->is_variable() && try_pair(rhs, lhs))) {
                    break;
                }
                if (!elim_tv && (try_pair(lhs, rhs) || try_pair(rhs, lhs))) {
                    // keep scanning in case a ground replacement exists
                }
            }
            if (!elim_tv || !elim_repl) break;
            std::unordered_map<TermVariable*, Term*> step_subst{{elim_tv, elim_repl}};
            qe.body = substitute_term(th_, qe.body, step_subst);
            for (auto& [k, v] : qe.der_subst) {
                v = substitute_term(th_, v, step_subst);
            }
            qe.der_subst[elim_tv] = elim_repl;
            qvars.erase(elim_tv);
            std::vector<TermVariable*> rem;
            for (TermVariable* v : qe.vars) {
                if (v != elim_tv) rem.push_back(v);
            }
            qe.vars = std::move(rem);
        }
        if (qe.vars.empty()) {
            Term* raw_pos_inst = substitute_term(th_, qe.formula->subformula(), qe.der_subst);
            clausifier_.add_quant_inst(qe.guard_lit, qe.formula, qe.positive, raw_pos_inst, qe.source, qe.guard_pf);
            return;
        }
    }

    if (qe.patterns.empty() && !is_sygus_inst_only()) {
        synthesize_patterns(qe);
    }
    extract_bound_constraints(qe);
    extract_quant_equalities(qe);
    size_t qidx = quants_.size();
    quants_.push_back(std::move(qe));
    index_trigger_watchers(qidx);
    hit_incomplete_ = true;
}

void QuantifierTheory::synthesize_patterns(QuantEntry& qe) {
    // veriT-inspired trigger selection (--triggers-sel-rm-specific / --triggers-new):
    //   1. Collect all eligible inner and outer trigger candidates (not stopping at the first max app).
    //   2. Score each candidate by matching-loop risk, theory/ite args, ground specificity, non-var args,
    //      AST size, and depth.
    //   3. Drop overly specific or looping single triggers when cleaner full-coverage triggers exist,
    //      and skip strict super-patterns of an already selected equally clean single trigger.
    //   4. When no single trigger covers all qvars, build up to 2 ranked greedy multi-patterns.
    std::unordered_set<TermVariable*> qvars(qe.vars.begin(), qe.vars.end());
    std::vector<Term*> candidates;
    std::unordered_set<Term*> seen_cand;
    std::unordered_map<FunctionSymbol*, std::vector<Term*>> head_occs;

    auto is_trigger_head = [](FunctionSymbol* fn) -> bool {
        std::string_view nm = fn->name();
        return fn->is_uninterpreted() || nm == "select" || nm == "store" ||
               fn->is_constructor() || fn->is_selector();
    };
    auto is_theory_op = [](FunctionSymbol* fn) -> bool {
        std::string_view nm = fn->name();
        return nm == smtlib::PLUS || nm == smtlib::MINUS || nm == smtlib::MUL ||
               nm == smtlib::DIV || nm == smtlib::MOD || nm == smtlib::DIVIDE ||
               nm == smtlib::ABS || nm == smtlib::TO_INT || nm == smtlib::TO_REAL ||
               nm == smtlib::ITE;
    };

    std::unordered_set<Term*> visited_top;
    std::function<void(Term*, std::unordered_set<TermVariable*>&)> collect =
        [&](Term* t, std::unordered_set<TermVariable*>& shadowed) {
            if (!t) return;
            if (shadowed.empty() && !visited_top.insert(t).second) return;
            if (t->is_quantified()) {
                auto* qf = t->as_quant();
                std::vector<TermVariable*> added;
                for (TermVariable* bv : qf->variables()) {
                    if (shadowed.insert(bv).second) added.push_back(bv);
                }
                collect(qf->subformula(), shadowed);
                for (TermVariable* bv : added) shadowed.erase(bv);
                return;
            }
            if (t->is_annotated()) {
                collect(t->as_annot()->subterm(), shadowed);
                return;
            }
            if (!t->is_application()) return;
            auto* app = t->as_app();
            FunctionSymbol* fn = app->function();
            if (is_trigger_head(fn) && app->num_params() > 0) {
                bool has_qvar = false, has_shadow = false;
                for (TermVariable* fv : t->free_vars()) {
                    if (shadowed.count(fv)) { has_shadow = true; break; }
                    if (qvars.count(fv)) has_qvar = true;
                }
                if (has_qvar && !has_shadow) {
                    if (seen_cand.insert(t).second && candidates.size() < 96) {
                        candidates.push_back(t);
                        head_occs[fn].push_back(t);
                    }
                }
            }
            for (Term* p : app->parameters()) collect(p, shadowed);
        };
    std::unordered_set<TermVariable*> shadowed;
    collect(qe.body, shadowed);
    if (candidates.empty()) return;

    auto contains_var = [](Term* root, TermVariable* tv) -> bool {
        for (TermVariable* fv : root->free_vars()) {
            if (fv == tv) return true;
        }
        return false;
    };
    auto contains_subterm = [](Term* root, Term* needle) -> bool {
        if (root == needle) return true;
        std::vector<Term*> st{root};
        std::unordered_set<Term*> vis;
        while (!st.empty()) {
            Term* cur = st.back();
            st.pop_back();
            if (!cur || !vis.insert(cur).second) continue;
            if (cur == needle) return true;
            if (cur->is_application()) {
                for (Term* p : cur->as_app()->parameters()) st.push_back(p);
            }
        }
        return false;
    };

    struct CandInfo {
        Term* term;
        size_t cov = 0;
        bool is_dt_op = false;
        bool loops = false;
        bool has_theory_arg = false;
        size_t ground_subterms = 0;
        size_t non_var_args = 0;
        size_t ast_size = 0;
        size_t depth = 0;
        bool has_qvar_in_sub(Term* s, const std::unordered_set<TermVariable*>& qv) const {
            (void)this;
            for (TermVariable* fv : s->free_vars()) if (qv.count(fv)) return true;
            return false;
        }
    };

    auto score_cand = [&](Term* t) -> CandInfo {
        CandInfo info;
        info.term = t;
        for (TermVariable* fv : t->free_vars()) {
            if (qvars.count(fv)) ++info.cov;
        }
        auto* app = t->as_app();
        FunctionSymbol* hfn = app->function();
        info.is_dt_op = hfn->is_constructor() || hfn->is_selector();
        for (Term* p : app->parameters()) {
            if (!(p->is_variable() && qvars.count(p->as_var()))) ++info.non_var_args;
        }
        std::function<size_t(Term*)> walk = [&](Term* cur) -> size_t {
            ++info.ast_size;
            if (!info.has_qvar_in_sub(cur, qvars)) {
                ++info.ground_subterms;
                return 1;
            }
            if (!cur->is_application()) return 1;
            auto* ca = cur->as_app();
            if (cur != t && is_theory_op(ca->function())) info.has_theory_arg = true;
            size_t max_d = 0;
            for (Term* p : ca->parameters()) max_d = std::max(max_d, walk(p));
            return max_d + 1;
        };
        info.depth = walk(t);
        // Simple direct matching-loop check: another f(...) in qe.body grows a bare qvar arg of f(...).
        auto it = head_occs.find(app->function());
        if (it != head_occs.end()) {
            for (Term* other : it->second) {
                if (other == t || !other->is_application()) continue;
                auto* oa = other->as_app();
                if (oa->num_params() != app->num_params()) continue;
                bool matched_any = false;
                for (uint32_t k = 0; k < app->num_params(); ++k) {
                    Term* tk = app->param(k);
                    Term* ok = oa->param(k);
                    if (tk->is_variable() && qvars.count(tk->as_var()) && ok != tk && contains_var(ok, tk->as_var())) {
                        matched_any = true;
                        break;
                    }
                }
                if (matched_any) { info.loops = true; break; }
            }
        }
        return info;
    };

    std::vector<CandInfo> scored;
    scored.reserve(candidates.size());
    for (Term* c : candidates) scored.push_back(score_cand(c));

    // 1. Single-trigger candidates covering all qvars.
    std::vector<CandInfo> singles;
    for (const auto& ci : scored) {
        if (ci.cov == qvars.size()) singles.push_back(ci);
    }
    if (!singles.empty()) {
        std::sort(singles.begin(), singles.end(), [](const CandInfo& a, const CandInfo& b) {
            if (a.is_dt_op != b.is_dt_op) return a.is_dt_op < b.is_dt_op;
            if (a.has_theory_arg != b.has_theory_arg) return a.has_theory_arg < b.has_theory_arg;
            if (a.loops != b.loops) return a.loops < b.loops;
            if (a.ground_subterms != b.ground_subterms) return a.ground_subterms < b.ground_subterms;
            if (a.non_var_args != b.non_var_args) return a.non_var_args < b.non_var_args;
            if (a.ast_size != b.ast_size) return a.ast_size < b.ast_size;
            if (a.depth != b.depth) return a.depth < b.depth;
            return a.term->id() < b.term->id();
        });
        const CandInfo& best = singles.front();
        std::vector<CandInfo> selected;
        for (const auto& ci : singles) {
            // --triggers-sel-rm-specific: prefer UF/array heads over datatype constructors/selectors,
            // and drop looping / theory / overly-specific triggers when cleaner UF/array ones exist.
            // Only suppress a looping trigger when a clean bare-variable non-looping alternative exists,
            // preserving forward chaining for standalone inductive rules like `P(x) => P(s(x))`.
            if (!best.is_dt_op && ci.is_dt_op) continue;
            if (!best.has_theory_arg && ci.has_theory_arg) continue;
            if (!best.loops && !best.has_theory_arg && !best.is_dt_op &&
                best.non_var_args == 0 && ci.loops) continue;
            if (best.ground_subterms == 0 && ci.ground_subterms > 0) continue;
            bool wraps_selected = false;
            for (const auto& prev : selected) {
                if (prev.is_dt_op <= ci.is_dt_op &&
                    prev.loops <= ci.loops && prev.ground_subterms <= ci.ground_subterms &&
                    contains_subterm(ci.term, prev.term)) {
                    wraps_selected = true;
                    break;
                }
            }
            if (wraps_selected) continue;
            selected.push_back(ci);
            qe.patterns.push_back({ci.term});
            if (selected.size() >= 4) break;
        }
        return;
    }

    // 2. Multi-pattern fallback: build up to 2 ranked greedy covering multi-patterns.
    std::sort(scored.begin(), scored.end(), [](const CandInfo& a, const CandInfo& b) {
        if (a.is_dt_op != b.is_dt_op) return a.is_dt_op < b.is_dt_op;
        if (a.has_theory_arg != b.has_theory_arg) return a.has_theory_arg < b.has_theory_arg;
        if (a.loops != b.loops) return a.loops < b.loops;
        if (a.ground_subterms != b.ground_subterms) return a.ground_subterms < b.ground_subterms;
        if (a.cov != b.cov) return a.cov > b.cov;
        if (a.non_var_args != b.non_var_args) return a.non_var_args < b.non_var_args;
        if (a.ast_size != b.ast_size) return a.ast_size < b.ast_size;
        if (a.depth != b.depth) return a.depth < b.depth;
        return a.term->id() < b.term->id();
    });
    Term* skip_first = nullptr;
    for (int attempt = 0; attempt < 2; ++attempt) {
        std::vector<Term*> multi;
        std::unordered_set<TermVariable*> covered;
        Term* picked_first = nullptr;
        for (const auto& ci : scored) {
            if (attempt == 1 && ci.term == skip_first) continue;
            bool adds = false;
            for (TermVariable* fv : ci.term->free_vars()) {
                if (qvars.count(fv) && covered.insert(fv).second) adds = true;
            }
            if (adds) {
                if (!picked_first) picked_first = ci.term;
                multi.push_back(ci.term);
            }
            if (covered.size() == qvars.size()) break;
        }
        if (covered.size() == qvars.size()) {
            bool dup = false;
            for (const auto& ep : qe.patterns) {
                if (ep == multi) { dup = true; break; }
            }
            if (!dup) qe.patterns.push_back(std::move(multi));
            if (attempt == 0) skip_first = picked_first;
            else break;
        } else {
            break;
        }
    }
}

bool QuantifierTheory::match_pattern(Term* pat, CCTerm* ground,
                                     const std::unordered_set<TermVariable*>& qvars,
                                     std::unordered_map<TermVariable*, Term*>& subst) {
    if (pat->is_variable()) {
        TermVariable* tv = pat->as_var();
        if (qvars.count(tv)) {
            if (!tv->sort()->equals_sort(ground->sort())) return false;
            auto it = subst.find(tv);
            if (it == subst.end()) {
                subst[tv] = ground->flat_term();
                return true;
            }
            CCTerm* prev = cc_.get_cc_term(it->second);
            return prev && prev->rep() == ground->rep();
        }
        CCTerm* pc = cc_.get_cc_term(pat);
        return pc && pc->rep() == ground->rep();
    }
    if (!pat->is_application() || pat->as_app()->num_params() == 0) {
        CCTerm* pc = cc_.get_cc_term(pat);
        return pc ? (pc->rep() == ground->rep()) : (pat == ground->flat_term());
    }
    auto* papp = pat->as_app();
    // Look for any member of ground's equivalence class with the same function symbol!
    for (CCTerm* m : ground->rep()->members) {
        if (!m->is_app()) continue;
        CCAppTerm* gapp = m->as_app();
        if (gapp->func() != papp->function() || gapp->num_args() != papp->num_params()) continue;
        auto saved = subst;
        bool ok = true;
        for (size_t i = 0; i < papp->num_params(); ++i) {
            if (!match_pattern(papp->param(i), gapp->arg(i), qvars, subst)) {
                ok = false;
                break;
            }
        }
        if (ok) return true;
        subst = std::move(saved);
    }
    return false;
}

void QuantifierTheory::match_multi_pattern(const QuantEntry& qe, size_t pat_idx,
                                           const std::vector<Term*>& pats,
                                           const std::unordered_set<TermVariable*>& qvars,
                                           std::unordered_map<TermVariable*, Term*>& subst,
                                           std::vector<std::unordered_map<TermVariable*, Term*>>& results,
                                           size_t max_results) {
    thread_local size_t mp_steps = 0;
    thread_local bool mp_aborted = false;
    if (pat_idx == 0) {
        mp_steps = 0;
        mp_aborted = false;
    }
    if (mp_aborted || results.size() >= max_results) return;
    if ((++mp_steps & 1023u) == 0 && engine_.is_termination_requested()) {
        mp_aborted = true;
        return;
    }
    if (pat_idx == pats.size()) {
        if (subst.size() == qvars.size()) results.push_back(subst);
        return;
    }
    Term* pat = pats[pat_idx];
    for (CCTerm* t : cc_.all_terms()) {
        if (mp_aborted || results.size() >= max_results) break;
        if (!t->sort()->equals_sort(pat->sort())) continue;
        if (term_contains_sygus_inst_skolem(t->flat_term())) continue;
        if (pat->is_application() && !t->is_app()) continue;
        if (pat->is_application() && t->as_app()->func() != pat->as_app()->function()) continue;
        auto saved = subst;
        if (match_pattern(pat, t, qvars, subst)) {
            match_multi_pattern(qe, pat_idx + 1, pats, qvars, subst, results, max_results);
        }
        subst = std::move(saved);
    }
}

bool QuantifierTheory::instantiate_entry(size_t qidx) {
    // Re-index quants_[qidx] after every clausifier_.add_formula() because nested quantifiers
    // may call register_quantified() and reallocate quants_!
    if (qidx >= quants_.size()) return false;
    if (!engine_.is_true(quants_[qidx].guard_lit)) return false;
    if (term_contains_sygus_inst_skolem(quants_[qidx].body)) return false;
    if (quants_[qidx].inst_count >= max_inst_per_quant_) {
        hit_incomplete_ = true;
        return false;
    }
    const std::vector<TermVariable*> vars_copy = quants_[qidx].vars;
    const std::vector<std::vector<Term*>> pats_copy = quants_[qidx].patterns;
    Term* body = quants_[qidx].body;
    Literal guard_lit = quants_[qidx].guard_lit;
    QuantifiedFormula* const orig_formula = quants_[qidx].formula;
    const bool orig_positive = quants_[qidx].positive;
    Term* const guard_pf = quants_[qidx].guard_pf;
    const auto der_subst_copy = quants_[qidx].der_subst;
    const SourceAnnotation* source = quants_[qidx].source;
    auto build_raw_pos_inst = [&](const std::unordered_map<TermVariable*, Term*>& subst) -> Term* {
        if (der_subst_copy.empty()) return substitute_term(th_, orig_formula->subformula(), subst);
        auto full = der_subst_copy;
        for (auto& [k, v] : full) v = substitute_term(th_, v, subst);
        for (const auto& [k, v] : subst) full[k] = v;
        return substitute_term(th_, orig_formula->subformula(), full);
    };
    std::unordered_set<TermVariable*> qvars(vars_copy.begin(), vars_copy.end());
    bool added_any = false;

    // Conflict-driven E-matching with register bytecode VM + DAWG rep-tuple pruning:
    //   1. Compile each (multi-)pattern into FIND / REVERSE / GET_ARG / COMPARE / YIELD bytecode.
    //   2. Execute against CClosure, skipping rep tuples already marked emitted in DAWG for this CC epoch.
    //   3. Score each candidate substitution with 3-valued CC/DPLL evaluation:
    //        -1 (FALSE / conflict)  -> emitted FIRST
    //         0 (UNKNOWN)           -> emitted next
    //        +1 (TRUE / satisfied)  -> skipped on this branch (not permanently marked in inst_seen_)
    uint64_t cur_epoch = cc_.merge_epoch();
    if (quants_[qidx].dawg_epoch != cur_epoch) {
        quants_[qidx].emitted_dawg = nullptr;
        quants_[qidx].dawg_epoch = cur_epoch;
    }
    struct ScoredMatch {
        int score; // -1 conflict, 0 unknown, +1 satisfied
        std::vector<CCTerm*> rep_tuple;
        std::vector<uint32_t> matched_term_ids;
        std::unordered_map<TermVariable*, Term*> subst;
    };
    std::vector<ScoredMatch> scored;
    std::unordered_set<Term*, TermPtrHash, TermPtrEq> cand_inst_seen;
    bool had_satisfied_match = false;

    for (const auto& mp : pats_copy) {
        EMatchingProgram prog = EMatchingEngine::compile(cc_, vars_copy, mp);
        std::vector<EMatchResult> em_matches;
        if (prog.valid) {
            EMatchingEngine::execute(cc_, prog, &dawg_, quants_[qidx].emitted_dawg, 1, 64,
                                     em_matches, rl_order_ ? &term_learner_ : nullptr,
                                     [this]() { return engine_.is_termination_requested(); });
        } else {
            // Fallback recursive matcher for bare-variable or non-compiled triggers
            std::unordered_map<TermVariable*, Term*> subst;
            std::vector<std::unordered_map<TermVariable*, Term*>> raw_matches;
            match_multi_pattern(quants_[qidx], 0, mp, qvars, subst, raw_matches, 32);
            for (auto& m : raw_matches) {
                EMatchResult er;
                er.subst = std::move(m);
                for (TermVariable* v : vars_copy) {
                    auto it = er.subst.find(v);
                    CCTerm* ct = (it != er.subst.end()) ? cc_.get_cc_term(it->second) : nullptr;
                    er.rep_tuple.push_back(ct ? ct->rep() : nullptr);
                }
                em_matches.push_back(std::move(er));
            }
        }
        for (auto& er : em_matches) {
            bool uses_sygus_skolem = false;
            for (const auto& [sv, st] : er.subst) {
                (void)sv;
                if (term_contains_sygus_inst_skolem(st)) {
                    uses_sygus_skolem = true;
                    break;
                }
            }
            if (uses_sygus_skolem) continue;
            Term* inst = substitute_term(th_, body, er.subst);
            if (inst_seen_.count(inst) || !cand_inst_seen.insert(inst).second) continue;
            if (inst_method_ == INST_EMATCHING_LAZY) {
                scored.push_back({0, std::move(er.rep_tuple), std::move(er.matched_term_ids), std::move(er.subst)});
                continue;
            }
            int sc = eval_ground_status(inst);
            if (sc > 0) {
                had_satisfied_match = true;
                if (rl_order_) {
                    for (uint32_t tid : er.matched_term_ids) {
                        term_learner_.update_index_reward(tid, 25.0);
                    }
                }
                continue; // already satisfied under current assignment
            }
            if (inst_method_ == INST_AUF_CONFLICT && sc == 0) {
                // In AUF_CONFLICT mode, keep array/UF-trigger matches and still allow fallback if none conflict
                bool has_auf = false;
                for (Term* pt : mp) {
                    if (pt->is_application()) {
                        FunctionSymbol* pfn = pt->as_app()->function();
                        if (pfn->is_uninterpreted() || pfn->name() == smtlib::SELECT || pfn->name() == smtlib::STORE) {
                            has_auf = true; break;
                        }
                    }
                }
                if (!has_auf) continue;
            }
            scored.push_back({sc, std::move(er.rep_tuple), std::move(er.matched_term_ids), std::move(er.subst)});
        }
    }

    // Prioritize falsified/conflict-inducing substitutions first (except in E_MATCHING_LAZY mode)!
    if (inst_method_ != INST_EMATCHING_LAZY) {
        std::stable_sort(scored.begin(), scored.end(), [](const ScoredMatch& a, const ScoredMatch& b) {
            return a.score < b.score;
        });
    }

    for (const auto& sm : scored) {
        if (quants_[qidx].inst_count >= max_inst_per_quant_) break;
        Term* inst = substitute_term(th_, body, sm.subst);
        if (!inst_seen_.insert(inst).second) continue;
        bool full_reps = (sm.rep_tuple.size() == vars_copy.size());
        for (CCTerm* r : sm.rep_tuple) if (!r) { full_reps = false; break; }
        if (full_reps) {
            uint8_t tag = (sm.score < 0) ? DAWG_CONFLICT : DAWG_EMITTED;
            if (unknown_term_dawgs_ && !propagate_unknown_terms_ && sm.score == 0) {
                // Keep 4th lattice value UNKNOWN_TERM and mark quantifier for re-evaluation
                tag = DAWG_UNKNOWN_TERM;
                quants_[qidx].unknown_dawg_pending = true;
            }
            quants_[qidx].emitted_dawg = dawg_.insert(quants_[qidx].emitted_dawg, sm.rep_tuple, tag);
        }
        if (!propagate_unknown_aux_ && inst->is_application() &&
            inst->as_app()->function()->name().rfind("@AUX", 0) == 0) {
            continue;
        }
        // Assert guard => inst via native :forall- / :exists+
        Term* raw_pos_inst = build_raw_pos_inst(sm.subst);
        ++quants_[qidx].inst_count;
        added_any = true;
        if (rl_order_) {
            double r = (sm.score < 0) ? 200.0 : 100.0;
            for (uint32_t tid : sm.matched_term_ids) {
                term_learner_.record_used(tid);
                term_learner_.update_index_reward(tid, r);
            }
        }
        clausifier_.add_quant_inst(guard_lit, orig_formula, orig_positive, raw_pos_inst, source, guard_pf);
    }

    // QuantEquality-guided instantiation (single-variable equality premises `(= v g)`):
    // When a quantified clause contains `(not (= v g))` (i.e. `v = g => ...`) with ground `g`,
    // instantiate `v` with ground representatives from `g`'s CC equivalence class.
    if (vars_copy.size() == 1 && !quants_[qidx].quant_equalities.empty() &&
        quants_[qidx].inst_count < max_inst_per_quant_) {
        TermVariable* v = vars_copy[0];
        const auto qeqs_copy = quants_[qidx].quant_equalities;
        std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen_qe_cands;
        for (const auto& qeq : qeqs_copy) {
            if (qeq.positive) continue;
            Term* cand_g = nullptr;
            if (qeq.lhs == v && qeq.rhs && qeq.rhs->free_vars().empty()) cand_g = qeq.rhs;
            else if (qeq.rhs == v && qeq.lhs && qeq.lhs->free_vars().empty()) cand_g = qeq.lhs;
            if (!cand_g || !cand_g->sort()->equals_sort(v->sort())) continue;
            std::vector<Term*> cands{cand_g};
            if (CCTerm* gc = cc_.get_cc_term(cand_g)) {
                size_t cap = std::min<size_t>(gc->rep()->members.size(), 4);
                for (size_t mi = 0; mi < cap; ++mi) {
                    Term* mt = gc->rep()->members[mi]->flat_term();
                    if (mt && mt->sort()->equals_sort(v->sort()) && mt->free_vars().empty()) {
                        cands.push_back(mt);
                    }
                }
            }
            for (Term* ct : cands) {
                if (quants_[qidx].inst_count >= max_inst_per_quant_) break;
                if (term_contains_sygus_inst_skolem(ct)) continue;
                if (!seen_qe_cands.insert(ct).second) continue;
                std::unordered_map<TermVariable*, Term*> subst{{v, ct}};
                Term* inst = substitute_term(th_, body, subst);
                if (!inst_seen_.insert(inst).second) continue;
                Term* raw_pos_inst = build_raw_pos_inst(subst);
                ++quants_[qidx].inst_count;
                added_any = true;
                clausifier_.add_quant_inst(guard_lit, orig_formula, orig_positive, raw_pos_inst, source, guard_pf);
            }
        }
    }

    // QuantBoundConstraint-guided arithmetic instantiation (single-variable linear bounds):
    // When a quantified variable has linear bounds `x <= b` / `x >= b`, try exact boundary
    // terms (`b`, and `b ± 1` for Int) plus active finite LinAr bounds matching the sort.
    if (vars_copy.size() == 1 && !quants_[qidx].bound_constraints.empty() &&
        quants_[qidx].inst_count < max_inst_per_quant_) {
        TermVariable* v = vars_copy[0];
        std::vector<Term*> b_cands;
        std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen_bc;
        auto push_bc = [&](Term* cand) {
            if (!cand || !cand->sort()->equals_sort(v->sort()) || b_cands.size() >= 8) return;
            if (term_contains_sygus_inst_skolem(cand)) return;
            if (seen_bc.insert(cand).second) b_cands.push_back(cand);
        };
        const auto bcs_copy = quants_[qidx].bound_constraints;
        for (const auto& bc : bcs_copy) {
            if (bc.var != v || !bc.bound_term) continue;
            push_bc(bc.bound_term);
            if (bc.is_int && bc.bound_term->is_constant() && bc.bound_term->as_const()->rational().is_integral()) {
                Rational bv = bc.bound_term->as_const()->rational();
                Rational off = bc.is_lower ? Rational::one() : Rational::mone();
                push_bc(th_.constant(bv.add(off), v->sort()));
            }
        }
        for (LinVar* lv : linar_.vars()) {
            if (b_cands.size() >= 8) break;
            if (!lv || lv->is_slack || !lv->term || !lv->term->sort()->equals_sort(v->sort())) continue;
            if (lv->lower.is_finite()) {
                const Rational& lb = lv->lower.real();
                if (!v->sort()->is_int_sort() || lb.is_integral()) push_bc(th_.constant(lb, v->sort()));
            }
            if (lv->upper.is_finite()) {
                const Rational& ub = lv->upper.real();
                if (!v->sort()->is_int_sort() || ub.is_integral()) push_bc(th_.constant(ub, v->sort()));
            }
        }
        for (Term* cand : b_cands) {
            if (quants_[qidx].inst_count >= max_inst_per_quant_) break;
            std::unordered_map<TermVariable*, Term*> subst{{v, cand}};
            Term* inst = substitute_term(th_, body, subst);
            if (inst_seen_.count(inst)) continue;
            int sc = eval_ground_status(inst);
            if (sc > 0) { had_satisfied_match = true; continue; }
            if (!inst_seen_.insert(inst).second) continue;
            Term* raw_pos_inst = build_raw_pos_inst(subst);
            ++quants_[qidx].inst_count;
            added_any = true;
            clausifier_.add_quant_inst(guard_lit, orig_formula, orig_positive, raw_pos_inst, source, guard_pf);
        }
    }

    // Fallback: if no pattern matches produced instances yet, instantiate with up to 4 distinct
    // ground representatives of matching sort (handles nested quantifiers like aux_forall.smt2!).
    if (!added_any && !had_satisfied_match && quants_[qidx].inst_count < 8 && !vars_copy.empty()) {
        std::vector<std::vector<Term*>> cands(vars_copy.size());
        bool ok = true;
        for (size_t vi = 0; vi < vars_copy.size(); ++vi) {
            TermVariable* v = vars_copy[vi];
            std::unordered_set<CCTerm*> seen_reps;
            for (CCTerm* t : cc_.all_terms()) {
                if (!t->sort()->equals_sort(v->sort()) || t->flat_term()->is_quantified()) continue;
                if (term_contains_sygus_inst_skolem(t->flat_term())) continue;
                if (t->flat_term()->is_application() &&
                    t->flat_term()->as_app()->function()->name().rfind("@", 0) == 0) continue;
                if (seen_reps.insert(t->rep()).second) {
                    cands[vi].push_back(t->flat_term());
                    if (cands[vi].size() >= 4) break;
                }
            }
            if (cands[vi].empty()) {
                // Allow internal terms if no user ground terms exist
                for (CCTerm* t : cc_.all_terms()) {
                    if (t->sort()->equals_sort(v->sort()) && !t->flat_term()->is_quantified() &&
                        !term_contains_sygus_inst_skolem(t->flat_term()) &&
                        seen_reps.insert(t->rep()).second) {
                        cands[vi].push_back(t->flat_term());
                        if (cands[vi].size() >= 2) break;
                    }
                }
            }
            if (cands[vi].empty()) {
                Term* pick = nullptr;
                if (v->sort()->is_int_sort()) pick = th_.numeral(0, v->sort());
                else if (v->sort()->is_real_sort()) pick = th_.constant(Rational::zero(), v->sort());
                else if (v->sort()->is_bool_sort()) pick = th_.false_term();
                else if (!v->sort()->is_array_sort() && !v->sort()->is_numeric_sort()) {
                    // Every SMT-LIB 2 sort is non-empty: reuse a single fresh witness constant per sort (quanttest005).
                    std::string wname = "@qwitness_" + v->sort()->to_string();
                    FunctionSymbol* wfn = th_.get_or_create_instantiated_fun(
                        wname, {}, {}, v->sort(),
                        FunctionSymbol::INTERNAL | FunctionSymbol::UNINTERPRETEDINTERNAL);
                    pick = th_.term(wfn);
                    clausifier_.create_cc_term(pick, source);
                }
                if (!pick) { ok = false; break; }
                cands[vi].push_back(pick);
            }
        }
        if (ok) {
            std::vector<size_t> idx(vars_copy.size(), 0);
            size_t emitted = 0;
            while (emitted < 8 && quants_[qidx].inst_count < max_inst_per_quant_) {
                std::unordered_map<TermVariable*, Term*> subst;
                for (size_t vi = 0; vi < vars_copy.size(); ++vi) {
                    subst[vars_copy[vi]] = cands[vi][idx[vi]];
                }
                Term* inst = substitute_term(th_, body, subst);
                if (inst_seen_.insert(inst).second) {
                    Term* raw_pos_inst = build_raw_pos_inst(subst);
                    ++quants_[qidx].inst_count;
                    added_any = true;
                    ++emitted;
                    clausifier_.add_quant_inst(guard_lit, orig_formula, orig_positive, raw_pos_inst, source, guard_pf);
                }
                // Advance cartesian odometer
                size_t k = vars_copy.size();
                while (k > 0) {
                    --k;
                    if (++idx[k] < cands[k].size()) break;
                    idx[k] = 0;
                    if (k == 0) emitted = 999; // exhausted all combinations
                }
            }
        }
    }
    return added_any;
}

int QuantifierTheory::eval_ground_status(Term* term) {
    if (!term) return 0;
    if (term->is_annotated()) return eval_ground_status(term->as_annot()->subterm());
    if (term == th_.true_term()) return 1;
    if (term == th_.false_term()) return -1;
    if (term->is_application()) {
        auto* app = term->as_app();
        std::string_view fn = app->function()->name();
        if (fn == smtlib::NOT && app->num_params() == 1) {
            return -eval_ground_status(app->param(0));
        }
        if (fn == smtlib::AND) {
            bool any_unk = false;
            for (Term* p : app->parameters()) {
                int s = eval_ground_status(p);
                if (s < 0) return -1;
                if (s == 0) any_unk = true;
            }
            return any_unk ? 0 : 1;
        }
        if (fn == smtlib::OR) {
            bool any_unk = false;
            for (Term* p : app->parameters()) {
                int s = eval_ground_status(p);
                if (s > 0) return 1;
                if (s == 0) any_unk = true;
            }
            return any_unk ? 0 : -1;
        }
        if (fn == smtlib::IMPLIES && app->num_params() == 2) {
            int s0 = eval_ground_status(app->param(0));
            if (s0 < 0) return 1;
            int s1 = eval_ground_status(app->param(1));
            if (s1 > 0) return 1;
            if (s0 > 0 && s1 < 0) return -1;
            return 0;
        }
        if (fn == smtlib::EQUALS && app->num_params() == 2) {
            CCTerm* c0 = cc_.get_cc_term(app->param(0));
            CCTerm* c1 = cc_.get_cc_term(app->param(1));
            if (c0 && c1) {
                if (c0->rep() == c1->rep()) return 1;
                if (cc_.are_disequal(c0, c1)) return -1;
            }
        }
    }
    Literal lit = clausifier_.find_literal(term);
    if (!lit.is_null()) {
        if (engine_.is_true(lit)) return 1;
        if (engine_.is_false(lit)) return -1;
    }
    return 0;
}

bool QuantifierTheory::has_active_quantifiers() const noexcept {
    for (const auto& qe : quants_) {
        if (engine_.is_true(qe.guard_lit) && !term_contains_sygus_inst_skolem(qe.body)) {
            return true;
        }
    }
    return false;
}

bool QuantifierTheory::try_enum_inst() {
    std::vector<size_t> active_indices;
    for (size_t i = 0; i < quants_.size(); ++i) {
        if (engine_.is_true(quants_[i].guard_lit) &&
            !term_contains_sygus_inst_skolem(quants_[i].body) &&
            quants_[i].inst_count < max_inst_per_quant_ &&
            !quants_[i].vars.empty() &&
            quants_[i].body != th_.true_term()) {
            active_indices.push_back(i);
        }
    }
    if (active_indices.empty()) return false;

    // Memoized bounded AST size so smaller ground terms are enumerated first.
    std::unordered_map<const Term*, uint32_t> size_cache;
    auto term_size = [&](Term* root) -> uint32_t {
        if (!root) return UINT32_MAX;
        if (auto it = size_cache.find(root); it != size_cache.end()) return it->second;
        struct Frame { const Term* t; bool post; };
        std::vector<Frame> st{{root, false}};
        std::unordered_set<const Term*> visiting;
        while (!st.empty()) {
            Frame fr = st.back();
            st.pop_back();
            const Term* t = fr.t;
            while (t && t->is_annotated()) t = t->as_annot()->subterm();
            if (!t || size_cache.count(t)) continue;
            if (!fr.post) {
                if (!t->is_application() || t->as_app()->num_params() == 0) {
                    size_cache[t] = 1;
                    continue;
                }
                if (size_cache.size() > 4096) {
                    size_cache[t] = 64;
                    continue;
                }
                if (!visiting.insert(t).second) {
                    continue;
                }
                st.push_back({t, true});
                for (Term* p : t->as_app()->parameters()) st.push_back({p, false});
            } else {
                uint32_t s = 1;
                for (Term* p : t->as_app()->parameters()) {
                    const Term* sp = p;
                    while (sp && sp->is_annotated()) sp = sp->as_annot()->subterm();
                    auto it = size_cache.find(sp);
                    uint32_t cs = (it != size_cache.end()) ? it->second : 1;
                    s = (s + cs > 1024) ? 1024 : (s + cs);
                }
                size_cache[t] = s;
            }
        }
        const Term* sr = root;
        while (sr && sr->is_annotated()) sr = sr->as_annot()->subterm();
        auto it = size_cache.find(sr);
        return (it != size_cache.end()) ? it->second : 1;
    };

    // For each CC equivalence class, pick its smallest non-internal representative member.
    struct RepChoice {
        Term* term = nullptr;
        uint32_t size = UINT32_MAX;
        bool is_internal = false;
    };
    std::unordered_map<CCTerm*, RepChoice> best_per_rep;
    for (CCTerm* t : cc_.all_terms()) {
        if (!t || !t->flat_term() || t->flat_term()->is_quantified()) continue;
        Term* ft = t->flat_term();
        if (term_contains_sygus_inst_skolem(ft)) continue;
        bool is_int = ft->is_application() &&
                      ft->as_app()->function()->name().rfind("@", 0) == 0;
        uint32_t sz = term_size(ft);
        CCTerm* rep = t->rep();
        auto [it, ins] = best_per_rep.emplace(rep, RepChoice{ft, sz, is_int});
        if (!ins) {
            bool better = (!is_int && it->second.is_internal) ||
                          (is_int == it->second.is_internal &&
                           (sz < it->second.size ||
                            (sz == it->second.size && ft->id() < it->second.term->id())));
            if (better) it->second = RepChoice{ft, sz, is_int};
        }
    }

    auto collect_cands_for_sort = [&](Sort* s) -> std::vector<Term*> {
        std::vector<RepChoice> user_rc;
        std::vector<RepChoice> internal_rc;
        for (const auto& [rep, rc] : best_per_rep) {
            (void)rep;
            if (!rc.term->sort()->equals_sort(s)) continue;
            if (rc.is_internal) internal_rc.push_back(rc);
            else user_rc.push_back(rc);
        }
        auto& chosen = !user_rc.empty() ? user_rc : internal_rc;
        std::sort(chosen.begin(), chosen.end(), [](const RepChoice& a, const RepChoice& b) {
            if (a.size != b.size) return a.size < b.size;
            return a.term->id() < b.term->id();
        });
        std::vector<Term*> out;
        out.reserve(std::min<size_t>(chosen.size(), 32));
        for (const auto& rc : chosen) {
            out.push_back(rc.term);
            if (out.size() >= 32) break;
        }
        if (out.empty()) {
            Term* pick = nullptr;
            if (s->is_int_sort()) pick = th_.numeral(0, s);
            else if (s->is_real_sort()) pick = th_.constant(Rational::zero(), s);
            else if (s->is_bool_sort()) pick = th_.false_term();
            else if (!s->is_array_sort() && !s->is_numeric_sort()) {
                std::string wname = "@qwitness_" + s->to_string();
                FunctionSymbol* wfn = th_.get_or_create_instantiated_fun(
                    wname, {}, {}, s,
                    FunctionSymbol::INTERNAL | FunctionSymbol::UNINTERPRETEDINTERNAL);
                pick = th_.term(wfn);
                clausifier_.create_cc_term(pick, nullptr);
            }
            if (pick) out.push_back(pick);
        }
        return out;
    };

    bool added_any = false;
    for (size_t qidx : active_indices) {
        if (quants_[qidx].inst_count >= max_inst_per_quant_) continue;
        // Copy fields before clausifier_.add_quant_inst() may append nested quantifiers.
        const Literal guard_lit = quants_[qidx].guard_lit;
        QuantifiedFormula* const orig_formula = quants_[qidx].formula;
        const bool orig_positive = quants_[qidx].positive;
        Term* const guard_pf = quants_[qidx].guard_pf;
        const auto der_subst_copy = quants_[qidx].der_subst;
        Term* const body = quants_[qidx].body;
        const auto vars_copy = quants_[qidx].vars;
        const SourceAnnotation* const source = quants_[qidx].source;
        auto build_raw_pos_inst = [&](const std::unordered_map<TermVariable*, Term*>& subst) -> Term* {
            if (der_subst_copy.empty()) return substitute_term(th_, orig_formula->subformula(), subst);
            auto full = der_subst_copy;
            for (auto& [k, v] : full) v = substitute_term(th_, v, subst);
            for (const auto& [k, v] : subst) full[k] = v;
            return substitute_term(th_, orig_formula->subformula(), full);
        };

        std::vector<std::vector<Term*>> cands(vars_copy.size());
        size_t max_sum = 0;
        bool ok = true;
        for (size_t vi = 0; vi < vars_copy.size(); ++vi) {
            cands[vi] = collect_cands_for_sort(vars_copy[vi]->sort());
            if (cands[vi].empty()) { ok = false; break; }
            max_sum += cands[vi].size() - 1;
        }
        if (!ok) continue;

        // Enumerate index tuples in increasing sum order (cvc5 enumInstSum style).
        constexpr size_t kMaxAttemptsPerQuant = 256;
        size_t attempts = 0;
        bool emitted_for_q = false;
        std::vector<size_t> idx(vars_copy.size(), 0);
        auto dfs_sum = [&](auto& self, size_t vi, size_t rem) -> void {
            if (emitted_for_q || attempts >= kMaxAttemptsPerQuant ||
                quants_[qidx].inst_count >= max_inst_per_quant_) {
                return;
            }
            if (vi + 1 == vars_copy.size()) {
                if (rem >= cands[vi].size()) return;
                idx[vi] = rem;
                ++attempts;
                std::unordered_map<TermVariable*, Term*> subst;
                for (size_t k = 0; k < vars_copy.size(); ++k) {
                    subst[vars_copy[k]] = cands[k][idx[k]];
                }
                Term* inst = substitute_term(th_, body, subst);
                if (inst_seen_.count(inst)) return;
                if (eval_ground_status(inst) > 0) return;
                if (!propagate_unknown_aux_ && inst->is_application() &&
                    inst->as_app()->function()->name().rfind("@AUX", 0) == 0) {
                    return;
                }
                if (!inst_seen_.insert(inst).second) return;
                Term* raw_pos_inst = build_raw_pos_inst(subst);
                ++quants_[qidx].inst_count;
                added_any = true;
                emitted_for_q = true;
                clausifier_.add_quant_inst(guard_lit, orig_formula, orig_positive, raw_pos_inst, source, guard_pf);
                return;
            }
            size_t lim = std::min(rem, cands[vi].size() - 1);
            for (size_t c = 0; c <= lim; ++c) {
                idx[vi] = c;
                self(self, vi + 1, rem - c);
                if (emitted_for_q || attempts >= kMaxAttemptsPerQuant) return;
            }
        };
        for (size_t sum = 0; sum <= max_sum && !emitted_for_q && attempts < kMaxAttemptsPerQuant; ++sum) {
            dfs_sum(dfs_sum, 0, sum);
        }
    }
    return added_any;
}

bool QuantifierTheory::try_mbqi(bool& out_added_inst) {
    out_added_inst = false;
    std::vector<size_t> active_indices;
    for (size_t i = 0; i < quants_.size(); ++i) {
        if (engine_.is_true(quants_[i].guard_lit) &&
            !term_contains_sygus_inst_skolem(quants_[i].body)) {
            active_indices.push_back(i);
        }
    }
    if (active_indices.empty()) return true;

    auto has_quant = [](Term* root) -> bool {
        std::vector<Term*> st{root};
        std::unordered_set<Term*> vis;
        while (!st.empty()) {
            Term* t = st.back(); st.pop_back();
            if (!t || !vis.insert(t).second) continue;
            if (t->is_quantified()) return true;
            if (t->is_application()) for (Term* p : t->as_app()->parameters()) st.push_back(p);
            else if (t->is_let()) { st.push_back(t->as_let()->subterm()); for (Term* v : t->as_let()->values()) st.push_back(v); }
            else if (t->is_annotated()) st.push_back(t->as_annot()->subterm());
        }
        return false;
    };
    for (size_t qi : active_indices) {
        if (quants_[qi].vars.empty() || has_quant(quants_[qi].body)) return false;
    }

    auto is_eq_app = [](Term* t, Term*& l, Term*& r) {
        if (t && t->is_application() && t->as_app()->function()->name() == smtlib::EQUALS && t->as_app()->num_params() == 2) {
            l = t->as_app()->param(0); r = t->as_app()->param(1); return true;
        }
        return false;
    };
    auto is_nullary_uf = [](Term* t) {
        return t && t->is_application() && t->as_app()->num_params() == 0 && t->as_app()->function()->is_uninterpreted();
    };
    auto alpha_eq_rhs = [&](TermVariable* x1, Term* r1, TermVariable* x2, Term* r2) -> bool {
        if (!x1->sort()->equals_sort(x2->sort())) return false;
        std::unordered_map<TermVariable*, Term*> sm{{x2, x1}};
        return r1 == substitute_term(th_, r2, sm);
    };

    // Pass 1 (Family A): Generalized array extension macros  arr := \x. rhs(x)
    // Supports single-var Int/Real/Bool-element array macros (incl. ite RHS), multiple arrays,
    // and coexistence with remaining quantifiers handled in Pass 2.
    struct ArrDef { TermVariable* x; Term* rhs; };
    std::unordered_map<Term*, ArrDef> arr_defs;
    std::vector<size_t> remaining;
    for (size_t qi : active_indices) {
        const QuantEntry& qe = quants_[qi];
        bool matched = false;
        if (qe.vars.size() == 1) {
            TermVariable* x = qe.vars[0];
            Term *l = nullptr, *r = nullptr;
            if (is_eq_app(qe.body, l, r)) {
                auto try_arr = [&](Term* sel_t, Term* rhs_t) -> bool {
                    if (!sel_t->is_application() || sel_t->as_app()->function()->name() != smtlib::SELECT ||
                        sel_t->as_app()->num_params() != 2 || sel_t->as_app()->param(1) != x) return false;
                    Term* arr = sel_t->as_app()->param(0);
                    if (!is_nullary_uf(arr)) return false;
                    Sort* es = arr->sort()->real_sort()->args()[1]->real_sort();
                    if (!es->is_int_sort() && !es->is_real_sort()) return false;
                    // Keep rhs free of array select/store/const so macro cannot self-reference arrays
                    std::vector<Term*> st{rhs_t};
                    std::unordered_set<Term*> vis;
                    while (!st.empty()) {
                        Term* c = st.back(); st.pop_back();
                        if (!c || !vis.insert(c).second) continue;
                        if (c->sort()->real_sort()->is_array_sort()) return false;
                        if (c->is_application()) {
                            std::string_view fn = c->as_app()->function()->name();
                            if (fn == smtlib::SELECT || fn == smtlib::STORE || fn == smtlib::CONST_SYM) return false;
                            for (Term* p : c->as_app()->parameters()) st.push_back(p);
                        }
                    }
                    auto it = arr_defs.find(arr);
                    if (it != arr_defs.end()) {
                        return alpha_eq_rhs(it->second.x, it->second.rhs, x, rhs_t);
                    }
                    arr_defs[arr] = {x, rhs_t};
                    return true;
                };
                if (try_arr(l, r) || try_arr(r, l)) matched = true;
            }
        }
        if (!matched) remaining.push_back(qi);
    }

    if (!arr_defs.empty()) {
        bool ok = true;
        for (CCTerm* t : cc_.all_terms()) {
            if (!t->is_app()) continue;
            auto* app = t->as_app();
            FunctionSymbol* fn = app->func();
            if (fn->name() == smtlib::SELECT || fn->name() == smtlib::STORE || fn->name() == smtlib::DIFF) continue;
            for (CCTerm* a : app->args()) {
                if (arr_defs.count(a->flat_term())) { ok = false; break; }
            }
            if (!ok) break;
        }
        std::unordered_set<Term*> macro_src;
        for (size_t qi : active_indices) {
            const QuantEntry& qe = quants_[qi];
            if (qe.source && qe.source->orig_formula()) {
                Term* o = qe.source->orig_formula();
                while (o->is_annotated()) o = o->as_annot()->subterm();
                macro_src.insert(o);
            }
        }
        auto mentions_set = [&](Term* root, const std::unordered_set<Term*>& s) -> bool {
            std::vector<Term*> st{root};
            std::unordered_set<Term*> vis;
            while (!st.empty()) {
                Term* c = st.back(); st.pop_back();
                if (!c || !vis.insert(c).second) continue;
                if (s.count(c)) return true;
                if (c->is_application()) for (Term* p : c->as_app()->parameters()) st.push_back(p);
                else if (c->is_quantified()) st.push_back(c->as_quant()->subformula());
                else if (c->is_let()) { st.push_back(c->as_let()->subterm()); for (Term* v : c->as_let()->values()) st.push_back(v); }
            }
            return false;
        };
        std::unordered_set<Term*> arr_set;
        for (const auto& [k, _] : arr_defs) arr_set.insert(k);
        std::unordered_set<Term*> fset;
        std::vector<Term*> allowed_sto_origs;
        std::vector<Term*> all_origs;
        std::unordered_set<Term*> seen_orig;
        for (Clause* cls : engine_.clauses()) {
            if (!cls || cls->is_deleted() || cls->is_learnt()) continue;
            if (!cls->source_annot) continue;
            Term* orig = cls->source_annot->orig_formula();
            if (!orig) continue;
            while (orig->is_annotated()) orig = orig->as_annot()->subterm();
            if (!seen_orig.insert(orig).second) continue;
            all_origs.push_back(orig);
        }
        for (Term* orig : all_origs) {
            if (macro_src.count(orig)) continue;
            if (!mentions_set(orig, arr_set)) continue;
            Term *l = nullptr, *r = nullptr;
            bool is_neg_eq = false;
            if (orig->is_application() && orig->as_app()->function()->name() == smtlib::NOT &&
                orig->as_app()->num_params() == 1 && is_eq_app(orig->as_app()->param(0), l, r)) {
                is_neg_eq = true;
            } else if (orig->is_application() && orig->as_app()->function()->name() == smtlib::DISTINCT &&
                       orig->as_app()->num_params() == 2) {
                l = orig->as_app()->param(0);
                r = orig->as_app()->param(1);
                is_neg_eq = true;
            }
            if (is_neg_eq) {
                auto check_sto = [&](Term* at, Term* st) -> bool {
                    if (!arr_defs.count(at) || !st->is_application() ||
                        st->as_app()->function()->name() != smtlib::STORE || st->as_app()->num_params() != 3) {
                        return false;
                    }
                    Term* base = st->as_app()->param(0);
                    Term* val = st->as_app()->param(2);
                    if (!arr_defs.count(base)) return false;
                    if (!alpha_eq_rhs(arr_defs[at].x, arr_defs[at].rhs, arr_defs[base].x, arr_defs[base].rhs)) return false;
                    if (!is_nullary_uf(val) || !(val->sort()->is_int_sort() || val->sort()->is_real_sort())) return false;
                    fset.insert(val);
                    allowed_sto_origs.push_back(orig);
                    return true;
                };
                if (check_sto(l, r) || check_sto(r, l)) continue;
            } else if (is_eq_app(orig, l, r) && arr_defs.count(l) && arr_defs.count(r) &&
                       alpha_eq_rhs(arr_defs[l].x, arr_defs[l].rhs, arr_defs[r].x, arr_defs[r].rhs)) {
                continue;
            }
            ok = false; break;
        }
        if (ok && !fset.empty()) {
            std::unordered_set<Term*> sto_ok(allowed_sto_origs.begin(), allowed_sto_origs.end());
            for (Term* orig : all_origs) {
                if (sto_ok.count(orig)) continue;
                if (mentions_set(orig, fset)) { ok = false; break; }
            }
        }
        if (ok) {
            for (size_t qi : remaining) {
                if (mentions_set(quants_[qi].body, arr_set)) { ok = false; break; }
            }
        }
        if (ok && remaining.empty()) return true;
        if (!ok) return false;
    }

    // Pass 2 (Family B): General multi-arity, multi-sort MBQI + CEGAR loop!
    // Supports arbitrary arity k >= 1 uninterpreted functions AND Bool predicates
    // over Int, Real, Bool, and uninterpreted sorts U (finite Herbrand universe).
    if (remaining.empty()) return true;

    auto is_supported_sort = [](Sort* s) -> bool {
        s = s->real_sort();
        if (s->is_int_sort() || s->is_real_sort() || s->is_bool_sort()) return true;
        if (!s->is_internal() && !s->is_array_sort() && !s->is_bitvec_sort() &&
            !s->is_datatype_sort() && s->num_args() == 0) {
            return true; // uninterpreted sort U
        }
        return false;
    };
    auto is_uninterp_sort = [](Sort* s) -> bool {
        s = s->real_sort();
        return !s->is_internal() && !s->is_int_sort() && !s->is_real_sort() &&
               !s->is_bool_sort() && !s->is_array_sort() && !s->is_bitvec_sort() &&
               !s->is_datatype_sort() && s->num_args() == 0;
    };

    // Snapshot boolean truth values from DPLL engine + CClosure
    std::unordered_map<Term*, bool> bool_vals;
    for (DPLLAtom* atom : engine_.all_atoms()) {
        if (!atom) continue;
        Term* ft = atom->get_smt_formula(th_);
        if (!ft || !ft->sort()->is_bool_sort()) continue;
        Literal pos = atom->get_pos_lit();
        if (engine_.is_true(pos)) bool_vals[ft] = true;
        else if (engine_.is_false(pos)) bool_vals[ft] = false;
    }

    // Collect finite Herbrand universes for every uninterpreted sort U mentioned in remaining quantifiers or CC
    std::unordered_map<Sort*, std::vector<Term*>> u_univ;
    std::unordered_map<Sort*, std::unordered_map<CCTerm*, size_t>> u_rep_to_idx;
    std::unordered_map<Sort*, std::vector<std::string>> u_elem_names;
    std::unordered_set<Sort*> needed_u_sorts;

    auto register_u_sort = [&](Sort* s) {
        s = s->real_sort();
        if (is_uninterp_sort(s)) needed_u_sorts.insert(s);
    };

    // Collect all target UFs/predicates and validate sorts/structure across all remaining quantifiers
    std::unordered_set<FunctionSymbol*> target_fns;
    std::unordered_set<FunctionSymbol*> free_consts;
    Rational max_num = Rational::zero();
    bool need_int = false, need_real = false, need_nl = false;

    for (size_t qi : remaining) {
        const QuantEntry& qe = quants_[qi];
        for (TermVariable* v : qe.vars) {
            Sort* vs = v->sort()->real_sort();
            if (!is_supported_sort(vs)) return false;
            if (vs->is_int_sort()) need_int = true;
            if (vs->is_real_sort()) need_real = true;
            register_u_sort(vs);
        }
        std::vector<Term*> st{qe.body};
        std::unordered_set<Term*> vis;
        while (!st.empty()) {
            Term* c = st.back(); st.pop_back();
            if (!c || !vis.insert(c).second) continue;
            Sort* cs = c->sort()->real_sort();
            if (!is_supported_sort(cs)) return false;
            if (cs->is_int_sort()) need_int = true;
            if (cs->is_real_sort()) need_real = true;
            register_u_sort(cs);
            if (c->is_constant()) {
                if (cs->is_int_sort() || cs->is_real_sort()) {
                    const Rational& rv = c->as_const()->rational();
                    if (rv > max_num) max_num = rv;
                }
                continue;
            }
            if (c->is_annotated()) { st.push_back(c->as_annot()->subterm()); continue; }
            if (c->is_let()) {
                st.push_back(c->as_let()->subterm());
                for (Term* val : c->as_let()->values()) st.push_back(val);
                continue;
            }
            if (!c->is_application()) continue;
            auto* a = c->as_app();
            FunctionSymbol* fn = a->function();
            if (fn->is_intern() && !fn->is_uninterpreted()) {
                std::string_view fname = fn->name();
                if (fname == smtlib::MUL) {
                    int nc = 0;
                    for (Term* p : a->parameters()) if (!p->is_constant()) ++nc;
                    if (nc >= 2) need_nl = true;
                } else if (fname == smtlib::DIV || fname == smtlib::MOD || fname == smtlib::DIVIDE) {
                    for (uint32_t i = 1; i < a->num_params(); ++i) {
                        if (!a->param(i)->is_constant()) need_nl = true;
                    }
                } else if (fname == smtlib::SELECT || fname == smtlib::STORE ||
                           fname == smtlib::CONST_SYM || fname == smtlib::DIFF) {
                    return false;
                }
                for (Term* p : a->parameters()) st.push_back(p);
                continue;
            }
            if (fn->is_uninterpreted()) {
                if (!is_supported_sort(fn->return_sort())) return false;
                for (Sort* ps : fn->param_sorts()) {
                    if (!is_supported_sort(ps)) return false;
                    register_u_sort(ps);
                }
                register_u_sort(fn->return_sort());
                if (a->num_params() == 0) {
                    free_consts.insert(fn);
                } else {
                    target_fns.insert(fn);
                    for (Term* p : a->parameters()) st.push_back(p);
                }
                continue;
            }
            return false;
        }
    }

    // Populate finite Herbrand universe for every uninterpreted sort U from CClosure reps
    for (Sort* us : needed_u_sorts) {
        auto& rep_map = u_rep_to_idx[us];
        auto& elems = u_univ[us];
        auto& names = u_elem_names[us];
        for (CCTerm* t : cc_.all_terms()) {
            if (!t->sort()->real_sort()->equals_sort(us)) continue;
            CCTerm* r = t->rep();
            if (rep_map.count(r)) continue;
            size_t idx = elems.size();
            if (idx >= 16) return false; // keep finite enumeration crisp
            rep_map[r] = idx;
            elems.push_back(t->flat_term());
            names.push_back("@mbqi_u_" + std::to_string(us->id()) + "_" + std::to_string(idx));
        }
        if (elems.empty()) {
            // Every SMT-LIB sort is non-empty: mint 1 witness element
            std::string wname = "@mbqi_u_" + std::to_string(us->id()) + "_0";
            FunctionSymbol* wf = th_.get_or_create_fresh_aux_fun(wname, {}, us);
            Term* wt = th_.term(wf);
            elems.push_back(wt);
            names.push_back(wname);
        }
    }

    // Helper: extract concrete value Term* (in th_) for a CCTerm* in the current model
    auto concrete_val_term = [&](CCTerm* ct, Sort* rs) -> Term* {
        rs = rs->real_sort();
        if (rs->is_bool_sort()) {
            if (cc_.true_cc() && ct->rep() == cc_.true_cc()->rep()) return th_.true_term();
            if (cc_.false_cc() && ct->rep() == cc_.false_cc()->rep()) return th_.false_term();
            for (CCTerm* m : ct->rep()->members) {
                Term* ft = m->flat_term();
                if (ft == th_.true_term()) return th_.true_term();
                if (ft == th_.false_term()) return th_.false_term();
                auto it = bool_vals.find(ft);
                if (it != bool_vals.end()) return it->second ? th_.true_term() : th_.false_term();
            }
            return th_.false_term();
        }
        if (rs->is_int_sort() || rs->is_real_sort()) {
            for (CCTerm* m : ct->rep()->members) {
                if (m->flat_term()->is_constant()) {
                    const Rational& rv = m->flat_term()->as_const()->rational();
                    if (rv > max_num) max_num = rv;
                    return m->flat_term();
                }
            }
            if (linar_.has_var(ct->flat_term())) {
                Rational mv = linar_.get_model_value(ct->flat_term());
                if (!rs->is_int_sort() || mv.is_integral()) {
                    if (mv > max_num) max_num = mv;
                    return th_.constant(mv, rs);
                }
            }
            return nullptr;
        }
        if (is_uninterp_sort(rs)) {
            auto it = u_rep_to_idx.find(rs);
            if (it == u_rep_to_idx.end()) return nullptr;
            auto jt = it->second.find(ct->rep());
            if (jt == it->second.end()) return nullptr;
            // Encode as fresh universe symbol marker stored in a synthetic FunctionSymbol
            FunctionSymbol* uf = th_.get_or_create_instantiated_fun(
                u_elem_names[rs][jt->second], {}, {}, rs, FunctionSymbol::INTERNAL);
            return th_.term(uf);
        }
        return nullptr;
    };

    // Build concrete assignments for every free nullary constant referenced in quantifiers
    std::unordered_map<FunctionSymbol*, Term*> const_vals;
    for (FunctionSymbol* cf : free_consts) {
        Sort* rs = cf->return_sort()->real_sort();
        Term* ct_term = th_.term(cf);
        CCTerm* cc_t = cc_.get_cc_term(ct_term);
        Term* cv = nullptr;
        if (cc_t) {
            cv = concrete_val_term(cc_t, rs);
        } else if (rs->is_int_sort() || rs->is_real_sort()) {
            Rational mv = linar_.has_var(ct_term) ? linar_.get_model_value(ct_term) : Rational::zero();
            if (rs->is_int_sort() && !mv.is_integral()) return false;
            if (mv > max_num) max_num = mv;
            cv = th_.constant(mv, rs);
        } else if (rs->is_bool_sort()) {
            auto it = bool_vals.find(ct_term);
            cv = (it != bool_vals.end() && it->second) ? th_.true_term() : th_.false_term();
        } else if (is_uninterp_sort(rs)) {
            FunctionSymbol* uf = th_.get_or_create_instantiated_fun(
                u_elem_names[rs][0], {}, {}, rs, FunctionSymbol::INTERNAL);
            cv = th_.term(uf);
        }
        if (!cv) return false;
        const_vals[cf] = cv;
    }

    // Verify CC disequalities among free Int/Real constants hold under concrete const_vals!
    std::vector<FunctionSymbol*> num_consts;
    for (FunctionSymbol* cf : free_consts) {
        Sort* rs = cf->return_sort()->real_sort();
        if (rs->is_int_sort() || rs->is_real_sort()) num_consts.push_back(cf);
    }
    for (size_t i = 0; i < num_consts.size(); ++i) {
        CCTerm* ci = cc_.get_cc_term(th_.term(num_consts[i]));
        if (!ci) continue;
        for (size_t j = i + 1; j < num_consts.size(); ++j) {
            CCTerm* cj = cc_.get_cc_term(th_.term(num_consts[j]));
            if (!cj) continue;
            if (cc_.are_disequal(ci, cj) && const_vals[num_consts[i]] == const_vals[num_consts[j]]) {
                return false;
            }
            if (cc_.are_equal(ci, cj) && const_vals[num_consts[i]] != const_vals[num_consts[j]]) {
                return false;
            }
        }
    }

    // Build multi-arity concrete ITE templates for every target UF / Bool predicate
    struct FnPoint {
        std::vector<Term*> args;
        Term* val;
    };
    struct FnTemplate {
        std::vector<FnPoint> pts;
        Term* default_val;
    };
    std::unordered_map<FunctionSymbol*, FnTemplate> fn_templates;
    for (FunctionSymbol* fn : target_fns) {
        Sort* rs = fn->return_sort()->real_sort();
        std::vector<FnPoint> pts;
        size_t bool_true = 0, bool_false = 0;
        for (CCTerm* t : cc_.all_terms()) {
            if (!t->is_app() || t->as_app()->func() != fn) continue;
            CCAppTerm* app = t->as_app();
            if (app->num_args() != fn->num_params()) continue;
            std::vector<Term*> cargs;
            cargs.reserve(app->num_args());
            bool args_ok = true;
            for (size_t i = 0; i < app->num_args(); ++i) {
                Term* av = concrete_val_term(app->arg(i), fn->param_sorts()[i]);
                if (!av) { args_ok = false; break; }
                cargs.push_back(av);
            }
            if (!args_ok) return false;
            Term* rval = concrete_val_term(t, rs);
            if (!rval) return false;
            if (rs->is_bool_sort()) {
                if (rval == th_.true_term()) ++bool_true;
                else ++bool_false;
            }
            // Check functional consistency against existing points with identical concrete args
            bool dup = false;
            for (const auto& prev : pts) {
                if (prev.args == cargs) {
                    if (prev.val != rval) return false; // inconsistent concrete model!
                    dup = true;
                    break;
                }
            }
            if (!dup) {
                pts.push_back({std::move(cargs), rval});
                if (pts.size() > 24) return false;
            }
        }
        Term* def_v = nullptr;
        if (rs->is_int_sort()) {
            max_num = max_num.ceil().add(Rational::one());
            def_v = th_.numeral(max_num.numerator(), rs);
        } else if (rs->is_real_sort()) {
            max_num = max_num.add(Rational::one());
            def_v = th_.constant(max_num, rs);
        } else if (rs->is_bool_sort()) {
            // Smart default for Bool predicates: if all ground samples are true (and none false), default true!
            def_v = (bool_false == 0 && bool_true > 0) ? th_.true_term() : th_.false_term();
        } else if (is_uninterp_sort(rs)) {
            FunctionSymbol* uf = th_.get_or_create_instantiated_fun(
                u_elem_names[rs][0], {}, {}, rs, FunctionSymbol::INTERNAL);
            def_v = th_.term(uf);
        }
        if (!def_v) return false;
        fn_templates[fn] = {std::move(pts), def_v};
    }

    // Substitute concrete const_vals & fn_templates into every active quantifier body and check ~q.body
    // If ANY quantifier fails (SAT), perform true CEGAR refinement by extracting the counterexample tuple!
    bool all_unsat = true;
    for (size_t qi : remaining) {
        const QuantEntry& qe = quants_[qi];
        std::function<Term*(Term*)> subst_fn = [&](Term* cur) -> Term* {
            if (!cur) return cur;
            if (cur->is_annotated()) return subst_fn(cur->as_annot()->subterm());
            if (cur->is_let()) {
                return subst_fn(formula_unlet(cur));
            }
            if (cur->is_application()) {
                auto* a = cur->as_app();
                FunctionSymbol* fn = a->function();
                if (a->num_params() == 0) {
                    if (auto it = const_vals.find(fn); it != const_vals.end()) {
                        return it->second;
                    }
                    return cur;
                }
                if (auto it = fn_templates.find(fn); it != fn_templates.end() && a->num_params() == fn->num_params()) {
                    std::vector<Term*> sargs;
                    sargs.reserve(a->num_params());
                    for (Term* p : a->parameters()) sargs.push_back(subst_fn(p));
                    Term* res = it->second.default_val;
                    const auto& pts = it->second.pts;
                    for (size_t i = pts.size(); i > 0; --i) {
                        std::vector<Term*> eqs;
                        eqs.reserve(sargs.size());
                        for (size_t k = 0; k < sargs.size(); ++k) {
                            eqs.push_back(th_.mk_eq(sargs[k], pts[i - 1].args[k]));
                        }
                        Term* cond = (eqs.size() == 1) ? eqs[0] : th_.mk_and(eqs);
                        res = th_.mk_ite(cond, pts[i - 1].val, res);
                    }
                    return res;
                }
                std::vector<Term*> nps;
                nps.reserve(a->num_params());
                bool ch = false;
                for (Term* p : a->parameters()) {
                    Term* np = subst_fn(p);
                    if (np != p) ch = true;
                    nps.push_back(np);
                }
                return ch ? th_.term(fn, nps) : cur;
            }
            return cur;
        };

        Term* inst_body = subst_fn(qe.body);

        // Configure quiet sub-solver with exact required logic
        DefaultLogger silent;
        silent.set_loglevel(LogProxy::LOGLEVEL_OFF);
        OptionMap opts(silent, false);
        opts.set(":timeout", int64_t(200));
        opts.set(":produce-models", true);
        opts.set(":strict-logic-check", false);
        HelixSolver checker(opts);
        std::string sub_logic = "QF_";
        if (!needed_u_sorts.empty()) sub_logic += "UF";
        if (need_int && need_real) sub_logic += need_nl ? "NIRA" : "LIRA";
        else if (need_real) sub_logic += need_nl ? "NRA" : "LRA";
        else if (need_int) sub_logic += need_nl ? "NIA" : "LIA";
        else if (needed_u_sorts.empty()) sub_logic = "QF_UF";
        checker.set_logic(sub_logic);

        // Declare finite universe sorts & elements with pairwise distinctness
        for (Sort* us : needed_u_sorts) {
            checker.declare_sort(us->name(), 0);
            Sort* cs = checker.theory().get_sort(us->name());
            std::vector<Term*> u_c_terms;
            for (const auto& nm : u_elem_names[us]) {
                checker.declare_fun(nm, {}, cs);
                u_c_terms.push_back(checker.theory().term(checker.theory().lookup_declared_fun(nm)));
            }
            if (u_c_terms.size() >= 2) {
                checker.assert_term(checker.theory().mk_distinct(u_c_terms));
            }
        }

        // Declare one variable constant per bound variable of qe and restrict U-sorted vars to finite universe
        std::unordered_map<TermVariable*, Term*> sm;
        std::vector<FunctionSymbol*> q_x_syms;
        for (size_t vi = 0; vi < qe.vars.size(); ++vi) {
            TermVariable* xv = qe.vars[vi];
            Sort* xs = xv->sort()->real_sort();
            FunctionSymbol* xf = th_.get_or_create_fresh_aux_fun("@mbqi_x" + std::to_string(vi), {}, xs);
            Sort* cxs = checker.theory().get_sort(xs->name());
            checker.declare_fun(xf->name(), {}, cxs);
            q_x_syms.push_back(checker.theory().lookup_declared_fun(xf->name()));
            sm[xv] = th_.term(xf);
            if (is_uninterp_sort(xs)) {
                std::vector<Term*> disj;
                Term* xct = checker.theory().term(q_x_syms.back());
                for (const auto& nm : u_elem_names[xs]) {
                    Term* ut = checker.theory().term(checker.theory().lookup_declared_fun(nm));
                    disj.push_back(checker.theory().mk_eq(xct, ut));
                }
                checker.assert_term(disj.size() == 1 ? disj[0] : checker.theory().mk_or(disj));
            }
        }

        Term* closed = substitute_term(th_, inst_body, sm);
        SMTLIB2Parser parser(checker, opts, std::cerr);
        Term* parsed = parser.parse_term_from_string(print_term::format_term(closed, false));
        checker.assert_term(checker.theory().mk_not(parsed));

        LBool res = checker.check_sat();
        if (res == LBool::UNSAT) {
            continue;
        }
        all_unsat = false;
        if (res == LBool::SAT && mbqi_cegar_total_ < 24 && qe.inst_count < max_inst_per_quant_) {
            // Extract counterexample tuple for CEGAR instantiation!
            auto get_one_val = [&](Term* t) -> Term* {
                Term* arr[1] = {t};
                auto r = checker.get_value(arr);
                return r.empty() ? nullptr : r[0].value;
            };
            std::unordered_map<TermVariable*, Term*> cegar_subst;
            bool ok_ext = true;
            for (size_t vi = 0; vi < qe.vars.size(); ++vi) {
                TermVariable* xv = qe.vars[vi];
                Sort* xs = xv->sort()->real_sort();
                Term* xct = checker.theory().term(q_x_syms[vi]);
                if (is_uninterp_sort(xs)) {
                    Term* picked = nullptr;
                    for (size_t ui = 0; ui < u_elem_names[xs].size(); ++ui) {
                        Term* ut = checker.theory().term(checker.theory().lookup_declared_fun(u_elem_names[xs][ui]));
                        Term* eqv = get_one_val(checker.theory().mk_eq(xct, ut));
                        if (eqv == checker.theory().true_term()) {
                            picked = u_univ[xs][ui];
                            break;
                        }
                    }
                    if (!picked) { ok_ext = false; break; }
                    cegar_subst[xv] = picked;
                } else if (xs->is_bool_sort()) {
                    Term* bv = get_one_val(xct);
                    cegar_subst[xv] = (bv == checker.theory().true_term()) ? th_.true_term() : th_.false_term();
                } else if (xs->is_int_sort() || xs->is_real_sort()) {
                    Term* nv = get_one_val(xct);
                    Rational rv;
                    bool got = false;
                    if (nv && nv->is_constant()) { rv = nv->as_const()->rational(); got = true; }
                    else if (nv && nv->is_application() && nv->as_app()->function()->name() == smtlib::MINUS &&
                             nv->as_app()->num_params() == 1 && nv->as_app()->param(0)->is_constant()) {
                        rv = nv->as_app()->param(0)->as_const()->rational().negate(); got = true;
                    } else if (nv && nv->is_application() && nv->as_app()->function()->name() == smtlib::DIVIDE &&
                               nv->as_app()->num_params() == 2) {
                        Term* p0 = nv->as_app()->param(0);
                        Term* p1 = nv->as_app()->param(1);
                        if (p0->is_constant() && p1->is_constant() && !p1->as_const()->rational().is_zero()) {
                            rv = p0->as_const()->rational().div(p1->as_const()->rational()); got = true;
                        }
                    }
                    if (!got) { ok_ext = false; break; }
                    if (xs->is_int_sort() && !rv.is_integral()) rv = rv.floor();
                    cegar_subst[xv] = th_.constant(rv, xs);
                } else {
                    ok_ext = false; break;
                }
            }
            if (ok_ext) {
                Term* inst = substitute_term(th_, qe.body, cegar_subst);
                if (inst_seen_.insert(inst).second) {
                    auto full = qe.der_subst;
                    for (auto& [k, v] : full) v = substitute_term(th_, v, cegar_subst);
                    for (const auto& [k, v] : cegar_subst) full[k] = v;
                    Term* raw_pos_inst = substitute_term(th_, qe.formula->subformula(), full);
                    const SourceAnnotation* src = qe.source;
                    ++quants_[qi].inst_count;
                    ++mbqi_cegar_total_;
                    out_added_inst = true;
                    clausifier_.add_quant_inst(qe.guard_lit, qe.formula, qe.positive, raw_pos_inst, src, qe.guard_pf);
                    return false;
                }
            }
        }
        return false;
    }
    return all_unsat;
}

Clause* QuantifierTheory::final_check() {
    if (quants_.empty()) {
        mbqi_verified_ = false;
        if ((is_sygus_inst_active() || is_sygus_inst_only()) && sygus_inst_) {
            bool sygus_added = false;
            sygus_inst_->final_check(sygus_added);
            if (engine_.is_unsat()) return engine_.get_proof();
        }
        return nullptr;
    }

    // Dedicated SyGuS-Inst-only mode: bypass E-matching, MBQI, and enum-inst.
    if (is_sygus_inst_only() && sygus_inst_) {
        bool sygus_added = false;
        sygus_inst_->final_check(sygus_added);
        if (engine_.is_unsat()) return engine_.get_proof();
        return nullptr;
    }

    if (rounds_ >= max_rounds_) {
        hit_incomplete_ = true;
        mbqi_verified_ = false;
        if (is_sygus_inst_active() && sygus_inst_) {
            bool sygus_added = false;
            sygus_inst_->final_check(sygus_added);
            if (engine_.is_unsat()) return engine_.get_proof();
        }
        return nullptr;
    }
    size_t trail_before = engine_.trail().size();
    size_t atoms_before = engine_.all_atoms().size();
    bool any = false;
    size_t n = quants_.size();
    uint64_t cur_epoch = cc_.merge_epoch();
    bool global_changed = (trail_before != last_fc_trail_size_ || atoms_before != last_fc_atoms_size_);
    std::vector<uint32_t> order;
    order.reserve(n);
    for (size_t i = 0; i < n; ++i) {
        bool has_bc = !quants_[i].bound_constraints.empty();
        bool has_unk = quants_[i].unknown_dawg_pending;
        bool is_dirty = (dirty_quants_.count(i) > 0);
        if (quants_[i].evaluated_once && quants_[i].dawg_epoch == cur_epoch &&
            !is_dirty && !((has_bc || has_unk) && global_changed)) {
            continue;
        }
        order.push_back(static_cast<uint32_t>(i));
    }
    if (rl_order_ && order.size() > 1) {
        cnstr_learner_.ensure_size(n);
        cnstr_learner_.order_candidates(order);
    }
    if (rl_order_) {
        cnstr_learner_.commit_round();
        cnstr_learner_.decay_epsilon();
        cnstr_learner_.reset_round();
        term_learner_.commit_round();
        term_learner_.decay_epsilon();
        term_learner_.reset_round();
    }
    for (uint32_t idx : order) {
        if (engine_.is_termination_requested()) {
            hit_incomplete_ = true;
            break;
        }
        size_t i = idx;
        dirty_quants_.erase(i);
        quants_[i].unknown_dawg_pending = false;
        quants_[i].evaluated_once = true;
        size_t tb = engine_.trail().size();
        bool inst_did = instantiate_entry(i);
        if (inst_did) {
            any = true;
            if (rl_order_) {
                cnstr_learner_.record_used(idx);
                if (engine_.has_conflict()) {
                    cnstr_learner_.update_index_reward(idx, 200.0);
                } else if (engine_.trail().size() > tb) {
                    cnstr_learner_.update_index_reward(idx, 120.0);
                } else {
                    cnstr_learner_.update_index_reward(idx, 50.0);
                }
            }
        }
    }
    last_fc_trail_size_ = engine_.trail().size();
    last_fc_atoms_size_ = engine_.all_atoms().size();
    bool engine_changed = (engine_.trail().size() != trail_before || engine_.all_atoms().size() != atoms_before);
    bool linar_pending = linar_.has_pending_suggestion() ||
                         linar_.has_non_integral_int_var() ||
                         (linar_.nl_has_constraints() && !linar_.nl_all_satisfied());
    if (mbqi_verified_ && (linar_pending ||
                           mbqi_verified_trail_ != engine_.trail().size() ||
                           mbqi_verified_atoms_ != engine_.all_atoms().size() ||
                           mbqi_verified_epoch_ != cc_.merge_epoch())) {
        mbqi_verified_ = false;
    }
    if (any && engine_changed) {
        ++rounds_;
        invalidate_mbqi();
    } else {
        bool cegar_added = false;
        if (!mbqi_verified_ && mbqi_rounds_ < 6) {
            ++mbqi_rounds_;
            bool ok = try_mbqi(cegar_added);
            if (ok) {
                bool still_pending = linar_.has_pending_suggestion() ||
                                     linar_.has_non_integral_int_var() ||
                                     (linar_.nl_has_constraints() && !linar_.nl_all_satisfied());
                if (!still_pending) {
                    mbqi_verified_ = true;
                    mbqi_verified_trail_ = engine_.trail().size();
                    mbqi_verified_atoms_ = engine_.all_atoms().size();
                    mbqi_verified_epoch_ = cc_.merge_epoch();
                }
            } else if (cegar_added) {
                invalidate_mbqi();
                ++rounds_;
            }
        }
        bool sygus_added = false;
        if (!mbqi_verified_ && !cegar_added && is_sygus_inst_active() && sygus_inst_) {
            sygus_inst_->final_check(sygus_added);
            if (engine_.is_unsat()) return engine_.get_proof();
        }
        if (!mbqi_verified_ && !cegar_added && !sygus_added &&
            !is_sygus_inst_verified() && enum_inst_ && enum_inst_rounds_ < enum_inst_limit_) {
            if (try_enum_inst()) {
                ++enum_inst_rounds_;
                ++rounds_;
                invalidate_mbqi();
            }
        }
    }
    if (engine_.is_unsat()) return engine_.get_proof();
    return nullptr;
}

int QuantifierTheory::check_completeness() {
    if (quants_.empty()) return DPLLEngine::COMPLETE;
    if (mbqi_verified_ &&
        mbqi_verified_trail_ == engine_.trail().size() &&
        mbqi_verified_atoms_ == engine_.all_atoms().size() &&
        mbqi_verified_epoch_ == cc_.merge_epoch() &&
        !linar_.has_pending_suggestion() &&
        !linar_.has_non_integral_int_var() &&
        (!linar_.nl_has_constraints() || linar_.nl_all_satisfied())) {
        return DPLLEngine::COMPLETE;
    }
    if (is_sygus_inst_verified()) {
        return DPLLEngine::COMPLETE;
    }
    return DPLLEngine::INCOMPLETE_QUANTIFIER;
}

void QuantifierTheory::backtrack_all() {
    if (rl_order_ && last_decide_level_ > 0) {
        double r = static_cast<double>(last_decide_level_) * 10.0;
        cnstr_learner_.add_reward(r);
        cnstr_learner_.commit_round();
        term_learner_.add_reward(r);
        term_learner_.commit_round();
    }
    last_decide_level_ = 0;
    invalidate_mbqi();
    if (sygus_inst_) sygus_inst_->backtrack_all();
    for (size_t i = 0; i < quants_.size(); ++i) dirty_quants_.insert(i);
}

void QuantifierTheory::push() {
    quant_marks_.push_back(quants_.size());
    if (sygus_inst_) sygus_inst_->push();
    invalidate_mbqi();
}

void QuantifierTheory::pop() {
    quants_.resize(quant_marks_.back());
    quant_marks_.pop_back();
    if (sygus_inst_) sygus_inst_->pop(quants_.size());
    cnstr_learner_.resize(quants_.size());
    term_learner_.resize(cc_.all_terms().size());
    trigger_watchers_.clear();
    func_trigger_indices_.clear();
    triggers_.clear();
    compare_trigger_quants_.clear();
    multi_pattern_quants_.clear();
    dyn_rev_seen_.clear();
    dyn_rev_counts_.clear();
    dirty_quants_.clear();
    // Surviving level < pop quantifiers remain registered in CClosure::trigger_network().
    for (size_t i = 0; i < quants_.size(); ++i) index_trigger_watchers(i, false);
    inst_seen_.clear();
    dawg_.clear();
    for (auto& qe : quants_) {
        qe.emitted_dawg = nullptr;
        qe.dawg_epoch = UINT64_MAX;
        qe.evaluated_once = false;
    }
    last_fc_trail_size_ = 0;
    last_fc_atoms_size_ = 0;
    rounds_ = 0;
    enum_inst_rounds_ = 0;
    invalidate_mbqi();
    mbqi_cegar_total_ = 0;
    hit_incomplete_ = !quants_.empty();
}

} // namespace helix

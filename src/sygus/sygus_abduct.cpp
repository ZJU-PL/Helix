#include "sygus/sygus_abduct.hpp"

#include "logic/exceptions.hpp"
#include "logic/smtlib_constants.hpp"
#include "logic/term_translator.hpp"
#include "logic/term_utils.hpp"
#include "model/mbp/mbp.hpp"
#include "smtlib2/helix_solver.hpp"
#include "sygus/sygus_grammar_cons.hpp"
#include "sygus/sygus_grammar_norm.hpp"

#include <algorithm>
#include <unordered_set>

namespace helix::sygus {

namespace {

bool has_quantifier_abduct(const Term* root) {
    if (!root) return false;
    std::unordered_set<const Term*> visited;
    std::vector<const Term*> st{root};
    while (!st.empty()) {
        const Term* t = st.back();
        st.pop_back();
        if (!t || !visited.insert(t).second) continue;
        switch (t->kind()) {
            case TermKind::Quantified:
                return true;
            case TermKind::Application:
                for (Term* p : t->as_app()->parameters()) st.push_back(p);
                break;
            case TermKind::Let:
                st.push_back(t->as_let()->subterm());
                for (Term* v : t->as_let()->values()) st.push_back(v);
                break;
            case TermKind::Annotated:
                st.push_back(t->as_annot()->subterm());
                break;
            case TermKind::Lambda:
                st.push_back(t->as_lambda()->subterm());
                break;
            case TermKind::Match:
                st.push_back(t->as_match()->data_term());
                for (const auto& c : t->as_match()->cases()) st.push_back(c.body);
                break;
            default:
                break;
        }
    }
    return false;
}

struct CollectedProblemSymbols {
    std::vector<FunctionSymbol*> nullary_consts;
    std::vector<FunctionSymbol*> extra_funs;
    std::vector<Term*> extra_consts;
};

// Recursively collects free declared symbols (both 0-ary constants and k-ary UFs) and
// conjecture constants from `terms`, walking through `define-fun` bodies so defined
// wrapper symbols expose their underlying variables.
CollectedProblemSymbols collect_problem_symbols(std::span<Term* const> terms) {
    CollectedProblemSymbols res;
    std::unordered_set<const Term*> visited;
    std::unordered_set<FunctionSymbol*> seen_nullary;
    std::unordered_set<FunctionSymbol*> seen_uf;
    std::unordered_set<Term*> seen_const;
    std::unordered_set<FunctionSymbol*> visited_defs;
    std::vector<const Term*> st(terms.begin(), terms.end());

    while (!st.empty()) {
        const Term* t = st.back();
        st.pop_back();
        if (!t || !visited.insert(t).second) continue;

        if (t->is_constant()) {
            Term* mut_t = const_cast<Term*>(t);
            if (seen_const.insert(mut_t).second) res.extra_consts.push_back(mut_t);
            continue;
        }

        switch (t->kind()) {
            case TermKind::Application: {
                const auto* app = t->as_app();
                FunctionSymbol* fn = app->function();
                // Negative numeric constant `(- c)` counts as a conjecture constant.
                if (Theory::is_neg_constant(t)) {
                    Term* mut_t = const_cast<Term*>(t);
                    if (seen_const.insert(mut_t).second) res.extra_consts.push_back(mut_t);
                    break;
                }
                if (fn->is_defined() && fn->definition()) {
                    if (visited_defs.insert(fn).second) {
                        st.push_back(fn->definition());
                    }
                } else if (fn->is_uninterpreted() && !fn->is_constructor() &&
                           !fn->is_selector() && !fn->is_tester() && !fn->is_model_value()) {
                    if (fn->num_params() == 0) {
                        if (seen_nullary.insert(fn).second) res.nullary_consts.push_back(fn);
                    } else {
                        if (seen_uf.insert(fn).second) res.extra_funs.push_back(fn);
                    }
                }
                for (Term* p : app->parameters()) st.push_back(p);
                break;
            }
            case TermKind::Let:
                st.push_back(t->as_let()->subterm());
                for (Term* v : t->as_let()->values()) st.push_back(v);
                break;
            case TermKind::Annotated:
                st.push_back(t->as_annot()->subterm());
                break;
            case TermKind::Quantified:
                st.push_back(t->as_quant()->subformula());
                break;
            case TermKind::Lambda:
                st.push_back(t->as_lambda()->subterm());
                break;
            case TermKind::Match:
                st.push_back(t->as_match()->data_term());
                for (const auto& c : t->as_match()->cases()) st.push_back(c.body);
                break;
            default:
                break;
        }
    }

    std::sort(res.nullary_consts.begin(), res.nullary_consts.end(),
              [](const FunctionSymbol* a, const FunctionSymbol* b) { return a->id() < b->id(); });
    std::sort(res.extra_funs.begin(), res.extra_funs.end(),
              [](const FunctionSymbol* a, const FunctionSymbol* b) { return a->id() < b->id(); });
    return res;
}

void collect_grammar_nullary_terms(const SygusGrammar& g, std::vector<Term*>& out) {
    std::unordered_set<Term*> seen;
    std::unordered_set<const Term*> visited;
    std::vector<const Term*> st;
    for (const auto& nt : g.nonterminals) {
        for (const auto& rule : nt.rules) {
            if (rule.payload) st.push_back(rule.payload);
        }
    }
    while (!st.empty()) {
        const Term* t = st.back();
        st.pop_back();
        if (!t || !visited.insert(t).second) continue;
        if (t->is_application()) {
            const auto* app = t->as_app();
            FunctionSymbol* fn = app->function();
            if (app->num_params() == 0 && fn->is_uninterpreted() &&
                !fn->is_defined() && !fn->is_constructor() && !fn->is_model_value()) {
                Term* mut_t = const_cast<Term*>(t);
                if (seen.insert(mut_t).second) out.push_back(mut_t);
            }
            for (Term* p : app->parameters()) st.push_back(p);
        } else if (t->is_annotated()) {
            st.push_back(t->as_annot()->subterm());
        } else if (t->is_let()) {
            st.push_back(t->as_let()->subterm());
            for (Term* v : t->as_let()->values()) st.push_back(v);
        }
    }
    std::sort(out.begin(), out.end(),
              [](const Term* a, const Term* b) { return a->id() < b->id(); });
}

bool grammar_allows_true(const Theory& th, const SygusGrammar& g) {
    if (g.start_nt >= g.num_nonterminals()) return false;
    for (const auto& rule : g.nt(g.start_nt).rules) {
        if ((rule.kind == GrammarRule::Kind::CONSTANT ||
             rule.kind == GrammarRule::Kind::TEMPLATE_TERM) &&
            rule.arg_nts.empty() && rule.payload == th.true_term()) {
            return true;
        }
        if (rule.kind == GrammarRule::Kind::ANY_CONSTANT &&
            g.nt(g.start_nt).sort && g.nt(g.start_nt).sort->is_bool_sort()) {
            return true;
        }
    }
    return false;
}

// Returns true iff the start nonterminal has a recursive conjunction production
// `Start -> (and Start ... Start)` so that L(Start) is closed under arbitrary conjunctions
// of Start atoms (required for soundness of CegisCoreConnective).
bool has_recursive_start_and(const SygusGrammar& g) {
    if (g.start_nt >= g.num_nonterminals()) return false;
    for (const auto& rule : g.nt(g.start_nt).rules) {
        if (rule.kind != GrammarRule::Kind::OP_APP) continue;
        bool is_and = (rule.op_sym && rule.op_sym->is_intern() &&
                       rule.op_sym->name() == smtlib::AND) ||
                      rule.op_name == smtlib::AND;
        if (!is_and || rule.arg_nts.size() < 2) continue;
        bool all_start = true;
        for (NtId c : rule.arg_nts) {
            if (c != g.start_nt) {
                all_start = false;
                break;
            }
        }
        if (all_start) return true;
    }
    return false;
}

void flatten_conjuncts(Term* t, std::vector<Term*>& out) {
    if (!t) return;
    while (t->is_annotated()) t = t->as_annot()->subterm();
    if (t->is_application() && t->as_app()->function()->is_intern() &&
        t->as_app()->function()->name() == smtlib::AND) {
        for (Term* p : t->as_app()->parameters()) flatten_conjuncts(p, out);
        return;
    }
    out.push_back(t);
}

} // namespace

// =========================================================================
// SolutionFilterStrength
// =========================================================================

SolutionFilterStrength::SolutionFilterStrength(Theory& th,
                                               SygusFilterSolMode mode,
                                               std::span<Term* const> axioms,
                                               int64_t verify_timeout_ms)
    : th_(th),
      mode_(mode),
      axioms_(axioms.begin(), axioms.end()),
      verify_timeout_ms_(verify_timeout_ms) {}

void SolutionFilterStrength::add_solution(Term* solution) {
    if (!solution) return;
    if (std::find(solutions_.begin(), solutions_.end(), solution) == solutions_.end()) {
        solutions_.push_back(solution);
    }
}

LBool SolutionFilterStrength::check_sat_with(std::span<Term* const> extra_assertions) const {
    try {
        HelixSolver worker;
        worker.set_option(smtlib::PRINT_SUCCESS, false);
        worker.set_option(smtlib::PRODUCE_MODELS, false);
        worker.set_option(smtlib::STRICT_LOGIC_CHECK, false);
        if (verify_timeout_ms_ > 0) {
            worker.set_option(smtlib::TIMEOUT, verify_timeout_ms_);
        }
        bool has_q = false;
        for (Term* a : axioms_) {
            if (has_quantifier_abduct(a)) { has_q = true; break; }
        }
        if (!has_q) {
            for (Term* e : extra_assertions) {
                if (has_quantifier_abduct(e)) { has_q = true; break; }
            }
        }
        worker.set_logic(has_q ? "ALL" : "QF_ALL");

        TermTranslator tr(th_, worker.theory());
        tr.clone_declarations();
        for (Term* a : axioms_) {
            worker.assert_term(tr.translate_term(a));
        }
        for (Term* e : extra_assertions) {
            worker.assert_term(tr.translate_term(e));
        }
        return worker.check_sat();
    } catch (...) {
        return LBool::UNKNOWN;
    }
}

bool SolutionFilterStrength::should_accept(Term* candidate) const {
    if (!candidate) return false;
    if (solutions_.empty()) return true;

    for (Term* prev : solutions_) {
        if (prev == candidate) return false;
    }

    switch (mode_) {
        case SygusFilterSolMode::STRONG: {
            // Reject candidate if `axioms /\ candidate /\ ~(\/_i sol_i)` is UNSAT
            // (i.e., candidate is logically stronger than or subsumed by previous solutions).
            std::vector<Term*> extra;
            extra.reserve(solutions_.size() + 1);
            extra.push_back(candidate);
            for (Term* prev : solutions_) {
                extra.push_back(th_.mk_not(prev));
            }
            return check_sat_with(extra) == LBool::SAT;
        }
        case SygusFilterSolMode::WEAK: {
            // Reject candidate if `axioms /\ sol_i /\ ~candidate` is UNSAT for any prev sol_i
            // (i.e., candidate is logically weaker than or equivalent to some previous solution).
            Term* not_cand = th_.mk_not(candidate);
            for (Term* prev : solutions_) {
                Term* extra[2] = {prev, not_cand};
                if (check_sat_with(extra) != LBool::SAT) {
                    return false;
                }
            }
            return true;
        }
        case SygusFilterSolMode::NONE: {
            // Reject only if candidate is logically equivalent to an already-returned solution.
            for (Term* prev : solutions_) {
                Term* neq = th_.mk_not(th_.mk_eq(candidate, prev));
                Term* extra[1] = {neq};
                if (check_sat_with(extra) != LBool::SAT) {
                    return false;
                }
            }
            return true;
        }
    }
    return true;
}

// =========================================================================
// SygusAbductSolver
// =========================================================================

SygusAbductSolver::SygusAbductSolver(Theory& th, SygusAbductOptions opts)
    : th_(th),
      opts_(std::move(opts)),
      rewriter_(th, opts_.rewriter_level),
      evaluator_(th, /*default_on_unspecified_fp=*/false) {}

SygusAbductSolver::~SygusAbductSolver() = default;

void SygusAbductSolver::reset() {
    active_ = false;
    exhausted_ = false;
    using_core_connective_ = false;
    preserve_syntax_ = false;
    abduct_name_.clear();
    assertions_.clear();
    goal_ = nullptr;
    grammar_ = SygusGrammar{};
    param_to_orig_.clear();
    filter_.reset();
    core_conn_.reset();
    direct_enum_.reset();
    direct_rw_seen_per_nt_.clear();
    direct_ce_points_.clear();
    direct_obs_cache_.clear();
    direct_saw_incomplete_ = false;
    stats_ = SygusAbductStats{};
    rewriter_.set_level(opts_.rewriter_level);
    rewriter_.clear_cache();
}

bool SygusAbductSolver::is_timed_out() const noexcept {
    return opts_.timeout && opts_.timeout->is_termination_requested();
}

bool SygusAbductSolver::check_abduct(Theory& th,
                                     std::span<Term* const> assertions,
                                     Term* goal,
                                     Term* abduct,
                                     int64_t timeout_ms) {
    if (!goal || !abduct) return false;
    bool has_q = has_quantifier_abduct(goal) || has_quantifier_abduct(abduct);
    for (Term* a : assertions) {
        if (has_q) break;
        has_q = has_quantifier_abduct(a);
    }
    const std::string logic_name = has_q ? "ALL" : "QF_ALL";

    auto run_phase = [&](bool negate_goal) -> LBool {
        try {
            HelixSolver worker;
            worker.set_option(smtlib::PRINT_SUCCESS, false);
            worker.set_option(smtlib::PRODUCE_MODELS, false);
            worker.set_option(smtlib::STRICT_LOGIC_CHECK, false);
            if (timeout_ms > 0) worker.set_option(smtlib::TIMEOUT, timeout_ms);
            worker.set_logic(logic_name);

            TermTranslator tr(th, worker.theory());
            tr.clone_declarations();
            for (Term* a : assertions) worker.assert_term(tr.translate_term(a));
            worker.assert_term(tr.translate_term(abduct));
            if (negate_goal) {
                worker.assert_term(worker.theory().mk_not(tr.translate_term(goal)));
            }
            return worker.check_sat();
        } catch (...) {
            return LBool::UNKNOWN;
        }
    };

    // Phase 1: consistency (`A /\ C` SAT)
    if (run_phase(/*negate_goal=*/false) != LBool::SAT) return false;
    // Phase 2: entailment (`A /\ C /\ ~G` UNSAT)
    if (run_phase(/*negate_goal=*/true) != LBool::UNSAT) return false;
    return true;
}

LBool SygusAbductSolver::check_isolated(std::span<Term* const> extra,
                                        bool extract_ce,
                                        SamplePoint* out_ce) const {
    try {
        HelixSolver worker;
        worker.set_option(smtlib::PRINT_SUCCESS, false);
        worker.set_option(smtlib::PRODUCE_MODELS, extract_ce);
        worker.set_option(smtlib::STRICT_LOGIC_CHECK, false);
        if (opts_.verify_timeout_ms > 0) {
            worker.set_option(smtlib::TIMEOUT, opts_.verify_timeout_ms);
        }
        bool has_q = false;
        for (Term* a : assertions_) {
            if (has_quantifier_abduct(a)) { has_q = true; break; }
        }
        if (!has_q) {
            for (Term* e : extra) {
                if (has_quantifier_abduct(e)) { has_q = true; break; }
            }
        }
        worker.set_logic(has_q ? "ALL" : "QF_ALL");

        TermTranslator tr(th_, worker.theory());
        tr.clone_declarations();
        for (Term* a : assertions_) worker.assert_term(tr.translate_term(a));
        for (Term* e : extra) worker.assert_term(tr.translate_term(e));

        LBool res = worker.check_sat();
        if (res == LBool::SAT && extract_ce && out_ce && !grammar_.formal_params.empty()) {
            out_ce->clear();
            std::vector<Term*> query_terms;
            query_terms.reserve(grammar_.formal_params.size());
            bool all_mapped = true;
            for (TermVariable* fp : grammar_.formal_params) {
                auto it = param_to_orig_.find(fp);
                if (it == param_to_orig_.end() || !it->second) {
                    all_mapped = false;
                    break;
                }
                query_terms.push_back(tr.translate_term(it->second));
            }
            if (all_mapped) {
                auto vals = worker.get_value(query_terms);
                TermTranslator back(worker.theory(), th_);
                bool all_ok = (vals.size() == query_terms.size());
                for (size_t i = 0; i < vals.size() && all_ok; ++i) {
                    Term* v_src = vals[i].value ? back.translate_term(vals[i].value) : nullptr;
                    ConcreteValue cv = SygusEvaluator::from_term_static(v_src);
                    if (!cv.is_valid()) { all_ok = false; break; }
                    out_ce->push_back(std::move(cv));
                }
                if (!all_ok) out_ce->clear();
            }
        }
        return res;
    } catch (...) {
        return LBool::UNKNOWN;
    }
}

std::vector<Term*> SygusAbductSolver::extract_mbp_seed_atoms(std::span<Term* const> assertions,
                                                             Term* goal) {
    std::vector<Term*> seeds;
    std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen;
    auto push_seed = [&](Term* t) {
        if (!t || !t->sort()->real_sort()->is_bool_sort()) return;
        Term* rw = (opts_.rewriter_level != RewriteLevel::NONE) ? rewriter_.rewrite(t) : t;
        if (!rw || rw == th_.true_term() || rw == th_.false_term()) return;
        if (seen.insert(rw).second) seeds.push_back(rw);
    };

    // 1. Top-level conjuncts of goal (expanded if defined) are always high-value candidate atoms.
    Term* exp_goal = th_.has_defined_funs() ? expand_definitions(th_, goal) : goal;
    std::vector<Term*> goal_conjs;
    flatten_conjuncts(exp_goal, goal_conjs);
    for (Term* gc : goal_conjs) push_seed(gc);
    if (goal != exp_goal) push_seed(goal);

    // 2. Use mbp::generalize_model on a concrete model of `A /\ goal` to extract clean
    //    model-true implicant literals (e.g., disjuncts of `goal` that hold under M).
    try {
        HelixSolver worker;
        worker.set_option(smtlib::PRINT_SUCCESS, false);
        worker.set_option(smtlib::PRODUCE_MODELS, true);
        worker.set_option(smtlib::STRICT_LOGIC_CHECK, false);
        if (opts_.verify_timeout_ms > 0) {
            worker.set_option(smtlib::TIMEOUT, std::min<int64_t>(opts_.verify_timeout_ms, 500));
        }
        bool has_q = has_quantifier_abduct(goal);
        for (Term* a : assertions) {
            if (has_quantifier_abduct(a)) { has_q = true; break; }
        }
        worker.set_logic(has_q ? "ALL" : "QF_ALL");

        TermTranslator tr(th_, worker.theory());
        tr.clone_declarations();
        for (Term* a : assertions) worker.assert_term(tr.translate_term(a));
        Term* wgoal = tr.translate_term(exp_goal);
        worker.assert_term(wgoal);

        if (worker.check_sat() == LBool::SAT) {
            TermTranslator back(worker.theory(), th_);
            auto eval_fn = [&](Term* t) -> Term* {
                Term* wt = tr.translate_term(t);
                Term* q[1] = {wt};
                auto vals = worker.get_value(q);
                if (vals.empty() || !vals[0].value) return nullptr;
                return back.translate_term(vals[0].value);
            };
            Term* fmls[1] = {exp_goal};
            Term* gen = mbp::generalize_model(th_, eval_fn, fmls, {}, mbp::GenMode::PROJ_LOCAL, 4);
            if (gen) {
                std::vector<Term*> gen_lits;
                flatten_conjuncts(gen, gen_lits);
                for (Term* lit : gen_lits) push_seed(lit);
            }
        }
    } catch (...) {
        // Best-effort seeding; ignore failures on theories unsupported by MBP.
    }

    return seeds;
}

AbductResult SygusAbductSolver::get_abduct(std::string_view name,
                                           std::span<Term* const> assertions,
                                           Term* goal,
                                           const SygusGrammar* opt_grammar) {
    reset();
    if (!goal || !goal->sort()->real_sort()->is_bool_sort()) {
        throw SMTLIBException("get-abduct goal must be a Bool term");
    }

    active_ = true;
    abduct_name_ = std::string(name);
    assertions_.assign(assertions.begin(), assertions.end());
    goal_ = goal;

    // Pre-check: `A /\ goal` MUST be SAT for any valid abduct to exist
    // (immediately handles inconsistent axioms A and impossible goals like `false`).
    Term* g_only[1] = {goal_};
    LBool ag_sat = check_isolated(g_only, /*extract_ce=*/false, nullptr);
    if (ag_sat == LBool::UNSAT) {
        exhausted_ = true;
        return {LBool::UNSAT, abduct_name_, nullptr};
    }

    // Collect free symbols and conjecture constants from `assertions U {goal}`.
    std::vector<Term*> all_terms(assertions_.begin(), assertions_.end());
    all_terms.push_back(goal_);
    CollectedProblemSymbols ps = collect_problem_symbols(all_terms);

    bool allow_empty_conj = false;
    std::vector<Term*> mbp_seeds;
    RewriteFn norm_rw;
    if (opts_.rewriter_level != RewriteLevel::NONE) {
        norm_rw = [this](Term* t) { return rewriter_.rewrite(t); };
    }

    if (opt_grammar != nullptr) {
        grammar_ = *opt_grammar;
        if (!grammar_.start_sort() || !grammar_.start_sort()->real_sort()->is_bool_sort()) {
            throw SMTLIBException("get-abduct grammar start nonterminal must have sort Bool");
        }
        // Normalize first so any 0-ary define-fun rules expand before symbol generalization
        // and `true`/conjunction detection.
        SygusGrammarNorm::normalize(th_, grammar_, norm_rw, opts_.min_grammar);
        if (!grammar_.is_well_founded()) {
            exhausted_ = true;
            return {LBool::UNSAT, abduct_name_, nullptr};
        }
        allow_empty_conj = grammar_allows_true(th_, grammar_);

        // Generalize declared 0-ary SMT symbols appearing in user grammar into formal params.
        if (grammar_.formal_params.empty()) {
            std::vector<Term*> g_syms;
            collect_grammar_nullary_terms(grammar_, g_syms);
            if (!g_syms.empty()) {
                auto fps = grammar_.generalize_from_symbols(th_, g_syms);
                for (size_t i = 0; i < g_syms.size() && i < fps.size(); ++i) {
                    param_to_orig_[fps[i]] = g_syms[i];
                }
            }
        }
    } else {
        // Construct default abduction grammar (`use_disj = false` by default).
        allow_empty_conj = true;
        std::vector<TermVariable*> fps;
        fps.reserve(ps.nullary_consts.size());
        for (FunctionSymbol* fs : ps.nullary_consts) {
            std::string nm(fs->name());
            TermVariable* tv = th_.create_fresh_term_variable("__abd_" + nm, fs->return_sort()->real_sort());
            fps.push_back(tv);
            param_to_orig_[tv] = th_.term(fs);
        }

        GrammarConsOptions gopts;
        gopts.mode = GrammarConsMode::SIMPLE;
        gopts.use_disj = opts_.use_disj;
        gopts.include_ite = opts_.use_disj;
        gopts.add_bv_special_consts = true;
        gopts.extra_funs = ps.extra_funs;
        if (opts_.add_const_grammar) {
            gopts.extra_terms = ps.extra_consts;
        }
        grammar_ = SygusGrammarCons::mk_default_grammar(th_, th_.bool_sort(), fps, gopts);
        SygusGrammarNorm::normalize(th_, grammar_, norm_rw, opts_.min_grammar);
        if (!grammar_.is_well_founded()) {
            exhausted_ = true;
            return {LBool::UNSAT, abduct_name_, nullptr};
        }

        if (opts_.use_mbp_seeds) {
            mbp_seeds = extract_mbp_seed_atoms(assertions_, goal_);
        }
    }

    filter_ = std::make_unique<SolutionFilterStrength>(
        th_, opts_.filter_mode, assertions_, opts_.verify_timeout_ms);

    preserve_syntax_ = (opt_grammar != nullptr);
    using_core_connective_ = has_recursive_start_and(grammar_);
    stats_.used_core_connective = using_core_connective_;

    if (using_core_connective_) {
        CoreConnectiveOptions copts;
        copts.allow_empty_conj = allow_empty_conj;
        copts.prune_supersets_of_blocked = (opts_.filter_mode == SygusFilterSolMode::STRONG);
        copts.use_core_minimize = true;
        copts.min_grammar = opts_.min_grammar;
        copts.preserve_syntax = preserve_syntax_;
        copts.rewriter_level = opts_.rewriter_level;
        copts.max_size = opts_.max_size;
        copts.max_candidates = opts_.max_candidates;
        copts.verify_timeout_ms = opts_.verify_timeout_ms;
        copts.timeout = opts_.timeout;

        core_conn_ = std::make_unique<CegisCoreConnective>(th_, std::move(copts));
        core_conn_->init(grammar_, param_to_orig_, assertions_, goal_, nullptr, mbp_seeds);
        core_conn_->set_accept_filter([this](Term* cand) -> bool {
            if (!filter_->should_accept(cand)) {
                ++stats_.strength_filtered;
                return false;
            }
            return true;
        });
    } else {
        // Fallback: direct single-predicate CEGIS enumeration for user grammars without
        // recursive start `and`.
        EnumOptions eopts;
        eopts.max_size = opts_.max_size;
        eopts.enable_symmetry_breaking = true;
        eopts.enum_any_const_holes = false;
        eopts.any_const_per_size_budget = 6;
        if (opts_.rewriter_level != RewriteLevel::NONE) {
            if (preserve_syntax_) {
                // Keep raw grammar syntax; deduplicate rewrite-equivalent subterms via filter key.
                direct_rw_seen_per_nt_.assign(grammar_.num_nonterminals(), {});
                eopts.filter = [this](NtId nt, Term* cand) -> bool {
                    if (nt >= direct_rw_seen_per_nt_.size()) return true;
                    Term* rw = rewriter_.rewrite(cand);
                    Term* key = rw ? rw : cand;
                    return direct_rw_seen_per_nt_[nt].insert(key).second;
                };
            } else {
                eopts.rewriter = [this](Term* t) { return rewriter_.rewrite(t); };
            }
        }
        direct_enum_ = std::make_unique<SygusEnumerator>(th_, grammar_, std::move(eopts));
        direct_ce_points_.set_params(grammar_.formal_params);
        direct_obs_cache_.clear();
    }

    return get_abduct_next();
}

AbductResult SygusAbductSolver::get_abduct_next() {
    if (!active_ || exhausted_) {
        return {LBool::UNSAT, abduct_name_, nullptr};
    }

    AbductResult res{LBool::UNKNOWN, abduct_name_, nullptr};

    if (using_core_connective_ && core_conn_) {
        auto [st, sol] = core_conn_->next_solution();
        stats_.candidates_checked = core_conn_->stats().atoms_enumerated;
        if (st == LBool::SAT && sol != nullptr) {
            if (opts_.check_abducts &&
                !check_abduct(th_, assertions_, goal_, sol, opts_.verify_timeout_ms)) {
                throw SMTLIBException("Internal error: produced abduct failed verification");
            }
            filter_->add_solution(sol);
            ++stats_.abducts_produced;
            return {LBool::SAT, abduct_name_, sol};
        }
        if (st == LBool::UNSAT) exhausted_ = true;
        return {st, abduct_name_, nullptr};
    }

    res = next_direct_cegis();
    if (res.status == LBool::SAT && res.abduct != nullptr) {
        if (opts_.check_abducts &&
            !check_abduct(th_, assertions_, goal_, res.abduct, opts_.verify_timeout_ms)) {
            throw SMTLIBException("Internal error: produced abduct failed verification");
        }
        filter_->add_solution(res.abduct);
        ++stats_.abducts_produced;
    } else if (res.status == LBool::UNSAT) {
        exhausted_ = true;
    }
    return res;
}

AbductResult SygusAbductSolver::next_direct_cegis() {
    if (!direct_enum_) return {LBool::UNSAT, abduct_name_, nullptr};

    uint64_t budget = 0;
    Term* not_goal = th_.mk_not(goal_);

    while (!direct_enum_->is_exhausted() && !is_timed_out()) {
        if (opts_.max_candidates > 0 && budget >= opts_.max_candidates) {
            direct_saw_incomplete_ = true;
            return {LBool::UNKNOWN, abduct_name_, nullptr};
        }
        Term* cand_var = direct_enum_->next();
        if (!cand_var) break;
        ++budget;
        ++stats_.candidates_checked;

        // Concrete counterexample pre-filter: every accumulated CE point is a model of `A /\ ~G`,
        // so any valid abduct MUST evaluate to `false` on every CE point!
        bool fails_ce = false;
        for (size_t p = 0; p < direct_ce_points_.size(); ++p) {
            ConcreteValue v = evaluator_.eval_point(cand_var, direct_ce_points_, p);
            if (v.is_bool() && v.as_bool()) {
                fails_ce = true;
                break;
            }
        }
        if (fails_ce) {
            ++stats_.ce_prefilter_rejected;
            continue;
        }

        Term* cand_orig = param_to_orig_.empty()
                              ? cand_var
                              : substitute_term(th_, cand_var, param_to_orig_);
        Term* key_orig = (opts_.rewriter_level != RewriteLevel::NONE)
                             ? rewriter_.rewrite(cand_orig)
                             : cand_orig;
        if (key_orig == th_.false_term()) continue;

        // 1. Check entailment: `A /\ cand /\ ~G` must be UNSAT.
        Term* entail_extra[2] = {cand_orig, not_goal};
        SamplePoint ce;
        LBool er = check_isolated(entail_extra, /*extract_ce=*/true, &ce);
        if (er == LBool::SAT) {
            if (!ce.empty() && ce.size() == grammar_.formal_params.size()) {
                direct_ce_points_.add_point(std::move(ce));
            }
            continue;
        }
        if (er == LBool::UNKNOWN) {
            direct_saw_incomplete_ = true;
            continue;
        }

        // 2. Check consistency: `A /\ cand` must be SAT.
        Term* cons_extra[1] = {cand_orig};
        LBool cr = check_isolated(cons_extra, /*extract_ce=*/false, nullptr);
        if (cr != LBool::SAT) {
            if (cr == LBool::UNKNOWN) direct_saw_incomplete_ = true;
            continue;
        }

        // 3. Apply strength filter (`STRONG` / `WEAK` / `NONE`).
        if (filter_ && !filter_->should_accept(cand_orig)) {
            ++stats_.strength_filtered;
            continue;
        }

        return {LBool::SAT, abduct_name_, cand_orig};
    }

    if (is_timed_out() || direct_saw_incomplete_ || opts_.max_size > 0 ||
        !direct_enum_->is_exhausted()) {
        return {LBool::UNKNOWN, abduct_name_, nullptr};
    }
    return {LBool::UNSAT, abduct_name_, nullptr};
}

} // namespace helix::sygus

// Helix C API: goals, end-to-end tactics, apply_results, probes, and
// tactic-backed solvers (Helix_mk_solver_from_tactic).

#include "api/api_context.hpp"
#include "logic/term_utils.hpp"
#include "model/mbp/lra_qe.hpp"
#include "theory/fp/fp_rewriter.hpp"

#include <algorithm>
#include <chrono>
#include <cmath>
#include <sstream>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <vector>

namespace {

using namespace helix;
using namespace helix::api;

Term* strip_annot(Term* t) {
    while (t && t->is_annotated()) t = t->as_annot()->subterm();
    return t;
}

void flatten_and(Term* t, std::vector<Term*>& out) {
    Term* s = strip_annot(t);
    if (s->is_application() && !s->as_app()->function()->is_uninterpreted() &&
        s->as_app()->function()->name() == smtlib::AND) {
        for (Term* p : s->as_app()->parameters()) flatten_and(p, out);
        return;
    }
    out.push_back(t);
}

goal_ref* clone_goal(context* ctx, const goal_ref& src) {
    auto* g = new goal_ref(*ctx);
    g->formulas = src.formulas;
    g->models = src.models;
    g->unsat_cores = src.unsat_cores;
    g->proofs = src.proofs;
    g->depth = src.depth;
    g->precision = src.precision;
    g->inconsistent = src.inconsistent;
    g->mc = src.mc;
    if (src.base_model) g->set_base_model(src.base_model);
    return g;
}

// ---------------------------------------------------------------------------
// Goal statistics / probes
// ---------------------------------------------------------------------------

struct GoalMetrics {
    unsigned num_exprs = 0;
    unsigned num_consts = 0;
    unsigned num_bool_consts = 0;
    unsigned num_arith_consts = 0;
    unsigned num_bv_consts = 0;
    bool has_quant = false;
    bool has_array = false;
    bool has_dt = false;
    bool has_uf = false;
    bool has_int = false;
    bool has_real = false;
    bool has_bv = false;
    bool has_fp = false;
    bool has_nonlin = false;
    bool has_non_bool = false;
};

GoalMetrics analyze_goal(const goal_ref& g) {
    GoalMetrics m;
    std::unordered_set<const Term*> vis;
    std::unordered_set<FunctionSymbol*> consts;
    std::vector<const Term*> st(g.formulas.begin(), g.formulas.end());
    auto inspect_sort = [&](auto&& self, const Sort* s) -> void {
        if (!s) return;
        const Sort* rs = s->real_sort();
        if (rs->is_array_sort()) {
            m.has_array = true;
            m.has_non_bool = true;
            for (const Sort* arg : rs->args()) self(self, arg);
        }
        else if (rs->is_datatype_sort()) { m.has_dt = true; m.has_non_bool = true; }
        else if (rs->is_int_sort()) { m.has_int = true; m.has_non_bool = true; }
        else if (rs->is_real_sort()) { m.has_real = true; m.has_non_bool = true; }
        else if (rs->is_bitvec_sort()) { m.has_bv = true; m.has_non_bool = true; }
        else if (rs->is_fp_sort() || rs->is_rm_sort()) { m.has_fp = true; m.has_non_bool = true; }
        else if (!rs->is_bool_sort()) { m.has_uf = true; m.has_non_bool = true; }
    };
    while (!st.empty()) {
        const Term* t = st.back();
        st.pop_back();
        if (!t || !vis.insert(t).second) continue;
        ++m.num_exprs;
        inspect_sort(inspect_sort, t->sort());
        switch (t->kind()) {
            case TermKind::Application: {
                const auto* app = t->as_app();
                FunctionSymbol* fn = app->function();
                if (fn->is_uninterpreted()) {
                    if (app->num_params() == 0) {
                        if (consts.insert(fn).second) {
                            ++m.num_consts;
                            const Sort* rs = fn->return_sort()->real_sort();
                            if (rs->is_bool_sort()) ++m.num_bool_consts;
                            else if (rs->is_numeric_sort()) ++m.num_arith_consts;
                            else if (rs->is_bitvec_sort()) ++m.num_bv_consts;
                        }
                    } else {
                        m.has_uf = true;
                    }
                } else {
                    std::string_view n = fn->name();
                    if (fn->is_intern() && n == smtlib::TO_FP && app->num_params() == 2 &&
                        app->param(1)->sort()->real_sort()->is_numeric_sort()) {
                        Rational tmp;
                        if (fp::eval_const_rational(app->param(1), tmp)) {
                            st.push_back(app->param(0));
                            break;
                        }
                    }
                    if (n == smtlib::MUL || n == smtlib::DIV || n == smtlib::MOD || n == smtlib::DIVIDE) {
                        int non_const = 0;
                        for (Term* p : app->parameters()) {
                            Term* sp = strip_annot(p);
                            if (!sp->is_constant()) ++non_const;
                        }
                        if ((n == smtlib::MUL && non_const >= 2) ||
                            ((n == smtlib::DIV || n == smtlib::MOD || n == smtlib::DIVIDE) &&
                             app->num_params() >= 2 && !strip_annot(app->param(1))->is_constant())) {
                            m.has_nonlin = true;
                        }
                    }
                    if (fn->is_defined() && fn->definition()) {
                        st.push_back(fn->definition());
                    }
                }
                for (Term* p : app->parameters()) st.push_back(p);
                break;
            }
            case TermKind::Quantified:
                m.has_quant = true;
                for (TermVariable* v : t->as_quant()->variables()) inspect_sort(inspect_sort, v->sort());
                st.push_back(t->as_quant()->subformula());
                break;
            case TermKind::Lambda:
                m.has_array = true;
                m.has_non_bool = true;
                for (TermVariable* v : t->as_lambda()->variables()) inspect_sort(inspect_sort, v->sort());
                st.push_back(t->as_lambda()->subterm());
                break;
            case TermKind::Let:
                for (Term* v : t->as_let()->values()) st.push_back(v);
                st.push_back(t->as_let()->subterm());
                break;
            case TermKind::Annotated:
                st.push_back(t->as_annot()->subterm());
                break;
            case TermKind::Match:
                m.has_dt = true;
                m.has_non_bool = true;
                st.push_back(t->as_match()->data_term());
                for (const auto& c : t->as_match()->cases()) st.push_back(c.body);
                break;
            case TermKind::Constant:
            case TermKind::Variable:
                break;
        }
    }
    return m;
}

struct NamedDesc {
    const char* name;
    const char* descr;
};

const NamedDesc kProbes[] = {
    {"memory", "amount of used memory in megabytes"},
    {"depth", "depth of the input goal"},
    {"size", "number of assertions in the given goal"},
    {"num-exprs", "number of expressions/terms in the given goal"},
    {"num-consts", "number of non-Boolean and Boolean uninterpreted constants in the goal"},
    {"num-bool-consts", "number of Boolean uninterpreted constants in the goal"},
    {"num-arith-consts", "number of arithmetic uninterpreted constants in the goal"},
    {"num-bv-consts", "number of bit-vector uninterpreted constants in the goal"},
    {"is-propositional", "true if the goal is in propositional logic"},
    {"is-qfbv", "true if the goal is in QF_BV"},
    {"is-qflia", "true if the goal is in QF_LIA"},
    {"is-qflra", "true if the goal is in QF_LRA"},
    {"is-qflira", "true if the goal is in QF_LIRA"},
    {"is-qfuf", "true if the goal is in QF_UF"},
    {"is-qfnia", "true if the goal is in QF_NIA"},
    {"is-qfnra", "true if the goal is in QF_NRA"},
    {"is-qfaufbv", "true if the goal is in QF_AUFBV"},
    {"is-qfauflia", "true if the goal is in QF_AUFLIA"},
    {"is-qffp", "true if the goal is in QF_FP"},
    {"is-qfbvfp", "true if the goal is in QF_BVFP"},
    {"has-quantifiers", "true if the goal contains quantifiers"},
    {"has-arrays", "true if the goal contains arrays"},
    {"has-datatypes", "true if the goal contains algebraic datatypes"},
    {"has-fp", "true if the goal contains floating-point expressions"},
    {"produce-proofs", "true if proof generation is enabled for the goal"},
    {"produce-model", "true if model generation is enabled for the goal"},
    {"produce-unsat-cores", "true if unsat-core generation is enabled for the goal"},
};

const NamedDesc* find_probe_desc(const std::string& name) {
    for (const auto& p : kProbes) {
        if (name == p.name) return &p;
    }
    return nullptr;
}

double eval_probe(const probe_node& p, const goal_ref& g) {
    switch (p.kind) {
        case probe_node::kind_t::Const: return p.value;
        case probe_node::kind_t::Lt: return eval_probe(*p.children[0], g) < eval_probe(*p.children[1], g) ? 1.0 : 0.0;
        case probe_node::kind_t::Gt: return eval_probe(*p.children[0], g) > eval_probe(*p.children[1], g) ? 1.0 : 0.0;
        case probe_node::kind_t::Le: return eval_probe(*p.children[0], g) <= eval_probe(*p.children[1], g) ? 1.0 : 0.0;
        case probe_node::kind_t::Ge: return eval_probe(*p.children[0], g) >= eval_probe(*p.children[1], g) ? 1.0 : 0.0;
        case probe_node::kind_t::Eq: return eval_probe(*p.children[0], g) == eval_probe(*p.children[1], g) ? 1.0 : 0.0;
        case probe_node::kind_t::And:
            return (eval_probe(*p.children[0], g) != 0.0 && eval_probe(*p.children[1], g) != 0.0) ? 1.0 : 0.0;
        case probe_node::kind_t::Or:
            return (eval_probe(*p.children[0], g) != 0.0 || eval_probe(*p.children[1], g) != 0.0) ? 1.0 : 0.0;
        case probe_node::kind_t::Not:
            return eval_probe(*p.children[0], g) == 0.0 ? 1.0 : 0.0;
        case probe_node::kind_t::Named: {
            const std::string& n = p.name;
            if (n == "memory") return 0.0;
            if (n == "depth") return static_cast<double>(g.depth);
            if (n == "size") return static_cast<double>(g.formulas.size());
            if (n == "produce-proofs") return g.proofs ? 1.0 : 0.0;
            if (n == "produce-model") return g.models ? 1.0 : 0.0;
            if (n == "produce-unsat-cores") return g.unsat_cores ? 1.0 : 0.0;
            GoalMetrics m = analyze_goal(g);
            if (n == "num-exprs") return static_cast<double>(m.num_exprs);
            if (n == "num-consts") return static_cast<double>(m.num_consts);
            if (n == "num-bool-consts") return static_cast<double>(m.num_bool_consts);
            if (n == "num-arith-consts") return static_cast<double>(m.num_arith_consts);
            if (n == "num-bv-consts") return static_cast<double>(m.num_bv_consts);
            if (n == "has-quantifiers") return m.has_quant ? 1.0 : 0.0;
            if (n == "has-arrays") return m.has_array ? 1.0 : 0.0;
            if (n == "has-datatypes") return m.has_dt ? 1.0 : 0.0;
            if (n == "has-fp") return m.has_fp ? 1.0 : 0.0;
            if (n == "is-propositional") return (!m.has_quant && !m.has_non_bool && !m.has_uf) ? 1.0 : 0.0;
            if (n == "is-qfbv") return (!m.has_quant && !m.has_int && !m.has_real && !m.has_array && !m.has_dt && !m.has_uf && !m.has_fp) ? 1.0 : 0.0;
            if (n == "is-qflia") return (!m.has_quant && !m.has_real && !m.has_bv && !m.has_array && !m.has_dt && !m.has_uf && !m.has_fp && !m.has_nonlin) ? 1.0 : 0.0;
            if (n == "is-qflra") return (!m.has_quant && !m.has_int && !m.has_bv && !m.has_array && !m.has_dt && !m.has_uf && !m.has_fp && !m.has_nonlin) ? 1.0 : 0.0;
            if (n == "is-qflira") return (!m.has_quant && !m.has_bv && !m.has_array && !m.has_dt && !m.has_uf && !m.has_fp && !m.has_nonlin) ? 1.0 : 0.0;
            if (n == "is-qfuf") return (!m.has_quant && !m.has_int && !m.has_real && !m.has_bv && !m.has_array && !m.has_dt && !m.has_fp) ? 1.0 : 0.0;
            if (n == "is-qfnia") return (!m.has_quant && !m.has_real && !m.has_bv && !m.has_array && !m.has_dt && !m.has_uf && !m.has_fp) ? 1.0 : 0.0;
            if (n == "is-qfnra") return (!m.has_quant && !m.has_int && !m.has_bv && !m.has_array && !m.has_dt && !m.has_uf && !m.has_fp) ? 1.0 : 0.0;
            if (n == "is-qfaufbv") return (!m.has_quant && !m.has_int && !m.has_real && !m.has_dt && !m.has_fp) ? 1.0 : 0.0;
            if (n == "is-qfauflia") return (!m.has_quant && !m.has_real && !m.has_bv && !m.has_dt && !m.has_fp && !m.has_nonlin) ? 1.0 : 0.0;
            if (n == "is-qffp") return (!m.has_quant && !m.has_int && !m.has_real && !m.has_bv && !m.has_array && !m.has_dt && !m.has_uf) ? 1.0 : 0.0;
            if (n == "is-qfbvfp") return (!m.has_quant && !m.has_int && !m.has_real && !m.has_array && !m.has_dt && !m.has_uf) ? 1.0 : 0.0;
            return 0.0;
        }
    }
    return 0.0;
}

// ---------------------------------------------------------------------------
// Tactics registry (end-to-end solving & control tactics)
// ---------------------------------------------------------------------------

const NamedDesc kTactics[] = {
    {"skip", "do nothing tactic"},
    {"fail", "always fail tactic"},
    {"fail-if-undecided", "fail if goal is undecided"},
    {"qe", "eliminate linear real arithmetic quantifiers"},
    {"smt", "apply the general Helix SMT solver"},
    {"sat", "decide the goal using Helix"},
    {"default", "default Helix strategy"},
    {"qfbv", "decide QF_BV goals"},
    {"qflia", "decide QF_LIA goals"},
    {"qflra", "decide QF_LRA goals"},
    {"qfuf", "decide QF_UF goals"},
    {"qfnia", "decide QF_NIA goals"},
    {"qfnra", "decide QF_NRA goals"},
    {"qfauflia", "decide QF_AUFLIA goals"},
    {"qfaufbv", "decide QF_AUFBV goals"},
    {"qffp", "decide QF_FP goals"},
    {"qfbvfp", "decide QF_BVFP goals"},
    {"lia", "decide LIA goals"},
    {"lra", "decide LRA goals"},
    {"auflia", "decide AUFLIA goals"},
    {"ufbv", "decide UFBV goals"},
};

const NamedDesc* find_tactic_desc(const std::string& name) {
    for (const auto& t : kTactics) {
        if (name == t.name) return &t;
    }
    return nullptr;
}

// ---------------------------------------------------------------------------
// Tactic execution engine
// ---------------------------------------------------------------------------

struct TacticExec {
    context* ctx;
    std::chrono::steady_clock::time_point deadline;
    bool has_deadline = false;
    param_entries active_params;

    bool timed_out() const {
        return has_deadline && std::chrono::steady_clock::now() >= deadline;
    }
    unsigned remaining_ms() const {
        if (!has_deadline) return 0;
        auto now = std::chrono::steady_clock::now();
        if (now >= deadline) return 1;
        auto d = std::chrono::duration_cast<std::chrono::milliseconds>(deadline - now).count();
        return static_cast<unsigned>(std::max<int64_t>(1, d));
    }
};

struct TacticOut {
    bool ok = true;
    std::string err;
    std::vector<goal_ref*> subgoals; // held refs when user_rc
};

void release_goals(context* ctx, std::vector<goal_ref*>& gs) {
    for (goal_ref* g : gs) ctx->release(g);
    gs.clear();
}

void push_goal(context* ctx, std::vector<goal_ref*>& dst, goal_ref* g) {
    ctx->hold(g);
    dst.push_back(g);
}

// Runs a fresh HelixSolver on `g`'s formulas under `logic_name` (empty => ALL).
TacticOut solve_goal_with_logic(TacticExec& ex, const goal_ref& g, const std::string& logic_name) {
    TacticOut out;
    if (ex.timed_out()) { out.ok = false; out.err = "tactic timeout"; return out; }
    context* ctx = ex.ctx;
    if (g.inconsistent) {
        goal_ref* ng = clone_goal(ctx, g);
        push_goal(ctx, out.subgoals, ng);
        return out;
    }
    if (g.formulas.empty()) {
        goal_ref* ng = clone_goal(ctx, g);
        ng->depth = g.depth + 1;
        push_goal(ctx, out.subgoals, ng);
        return out;
    }
    solver_ref* sr = ctx->mk_solver(logic_name);
    ctx->hold(sr);
    struct Guard { context* c; solver_ref* s; ~Guard() { c->release(s); } } guard{ctx, sr};
    if (ex.has_deadline) {
        sr->solver->set_option(smtlib::TIMEOUT, static_cast<int64_t>(ex.remaining_ms()));
    }
    for (const auto& [k, v] : ex.active_params) {
        ctx->apply_param_val(*sr->solver, k, v);
    }
    for (Term* f : g.formulas) {
        ensure_rec_axioms(ctx, sr, f);
        sr->solver->assert_term(ctx_to_solver_term(ctx, sr, f));
    }
    LBool res = sr->solver->check_sat();
    if (res == LBool::UNSAT) {
        goal_ref* ng = clone_goal(ctx, g);
        ng->formulas.clear();
        ng->formulas.push_back(ctx->theory().false_term());
        ng->inconsistent = true;
        ng->depth = g.depth + 1;
        push_goal(ctx, out.subgoals, ng);
        return out;
    }
    if (res == LBool::SAT) {
        goal_ref* ng = clone_goal(ctx, g);
        ng->formulas.clear();
        ng->inconsistent = false;
        ng->depth = g.depth + 1;
        if (g.models) {
            model_ref* m = snapshot_model(ctx, *sr->solver, sr->owns_solver);
            ng->set_base_model(m);
        }
        push_goal(ctx, out.subgoals, ng);
        return out;
    }
    // UNKNOWN: leave goal undecided.
    goal_ref* ng = clone_goal(ctx, g);
    ng->depth = g.depth + 1;
    push_goal(ctx, out.subgoals, ng);
    return out;
}

// Applies a named end-to-end or control tactic to a single goal.
TacticOut run_named_tactic(TacticExec& ex, const std::string& name, const goal_ref& g) {
    TacticOut out;
    if (ex.timed_out()) { out.ok = false; out.err = "tactic timeout"; return out; }
    context* ctx = ex.ctx;

    if (name == "skip") {
        push_goal(ctx, out.subgoals, clone_goal(ctx, g));
        return out;
    }
    if (name == "fail") {
        out.ok = false;
        out.err = "tactic failed";
        return out;
    }
    if (name == "fail-if-undecided") {
        bool decided = g.inconsistent || g.formulas.empty();
        if (!decided) {
            out.ok = false;
            out.err = "goal is undecided";
            return out;
        }
        push_goal(ctx, out.subgoals, clone_goal(ctx, g));
        return out;
    }
    if (g.inconsistent) {
        push_goal(ctx, out.subgoals, clone_goal(ctx, g));
        return out;
    }

    if (name == "qe") {
        goal_ref* ng = clone_goal(ctx, g);
        ng->formulas.clear();
        ng->inconsistent = false;
        ng->depth = g.depth + 1;
        for (Term* f : g.formulas) {
            bool changed = false;
            Term* qf = mbp::eliminate_lra_quantifiers(ctx->theory(), f, changed);
            ng->add(qf);
            if (ng->inconsistent) break;
        }
        push_goal(ctx, out.subgoals, ng);
        return out;
    }

    // End-to-end deciding tactics: map name -> logic.
    if (name == "smt" || name == "sat" || name == "default") return solve_goal_with_logic(ex, g, "");
    if (name == "qfbv") return solve_goal_with_logic(ex, g, "QF_BV");
    if (name == "qflia") return solve_goal_with_logic(ex, g, "QF_LIA");
    if (name == "qflra") return solve_goal_with_logic(ex, g, "QF_LRA");
    if (name == "qfuf") return solve_goal_with_logic(ex, g, "QF_UF");
    if (name == "qfnia") return solve_goal_with_logic(ex, g, "QF_NIA");
    if (name == "qfnra") return solve_goal_with_logic(ex, g, "QF_NRA");
    if (name == "qfauflia") return solve_goal_with_logic(ex, g, "QF_AUFLIA");
    if (name == "qfaufbv") return solve_goal_with_logic(ex, g, "QF_AUFBV");
    if (name == "qffp") return solve_goal_with_logic(ex, g, "QF_FP");
    if (name == "qfbvfp") return solve_goal_with_logic(ex, g, "QF_BVFP");
    if (name == "lia") return solve_goal_with_logic(ex, g, "LIA");
    if (name == "lra") return solve_goal_with_logic(ex, g, "LRA");
    if (name == "auflia") return solve_goal_with_logic(ex, g, "AUFLIA");
    if (name == "ufbv") return solve_goal_with_logic(ex, g, "UFBV");

    out.ok = false;
    out.err = "unknown tactic '" + name + "'";
    return out;
}

TacticOut run_tactic(TacticExec& ex, const tactic_node& t, const goal_ref& g) {
    if (ex.timed_out()) {
        TacticOut out;
        out.ok = false;
        out.err = "tactic timeout";
        return out;
    }
    context* ctx = ex.ctx;
    switch (t.kind) {
        case tactic_node::kind_t::Named:
            return run_named_tactic(ex, t.name, g);
        case tactic_node::kind_t::OrElse:
        case tactic_node::kind_t::ParOr: {
            std::string last_err = "tactic failed";
            for (const auto& ch : t.children) {
                TacticOut r = run_tactic(ex, *ch, g);
                if (r.ok) return r;
                last_err = r.err;
            }
            TacticOut out;
            out.ok = false;
            out.err = last_err;
            return out;
        }
        case tactic_node::kind_t::TryFor: {
            TacticExec sub = ex;
            auto lim = std::chrono::steady_clock::now() + std::chrono::milliseconds(t.num);
            if (!sub.has_deadline || lim < sub.deadline) {
                sub.deadline = lim;
                sub.has_deadline = true;
            }
            return run_tactic(sub, *t.children[0], g);
        }
        case tactic_node::kind_t::When: {
            if (eval_probe(*t.probe, g) != 0.0) return run_tactic(ex, *t.children[0], g);
            TacticOut out;
            push_goal(ctx, out.subgoals, clone_goal(ctx, g));
            return out;
        }
        case tactic_node::kind_t::Cond: {
            if (eval_probe(*t.probe, g) != 0.0) return run_tactic(ex, *t.children[0], g);
            return run_tactic(ex, *t.children[1], g);
        }
        case tactic_node::kind_t::FailIf: {
            if (eval_probe(*t.probe, g) != 0.0) {
                TacticOut out;
                out.ok = false;
                out.err = "fail-if probe evaluated to true";
                return out;
            }
            TacticOut out;
            push_goal(ctx, out.subgoals, clone_goal(ctx, g));
            return out;
        }
        case tactic_node::kind_t::UsingParams: {
            TacticExec sub = ex;
            for (const auto& kv : t.params) {
                bool replaced = false;
                for (auto& existing : sub.active_params) {
                    if (existing.first == kv.first) { existing.second = kv.second; replaced = true; break; }
                }
                if (!replaced) sub.active_params.push_back(kv);
            }
            return run_tactic(sub, *t.children[0], g);
        }
    }
    TacticOut out;
    out.ok = false;
    out.err = "invalid tactic";
    return out;
}

void copy_solver_options(const HelixSolver& src, HelixSolver& dst) {
    static const char* const kOpts[] = {
        smtlib::PRODUCE_MODELS, smtlib::PRODUCE_PROOFS, smtlib::PRODUCE_UNSAT_CORES,
        smtlib::PRODUCE_UNSAT_ASSUMPTIONS, smtlib::PRODUCE_INTERPOLANTS,
        smtlib::PRODUCE_ASSERTIONS, smtlib::TIMEOUT, smtlib::REPRODUCIBLE_RESOURCE_LIMIT,
        smtlib::RANDOM_SEED, smtlib::MODEL_CHECK_MODE, smtlib::PROOF_CHECK_MODE,
    };
    const OptionMap& so = src.options();
    for (const char* k : kOpts) {
        if (so.has_option(k)) dst.set_option(k, so.get(k));
    }
}

std::vector<Term*> get_ctx_assertions(context* ctx, solver_ref* sr) {
    std::vector<Term*> out;
    if (sr->owns_solver) {
        translator tr(sr->solver->theory(), ctx->theory());
        for (Term* a : sr->solver->get_assertions()) out.push_back(tr.translate_term(a));
    } else {
        out = sr->solver->get_assertions();
    }
    return out;
}

} // namespace

// =========================================================================
// Lifecycle methods and transform-then-solve solver hooks
// =========================================================================

namespace helix::api {

goal_ref::~goal_ref() {
    if (base_model) ctx().release(base_model);
}

void goal_ref::add(Term* f) {
    if (!f || inconsistent) return;
    Theory& th = ctx().theory();
    std::vector<Term*> conj;
    flatten_and(f, conj);
    for (Term* c : conj) {
        Term* s = strip_annot(c);
        if (s == th.true_term()) continue;
        if (s == th.false_term()) {
            formulas.clear();
            formulas.push_back(th.false_term());
            inconsistent = true;
            return;
        }
        formulas.push_back(c);
    }
}

void goal_ref::set_base_model(model_ref* m) {
    if (base_model == m) return;
    if (m) ctx().hold(m);
    if (base_model) ctx().release(base_model);
    base_model = m;
}

apply_result_ref::~apply_result_ref() {
    for (goal_ref* g : subgoals) ctx().release(g);
}

void pp_solver_reset_results(solver_ref* sr) {
    if (!sr) return;
    sr->pp_last.reset();
    if (sr->pp_model) {
        sr->ctx().release(sr->pp_model);
        sr->pp_model = nullptr;
    }
    sr->pp_mc.clear();
    sr->pp_core.clear();
    sr->pp_result = HELIX_L_UNDEF;
    sr->pp_reason.clear();
    sr->pp_epoch = 0;
}

Helix_lbool pp_solver_check(context* ctx, solver_ref* sr, const std::vector<Term*>& assumptions) {
    pp_solver_reset_results(sr);
    sr->pp_epoch = sr->model_epoch;

    auto* g = new goal_ref(*ctx);
    ctx->hold(g);
    struct GGuard { context* c; goal_ref* g; ~GGuard() { c->release(g); } } gguard{ctx, g};
    g->models = sr->solver->options().produce_models();
    g->unsat_cores = sr->solver->options().produce_unsat_cores();
    g->proofs = sr->solver->options().produce_proofs();

    std::vector<Term*> asserts = get_ctx_assertions(ctx, sr);
    for (Term* a : asserts) g->add(a);
    for (Term* a : assumptions) g->add(a);

    TacticExec ex;
    ex.ctx = ctx;
    if (sr->solver->options().timeout_ms() > 0) {
        ex.has_deadline = true;
        ex.deadline = std::chrono::steady_clock::now() +
                      std::chrono::milliseconds(sr->solver->options().timeout_ms());
    }

    if ((g->unsat_cores && !sr->tracked_assertions.empty()) || g->proofs) {
        solver_ref* tmp = ctx->mk_solver(sr->logic_name);
        ctx->hold(tmp);
        struct TGuard { context* c; solver_ref* s; ~TGuard() { c->release(s); } } tguard{ctx, tmp};
        copy_solver_options(*sr->solver, *tmp->solver);
        for (Term* f : asserts) {
            ensure_rec_axioms(ctx, tmp, f);
            tmp->solver->assert_term(ctx_to_solver_term(ctx, tmp, f));
        }
        LBool r;
        if (!assumptions.empty()) {
            std::vector<Term*> sa;
            sa.reserve(assumptions.size());
            for (Term* a : assumptions) {
                ensure_rec_axioms(ctx, tmp, a);
                sa.push_back(ctx_to_solver_term(ctx, tmp, a));
            }
            r = tmp->solver->check_sat_assuming(sa);
        } else {
            r = tmp->solver->check_sat();
        }
        if (r == LBool::SAT) {
            model_ref* m = snapshot_model(ctx, *tmp->solver, tmp->owns_solver);
            ctx->hold(m);
            sr->pp_model = m;
            sr->pp_result = HELIX_L_TRUE;
        } else if (r == LBool::UNSAT) {
            sr->pp_result = HELIX_L_FALSE;
        } else {
            sr->pp_result = HELIX_L_UNDEF;
        }
        sr->pp_last = ctx->detach_solver(tmp);
        return sr->pp_result;
    }

    TacticOut res = run_tactic(ex, *sr->pp_tactic, *g);
    if (!res.ok) {
        sr->pp_result = HELIX_L_UNDEF;
        sr->pp_reason = res.err;
        return HELIX_L_UNDEF;
    }
    struct RGuard { context* c; std::vector<goal_ref*>& gs; ~RGuard() { release_goals(c, gs); } } rguard{ctx, res.subgoals};

    // Fast path: all subgoals already inconsistent.
    bool all_unsat = true;
    for (goal_ref* sg : res.subgoals) {
        if (!sg->inconsistent) { all_unsat = false; break; }
    }
    if (all_unsat) {
        sr->pp_result = HELIX_L_FALSE;
        sr->pp_core = assumptions;
        return HELIX_L_FALSE;
    }

    // Fast path: a subgoal was already decided SAT.
    for (goal_ref* sg : res.subgoals) {
        if (!sg->inconsistent && sg->formulas.empty()) {
            model_ref* m = convert_model(ctx, sg->base_model, sg->mc);
            ctx->hold(m);
            sr->pp_model = m;
            sr->pp_mc = sg->mc;
            sr->pp_result = HELIX_L_TRUE;
            return HELIX_L_TRUE;
        }
    }

    // Fallback: solve any undecided subgoals (e.g. from `skip`) with fresh HelixSolvers.
    bool saw_unknown = false;
    std::string unk_reason;
    for (goal_ref* sg : res.subgoals) {
        if (sg->inconsistent) continue;
        solver_ref* tmp = ctx->mk_solver(sr->logic_name);
        ctx->hold(tmp);
        struct TGuard { context* c; solver_ref* s; ~TGuard() { c->release(s); } } tguard{ctx, tmp};
        copy_solver_options(*sr->solver, *tmp->solver);
        if (ex.has_deadline) {
            tmp->solver->set_option(smtlib::TIMEOUT, static_cast<int64_t>(ex.remaining_ms()));
        }
        for (Term* f : sg->formulas) {
            ensure_rec_axioms(ctx, tmp, f);
            tmp->solver->assert_term(ctx_to_solver_term(ctx, tmp, f));
        }
        LBool r = tmp->solver->check_sat();
        if (r == LBool::SAT) {
            model_ref* raw_m = snapshot_model(ctx, *tmp->solver, tmp->owns_solver);
            model_ref* conv = convert_model(ctx, raw_m, sg->mc);
            if (ctx->user_ref_count()) { raw_m->inc_ref(); raw_m->dec_ref(); }
            ctx->hold(conv);
            sr->pp_model = conv;
            sr->pp_mc = sg->mc;
            sr->pp_last = ctx->detach_solver(tmp);
            sr->pp_result = HELIX_L_TRUE;
            return HELIX_L_TRUE;
        }
        if (r == LBool::UNSAT) {
            if (res.subgoals.size() == 1) {
                sr->pp_last = ctx->detach_solver(tmp);
            }
            continue;
        }
        saw_unknown = true;
        if (res.subgoals.size() == 1) {
            sr->pp_last = ctx->detach_solver(tmp);
        }
    }

    if (saw_unknown) {
        sr->pp_result = HELIX_L_UNDEF;
        sr->pp_reason = unk_reason.empty() ? "incomplete" : unk_reason;
        return HELIX_L_UNDEF;
    }
    sr->pp_result = HELIX_L_FALSE;
    if (sr->pp_core.empty()) sr->pp_core = assumptions;
    return HELIX_L_FALSE;
}

} // namespace helix::api

extern "C" {

// =========================================================================
// Goals
// =========================================================================

Helix_goal HELIX_API Helix_mk_goal(Helix_context c, bool models, bool unsat_cores, bool proofs) {
    HELIX_RESET_ERR_RET(c, nullptr);
    HELIX_API_TRY
        auto* g = new goal_ref(*to_ctx(c));
        g->models = models;
        g->unsat_cores = unsat_cores;
        g->proofs = proofs;
        return of_goal(g);
    HELIX_API_CATCH(c, nullptr)
}

void HELIX_API Helix_goal_inc_ref(Helix_context, Helix_goal g) {
    if (g) to_goal(g)->inc_ref();
}

void HELIX_API Helix_goal_dec_ref(Helix_context, Helix_goal g) {
    if (g) to_goal(g)->dec_ref();
}

Helix_goal_prec HELIX_API Helix_goal_precision(Helix_context c, Helix_goal g) {
    HELIX_RESET_ERR_RET(c, HELIX_GOAL_PRECISE);
    return g ? to_goal(g)->precision : HELIX_GOAL_PRECISE;
}

void HELIX_API Helix_goal_assert(Helix_context c, Helix_goal g, Helix_ast a) {
    HELIX_RESET_ERR(c);
    if (!g) { to_ctx(c)->set_error(HELIX_INVALID_ARG, "null goal"); return; }
    HELIX_API_TRY
        Term* t = get_term(c, a);
        if (!t) return;
        if (!t->sort()->is_bool_sort()) {
            to_ctx(c)->set_error(HELIX_SORT_ERROR, "goal assertion must have sort Bool");
            return;
        }
        to_goal(g)->add(t);
    HELIX_API_CATCH_VOID(c)
}

bool HELIX_API Helix_goal_inconsistent(Helix_context c, Helix_goal g) {
    HELIX_RESET_ERR_RET(c, false);
    return g ? to_goal(g)->inconsistent : false;
}

unsigned HELIX_API Helix_goal_depth(Helix_context c, Helix_goal g) {
    HELIX_RESET_ERR_RET(c, 0);
    return g ? to_goal(g)->depth : 0;
}

void HELIX_API Helix_goal_reset(Helix_context c, Helix_goal g) {
    HELIX_RESET_ERR(c);
    if (!g) return;
    auto* gr = to_goal(g);
    gr->formulas.clear();
    gr->inconsistent = false;
    gr->depth = 0;
    gr->precision = HELIX_GOAL_PRECISE;
    gr->mc.clear();
    gr->set_base_model(nullptr);
}

unsigned HELIX_API Helix_goal_size(Helix_context c, Helix_goal g) {
    HELIX_RESET_ERR_RET(c, 0);
    return g ? static_cast<unsigned>(to_goal(g)->formulas.size()) : 0;
}

Helix_ast HELIX_API Helix_goal_formula(Helix_context c, Helix_goal g, unsigned idx) {
    HELIX_RESET_ERR_RET(c, nullptr);
    if (!g || idx >= to_goal(g)->formulas.size()) {
        to_ctx(c)->set_error(HELIX_IOB, "goal formula index out of bounds");
        return nullptr;
    }
    HELIX_API_TRY
        return of_ast_ref(to_ctx(c)->wrap_term(to_goal(g)->formulas[idx]));
    HELIX_API_CATCH(c, nullptr)
}

unsigned HELIX_API Helix_goal_num_exprs(Helix_context c, Helix_goal g) {
    HELIX_RESET_ERR_RET(c, 0);
    if (!g) return 0;
    HELIX_API_TRY
        return analyze_goal(*to_goal(g)).num_exprs;
    HELIX_API_CATCH(c, 0)
}

bool HELIX_API Helix_goal_is_decided_sat(Helix_context c, Helix_goal g) {
    HELIX_RESET_ERR_RET(c, false);
    if (!g) return false;
    auto* gr = to_goal(g);
    return !gr->inconsistent && gr->formulas.empty() &&
           (gr->precision == HELIX_GOAL_PRECISE || gr->precision == HELIX_GOAL_UNDER);
}

bool HELIX_API Helix_goal_is_decided_unsat(Helix_context c, Helix_goal g) {
    HELIX_RESET_ERR_RET(c, false);
    if (!g) return false;
    auto* gr = to_goal(g);
    return gr->inconsistent &&
           (gr->precision == HELIX_GOAL_PRECISE || gr->precision == HELIX_GOAL_OVER);
}

Helix_goal HELIX_API Helix_goal_translate(Helix_context source, Helix_goal g, Helix_context target) {
    HELIX_RESET_ERR_RET(target, nullptr);
    if (!source || !g) {
        to_ctx(target)->set_error(HELIX_INVALID_ARG, "null source context or goal");
        return nullptr;
    }
    HELIX_API_TRY
        auto* src_ctx = to_ctx(source);
        auto* dst_ctx = to_ctx(target);
        auto* sg = to_goal(g);
        auto* dg = new goal_ref(*dst_ctx);
        dg->models = sg->models;
        dg->unsat_cores = sg->unsat_cores;
        dg->proofs = sg->proofs;
        dg->depth = sg->depth;
        dg->precision = sg->precision;
        dg->inconsistent = sg->inconsistent;
        if (source == target) {
            dg->formulas = sg->formulas;
            dg->mc = sg->mc;
            if (sg->base_model) dg->set_base_model(sg->base_model);
        } else {
            translator tr(src_ctx->theory(), dst_ctx->theory());
            src_ctx->copy_rec_defs_to(*dst_ctx, tr);
            for (Term* f : sg->formulas) dg->formulas.push_back(tr.translate_term(f));
            for (const auto& [fn, def] : sg->mc) {
                dg->mc.emplace_back(tr.translate_fun(fn), tr.translate_term(def));
            }
            if (sg->base_model) {
                Helix_model tm = Helix_model_translate(source, of_model(sg->base_model), target);
                if (tm) dg->set_base_model(to_model(tm));
            }
        }
        return of_goal(dg);
    HELIX_API_CATCH(target, nullptr)
}

Helix_model HELIX_API Helix_goal_convert_model(Helix_context c, Helix_goal g, Helix_model m) {
    HELIX_RESET_ERR_RET(c, nullptr);
    if (!g) { to_ctx(c)->set_error(HELIX_INVALID_ARG, "null goal"); return nullptr; }
    HELIX_API_TRY
        auto* ctx = to_ctx(c);
        auto* gr = to_goal(g);
        if (!m && !gr->base_model && !(gr->formulas.empty() && !gr->inconsistent)) {
            ctx->set_error(HELIX_INVALID_USAGE, "goal has no model to extract");
            return nullptr;
        }
        if (m && gr->base_model) {
            model_ref* merged = copy_model(ctx, *to_model(m));
            merge_model_into(ctx, *merged, *gr->base_model);
            apply_model_converter(ctx, *merged, gr->mc);
            return of_model(merged);
        }
        const model_ref* base = m ? to_model(m) : gr->base_model;
        return of_model(convert_model(ctx, base, gr->mc));
    HELIX_API_CATCH(c, nullptr)
}

Helix_string HELIX_API Helix_goal_to_string(Helix_context c, Helix_goal g) {
    HELIX_RESET_ERR_RET(c, "");
    if (!g) return "";
    HELIX_API_TRY
        auto* ctx = to_ctx(c);
        auto* gr = to_goal(g);
        std::ostringstream os;
        os << "(goal";
        for (Term* f : gr->formulas) os << "\n  " << ctx->format_term(f);
        os << "\n  :precision ";
        switch (gr->precision) {
            case HELIX_GOAL_PRECISE: os << "precise"; break;
            case HELIX_GOAL_UNDER: os << "under"; break;
            case HELIX_GOAL_OVER: os << "over"; break;
            case HELIX_GOAL_UNDER_OVER: os << "under-over"; break;
        }
        os << " :depth " << gr->depth << ")";
        return ctx->mk_external_string(os.str());
    HELIX_API_CATCH(c, "")
}

Helix_string HELIX_API Helix_goal_to_dimacs_string(Helix_context c, Helix_goal g, bool include_names) {
    HELIX_RESET_ERR_RET(c, "");
    if (!g) { to_ctx(c)->set_error(HELIX_INVALID_ARG, "null goal"); return ""; }
    HELIX_API_TRY
        auto* ctx = to_ctx(c);
        return ctx->mk_external_string(formulas_to_dimacs(ctx, to_goal(g)->formulas, include_names));
    HELIX_API_CATCH(c, "")
}

// =========================================================================
// Apply results
// =========================================================================

void HELIX_API Helix_apply_result_inc_ref(Helix_context, Helix_apply_result r) {
    if (r) to_ar(r)->inc_ref();
}

void HELIX_API Helix_apply_result_dec_ref(Helix_context, Helix_apply_result r) {
    if (r) to_ar(r)->dec_ref();
}

unsigned HELIX_API Helix_apply_result_get_num_subgoals(Helix_context c, Helix_apply_result r) {
    HELIX_RESET_ERR_RET(c, 0);
    return r ? static_cast<unsigned>(to_ar(r)->subgoals.size()) : 0;
}

Helix_goal HELIX_API Helix_apply_result_get_subgoal(Helix_context c, Helix_apply_result r, unsigned i) {
    HELIX_RESET_ERR_RET(c, nullptr);
    if (!r || i >= to_ar(r)->subgoals.size()) {
        to_ctx(c)->set_error(HELIX_IOB, "apply_result subgoal index out of bounds");
        return nullptr;
    }
    return of_goal(to_ar(r)->subgoals[i]);
}

Helix_string HELIX_API Helix_apply_result_to_string(Helix_context c, Helix_apply_result r) {
    HELIX_RESET_ERR_RET(c, "");
    if (!r) return "";
    HELIX_API_TRY
        std::ostringstream os;
        os << "(goals";
        for (goal_ref* g : to_ar(r)->subgoals) {
            os << "\n" << Helix_goal_to_string(c, of_goal(g));
        }
        os << "\n)";
        return to_ctx(c)->mk_external_string(os.str());
    HELIX_API_CATCH(c, "")
}

// =========================================================================
// Tactics
// =========================================================================

static Helix_tactic mk_named_tactic(Helix_context c, const std::string& name) {
    auto n = std::make_shared<tactic_node>();
    n->kind = tactic_node::kind_t::Named;
    n->name = name;
    return of_tactic(new tactic_ref(*to_ctx(c), std::move(n)));
}

Helix_tactic HELIX_API Helix_mk_tactic(Helix_context c, Helix_string name) {
    HELIX_RESET_ERR_RET(c, nullptr);
    if (!name || !find_tactic_desc(name)) {
        to_ctx(c)->set_error(HELIX_INVALID_ARG, std::string("unknown tactic: ") + (name ? name : "<null>"));
        return nullptr;
    }
    HELIX_API_TRY
        return mk_named_tactic(c, name);
    HELIX_API_CATCH(c, nullptr)
}

void HELIX_API Helix_tactic_inc_ref(Helix_context, Helix_tactic t) {
    if (t) to_tactic(t)->inc_ref();
}

void HELIX_API Helix_tactic_dec_ref(Helix_context, Helix_tactic t) {
    if (t) to_tactic(t)->dec_ref();
}

Helix_tactic HELIX_API Helix_tactic_or_else(Helix_context c, Helix_tactic t1, Helix_tactic t2) {
    HELIX_RESET_ERR_RET(c, nullptr);
    if (!t1 || !t2) { to_ctx(c)->set_error(HELIX_INVALID_ARG, "null tactic"); return nullptr; }
    HELIX_API_TRY
        auto n = std::make_shared<tactic_node>();
        n->kind = tactic_node::kind_t::OrElse;
        n->children = {to_tactic(t1)->node, to_tactic(t2)->node};
        return of_tactic(new tactic_ref(*to_ctx(c), std::move(n)));
    HELIX_API_CATCH(c, nullptr)
}

Helix_tactic HELIX_API Helix_tactic_par_or(Helix_context c, unsigned num, Helix_tactic const ts[]) {
    HELIX_RESET_ERR_RET(c, nullptr);
    if (num == 0 || !ts) { to_ctx(c)->set_error(HELIX_INVALID_ARG, "par_or requires at least one tactic"); return nullptr; }
    HELIX_API_TRY
        auto n = std::make_shared<tactic_node>();
        n->kind = tactic_node::kind_t::ParOr;
        for (unsigned i = 0; i < num; ++i) {
            if (!ts[i]) { to_ctx(c)->set_error(HELIX_INVALID_ARG, "null tactic in par_or"); return nullptr; }
            n->children.push_back(to_tactic(ts[i])->node);
        }
        return of_tactic(new tactic_ref(*to_ctx(c), std::move(n)));
    HELIX_API_CATCH(c, nullptr)
}

Helix_tactic HELIX_API Helix_tactic_try_for(Helix_context c, Helix_tactic t, unsigned ms) {
    HELIX_RESET_ERR_RET(c, nullptr);
    if (!t) { to_ctx(c)->set_error(HELIX_INVALID_ARG, "null tactic"); return nullptr; }
    HELIX_API_TRY
        auto n = std::make_shared<tactic_node>();
        n->kind = tactic_node::kind_t::TryFor;
        n->num = ms;
        n->children = {to_tactic(t)->node};
        return of_tactic(new tactic_ref(*to_ctx(c), std::move(n)));
    HELIX_API_CATCH(c, nullptr)
}

Helix_tactic HELIX_API Helix_tactic_when(Helix_context c, Helix_probe p, Helix_tactic t) {
    HELIX_RESET_ERR_RET(c, nullptr);
    if (!p || !t) { to_ctx(c)->set_error(HELIX_INVALID_ARG, "null probe or tactic"); return nullptr; }
    HELIX_API_TRY
        auto n = std::make_shared<tactic_node>();
        n->kind = tactic_node::kind_t::When;
        n->probe = to_probe(p)->node;
        n->children = {to_tactic(t)->node};
        return of_tactic(new tactic_ref(*to_ctx(c), std::move(n)));
    HELIX_API_CATCH(c, nullptr)
}

Helix_tactic HELIX_API Helix_tactic_cond(Helix_context c, Helix_probe p, Helix_tactic t1, Helix_tactic t2) {
    HELIX_RESET_ERR_RET(c, nullptr);
    if (!p || !t1 || !t2) { to_ctx(c)->set_error(HELIX_INVALID_ARG, "null probe or tactic"); return nullptr; }
    HELIX_API_TRY
        auto n = std::make_shared<tactic_node>();
        n->kind = tactic_node::kind_t::Cond;
        n->probe = to_probe(p)->node;
        n->children = {to_tactic(t1)->node, to_tactic(t2)->node};
        return of_tactic(new tactic_ref(*to_ctx(c), std::move(n)));
    HELIX_API_CATCH(c, nullptr)
}

Helix_tactic HELIX_API Helix_tactic_skip(Helix_context c) {
    HELIX_RESET_ERR_RET(c, nullptr);
    HELIX_API_TRY return mk_named_tactic(c, "skip"); HELIX_API_CATCH(c, nullptr)
}

Helix_tactic HELIX_API Helix_tactic_fail(Helix_context c) {
    HELIX_RESET_ERR_RET(c, nullptr);
    HELIX_API_TRY return mk_named_tactic(c, "fail"); HELIX_API_CATCH(c, nullptr)
}

Helix_tactic HELIX_API Helix_tactic_fail_if(Helix_context c, Helix_probe p) {
    HELIX_RESET_ERR_RET(c, nullptr);
    if (!p) { to_ctx(c)->set_error(HELIX_INVALID_ARG, "null probe"); return nullptr; }
    HELIX_API_TRY
        auto n = std::make_shared<tactic_node>();
        n->kind = tactic_node::kind_t::FailIf;
        n->probe = to_probe(p)->node;
        return of_tactic(new tactic_ref(*to_ctx(c), std::move(n)));
    HELIX_API_CATCH(c, nullptr)
}

Helix_tactic HELIX_API Helix_tactic_fail_if_not_decided(Helix_context c) {
    HELIX_RESET_ERR_RET(c, nullptr);
    HELIX_API_TRY return mk_named_tactic(c, "fail-if-undecided"); HELIX_API_CATCH(c, nullptr)
}

Helix_tactic HELIX_API Helix_tactic_using_params(Helix_context c, Helix_tactic t, Helix_params p) {
    HELIX_RESET_ERR_RET(c, nullptr);
    if (!t || !p) { to_ctx(c)->set_error(HELIX_INVALID_ARG, "null tactic or params"); return nullptr; }
    HELIX_API_TRY
        auto n = std::make_shared<tactic_node>();
        n->kind = tactic_node::kind_t::UsingParams;
        n->children = {to_tactic(t)->node};
        n->params = to_params(p)->entries;
        return of_tactic(new tactic_ref(*to_ctx(c), std::move(n)));
    HELIX_API_CATCH(c, nullptr)
}

Helix_string HELIX_API Helix_tactic_get_help(Helix_context c, Helix_tactic t) {
    HELIX_RESET_ERR_RET(c, "");
    if (!t) { to_ctx(c)->set_error(HELIX_INVALID_ARG, "null tactic"); return ""; }
    HELIX_API_TRY
        auto* ctx = to_ctx(c);
        const auto& node = *to_tactic(t)->node;
        std::ostringstream os;
        if (node.kind == tactic_node::kind_t::Named) {
            if (const auto* d = find_tactic_desc(node.name)) os << d->name << ": " << d->descr << "\n";
        } else {
            os << "compound tactic\n";
        }
        param_descrs_ref* pd = mk_simplify_param_descrs(ctx);
        for (const auto& e : pd->entries) os << "  :" << e.name << " - " << e.doc << "\n";
        if (ctx->user_ref_count()) { pd->inc_ref(); pd->dec_ref(); }
        return ctx->mk_external_string(os.str());
    HELIX_API_CATCH(c, "")
}

Helix_param_descrs HELIX_API Helix_tactic_get_param_descrs(Helix_context c, Helix_tactic t) {
    HELIX_RESET_ERR_RET(c, nullptr);
    if (!t) { to_ctx(c)->set_error(HELIX_INVALID_ARG, "null tactic"); return nullptr; }
    HELIX_API_TRY
        auto* ctx = to_ctx(c);
        const auto& node = *to_tactic(t)->node;
        if (node.kind == tactic_node::kind_t::Named &&
            (node.name == "smt" || node.name == "sat" || node.name == "default" ||
             node.name == "qfbv" || node.name == "qflia" || node.name == "qflra" ||
             node.name == "qfuf" || node.name == "qfnia" || node.name == "qfnra" ||
             node.name == "qfauflia" || node.name == "qfaufbv" || node.name == "lia" ||
             node.name == "lra" || node.name == "auflia" || node.name == "ufbv")) {
            return of_pd(mk_solver_param_descrs(ctx));
        }
        return of_pd(mk_simplify_param_descrs(ctx));
    HELIX_API_CATCH(c, nullptr)
}

Helix_string HELIX_API Helix_tactic_get_descr(Helix_context c, Helix_string name) {
    HELIX_RESET_ERR_RET(c, "");
    if (!name) { to_ctx(c)->set_error(HELIX_INVALID_ARG, "null tactic name"); return ""; }
    const auto* d = find_tactic_desc(name);
    if (!d) { to_ctx(c)->set_error(HELIX_INVALID_ARG, std::string("unknown tactic: ") + name); return ""; }
    return d->descr;
}

unsigned HELIX_API Helix_get_num_tactics(Helix_context c) {
    HELIX_RESET_ERR_RET(c, 0);
    return static_cast<unsigned>(std::size(kTactics));
}

Helix_string HELIX_API Helix_get_tactic_name(Helix_context c, unsigned i) {
    HELIX_RESET_ERR_RET(c, "");
    if (i >= std::size(kTactics)) {
        to_ctx(c)->set_error(HELIX_IOB, "tactic index out of bounds");
        return "";
    }
    return kTactics[i].name;
}

Helix_apply_result HELIX_API Helix_tactic_apply(Helix_context c, Helix_tactic t, Helix_goal g) {
    return Helix_tactic_apply_ex(c, t, g, nullptr);
}

Helix_apply_result HELIX_API Helix_tactic_apply_ex(Helix_context c, Helix_tactic t, Helix_goal g, Helix_params p) {
    HELIX_RESET_ERR_RET(c, nullptr);
    if (!t || !g) { to_ctx(c)->set_error(HELIX_INVALID_ARG, "null tactic or goal"); return nullptr; }
    HELIX_API_TRY
        auto* ctx = to_ctx(c);
        TacticExec ex;
        ex.ctx = ctx;
        if (p) ex.active_params = to_params(p)->entries;
        TacticOut res = run_tactic(ex, *to_tactic(t)->node, *to_goal(g));
        if (!res.ok) {
            ctx->set_error(HELIX_EXCEPTION, res.err.empty() ? "tactic failed" : res.err);
            return nullptr;
        }
        auto* ar = new apply_result_ref(*ctx);
        ar->subgoals = std::move(res.subgoals); // ownership of held refs transfers to apply_result_ref
        return of_ar(ar);
    HELIX_API_CATCH(c, nullptr)
}

Helix_solver HELIX_API Helix_mk_solver_from_tactic(Helix_context c, Helix_tactic t) {
    HELIX_RESET_ERR_RET(c, nullptr);
    if (!t) { to_ctx(c)->set_error(HELIX_INVALID_ARG, "null tactic"); return nullptr; }
    HELIX_API_TRY
        solver_ref* sr = to_ctx(c)->mk_solver("");
        sr->pp_tactic = to_tactic(t)->node;
        return of_solver(sr);
    HELIX_API_CATCH(c, nullptr)
}

// =========================================================================
// Probes
// =========================================================================

Helix_probe HELIX_API Helix_mk_probe(Helix_context c, Helix_string name) {
    HELIX_RESET_ERR_RET(c, nullptr);
    if (!name || !find_probe_desc(name)) {
        to_ctx(c)->set_error(HELIX_INVALID_ARG, std::string("unknown probe: ") + (name ? name : "<null>"));
        return nullptr;
    }
    HELIX_API_TRY
        auto n = std::make_shared<probe_node>();
        n->kind = probe_node::kind_t::Named;
        n->name = name;
        return of_probe(new probe_ref(*to_ctx(c), std::move(n)));
    HELIX_API_CATCH(c, nullptr)
}

void HELIX_API Helix_probe_inc_ref(Helix_context, Helix_probe p) {
    if (p) to_probe(p)->inc_ref();
}

void HELIX_API Helix_probe_dec_ref(Helix_context, Helix_probe p) {
    if (p) to_probe(p)->dec_ref();
}

Helix_probe HELIX_API Helix_probe_const(Helix_context c, double val) {
    HELIX_RESET_ERR_RET(c, nullptr);
    HELIX_API_TRY
        auto n = std::make_shared<probe_node>();
        n->kind = probe_node::kind_t::Const;
        n->value = val;
        return of_probe(new probe_ref(*to_ctx(c), std::move(n)));
    HELIX_API_CATCH(c, nullptr)
}

static Helix_probe mk_bin_probe(Helix_context c, probe_node::kind_t k, Helix_probe p1, Helix_probe p2) {
    HELIX_RESET_ERR_RET(c, nullptr);
    if (!p1 || !p2) { to_ctx(c)->set_error(HELIX_INVALID_ARG, "null probe"); return nullptr; }
    HELIX_API_TRY
        auto n = std::make_shared<probe_node>();
        n->kind = k;
        n->children = {to_probe(p1)->node, to_probe(p2)->node};
        return of_probe(new probe_ref(*to_ctx(c), std::move(n)));
    HELIX_API_CATCH(c, nullptr)
}

Helix_probe HELIX_API Helix_probe_lt(Helix_context c, Helix_probe p1, Helix_probe p2) {
    return mk_bin_probe(c, probe_node::kind_t::Lt, p1, p2);
}
Helix_probe HELIX_API Helix_probe_gt(Helix_context c, Helix_probe p1, Helix_probe p2) {
    return mk_bin_probe(c, probe_node::kind_t::Gt, p1, p2);
}
Helix_probe HELIX_API Helix_probe_le(Helix_context c, Helix_probe p1, Helix_probe p2) {
    return mk_bin_probe(c, probe_node::kind_t::Le, p1, p2);
}
Helix_probe HELIX_API Helix_probe_ge(Helix_context c, Helix_probe p1, Helix_probe p2) {
    return mk_bin_probe(c, probe_node::kind_t::Ge, p1, p2);
}
Helix_probe HELIX_API Helix_probe_eq(Helix_context c, Helix_probe p1, Helix_probe p2) {
    return mk_bin_probe(c, probe_node::kind_t::Eq, p1, p2);
}
Helix_probe HELIX_API Helix_probe_and(Helix_context c, Helix_probe p1, Helix_probe p2) {
    return mk_bin_probe(c, probe_node::kind_t::And, p1, p2);
}
Helix_probe HELIX_API Helix_probe_or(Helix_context c, Helix_probe p1, Helix_probe p2) {
    return mk_bin_probe(c, probe_node::kind_t::Or, p1, p2);
}

Helix_probe HELIX_API Helix_probe_not(Helix_context c, Helix_probe p) {
    HELIX_RESET_ERR_RET(c, nullptr);
    if (!p) { to_ctx(c)->set_error(HELIX_INVALID_ARG, "null probe"); return nullptr; }
    HELIX_API_TRY
        auto n = std::make_shared<probe_node>();
        n->kind = probe_node::kind_t::Not;
        n->children = {to_probe(p)->node};
        return of_probe(new probe_ref(*to_ctx(c), std::move(n)));
    HELIX_API_CATCH(c, nullptr)
}

double HELIX_API Helix_probe_apply(Helix_context c, Helix_probe p, Helix_goal g) {
    HELIX_RESET_ERR_RET(c, 0.0);
    if (!p || !g) { to_ctx(c)->set_error(HELIX_INVALID_ARG, "null probe or goal"); return 0.0; }
    HELIX_API_TRY
        return eval_probe(*to_probe(p)->node, *to_goal(g));
    HELIX_API_CATCH(c, 0.0)
}

unsigned HELIX_API Helix_get_num_probes(Helix_context c) {
    HELIX_RESET_ERR_RET(c, 0);
    return static_cast<unsigned>(std::size(kProbes));
}

Helix_string HELIX_API Helix_get_probe_name(Helix_context c, unsigned i) {
    HELIX_RESET_ERR_RET(c, "");
    if (i >= std::size(kProbes)) {
        to_ctx(c)->set_error(HELIX_IOB, "probe index out of bounds");
        return "";
    }
    return kProbes[i].name;
}

Helix_string HELIX_API Helix_probe_get_descr(Helix_context c, Helix_string name) {
    HELIX_RESET_ERR_RET(c, "");
    if (!name) { to_ctx(c)->set_error(HELIX_INVALID_ARG, "null probe name"); return ""; }
    const auto* d = find_probe_desc(name);
    if (!d) { to_ctx(c)->set_error(HELIX_INVALID_ARG, std::string("unknown probe: ") + name); return ""; }
    return d->descr;
}

} // extern "C"

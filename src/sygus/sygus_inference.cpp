#include "sygus/sygus_inference.hpp"

#include "logic/exceptions.hpp"
#include "logic/smtlib_constants.hpp"
#include "logic/term_utils.hpp"
#include "sygus/sygus_single_inv.hpp"
#include "sygus/sygus_solver.hpp"
#include "sygus/sygus_verifier.hpp"
#include "util/logger.hpp"

#include <algorithm>
#include <unordered_map>
#include <unordered_set>

namespace helix::sygus {

namespace {

bool is_supported_sygus_sort(Sort* s) {
    if (!s) return false;
    Sort* rs = s->real_sort();
    if (rs->is_bool_sort() || rs->is_int_sort() || rs->is_real_sort() ||
        rs->is_bitvec_sort() || rs->is_string_sort() || rs->is_fp_sort() ||
        rs->is_rm_sort() || rs->is_datatype_sort()) {
        return true;
    }
    if (rs->is_array_sort() && rs->args().size() == 2) {
        return is_supported_sygus_sort(rs->args()[0]) &&
               is_supported_sygus_sort(rs->args()[1]);
    }
    return false;
}

struct InferenceAnalysis {
    bool applicable = false;
    std::vector<FunctionSymbol*> uf_funs;        // Free non-nullary UFs (num_params > 0)
    std::vector<FunctionSymbol*> nullary_consts; // Free 0-ary uninterpreted constants
    std::vector<Term*> expanded_assertions;
};

InferenceAnalysis analyze_inference_problem(Theory& th,
                                            std::span<Term* const> assertions,
                                            const SygusInferenceOptions& opts) {
    InferenceAnalysis res;
    if (opts.mode == SygusInferenceMode::OFF || assertions.empty()) return res;

    res.expanded_assertions.reserve(assertions.size());
    for (Term* a : assertions) {
        if (!a || !a->sort()->real_sort()->is_bool_sort()) return res;
        Term* t = strip_annotations(formula_unlet(a));
        if (th.has_defined_funs()) t = expand_definitions(th, t);
        res.expanded_assertions.push_back(t);
    }

    std::unordered_set<FunctionSymbol*> seen_uf;
    std::unordered_set<FunctionSymbol*> seen_nullary;
    bool has_quantified_uf = false;
    bool has_unsupported = false;

    std::function<void(const Term*, bool, std::unordered_set<const Term*>&)> scan =
        [&](const Term* t, bool in_quant, std::unordered_set<const Term*>& vis) {
            if (!t || has_unsupported) return;
            if (!vis.insert(t).second) return;
            switch (t->kind()) {
                case TermKind::Constant:
                case TermKind::Variable:
                    return;
                case TermKind::Annotated:
                    scan(t->as_annot()->subterm(), in_quant, vis);
                    return;
                case TermKind::Lambda:
                case TermKind::Match:
                    has_unsupported = true;
                    return;
                case TermKind::Let: {
                    const auto* lt = t->as_let();
                    for (Term* v : lt->values()) scan(v, in_quant, vis);
                    scan(lt->subterm(), in_quant, vis);
                    return;
                }
                case TermKind::Quantified: {
                    std::unordered_set<const Term*> qvis;
                    scan(t->as_quant()->subformula(), /*in_quant=*/true, qvis);
                    return;
                }
                case TermKind::Application: {
                    const auto* app = t->as_app();
                    FunctionSymbol* fn = app->function();
                    if (fn->is_uninterpreted() && !fn->is_defined() && !fn->is_constructor() &&
                        !fn->is_selector() && !fn->is_tester() && !fn->is_model_value()) {
                        if (fn->num_params() > 0) {
                            if (in_quant) has_quantified_uf = true;
                            if (seen_uf.insert(fn).second) res.uf_funs.push_back(fn);
                        } else {
                            if (seen_nullary.insert(fn).second) res.nullary_consts.push_back(fn);
                        }
                    }
                    for (Term* p : app->parameters()) scan(p, in_quant, vis);
                    return;
                }
            }
        };

    for (Term* a : res.expanded_assertions) {
        std::unordered_set<const Term*> vis;
        scan(a, /*in_quant=*/false, vis);
        if (has_unsupported) return res;
    }

    if (res.uf_funs.empty() || !has_quantified_uf) return res;
    if (res.uf_funs.size() > opts.max_synth_funs) return res;
    if (res.nullary_consts.size() > opts.max_nullary_consts) return res;

    // Sort deterministically by symbol id and verify unique lookup + supported sorts.
    auto by_id = [](const FunctionSymbol* a, const FunctionSymbol* b) { return a->id() < b->id(); };
    std::sort(res.uf_funs.begin(), res.uf_funs.end(), by_id);
    std::sort(res.nullary_consts.begin(), res.nullary_consts.end(), by_id);

    auto check_fn = [&](FunctionSymbol* fn) -> bool {
        if (th.lookup_declared_fun(fn->name()) != fn) return false;
        if (!is_supported_sygus_sort(fn->return_sort())) return false;
        for (Sort* ps : fn->param_sorts()) {
            if (!is_supported_sygus_sort(ps)) return false;
        }
        return true;
    };
    for (FunctionSymbol* fn : res.uf_funs) {
        if (!check_fn(fn)) return res;
    }
    for (FunctionSymbol* fn : res.nullary_consts) {
        if (!check_fn(fn)) return res;
    }

    res.applicable = true;
    return res;
}

// Flattens top-level conjunctions and peels outer universal quantifiers (`forall` and
// `(not (exists ...))`) into sort-merged canonical universal variables so separate
// universal assertions like `(forall ((x Int)) P(x))` and `(forall ((y Int)) Q(y))`
// share the same universal variable `u_0` (exposing single-invocation structure and
// keeping the counterexample space minimal).
void peel_assertion_to_constraints(
    Theory& th,
    Term* assertion,
    std::unordered_map<Sort*, std::vector<TermVariable*>>& canon_vars_by_sort,
    std::vector<TermVariable*>& all_canon_vars,
    std::vector<Term*>& out_constraints) {
    if (!assertion) return;
    Term* t = strip_annotations(assertion);

    // Split top-level `and`.
    if (t->is_application() && t->as_app()->function()->is_intern() &&
        t->as_app()->function()->name() == smtlib::AND) {
        for (Term* p : t->as_app()->parameters()) {
            peel_assertion_to_constraints(th, p, canon_vars_by_sort, all_canon_vars, out_constraints);
        }
        return;
    }

    // Peel contiguous outer universal quantifier blocks (including `(not (exists ...))`).
    std::vector<TermVariable*> peeled_vars;
    Term* body = t;
    while (true) {
        body = strip_annotations(body);
        if (body->is_quantified() && body->as_quant()->is_forall()) {
            const auto* q = body->as_quant();
            for (TermVariable* v : q->variables()) peeled_vars.push_back(v);
            body = q->subformula();
            continue;
        }
        if (body->is_application() && body->as_app()->function()->is_intern() &&
            body->as_app()->function()->name() == smtlib::NOT &&
            body->as_app()->num_params() == 1) {
            Term* inner = strip_annotations(body->as_app()->param(0));
            if (inner->is_quantified() && inner->as_quant()->is_exists()) {
                const auto* q = inner->as_quant();
                for (TermVariable* v : q->variables()) peeled_vars.push_back(v);
                body = th.mk_not(q->subformula());
                continue;
            }
        }
        break;
    }

    if (peeled_vars.empty()) {
        out_constraints.push_back(body);
        return;
    }

    // Deduplicate shadowed variables in `peeled_vars` (keeping each unique variable once).
    std::vector<TermVariable*> unique_peeled;
    std::unordered_set<TermVariable*> seen_peeled;
    unique_peeled.reserve(peeled_vars.size());
    for (TermVariable* v : peeled_vars) {
        if (seen_peeled.insert(v).second) unique_peeled.push_back(v);
    }

    // Map each peeled universal variable to a distinct canonical variable of the same sort
    // within this clause, while sharing canonical variables across separate top-level clauses.
    std::unordered_map<Sort*, size_t> sort_cursor;
    std::unordered_map<TermVariable*, Term*> subst;
    subst.reserve(unique_peeled.size() * 2 + 1);
    for (TermVariable* v : unique_peeled) {
        Sort* rs = v->sort()->real_sort();
        size_t idx = sort_cursor[rs]++;
        auto& pool = canon_vars_by_sort[rs];
        while (pool.size() <= idx) {
            TermVariable* cv = th.create_fresh_term_variable(
                "__inf_u_" + std::to_string(all_canon_vars.size()), rs);
            pool.push_back(cv);
            all_canon_vars.push_back(cv);
        }
        subst[v] = pool[idx];
    }

    Term* inst_body = substitute_term(th, body, subst);
    // If the body itself is a conjunction, split into separate constraints.
    if (inst_body->is_application() && inst_body->as_app()->function()->is_intern() &&
        inst_body->as_app()->function()->name() == smtlib::AND) {
        for (Term* p : inst_body->as_app()->parameters()) {
            out_constraints.push_back(p);
        }
    } else {
        out_constraints.push_back(inst_body);
    }
}

std::string rewrite_level_to_string(RewriteLevel lvl) {
    switch (lvl) {
        case RewriteLevel::NONE:     return "none";
        case RewriteLevel::BASIC:    return "basic";
        case RewriteLevel::EXTENDED: return "extended";
    }
    return "extended";
}

} // namespace

// =========================================================================
// SygusInferenceSolver
// =========================================================================

SygusInferenceSolver::SygusInferenceSolver(Theory& th, SygusInferenceOptions opts)
    : th_(th), opts_(std::move(opts)) {}

bool SygusInferenceSolver::is_applicable(std::span<Term* const> assertions) const {
    return analyze_inference_problem(th_, assertions, opts_).applicable;
}

SygusInferenceResult SygusInferenceSolver::infer(std::span<Term* const> assertions,
                                                 std::span<Term* const> rec_fun_axioms) {
    stats_ = SygusInferenceStats{};
    SygusInferenceResult empty_res{LBool::UNKNOWN, {}, {}};

    if (opts_.timeout && opts_.timeout->is_termination_requested()) {
        return empty_res;
    }
    // Conservatively decline when recursive-function axioms are present so recursive
    // function symbols are never misclassified as free UFs to synthesize.
    if (!rec_fun_axioms.empty()) {
        return empty_res;
    }

    InferenceAnalysis analysis = analyze_inference_problem(th_, assertions, opts_);
    if (!analysis.applicable) {
        return empty_res;
    }

    stats_.applicable = true;
    stats_.num_ufs = static_cast<uint32_t>(analysis.uf_funs.size());
    stats_.num_nullary_consts = static_cast<uint32_t>(analysis.nullary_consts.size());

    // Bounded timeout intersected with any parent timeout.
    TimeoutHandler local_to;
    int64_t budget_ms = opts_.timeout_ms;
    if (opts_.timeout && opts_.timeout->has_timeout()) {
        int64_t rem = opts_.timeout->remaining_ms();
        budget_ms = (budget_ms > 0) ? std::min(budget_ms, rem) : rem;
    }
    if (budget_ms > 0) local_to.set_timeout_ms(budget_ms);

    // Combine free UFs and free 0-ary constants into the target synthesis function list.
    std::vector<FunctionSymbol*> target_fns;
    target_fns.reserve(analysis.uf_funs.size() + analysis.nullary_consts.size());
    for (FunctionSymbol* fn : analysis.uf_funs) target_fns.push_back(fn);
    for (FunctionSymbol* fn : analysis.nullary_consts) target_fns.push_back(fn);

    // Build peeled SyGuS constraints and canonical universal variables.
    std::unordered_map<Sort*, std::vector<TermVariable*>> canon_vars_by_sort;
    std::vector<TermVariable*> sygus_vars;
    std::vector<Term*> sygus_constraints;
    for (Term* a : analysis.expanded_assertions) {
        peel_assertion_to_constraints(th_, a, canon_vars_by_sort, sygus_vars, sygus_constraints);
    }

    // Configure an isolated SygusSolver with default grammars and bounded timeout.
    NullLogger log;
    OptionMap sopts(log, false);
    sopts.set(smtlib::SYGUS_REWRITER, rewrite_level_to_string(opts_.rewrite_level));
    sopts.set(smtlib::SYGUS_ADD_CONST_GRAMMAR, true);
    sopts.set(smtlib::SYGUS_MIN_GRAMMAR, true);
    sopts.set(smtlib::SYGUS_REPAIR_CONST, true);
    sopts.set(smtlib::CHECK_SYNTH_SOL, false); // Verified strictly on original assertions below!
    if (!opts_.sat_solver.empty() && opts_.sat_solver != "auto") {
        sopts.set(":sat-solver", opts_.sat_solver);
    }

    SygusSolver sygus(th_, sopts, &local_to);
    std::vector<std::vector<TermVariable*>> fn_params;
    fn_params.reserve(target_fns.size());
    for (size_t fi = 0; fi < target_fns.size(); ++fi) {
        FunctionSymbol* fn = target_fns[fi];
        std::vector<TermVariable*> ps;
        ps.reserve(fn->num_params());
        auto psorts = fn->param_sorts();
        for (size_t pi = 0; pi < psorts.size(); ++pi) {
            ps.push_back(th_.create_fresh_term_variable(
                "__inf_p_" + std::to_string(fi) + "_" + std::to_string(pi), psorts[pi]));
        }
        sygus.synth_fun(fn->name(), ps, fn->return_sort());
        fn_params.push_back(std::move(ps));
    }
    for (TermVariable* v : sygus_vars) sygus.declare_sygus_var(v);
    for (Term* c : sygus_constraints) sygus.add_constraint(c);
    if (!rec_fun_axioms.empty()) sygus.set_rec_fun_axioms(rec_fun_axioms);

    SynthResult synth_res{SynthStatus::UNKNOWN, {}};

    // Fast path: Single-Invocation solver when there is a single target function and no rec axioms.
    if (opts_.try_single_inv && target_fns.size() == 1 && rec_fun_axioms.empty() &&
        !local_to.is_termination_requested()) {
        SynthConjecture si_conj;
        si_conj.synth_funs = sygus.synth_funs();
        si_conj.vars = sygus_vars;
        si_conj.constraints = sygus_constraints;

        SingleInvOptions si_opts;
        si_opts.rewrite_level = opts_.rewrite_level;
        si_opts.check_synth_sol = false;
        si_opts.sat_solver = opts_.sat_solver;
        si_opts.timeout = &local_to;
        SingleInvSolver si_solver(th_, std::move(si_opts));
        if (auto opt_si = si_solver.solve(si_conj); opt_si.has_value()) {
            stats_.used_single_inv = true;
            if (opt_si->status == SynthStatus::NO_SOLUTION) {
                // Unconstrained SI problem has no solution; return UNKNOWN so main solver proves UNSAT.
                return empty_res;
            }
            if (opt_si->status == SynthStatus::SOLUTION) {
                synth_res = std::move(*opt_si);
            }
        }
    }

    // General path: SygusSolver (CEGIS + constant repair) within the remaining budget.
    if (synth_res.status != SynthStatus::SOLUTION && !local_to.is_termination_requested()) {
        try {
            synth_res = sygus.check_synth();
        } catch (...) {
            return empty_res;
        }
    }

    if (synth_res.status != SynthStatus::SOLUTION ||
        synth_res.solutions.size() != target_fns.size()) {
        return empty_res;
    }

    // Mandatory strict verification against the EXACT expanded original assertions:
    // confirms `(/\ original_assertions)[f_i := body_i]` is VALID (UNSAT negation)!
    SynthConjecture verify_conj;
    verify_conj.synth_funs = sygus.synth_funs();
    verify_conj.constraints = analysis.expanded_assertions;
    verify_conj.rec_fun_axioms.assign(rec_fun_axioms.begin(), rec_fun_axioms.end());

    std::vector<Term*> bodies;
    bodies.reserve(synth_res.solutions.size());
    for (const auto& s : synth_res.solutions) {
        if (!s.body) return empty_res;
        bodies.push_back(s.body);
    }

    std::string err;
    if (!SynthVerifier::verify_solution_strict(
            th_, verify_conj, bodies, err, &local_to, opts_.sat_solver)) {
        return empty_res;
    }

    stats_.verified = true;
    return SygusInferenceResult{LBool::SAT, std::move(target_fns), std::move(synth_res.solutions)};
}

} // namespace helix::sygus

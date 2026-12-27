#include "sygus/sygus_verifier.hpp"

#include "logic/bigint.hpp"
#include "logic/exceptions.hpp"
#include "logic/rational.hpp"
#include "logic/smtlib_constants.hpp"
#include "logic/term_utils.hpp"
#include "smtlib2/helix_solver.hpp"
#include "theory/fp/rounding_mode.hpp"

#include <algorithm>
#include <functional>
#include <unordered_set>

namespace helix::sygus {

namespace {

constexpr uint64_t kWorkerRecreateInterval = 256;

Term* mk_conj_clean(Theory& th, std::span<Term* const> parts) {
    std::vector<Term*> flat;
    flat.reserve(parts.size());
    for (Term* p : parts) {
        if (!p || p == th.true_term()) continue;
        if (p == th.false_term()) return th.false_term();
        flat.push_back(p);
    }
    if (flat.empty()) return th.true_term();
    if (flat.size() == 1) return flat[0];
    return th.mk_and(flat);
}

bool arg_term_is_pure(const Term* root,
                      const std::unordered_set<const FunctionSymbol*>& synth_set,
                      const std::unordered_set<const TermVariable*>& bound_vars) {
    if (!root) return false;
    std::unordered_set<const Term*> vis;
    std::vector<const Term*> stk{root};
    while (!stk.empty()) {
        const Term* t = stk.back();
        stk.pop_back();
        if (!t || !vis.insert(t).second) continue;
        switch (t->kind()) {
            case TermKind::Constant:
                break;
            case TermKind::Variable:
                if (bound_vars.count(t->as_var())) return false;
                break;
            case TermKind::Annotated:
                stk.push_back(t->as_annot()->subterm());
                break;
            case TermKind::Application: {
                const auto* app = t->as_app();
                const FunctionSymbol* fn = app->function();
                if (synth_set.count(fn)) return false;
                if (fn->is_uninterpreted() && !fn->is_defined() &&
                    !fn->is_constructor() && !fn->is_selector() && !fn->is_tester() &&
                    !fn->is_model_value()) {
                    return false;
                }
                for (Term* p : app->parameters()) stk.push_back(p);
                break;
            }
            case TermKind::Let:
                for (Term* v : t->as_let()->values()) stk.push_back(v);
                stk.push_back(t->as_let()->subterm());
                break;
            case TermKind::Quantified:
            case TermKind::Lambda:
            case TermKind::Match:
                return false;
        }
    }
    return true;
}

Term* build_default_term_rec(Theory& th, Sort* sort, std::unordered_set<Sort*>& visiting) {
    if (!sort) return nullptr;
    Sort* rs = sort->real_sort();
    if (rs->is_bool_sort()) return th.false_term();
    if (rs->is_int_sort()) return th.numeral(0, rs);
    if (rs->is_real_sort()) return th.constant(Rational::zero(), rs);
    if (rs->is_bitvec_sort()) return th.bitvec_const(BigInt::zero(), rs->bitvec_width());
    if (rs->is_string_sort()) return th.string_lit("");
    if (rs->is_reglan_sort()) return th.term(smtlib::RE_NONE);
    if (rs->is_fp_sort()) return th.fp_pos_zero(rs->fp_exp_width(), rs->fp_sig_width());
    if (rs->is_rm_sort()) return th.rm_const(fp::RoundingMode::RNE);
    if (rs->is_finite_field_sort()) return th.ff_const(BigInt::zero(), rs->ff_order());
    if (rs->is_array_sort()) {
        if (!visiting.insert(rs).second) return nullptr;
        Term* elem = build_default_term_rec(th, rs->args()[1], visiting);
        visiting.erase(rs);
        if (!elem) return nullptr;
        return th.term(th.get_const_array_fun(rs), elem);
    }
    if (rs->is_datatype_sort()) {
        if (!visiting.insert(rs).second) return nullptr;
        SortSymbol* sym = rs->symbol();
        auto dt_args = rs->args();
        const auto& ctors = sym->dt_constructors();
        // Prefer nullary constructors first to avoid recursion.
        for (size_t ci = 0; ci < ctors.size(); ++ci) {
            if (ctors[ci].selector_sorts.empty()) {
                FunctionSymbol* cfn = th.instantiate_dt_constructor(sym, ci, dt_args);
                visiting.erase(rs);
                return th.term(cfn);
            }
        }
        for (size_t ci = 0; ci < ctors.size(); ++ci) {
            std::vector<Term*> args;
            bool ok = true;
            for (Sort* ss : ctors[ci].selector_sorts) {
                Sort* inst = (sym->num_params() > 0) ? ss->map_sort(dt_args)->real_sort() : ss->real_sort();
                Term* sub = build_default_term_rec(th, inst, visiting);
                if (!sub) { ok = false; break; }
                args.push_back(sub);
            }
            if (ok) {
                FunctionSymbol* cfn = th.instantiate_dt_constructor(sym, ci, dt_args);
                visiting.erase(rs);
                return th.term(cfn, args);
            }
        }
        visiting.erase(rs);
        return nullptr;
    }
    // Uninterpreted sort: canonical model value @0.
    return th.term(th.get_or_create_model_value("@0", rs));
}

} // namespace

Term* substitute_synth_funs(
    Theory& th,
    Term* root,
    const std::unordered_map<FunctionSymbol*, std::pair<std::vector<TermVariable*>, Term*>>& defs) {
    if (!root || defs.empty()) return root;

    std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> memo;
    uint32_t binder_depth = 0;

    std::function<Term*(Term*)> go = [&](Term* t) -> Term* {
        if (!t) return nullptr;
        if (binder_depth == 0) {
            if (auto it = memo.find(t); it != memo.end()) return it->second;
        }

        Term* res = t;
        switch (t->kind()) {
            case TermKind::Constant:
            case TermKind::Variable:
                break;

            case TermKind::Annotated: {
                Term* sub = go(t->as_annot()->subterm());
                if (sub != t->as_annot()->subterm()) {
                    res = th.annotated_term(t->as_annot()->annotations(), sub);
                }
                break;
            }

            case TermKind::Application: {
                auto* app = t->as_app();
                bool changed = false;
                std::vector<Term*> nargs;
                nargs.reserve(app->num_params());
                for (Term* p : app->parameters()) {
                    Term* np = go(p);
                    if (np != p) changed = true;
                    nargs.push_back(np);
                }
                FunctionSymbol* fn = app->function();
                if (auto dit = defs.find(fn); dit != defs.end()) {
                    const auto& [params, body] = dit->second;
                    if (params.size() == nargs.size() && body) {
                        if (params.empty()) {
                            res = body;
                        } else {
                            std::unordered_map<TermVariable*, Term*> subst;
                            subst.reserve(params.size() * 2 + 1);
                            for (size_t i = 0; i < params.size(); ++i) {
                                subst[params[i]] = nargs[i];
                            }
                            res = substitute_term(th, body, subst);
                        }
                    } else if (changed) {
                        res = th.term(fn, nargs);
                    }
                } else if (changed) {
                    res = th.term(fn, nargs);
                }
                break;
            }

            case TermKind::Let: {
                auto* lt = t->as_let();
                bool changed = false;
                std::vector<Term*> nvals;
                nvals.reserve(lt->values().size());
                for (Term* v : lt->values()) {
                    Term* nv = go(v);
                    if (nv != v) changed = true;
                    nvals.push_back(nv);
                }
                ++binder_depth;
                Term* nsub = go(lt->subterm());
                --binder_depth;
                if (nsub != lt->subterm()) changed = true;
                if (changed) res = th.let(lt->variables(), nvals, nsub);
                break;
            }

            case TermKind::Quantified: {
                auto* q = t->as_quant();
                ++binder_depth;
                Term* nsub = go(q->subformula());
                --binder_depth;
                if (nsub != q->subformula()) {
                    res = th.quantified_formula(q->quantifier(), q->variables(), nsub);
                }
                break;
            }

            case TermKind::Lambda: {
                auto* l = t->as_lambda();
                ++binder_depth;
                Term* nsub = go(l->subterm());
                --binder_depth;
                if (nsub != l->subterm()) {
                    res = th.lambda(l->variables(), nsub);
                }
                break;
            }

            case TermKind::Match: {
                auto* m = t->as_match();
                Term* nd = go(m->data_term());
                bool changed = (nd != m->data_term());
                std::vector<MatchTerm::Case> ncases;
                ncases.reserve(m->cases().size());
                ++binder_depth;
                for (const auto& c : m->cases()) {
                    MatchTerm::Case nc = c;
                    nc.body = go(c.body);
                    if (nc.body != c.body) changed = true;
                    ncases.push_back(std::move(nc));
                }
                --binder_depth;
                if (changed) res = th.match(nd, ncases);
                break;
            }
        }

        if (binder_depth == 0) {
            memo[t] = res;
        }
        return res;
    };

    return go(root);
}

Term* build_conjecture_formula(Theory& th,
                               std::span<Term* const> assumes,
                               std::span<Term* const> constraints) {
    Term* conj_c = mk_conj_clean(th, constraints);
    if (assumes.empty()) return conj_c;
    Term* conj_a = mk_conj_clean(th, assumes);
    if (conj_a == th.true_term()) return conj_c;
    if (conj_a == th.false_term()) return th.true_term();
    return th.mk_implies(conj_a, conj_c);
}

Term* build_negated_conjecture(Theory& th,
                               std::span<Term* const> assumes,
                               std::span<Term* const> constraints) {
    Term* conj_c = mk_conj_clean(th, constraints);
    Term* neg_c = th.mk_not(conj_c);
    if (assumes.empty()) return neg_c;
    Term* conj_a = mk_conj_clean(th, assumes);
    if (conj_a == th.true_term()) return neg_c;
    if (conj_a == th.false_term()) return th.false_term();
    return th.mk_and(conj_a, neg_c);
}

Term* default_term_value_for_sort(Theory& th, Sort* sort) {
    std::unordered_set<Sort*> visiting;
    return build_default_term_rec(th, sort, visiting);
}

ConcreteValue default_concrete_value_for_sort(Theory& th, Sort* sort) {
    if (!sort) return ConcreteValue::invalid();
    Sort* rs = sort->real_sort();
    if (rs->is_bool_sort()) return ConcreteValue::from_bool(false);
    if (rs->is_int_sort()) return ConcreteValue::from_int(0);
    if (rs->is_real_sort()) return ConcreteValue::from_real(Rational::zero());
    if (rs->is_bitvec_sort()) return ConcreteValue::from_bv(uint64_t{0}, rs->bitvec_width());
    if (rs->is_string_sort()) return ConcreteValue::from_string(strings::UString{});
    Term* t = default_term_value_for_sort(th, rs);
    return t ? SygusEvaluator::from_term_static(t) : ConcreteValue::invalid();
}

// =========================================================================
// SynthVerifier
// =========================================================================

SynthVerifier::SynthVerifier(Theory& parent_th,
                             const SynthConjecture& conj,
                             const TimeoutHandler* parent_timeout,
                             std::string sat_solver)
    : parent_th_(parent_th),
      conj_(conj),
      parent_timeout_(parent_timeout),
      sat_solver_(std::move(sat_solver)) {
    analyze_conjecture();
    init_worker();
}

SynthVerifier::~SynthVerifier() = default;

void SynthVerifier::analyze_conjecture() {
    call_sites_.assign(conj_.synth_funs.size(), CallSiteInfo{});
    has_quantifiers_ = false;

    std::unordered_map<const FunctionSymbol*, size_t> fn_to_idx;
    std::unordered_set<const FunctionSymbol*> synth_set;
    for (size_t i = 0; i < conj_.synth_funs.size(); ++i) {
        if (conj_.synth_funs[i].fn) {
            fn_to_idx[conj_.synth_funs[i].fn] = i;
            synth_set.insert(conj_.synth_funs[i].fn);
        }
    }

    std::unordered_set<const TermVariable*> bound_vars;
    std::function<void(const Term*)> scan = [&](const Term* t) {
        if (!t) return;
        switch (t->kind()) {
            case TermKind::Constant:
            case TermKind::Variable:
                break;
            case TermKind::Annotated:
                scan(t->as_annot()->subterm());
                break;
            case TermKind::Application: {
                const auto* app = t->as_app();
                const FunctionSymbol* fn = app->function();
                if (auto it = fn_to_idx.find(fn); it != fn_to_idx.end()) {
                    size_t idx = it->second;
                    bool pure = true;
                    std::vector<Term*> args(app->parameters().begin(), app->parameters().end());
                    for (Term* a : args) {
                        if (!arg_term_is_pure(a, synth_set, bound_vars)) {
                            pure = false;
                            break;
                        }
                    }
                    if (!pure) {
                        call_sites_[idx].all_pure = false;
                    } else {
                        auto& tuples = call_sites_[idx].arg_tuples;
                        if (std::find(tuples.begin(), tuples.end(), args) == tuples.end()) {
                            tuples.push_back(std::move(args));
                        }
                    }
                }
                for (Term* p : app->parameters()) scan(p);
                break;
            }
            case TermKind::Let: {
                const auto* lt = t->as_let();
                for (Term* v : lt->values()) scan(v);
                std::vector<const TermVariable*> added;
                for (TermVariable* v : lt->variables()) {
                    if (bound_vars.insert(v).second) added.push_back(v);
                }
                scan(lt->subterm());
                for (const TermVariable* v : added) bound_vars.erase(v);
                break;
            }
            case TermKind::Quantified: {
                has_quantifiers_ = true;
                const auto* q = t->as_quant();
                std::vector<const TermVariable*> added;
                for (TermVariable* v : q->variables()) {
                    if (bound_vars.insert(v).second) added.push_back(v);
                }
                scan(q->subformula());
                for (const TermVariable* v : added) bound_vars.erase(v);
                break;
            }
            case TermKind::Lambda: {
                const auto* l = t->as_lambda();
                std::vector<const TermVariable*> added;
                for (TermVariable* v : l->variables()) {
                    if (bound_vars.insert(v).second) added.push_back(v);
                }
                scan(l->subterm());
                for (const TermVariable* v : added) bound_vars.erase(v);
                break;
            }
            case TermKind::Match: {
                const auto* m = t->as_match();
                scan(m->data_term());
                for (const auto& c : m->cases()) {
                    std::vector<const TermVariable*> added;
                    for (TermVariable* v : c.vars) {
                        if (bound_vars.insert(v).second) added.push_back(v);
                    }
                    scan(c.body);
                    for (const TermVariable* v : added) bound_vars.erase(v);
                }
                break;
            }
        }
    };

    for (Term* a : conj_.assumes) scan(a);
    for (Term* c : conj_.constraints) scan(c);

    // Quantifiers inside constraints/assumptions prevent sound pure-call-site ObsEq.
    if (has_quantifiers_) {
        for (auto& cs : call_sites_) cs.all_pure = false;
    }
}

void SynthVerifier::init_worker() {
    logger_ = std::make_unique<NullLogger>();
    worker_opts_ = std::make_unique<OptionMap>(*logger_, false);
    worker_opts_->set(smtlib::STRICT_LOGIC_CHECK, false);
    worker_opts_->set(smtlib::GLOBAL_DECLARATIONS, true);
    worker_opts_->set(smtlib::PRODUCE_MODELS, true);
    if (!sat_solver_.empty() && sat_solver_ != "auto") {
        worker_opts_->set(":sat-solver", sat_solver_);
    }

    worker_ = std::make_unique<HelixSolver>(*worker_opts_);
    worker_->set_logic("ALL");

    TermTranslatorOptions tr_opts;
    tr_opts.expand_defined_funs = false;
    tr_opts.preserve_annotations = false;
    tr_opts.preserve_defined_sorts = true;
    to_worker_ = std::make_unique<TermTranslator>(parent_th_, worker_->theory(), tr_opts);
    from_worker_ = std::make_unique<TermTranslator>(worker_->theory(), parent_th_, tr_opts);

    to_worker_->clone_declarations();

    // Translate synth-fun symbols and formal params BEFORE Skolemizing conjecture vars
    // (avoiding any collision if a synth-fun formal param shares a TermVariable* with a declare-var).
    worker_synth_funs_.clear();
    worker_synth_params_.clear();
    worker_synth_funs_.reserve(conj_.synth_funs.size());
    worker_synth_params_.reserve(conj_.synth_funs.size());
    for (const auto& sf : conj_.synth_funs) {
        FunctionSymbol* wfn = to_worker_->translate_fun(sf.fn);
        worker_synth_funs_.push_back(wfn);
        std::vector<TermVariable*> wps;
        wps.reserve(sf.params.size());
        for (TermVariable* p : sf.params) {
            wps.push_back(worker_->theory().create_fresh_term_variable(
                "sp_" + std::string(p->name()), to_worker_->translate_sort(p->sort())));
        }
        worker_synth_params_.push_back(std::move(wps));
    }

    // Create isolated Skolem constants in worker for each conjecture universal variable.
    worker_var_skolems_.clear();
    worker_var_skolems_.reserve(conj_.vars.size());
    for (size_t i = 0; i < conj_.vars.size(); ++i) {
        TermVariable* v = conj_.vars[i];
        Sort* ws = to_worker_->translate_sort(v->sort());
        std::string sk_name = "@sygus_v." + std::to_string(i);
        FunctionSymbol* sk = worker_->theory().declare_fun(sk_name, {}, ws);
        Term* sk_term = worker_->theory().term(sk);
        worker_var_skolems_.push_back(sk_term);
        to_worker_->bind_var(v, sk_term);
    }

    worker_assumes_.clear();
    worker_assumes_.reserve(conj_.assumes.size());
    for (Term* a : conj_.assumes) {
        worker_assumes_.push_back(to_worker_->translate_term(a));
    }

    worker_constraints_.clear();
    worker_constraints_.reserve(conj_.constraints.size());
    for (Term* c : conj_.constraints) {
        worker_constraints_.push_back(to_worker_->translate_term(c));
    }

    worker_rec_axioms_.clear();
    worker_rec_axioms_.reserve(conj_.rec_fun_axioms.size());
    for (Term* ax : conj_.rec_fun_axioms) {
        worker_rec_axioms_.push_back(to_worker_->translate_term(ax));
    }

    checks_since_reset_ = 0;
}

void SynthVerifier::apply_timeout(int64_t check_timeout_ms) {
    int64_t eff_ms = check_timeout_ms;
    if (parent_timeout_) {
        if (parent_timeout_->is_termination_requested()) {
            worker_->request_cancel();
            return;
        }
        if (parent_timeout_->has_timeout()) {
            int64_t rem = parent_timeout_->remaining_ms();
            eff_ms = (eff_ms > 0) ? std::min(eff_ms, rem) : rem;
        }
    }
    worker_->set_option(smtlib::TIMEOUT, eff_ms > 0 ? eff_ms : int64_t{0});
}

VerifyResult SynthVerifier::verify(std::span<Term* const> candidate_bodies,
                                   int64_t check_timeout_ms) {
    VerifyResult out;
    if (candidate_bodies.size() != conj_.synth_funs.size()) {
        out.status = LBool::UNKNOWN;
        out.reason_unknown = "candidate count mismatch";
        return out;
    }
    if (parent_timeout_ && parent_timeout_->is_termination_requested()) {
        out.status = LBool::UNKNOWN;
        out.reason_unknown = "timeout";
        return out;
    }

    // Periodically recreate worker to keep worker Theory arena bounded on long runs.
    if (checks_since_reset_ >= kWorkerRecreateInterval) {
        init_worker();
    }

    ++verify_calls_;
    ++checks_since_reset_;

    worker_->reset_assertions();
    apply_timeout(check_timeout_ms);
    if (worker_->is_cancelled()) {
        out.status = LBool::UNKNOWN;
        out.reason_unknown = "cancelled";
        return out;
    }

    // Translate each candidate body with a fresh per-call parameter mapping into worker Theory
    // so formal parameters never get confused with Skolemized conjecture variables.
    std::unordered_map<FunctionSymbol*, std::pair<std::vector<TermVariable*>, Term*>> wdefs;
    wdefs.reserve(conj_.synth_funs.size() * 2 + 1);
    for (size_t i = 0; i < conj_.synth_funs.size(); ++i) {
        TermTranslator cand_tr(parent_th_, worker_->theory(), to_worker_->options());
        const auto& sf = conj_.synth_funs[i];
        for (size_t p = 0; p < sf.params.size(); ++p) {
            cand_tr.bind_var(sf.params[p], worker_synth_params_[i][p]);
        }
        Term* wbody = cand_tr.translate_term(candidate_bodies[i]);
        wdefs.emplace(worker_synth_funs_[i], std::make_pair(worker_synth_params_[i], wbody));
    }

    Theory& wth = worker_->theory();
    for (Term* ax : worker_rec_axioms_) {
        worker_->assert_term(ax);
    }

    std::vector<Term*> subst_assumes;
    subst_assumes.reserve(worker_assumes_.size());
    for (Term* a : worker_assumes_) {
        subst_assumes.push_back(substitute_synth_funs(wth, a, wdefs));
    }
    std::vector<Term*> subst_constraints;
    subst_constraints.reserve(worker_constraints_.size());
    for (Term* c : worker_constraints_) {
        subst_constraints.push_back(substitute_synth_funs(wth, c, wdefs));
    }

    Term* neg_vc = build_negated_conjecture(wth, subst_assumes, subst_constraints);
    worker_->assert_term(neg_vc);

    LBool st = LBool::UNKNOWN;
    try {
        st = worker_->check_sat();
    } catch (const SMTLIBException& e) {
        out.status = LBool::UNKNOWN;
        out.reason_unknown = e.what();
        return out;
    }

    out.status = st;
    if (st == LBool::UNSAT) {
        return out;
    }
    if (st != LBool::SAT) {
        out.reason_unknown = "verifier returned unknown";
        return out;
    }

    // Extract counterexample model values for all conjecture variables.
    out.cex_terms.resize(conj_.vars.size(), nullptr);
    out.cex_point.resize(conj_.vars.size(), ConcreteValue::invalid());

    if (!worker_var_skolems_.empty()) {
        std::vector<GetValueResult> vals;
        try {
            vals = worker_->get_value(worker_var_skolems_);
        } catch (const SMTLIBException&) {
            vals.clear();
        }
        for (size_t i = 0; i < conj_.vars.size(); ++i) {
            Term* pval = nullptr;
            ConcreteValue cv = ConcreteValue::invalid();
            if (i < vals.size() && vals[i].value) {
                pval = from_worker_->translate_term(vals[i].value);
                cv = SygusEvaluator::from_term_static(pval);
            }
            if (!cv.is_valid()) {
                pval = default_term_value_for_sort(parent_th_, conj_.vars[i]->sort());
                cv = default_concrete_value_for_sort(parent_th_, conj_.vars[i]->sort());
            }
            out.cex_terms[i] = pval;
            out.cex_point[i] = std::move(cv);
        }
    }

    // Extract concrete call-site input SamplePoints for each synth-fun with pure call sites.
    SygusEvaluator eval(parent_th_);
    out.call_site_points.resize(conj_.synth_funs.size());
    for (size_t i = 0; i < conj_.synth_funs.size(); ++i) {
        if (!call_sites_[i].all_pure) continue;
        for (const auto& arg_tuple : call_sites_[i].arg_tuples) {
            SamplePoint sp;
            sp.reserve(arg_tuple.size());
            bool all_ok = true;
            for (Term* arg : arg_tuple) {
                ConcreteValue v = eval.eval_point(arg, out.cex_point, conj_.vars);
                if (!v.is_valid()) {
                    all_ok = false;
                    break;
                }
                sp.push_back(std::move(v));
            }
            if (all_ok) {
                out.call_site_points[i].push_back(std::move(sp));
            }
        }
    }

    return out;
}

bool SynthVerifier::are_semantically_distinct(std::span<Term* const> cand_a,
                                              std::span<Term* const> cand_b,
                                              std::vector<SamplePoint>* out_witness_args,
                                              int64_t check_timeout_ms) {
    if (cand_a.size() != conj_.synth_funs.size() || cand_b.size() != conj_.synth_funs.size()) {
        return false;
    }

    // Fast syntactic equality check.
    bool all_same = true;
    for (size_t i = 0; i < cand_a.size(); ++i) {
        if (cand_a[i] != cand_b[i]) { all_same = false; break; }
    }
    if (all_same) return false;

    NullLogger log;
    OptionMap opts(log, false);
    opts.set(smtlib::STRICT_LOGIC_CHECK, false);
    opts.set(smtlib::GLOBAL_DECLARATIONS, true);
    opts.set(smtlib::PRODUCE_MODELS, out_witness_args != nullptr);
    if (!sat_solver_.empty() && sat_solver_ != "auto") {
        opts.set(":sat-solver", sat_solver_);
    }

    HelixSolver checker(opts);
    checker.set_logic("ALL");

    int64_t eff_ms = check_timeout_ms;
    if (parent_timeout_) {
        if (parent_timeout_->is_termination_requested()) return false;
        if (parent_timeout_->has_timeout()) {
            int64_t rem = parent_timeout_->remaining_ms();
            eff_ms = (eff_ms > 0) ? std::min(eff_ms, rem) : rem;
        }
    }
    if (eff_ms > 0) checker.set_option(smtlib::TIMEOUT, eff_ms);

    TermTranslator tr(parent_th_, checker.theory());
    tr.clone_declarations();

    Theory& cth = checker.theory();
    std::vector<std::vector<Term*>> sk_per_fun(conj_.synth_funs.size());
    std::vector<Term*> disjs;
    for (size_t i = 0; i < conj_.synth_funs.size(); ++i) {
        const auto& sf = conj_.synth_funs[i];
        TermTranslator local_tr(parent_th_, cth);
        for (size_t p = 0; p < sf.params.size(); ++p) {
            Sort* ws = local_tr.translate_sort(sf.params[p]->sort());
            std::string nm = "@sygus_diff_" + std::to_string(i) + "_" + std::to_string(p);
            FunctionSymbol* sk = cth.declare_fun(nm, {}, ws);
            Term* skt = cth.term(sk);
            sk_per_fun[i].push_back(skt);
            local_tr.bind_var(sf.params[p], skt);
        }
        Term* ta = local_tr.translate_term(cand_a[i]);
        Term* tb = local_tr.translate_term(cand_b[i]);
        disjs.push_back(cth.mk_not(cth.mk_eq(ta, tb)));
    }

    Term* formula = (disjs.size() == 1) ? disjs[0] : cth.mk_or(disjs);
    checker.assert_term(formula);
    LBool res = LBool::UNKNOWN;
    try {
        res = checker.check_sat();
    } catch (const SMTLIBException&) {
        return false;
    }

    if (res == LBool::SAT && out_witness_args) {
        TermTranslator back_tr(cth, parent_th_);
        out_witness_args->assign(conj_.synth_funs.size(), {});
        for (size_t i = 0; i < sk_per_fun.size(); ++i) {
            if (sk_per_fun[i].empty()) continue;
            try {
                auto vals = checker.get_value(sk_per_fun[i]);
                for (const auto& gv : vals) {
                    Term* pv = back_tr.translate_term(gv.value);
                    (*out_witness_args)[i].push_back(SygusEvaluator::from_term_static(pv));
                }
            } catch (const SMTLIBException&) {
                (*out_witness_args)[i].clear();
            }
        }
    }
    return res == LBool::SAT;
}

bool SynthVerifier::verify_solution_strict(Theory& parent_th,
                                           const SynthConjecture& conj,
                                           std::span<Term* const> candidate_bodies,
                                           std::string& out_error,
                                           const TimeoutHandler* parent_timeout,
                                           const std::string& sat_solver) {
    if (candidate_bodies.size() != conj.synth_funs.size()) {
        out_error = "candidate count does not match synth-fun count";
        return false;
    }
    NullLogger log;
    OptionMap opts(log, false);
    opts.set(smtlib::STRICT_LOGIC_CHECK, false);
    opts.set(smtlib::GLOBAL_DECLARATIONS, true);
    opts.set(smtlib::PRODUCE_MODELS, false);
    if (!sat_solver.empty() && sat_solver != "auto") {
        opts.set(":sat-solver", sat_solver);
    }

    HelixSolver checker(opts);
    checker.set_logic("ALL");
    if (parent_timeout) {
        if (parent_timeout->is_termination_requested()) {
            out_error = "verification cancelled or timed out";
            return false;
        }
        if (parent_timeout->has_timeout()) {
            checker.set_option(smtlib::TIMEOUT, parent_timeout->remaining_ms());
        }
    }

    TermTranslator tr(parent_th, checker.theory());
    tr.clone_declarations();

    Theory& cth = checker.theory();
    std::unordered_map<FunctionSymbol*, std::pair<std::vector<TermVariable*>, Term*>> defs;
    for (size_t i = 0; i < conj.synth_funs.size(); ++i) {
        const auto& sf = conj.synth_funs[i];
        FunctionSymbol* cfn = tr.translate_fun(sf.fn);
        TermTranslator body_tr(parent_th, cth);
        std::vector<TermVariable*> cparams;
        cparams.reserve(sf.params.size());
        for (TermVariable* p : sf.params) {
            TermVariable* cp = cth.create_fresh_term_variable(
                "chk_" + std::string(p->name()), body_tr.translate_sort(p->sort()));
            body_tr.bind_var(p, cp);
            cparams.push_back(cp);
        }
        Term* cbody = body_tr.translate_term(candidate_bodies[i]);
        defs.emplace(cfn, std::make_pair(std::move(cparams), cbody));
    }

    for (size_t i = 0; i < conj.vars.size(); ++i) {
        Sort* ws = tr.translate_sort(conj.vars[i]->sort());
        FunctionSymbol* sk = cth.declare_fun("@sygus_strict_v." + std::to_string(i), {}, ws);
        tr.bind_var(conj.vars[i], cth.term(sk));
    }

    for (Term* ax : conj.rec_fun_axioms) {
        checker.assert_term(tr.translate_term(ax));
    }

    std::vector<Term*> cassumes, cconstraints;
    cassumes.reserve(conj.assumes.size());
    cconstraints.reserve(conj.constraints.size());
    for (Term* a : conj.assumes) {
        cassumes.push_back(substitute_synth_funs(cth, tr.translate_term(a), defs));
    }
    for (Term* c : conj.constraints) {
        cconstraints.push_back(substitute_synth_funs(cth, tr.translate_term(c), defs));
    }

    checker.assert_term(build_negated_conjecture(cth, cassumes, cconstraints));
    try {
        LBool st = checker.check_sat();
        if (st == LBool::UNSAT) return true;
        out_error = (st == LBool::SAT)
                        ? "independent solution check found a counterexample"
                        : "independent solution check returned unknown";
        return false;
    } catch (const SMTLIBException& e) {
        out_error = std::string("independent solution check failed: ") + e.what();
        return false;
    }
}

} // namespace helix::sygus

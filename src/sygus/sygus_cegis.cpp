#include "sygus/sygus_cegis.hpp"

#include "logic/bigint.hpp"
#include "logic/exceptions.hpp"
#include "logic/rational.hpp"
#include "logic/smtlib_constants.hpp"
#include "logic/term_translator.hpp"
#include "logic/term_utils.hpp"
#include "smtlib2/helix_solver.hpp"
#include "sygus/sygus_grammar_norm.hpp"
#include "util/logger.hpp"

#include <algorithm>
#include <cstdint>
#include <functional>
#include <limits>
#include <numeric>
#include <unordered_map>
#include <unordered_set>

namespace helix::sygus {

namespace {

constexpr uint32_t kMaxQfRepairIters = 6;
constexpr uint32_t kMaxIteTreeDepth = 5;
constexpr size_t kMaxItePoolTerms = 48;
constexpr size_t kMaxItePoolConds = 48;
constexpr uint32_t kMaxFunEvalDepth = 32;

bool term_is_ground_constant_safe(const Term* root) {
    if (!root) return false;
    if (!root->free_vars().empty()) return false;
    std::unordered_set<const Term*> vis;
    std::vector<const Term*> stk{root};
    while (!stk.empty()) {
        const Term* t = stk.back();
        stk.pop_back();
        if (!t || !vis.insert(t).second) continue;
        if (t->is_application()) {
            const FunctionSymbol* fn = t->as_app()->function();
            std::string_view nm = fn->name();
            if (fn->is_model_value() ||
                (fn->is_uninterpreted() && !fn->is_constructor() && !fn->is_defined()) ||
                nm.starts_with("@")) {
                return false;
            }
            for (Term* p : t->as_app()->parameters()) stk.push_back(p);
        } else if (t->is_annotated()) {
            stk.push_back(t->as_annot()->subterm());
        } else if (t->is_quantified() || t->is_lambda() || t->is_match() || t->is_let()) {
            return false;
        }
    }
    return true;
}

bool sort_supported_by_ef_qsat(const Sort* s) {
    if (!s) return false;
    const Sort* rs = s->real_sort();
    return rs->is_bool_sort() || rs->is_int_sort() || rs->is_real_sort() || rs->is_bitvec_sort();
}

bool term_has_only_ef_theories(const Term* root,
                               const std::unordered_set<const FunctionSymbol*>& synth_funs) {
    if (!root) return true;
    std::unordered_set<const Term*> vis;
    std::vector<const Term*> stk{root};
    while (!stk.empty()) {
        const Term* t = stk.back();
        stk.pop_back();
        if (!t || !vis.insert(t).second) continue;
        if (!sort_supported_by_ef_qsat(t->sort())) return false;
        if (t->is_application()) {
            const auto* app = t->as_app();
            const FunctionSymbol* fn = app->function();
            if (!synth_funs.count(fn) && fn->is_uninterpreted() && !fn->is_defined()) {
                return false;
            }
            std::string_view nm = fn->name();
            if (nm == smtlib::DIV || nm == smtlib::MOD || nm == smtlib::DIVIDE) {
                // Non-constant divisors are generally unsupported by pure linear EF.
                if (app->num_params() >= 2 && !app->param(1)->is_constant()) return false;
            }
            for (Term* p : app->parameters()) stk.push_back(p);
        } else if (t->is_annotated()) {
            stk.push_back(t->as_annot()->subterm());
        } else if (t->is_let()) {
            for (Term* v : t->as_let()->values()) stk.push_back(v);
            stk.push_back(t->as_let()->subterm());
        } else if (t->is_quantified() || t->is_lambda() || t->is_match()) {
            return false;
        }
    }
    return true;
}

// Canonicalize `AnyConstant` hole variables in appearance order so `(+ x c_4)` and `(+ x c_9)`
// hash to the same key in grammar-preserving rewriter deduplication and `rejected_cands`.
Term* canonicalize_holes_with_list(
    Theory& th, Term* t, std::span<TermVariable* const> holes,
    std::unordered_map<uint64_t, TermVariable*>& canon_vars) {
    if (holes.empty()) return t;
    std::unordered_map<TermVariable*, Term*> subst;
    subst.reserve(holes.size() * 2 + 1);
    std::unordered_map<Sort*, uint32_t> per_sort_idx;
    for (TermVariable* h : holes) {
        Sort* rs = h->sort()->real_sort();
        uint32_t idx = per_sort_idx[rs]++;
        uint64_t key = (static_cast<uint64_t>(rs->id()) << 32) | static_cast<uint64_t>(idx);
        auto it = canon_vars.find(key);
        TermVariable* cv = nullptr;
        if (it != canon_vars.end()) {
            cv = it->second;
        } else {
            cv = th.create_fresh_term_variable("__cegis_hc_" + std::to_string(idx), rs);
            canon_vars.emplace(key, cv);
        }
        subst[h] = cv;
    }
    return substitute_term(th, t, subst);
}

Term* canonicalize_holes_for_dedup(
    Theory& th, Term* t, const SygusEnumerator& enumerator,
    std::unordered_map<uint64_t, TermVariable*>& canon_vars) {
    std::vector<TermVariable*> holes = enumerator.collect_any_const_holes(t);
    return canonicalize_holes_with_list(th, t, holes, canon_vars);
}

SamplePoint make_seed_point(Theory& th, std::span<TermVariable* const> vars, int64_t seed_val) {
    SamplePoint pt;
    pt.reserve(vars.size());
    for (size_t i = 0; i < vars.size(); ++i) {
        Sort* rs = vars[i]->sort()->real_sort();
        if (rs->is_bool_sort()) {
            pt.push_back(ConcreteValue::from_bool(((seed_val + static_cast<int64_t>(i)) & 1) != 0));
        } else if (rs->is_int_sort()) {
            pt.push_back(ConcreteValue::from_int(seed_val + static_cast<int64_t>(i)));
        } else if (rs->is_real_sort()) {
            pt.push_back(ConcreteValue::from_real(seed_val + static_cast<int64_t>(i), 1));
        } else if (rs->is_bitvec_sort()) {
            uint64_t v = static_cast<uint64_t>(seed_val + static_cast<int64_t>(i));
            pt.push_back(ConcreteValue::from_bv(v, rs->bitvec_width()));
        } else if (rs->is_string_sort()) {
            pt.push_back(ConcreteValue::from_ascii(seed_val == 0 ? "" : "a"));
        } else {
            pt.push_back(default_concrete_value_for_sort(th, rs));
        }
    }
    return pt;
}

bool contains_sample_point(const SampleTable& tbl, const SamplePoint& pt) {
    for (const SamplePoint& existing : tbl.points()) {
        if (existing == pt) return true;
    }
    return false;
}

bool contains_point_vec(const std::vector<SamplePoint>& vec, const SamplePoint& pt) {
    for (const SamplePoint& existing : vec) {
        if (existing == pt) return true;
    }
    return false;
}

struct TermVecHash {
    size_t operator()(const std::vector<Term*>& v) const noexcept {
        size_t h = v.size() * 0x9e3779b97f4a7c15ULL;
        for (const Term* t : v) {
            size_t th = t ? static_cast<size_t>(t->hash_code()) : 0u;
            h ^= th + 0x9e3779b97f4a7c15ULL + (h << 6) + (h >> 2);
        }
        return h;
    }
};

// Collect which synth-fun indices appear in `root`.
void collect_mentioned_synth_funs(
    const Term* root,
    const std::unordered_map<const FunctionSymbol*, size_t>& fn_to_idx,
    std::unordered_set<size_t>& out) {
    if (!root) return;
    std::unordered_set<const Term*> vis;
    std::vector<const Term*> stk{root};
    while (!stk.empty()) {
        const Term* t = stk.back();
        stk.pop_back();
        if (!t || !vis.insert(t).second) continue;
        if (t->is_application()) {
            const auto* app = t->as_app();
            if (auto it = fn_to_idx.find(app->function()); it != fn_to_idx.end()) {
                out.insert(it->second);
            }
            for (Term* p : app->parameters()) stk.push_back(p);
        } else if (t->is_annotated()) {
            stk.push_back(t->as_annot()->subterm());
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

} // namespace

// =========================================================================
// SygusRepairConst
// =========================================================================

SygusRepairConst::SygusRepairConst(Theory& th,
                                   const SynthConjecture& conj,
                                   SynthVerifier& verifier,
                                   const TimeoutHandler* parent_timeout,
                                   std::string sat_solver)
    : th_(th),
      conj_(conj),
      verifier_(verifier),
      parent_timeout_(parent_timeout),
      sat_solver_(std::move(sat_solver)) {}

bool SygusRepairConst::is_distinct_from_blocked(
    std::span<Term* const> concrete_bodies,
    const std::vector<std::vector<Term*>>& blocked_solutions) const {
    for (const auto& prev : blocked_solutions) {
        if (!verifier_.are_semantically_distinct(concrete_bodies, prev)) {
            return false;
        }
    }
    return true;
}

bool SygusRepairConst::supports_quantified_ef_repair(
    std::span<Term* const> skeleton_bodies,
    std::span<TermVariable* const> holes) const {
    if (verifier_.has_quantifiers()) return false;
    for (TermVariable* h : holes) {
        if (!sort_supported_by_ef_qsat(h->sort())) return false;
    }
    for (TermVariable* v : conj_.vars) {
        if (!sort_supported_by_ef_qsat(v->sort())) return false;
    }
    std::unordered_set<const FunctionSymbol*> synth_set;
    for (const auto& sf : conj_.synth_funs) {
        if (sf.fn) synth_set.insert(sf.fn);
    }
    for (Term* sk : skeleton_bodies) {
        if (!term_has_only_ef_theories(sk, synth_set)) return false;
    }
    for (Term* a : conj_.assumes) {
        if (!term_has_only_ef_theories(a, synth_set)) return false;
    }
    for (Term* c : conj_.constraints) {
        if (!term_has_only_ef_theories(c, synth_set)) return false;
    }
    return true;
}

SygusRepairConst::RepairResult SygusRepairConst::repair(
    std::span<Term* const> skeleton_bodies,
    const std::vector<std::vector<TermVariable*>>& holes_per_fun,
    const std::vector<SamplePoint>& cex_points,
    const std::vector<std::vector<Term*>>& blocked_solutions,
    int64_t timeout_ms) {
    RepairResult res;
    if (skeleton_bodies.size() != conj_.synth_funs.size() ||
        holes_per_fun.size() != conj_.synth_funs.size()) {
        res.status = RepairResult::Status::INFEASIBLE;
        return res;
    }

    // Collect deduplicated list of all hole variables across all synth-funs.
    std::vector<TermVariable*> all_holes;
    std::unordered_set<TermVariable*> seen_holes;
    for (const auto& hv : holes_per_fun) {
        for (TermVariable* h : hv) {
            if (h && seen_holes.insert(h).second) all_holes.push_back(h);
        }
    }
    if (all_holes.empty()) {
        res.status = RepairResult::Status::INFEASIBLE;
        return res;
    }

    auto effective_timeout = [&](int64_t budget) -> int64_t {
        if (parent_timeout_ && parent_timeout_->has_timeout()) {
            int64_t rem = parent_timeout_->remaining_ms();
            return (budget > 0) ? std::min(budget, rem) : rem;
        }
        return budget;
    };

    if (parent_timeout_ && parent_timeout_->is_termination_requested()) {
        res.status = RepairResult::Status::UNKNOWN;
        return res;
    }

    // ---------------------------------------------------------------------
    // Step 1: Fast quantifier-free finite-point CEGIS constant fitting.
    // ---------------------------------------------------------------------
    std::vector<SamplePoint> local_cex = cex_points;
    if (local_cex.empty() && !conj_.vars.empty()) {
        local_cex.push_back(make_seed_point(th_, conj_.vars, 0));
        local_cex.push_back(make_seed_point(th_, conj_.vars, 1));
    }

    std::vector<std::vector<Term*>> blocked_hole_tuples;
    bool qf_converged_or_refuted = false;

    if (!local_cex.empty() || conj_.vars.empty()) {
        NullLogger log;
        OptionMap opts(log, false);
        opts.set(smtlib::STRICT_LOGIC_CHECK, false);
        opts.set(smtlib::GLOBAL_DECLARATIONS, true);
        opts.set(smtlib::PRODUCE_MODELS, true);
        opts.set(":ef-solver", std::string("off"));
        if (!sat_solver_.empty() && sat_solver_ != "auto") {
            opts.set(":sat-solver", sat_solver_);
        }

        HelixSolver qf_solver(opts);
        qf_solver.set_logic("ALL");
        int64_t tms = effective_timeout(timeout_ms);
        if (tms > 0) qf_solver.set_option(smtlib::TIMEOUT, tms);

        Theory& qth = qf_solver.theory();
        TermTranslator base_tr(th_, qth);
        base_tr.clone_declarations();

        // Declare existential 0-ary constants for holes.
        std::vector<Term*> q_hole_terms;
        q_hole_terms.reserve(all_holes.size());
        std::unordered_map<TermVariable*, Term*> hole_to_qterm;
        for (size_t i = 0; i < all_holes.size(); ++i) {
            Sort* hs = base_tr.translate_sort(all_holes[i]->sort());
            FunctionSymbol* hf = qth.declare_fun("@sygus_hole_" + std::to_string(i), {}, hs);
            Term* ht = qth.term(hf);
            q_hole_terms.push_back(ht);
            hole_to_qterm[all_holes[i]] = ht;
        }

        // Translate skeletons into qf_solver with formal params + hole constants.
        std::unordered_map<FunctionSymbol*, std::pair<std::vector<TermVariable*>, Term*>> qdefs;
        for (size_t i = 0; i < conj_.synth_funs.size(); ++i) {
            const auto& sf = conj_.synth_funs[i];
            FunctionSymbol* qfn = base_tr.translate_fun(sf.fn);
            TermTranslator sk_tr(th_, qth);
            std::vector<TermVariable*> qparams;
            qparams.reserve(sf.params.size());
            for (TermVariable* p : sf.params) {
                TermVariable* qp = qth.create_fresh_term_variable(
                    "qp_" + std::string(p->name()), sk_tr.translate_sort(p->sort()));
                sk_tr.bind_var(p, qp);
                qparams.push_back(qp);
            }
            for (const auto& [hv, qht] : hole_to_qterm) {
                sk_tr.bind_var(hv, qht);
            }
            Term* qbody = sk_tr.translate_term(skeleton_bodies[i]);
            qdefs.emplace(qfn, std::make_pair(std::move(qparams), qbody));
        }

        for (Term* ax : conj_.rec_fun_axioms) {
            qf_solver.assert_term(base_tr.translate_term(ax));
        }

        Term* conj_formula = build_conjecture_formula(th_, conj_.assumes, conj_.constraints);

        auto assert_point_constraint = [&](const SamplePoint& pt) -> bool {
            TermTranslator pt_tr(th_, qth);
            for (size_t vi = 0; vi < conj_.vars.size() && vi < pt.size(); ++vi) {
                Term* pval = SygusEvaluator::to_term(th_, pt[vi], conj_.vars[vi]->sort());
                if (!pval) return false;
                pt_tr.bind_var(conj_.vars[vi], pt_tr.translate_term(pval));
            }
            Term* qf_inst = substitute_synth_funs(qth, pt_tr.translate_term(conj_formula), qdefs);
            qf_solver.assert_term(qf_inst);
            return true;
        };

        bool setup_ok = true;
        if (conj_.vars.empty()) {
            setup_ok = assert_point_constraint(SamplePoint{});
        } else {
            for (const SamplePoint& pt : local_cex) {
                if (!assert_point_constraint(pt)) {
                    setup_ok = false;
                    break;
                }
            }
        }

        if (setup_ok) {
            TermTranslator back_tr(qth, th_);
            for (uint32_t iter = 0; iter < kMaxQfRepairIters; ++iter) {
                if (parent_timeout_ && parent_timeout_->is_termination_requested()) {
                    res.status = RepairResult::Status::UNKNOWN;
                    return res;
                }
                LBool st = LBool::UNKNOWN;
                try {
                    st = qf_solver.check_sat();
                } catch (const SMTLIBException&) {
                    break;
                }
                if (st == LBool::UNSAT) {
                    res.status = RepairResult::Status::INFEASIBLE;
                    qf_converged_or_refuted = true;
                    break;
                }
                if (st != LBool::SAT) {
                    break;
                }

                // Extract concrete values for all holes.
                std::vector<GetValueResult> hvals;
                try {
                    hvals = qf_solver.get_value(q_hole_terms);
                } catch (const SMTLIBException&) {
                    break;
                }
                if (hvals.size() != all_holes.size()) break;

                std::unordered_map<TermVariable*, Term*> hole_subst;
                std::vector<Term*> q_val_terms;
                std::vector<Term*> parent_val_terms;
                bool vals_ok = true;
                for (size_t i = 0; i < all_holes.size(); ++i) {
                    if (!hvals[i].value) { vals_ok = false; break; }
                    Term* pv = back_tr.translate_term(hvals[i].value);
                    if (!term_is_ground_constant_safe(pv)) { vals_ok = false; break; }
                    hole_subst[all_holes[i]] = pv;
                    q_val_terms.push_back(hvals[i].value);
                    parent_val_terms.push_back(pv);
                }
                if (!vals_ok) break;

                std::vector<Term*> concrete_bodies;
                concrete_bodies.reserve(skeleton_bodies.size());
                for (Term* sk : skeleton_bodies) {
                    concrete_bodies.push_back(substitute_term(th_, sk, hole_subst));
                }

                // For `check-synth-next`, block any hole tuple producing a previously returned solution.
                if (!blocked_solutions.empty() &&
                    !is_distinct_from_blocked(concrete_bodies, blocked_solutions)) {
                    blocked_hole_tuples.push_back(parent_val_terms);
                    std::vector<Term*> eqs;
                    eqs.reserve(all_holes.size());
                    for (size_t i = 0; i < all_holes.size(); ++i) {
                        eqs.push_back(qth.mk_eq(q_hole_terms[i], q_val_terms[i]));
                    }
                    Term* blk = qth.mk_not(eqs.size() == 1 ? eqs[0] : qth.mk_and(eqs));
                    qf_solver.assert_term(blk);
                    continue;
                }

                // Verify concrete repaired candidate against full conjecture.
                VerifyResult vr = verifier_.verify(concrete_bodies, effective_timeout(timeout_ms));
                if (vr.status == LBool::UNSAT) {
                    res.status = RepairResult::Status::REPAIRED;
                    res.concrete_bodies = std::move(concrete_bodies);
                    return res;
                }
                if (vr.status == LBool::SAT) {
                    SamplePoint new_pt = vr.cex_point;
                    res.new_cexes.push_back(std::move(vr));
                    if (conj_.vars.empty() || !assert_point_constraint(new_pt)) {
                        break;
                    }
                    continue;
                }
                break;
            }
        }
    }

    if (qf_converged_or_refuted) {
        return res;
    }

    // ---------------------------------------------------------------------
    // Step 2: Exact quantified Exists-Forall solve `forall vars. F(skel[c, vars], vars)`
    // via HelixSolver's EfSolver / QsatSolver / CEGQI.
    // ---------------------------------------------------------------------
    if (!supports_quantified_ef_repair(skeleton_bodies, all_holes)) {
        res.status = RepairResult::Status::UNKNOWN;
        return res;
    }
    if (parent_timeout_ && parent_timeout_->is_termination_requested()) {
        res.status = RepairResult::Status::UNKNOWN;
        return res;
    }

    NullLogger log;
    OptionMap opts(log, false);
    opts.set(smtlib::STRICT_LOGIC_CHECK, false);
    opts.set(smtlib::GLOBAL_DECLARATIONS, true);
    opts.set(smtlib::PRODUCE_MODELS, true);
    opts.set(":ef-solver", std::string("auto"));
    opts.set(":qsat-solver", std::string("auto"));
    if (!sat_solver_.empty() && sat_solver_ != "auto") {
        opts.set(":sat-solver", sat_solver_);
    }

    HelixSolver ef_worker(opts);
    ef_worker.set_logic("ALL");
    int64_t ef_tms = effective_timeout(timeout_ms);
    if (ef_tms > 0) ef_worker.set_option(smtlib::TIMEOUT, ef_tms);

    Theory& eth = ef_worker.theory();
    TermTranslator tr(th_, eth);
    tr.clone_declarations();

    std::vector<Term*> ef_hole_terms;
    ef_hole_terms.reserve(all_holes.size());
    std::unordered_map<TermVariable*, Term*> hole_to_eterm;
    for (size_t i = 0; i < all_holes.size(); ++i) {
        Sort* hs = tr.translate_sort(all_holes[i]->sort());
        FunctionSymbol* hf = eth.declare_fun("@sygus_ef_hole_" + std::to_string(i), {}, hs);
        Term* ht = eth.term(hf);
        ef_hole_terms.push_back(ht);
        hole_to_eterm[all_holes[i]] = ht;
    }

    std::unordered_map<FunctionSymbol*, std::pair<std::vector<TermVariable*>, Term*>> edefs;
    for (size_t i = 0; i < conj_.synth_funs.size(); ++i) {
        const auto& sf = conj_.synth_funs[i];
        FunctionSymbol* efn = tr.translate_fun(sf.fn);
        TermTranslator sk_tr(th_, eth);
        std::vector<TermVariable*> eparams;
        eparams.reserve(sf.params.size());
        for (TermVariable* p : sf.params) {
            TermVariable* ep = eth.create_fresh_term_variable(
                "ep_" + std::string(p->name()), sk_tr.translate_sort(p->sort()));
            sk_tr.bind_var(p, ep);
            eparams.push_back(ep);
        }
        for (const auto& [hv, eht] : hole_to_eterm) {
            sk_tr.bind_var(hv, eht);
        }
        Term* ebody = sk_tr.translate_term(skeleton_bodies[i]);
        edefs.emplace(efn, std::make_pair(std::move(eparams), ebody));
    }

    for (Term* ax : conj_.rec_fun_axioms) {
        ef_worker.assert_term(tr.translate_term(ax));
    }

    // Block any hole tuples already known to reproduce blocked solutions.
    for (const auto& prev_hvals : blocked_hole_tuples) {
        std::vector<Term*> eqs;
        eqs.reserve(all_holes.size());
        for (size_t i = 0; i < all_holes.size() && i < prev_hvals.size(); ++i) {
            eqs.push_back(eth.mk_eq(ef_hole_terms[i], tr.translate_term(prev_hvals[i])));
        }
        if (!eqs.empty()) {
            ef_worker.assert_term(eth.mk_not(eqs.size() == 1 ? eqs[0] : eth.mk_and(eqs)));
        }
    }

    std::vector<TermVariable*> qvars;
    qvars.reserve(conj_.vars.size());
    TermTranslator mat_tr(th_, eth);
    for (TermVariable* v : conj_.vars) {
        TermVariable* qv = eth.create_fresh_term_variable(
            "uv_" + std::string(v->name()), mat_tr.translate_sort(v->sort()));
        mat_tr.bind_var(v, qv);
        qvars.push_back(qv);
    }

    Term* conj_formula = build_conjecture_formula(th_, conj_.assumes, conj_.constraints);
    Term* matrix = substitute_synth_funs(eth, mat_tr.translate_term(conj_formula), edefs);
    Term* ef_query = qvars.empty() ? matrix : eth.forall(qvars, matrix);
    ef_worker.assert_term(ef_query);

    LBool st = LBool::UNKNOWN;
    try {
        st = ef_worker.check_sat();
    } catch (const SMTLIBException&) {
        res.status = RepairResult::Status::UNKNOWN;
        return res;
    }

    if (st == LBool::UNSAT) {
        res.status = RepairResult::Status::INFEASIBLE;
        return res;
    }
    if (st != LBool::SAT) {
        res.status = RepairResult::Status::UNKNOWN;
        return res;
    }

    std::vector<GetValueResult> hvals;
    try {
        hvals = ef_worker.get_value(ef_hole_terms);
    } catch (const SMTLIBException&) {
        res.status = RepairResult::Status::UNKNOWN;
        return res;
    }
    if (hvals.size() != all_holes.size()) {
        res.status = RepairResult::Status::UNKNOWN;
        return res;
    }

    TermTranslator back_tr(eth, th_);
    std::unordered_map<TermVariable*, Term*> hole_subst;
    for (size_t i = 0; i < all_holes.size(); ++i) {
        if (!hvals[i].value) {
            res.status = RepairResult::Status::UNKNOWN;
            return res;
        }
        Term* pv = back_tr.translate_term(hvals[i].value);
        if (!term_is_ground_constant_safe(pv)) {
            res.status = RepairResult::Status::UNKNOWN;
            return res;
        }
        hole_subst[all_holes[i]] = pv;
    }

    std::vector<Term*> concrete_bodies;
    concrete_bodies.reserve(skeleton_bodies.size());
    for (Term* sk : skeleton_bodies) {
        concrete_bodies.push_back(substitute_term(th_, sk, hole_subst));
    }

    if (!blocked_solutions.empty() && !is_distinct_from_blocked(concrete_bodies, blocked_solutions)) {
        res.status = RepairResult::Status::UNKNOWN;
        return res;
    }

    VerifyResult vr = verifier_.verify(concrete_bodies, effective_timeout(timeout_ms));
    if (vr.status == LBool::UNSAT) {
        res.status = RepairResult::Status::REPAIRED;
        res.concrete_bodies = std::move(concrete_bodies);
        return res;
    }
    if (vr.status == LBool::SAT) {
        res.new_cexes.push_back(std::move(vr));
    }
    res.status = RepairResult::Status::UNKNOWN;
    return res;
}

// =========================================================================
// CegisEngine
// =========================================================================

CegisEngine::CegisEngine(Theory& th,
                         SynthConjecture conj,
                         CegisOptions opts,
                         const TimeoutHandler* timeout)
    : th_(th),
      conj_(std::move(conj)),
      opts_(std::move(opts)),
      timeout_(timeout),
      rewriter_(th, opts_.rewrite_level),
      evaluator_(th) {}

bool CegisEngine::is_timed_out() const noexcept {
    return timeout_ && timeout_->is_termination_requested();
}

bool CegisEngine::eval_conjecture_at_point(std::span<Term* const> cand_bodies,
                                           const SamplePoint& pt) {
    // Wire arena-free FunEvalFn mapping each synth-fun to its candidate body.
    std::unordered_map<FunctionSymbol*, size_t> fn_map;
    fn_map.reserve(conj_.synth_funs.size() * 2 + 1);
    for (size_t i = 0; i < conj_.synth_funs.size(); ++i) {
        fn_map[conj_.synth_funs[i].fn] = i;
    }

    uint32_t rec_depth = 0;
    evaluator_.set_fun_evaluator(
        [&](FunctionSymbol* fn, std::span<const ConcreteValue> args) -> ConcreteValue {
            auto it = fn_map.find(fn);
            if (it == fn_map.end() || rec_depth >= kMaxFunEvalDepth) {
                return ConcreteValue::invalid();
            }
            size_t idx = it->second;
            const auto& params = conj_.synth_funs[idx].params;
            if (args.size() != params.size()) return ConcreteValue::invalid();
            SamplePoint arg_pt(args.begin(), args.end());
            ++rec_depth;
            ConcreteValue v = evaluator_.eval_point(cand_bodies[idx], arg_pt, params);
            --rec_depth;
            return v;
        });

    struct ClearGuard {
        SygusEvaluator& ev;
        ~ClearGuard() { ev.set_fun_evaluator(nullptr); }
    } guard{evaluator_};

    // Evaluate assumptions: if any assumption is concretely false, implication holds vacuously.
    bool assumes_uncertain = false;
    for (Term* a : conj_.assumes) {
        ConcreteValue av = evaluator_.eval_point(a, pt, conj_.vars);
        if (av.is_bool()) {
            if (!av.as_bool()) return true; // vacuously satisfied
        } else {
            assumes_uncertain = true;
        }
    }
    if (assumes_uncertain) return true; // conservatively pass to SynthVerifier

    // All assumptions hold: every constraint must evaluate to true (or invalid -> conservative pass).
    for (Term* c : conj_.constraints) {
        ConcreteValue cv = evaluator_.eval_point(c, pt, conj_.vars);
        if (cv.is_bool() && !cv.as_bool()) {
            return false; // definitely refuted on this counterexample!
        }
    }
    return true;
}

bool CegisEngine::passes_counterexamples(std::span<Term* const> cand_bodies,
                                         std::span<const SamplePoint> points) {
    for (const SamplePoint& pt : points) {
        if (!eval_conjecture_at_point(cand_bodies, pt)) {
            return false;
        }
    }
    return true;
}

bool CegisEngine::is_distinct_from_blocked(
    std::span<Term* const> cand_bodies,
    const std::vector<std::vector<Term*>>& blocked_solutions,
    SynthVerifier& verifier) {
    for (const auto& prev : blocked_solutions) {
        if (prev.size() != cand_bodies.size()) continue;
        bool syntactically_same = true;
        for (size_t i = 0; i < cand_bodies.size(); ++i) {
            if (cand_bodies[i] != prev[i]) { syntactically_same = false; break; }
        }
        if (syntactically_same) return false;
        if (!verifier.are_semantically_distinct(cand_bodies, prev, nullptr, opts_.verify_timeout_ms)) {
            return false;
        }
    }
    return true;
}

SynthResult CegisEngine::finalize_solution(std::span<Term* const> bodies,
                                           SynthVerifier& /*verifier*/) {
    if (opts_.check_synth_sol) {
        std::string err;
        if (!SynthVerifier::verify_solution_strict(
                th_, conj_, bodies, err, timeout_, opts_.sat_solver)) {
            throw SMTLIBException("check-synth-sol failed: " + err);
        }
    }
    SynthResult out;
    out.status = SynthStatus::SOLUTION;
    out.solutions.reserve(conj_.synth_funs.size());
    for (size_t i = 0; i < conj_.synth_funs.size(); ++i) {
        const auto& sf = conj_.synth_funs[i];
        out.solutions.push_back(SynthFunSolution{sf.name, sf.params, sf.ret_sort, bodies[i]});
    }
    return out;
}

Term* CegisEngine::try_build_ite_tree(const SygusGrammar& grammar,
                                      const SygusEnumerator& enumerator,
                                      NtId cond_nt,
                                      const std::vector<SamplePoint>& f_inputs_per_cex) {
    if (cex_points_.size() < 2 || f_inputs_per_cex.size() != cex_points_.size()) {
        return nullptr;
    }

    // Collect concrete start-NT leaf/small terms and concrete cond-NT predicates.
    std::vector<Term*> val_terms;
    for (Term* t : enumerator.cached_terms(grammar.start_nt)) {
        if (!t || !enumerator.collect_any_const_holes(t).empty()) continue;
        val_terms.push_back(t);
        if (val_terms.size() >= kMaxItePoolTerms) break;
    }
    std::vector<Term*> cond_terms;
    for (Term* c : enumerator.cached_terms(cond_nt)) {
        if (!c || c == th_.true_term() || c == th_.false_term()) continue;
        if (!enumerator.collect_any_const_holes(c).empty()) continue;
        cond_terms.push_back(c);
        if (cond_terms.size() >= kMaxItePoolConds) break;
    }
    if (val_terms.size() < 2 || cond_terms.empty()) return nullptr;

    const size_t n_pts = cex_points_.size();
    const size_t n_vals = val_terms.size();
    const size_t n_conds = cond_terms.size();

    // Precompute which val_terms satisfy the conjecture on each counterexample point.
    std::vector<std::vector<uint8_t>> val_ok(n_vals, std::vector<uint8_t>(n_pts, 0));
    std::vector<uint8_t> pt_coverable(n_pts, 0);
    for (size_t vi = 0; vi < n_vals; ++vi) {
        Term* cand_arr[1] = {val_terms[vi]};
        for (size_t pi = 0; pi < n_pts; ++pi) {
            if (eval_conjecture_at_point(cand_arr, cex_points_[pi])) {
                val_ok[vi][pi] = 1;
                pt_coverable[pi] = 1;
            }
        }
    }
    for (size_t pi = 0; pi < n_pts; ++pi) {
        if (!pt_coverable[pi]) return nullptr; // some point not covered by any available branch term
    }

    // Precompute cond_terms truth table at each point's primary input tuple.
    const auto& f_params = conj_.synth_funs[0].params;
    std::vector<std::vector<int8_t>> cond_val(n_conds, std::vector<int8_t>(n_pts, -1));
    for (size_t ci = 0; ci < n_conds; ++ci) {
        for (size_t pi = 0; pi < n_pts; ++pi) {
            ConcreteValue cv = evaluator_.eval_point(cond_terms[ci], f_inputs_per_cex[pi], f_params);
            if (cv.is_bool()) cond_val[ci][pi] = cv.as_bool() ? 1 : 0;
        }
    }

    // Recursive greedy decision-tree builder.
    std::function<Term*(const std::vector<size_t>&, uint32_t)> build =
        [&](const std::vector<size_t>& subset, uint32_t depth) -> Term* {
        if (subset.empty()) return val_terms[0];

        // Base case: find a single term covering every point in `subset`.
        for (size_t vi = 0; vi < n_vals; ++vi) {
            bool all_ok = true;
            for (size_t pi : subset) {
                if (!val_ok[vi][pi]) { all_ok = false; break; }
            }
            if (all_ok) return val_terms[vi];
        }
        if (depth >= kMaxIteTreeDepth) return nullptr;

        // Choose predicate maximizing single-term coverage quality of the two halves.
        size_t best_ci = n_conds;
        int64_t best_score = -1;
        std::vector<size_t> best_t, best_f;

        for (size_t ci = 0; ci < n_conds; ++ci) {
            std::vector<size_t> st, sf;
            bool valid = true;
            for (size_t pi : subset) {
                if (cond_val[ci][pi] < 0) { valid = false; break; }
                if (cond_val[ci][pi] == 1) st.push_back(pi);
                else sf.push_back(pi);
            }
            if (!valid || st.empty() || sf.empty()) continue;

            // Score = max single-term coverage on true side + max single-term coverage on false side.
            size_t max_t = 0, max_f = 0;
            for (size_t vi = 0; vi < n_vals; ++vi) {
                size_t ct = 0, cf = 0;
                for (size_t pi : st) ct += val_ok[vi][pi];
                for (size_t pi : sf) cf += val_ok[vi][pi];
                if (ct > max_t) max_t = ct;
                if (cf > max_f) max_f = cf;
            }
            int64_t score = static_cast<int64_t>(max_t + max_f);
            // Bonus if either half becomes immediately solvable by a single term.
            if (max_t == st.size()) score += 100;
            if (max_f == sf.size()) score += 100;
            if (score > best_score) {
                best_score = score;
                best_ci = ci;
                best_t = std::move(st);
                best_f = std::move(sf);
            }
        }
        if (best_ci == n_conds) return nullptr;

        Term* br_t = build(best_t, depth + 1);
        if (!br_t) return nullptr;
        Term* br_f = build(best_f, depth + 1);
        if (!br_f) return nullptr;
        if (br_t == br_f) return br_t;
        return th_.mk_ite(cond_terms[best_ci], br_t, br_f);
    };

    std::vector<size_t> all_idx(n_pts);
    std::iota(all_idx.begin(), all_idx.end(), 0);
    return build(all_idx, 0);
}

SynthResult CegisEngine::solve(const std::vector<std::vector<Term*>>& blocked_solutions) {
    if (conj_.synth_funs.empty()) {
        return SynthResult{SynthStatus::SOLUTION, {}};
    }

    // Normalize grammars (expanding define-funs and optionally minimizing redundant rules).
    RewriteFn rw_fn;
    if (opts_.rewrite_level != RewriteLevel::NONE) {
        rw_fn = [this](Term* t) { return rewriter_.rewrite(t); };
    }
    for (auto& sf : conj_.synth_funs) {
        SygusGrammarNorm::normalize(th_, sf.grammar, rw_fn, opts_.minimize_grammar);
        if (!sf.grammar.is_well_founded()) {
            return SynthResult{SynthStatus::NO_SOLUTION, {}};
        }
    }

    SynthVerifier verifier(th_, conj_, timeout_, opts_.sat_solver);
    SynthResult result = (conj_.synth_funs.size() == 1)
                             ? solve_single(verifier, blocked_solutions)
                             : solve_multi(verifier, blocked_solutions);
    stats_.verify_calls = verifier.verify_calls();
    stats_.cex_count = cex_points_.size();
    return result;
}

SynthResult CegisEngine::solve_single(SynthVerifier& verifier,
                                      const std::vector<std::vector<Term*>>& blocked_solutions) {
    const auto& sf = conj_.synth_funs[0];
    const auto& cs_info = verifier.call_sites()[0];
    const bool allow_obseq = cs_info.all_pure && blocked_solutions.empty();
    const bool preserve_syntax = sf.has_user_grammar;

    // Detect if start_nt has a direct `ite(cond_nt, start_nt, start_nt)` rule for ITE-tree synthesis.
    NtId ite_cond_nt = kInvalidNt;
    if (cs_info.all_pure && cs_info.arg_tuples.size() == 1) {
        const auto& start_rules = sf.grammar.nt(sf.grammar.start_nt).rules;
        for (const auto& rule : start_rules) {
            if (rule.kind == GrammarRule::Kind::OP_APP &&
                rule.effective_op_name() == smtlib::ITE &&
                rule.arg_nts.size() == 3 &&
                rule.arg_nts[1] == sf.grammar.start_nt &&
                rule.arg_nts[2] == sf.grammar.start_nt) {
                ite_cond_nt = rule.arg_nts[0];
                break;
            }
        }
    }

    SampleTable f_samples(sf.params);
    ExampleEvalCache eval_cache;
    std::vector<SamplePoint> primary_f_inputs_per_cex;

    // For restricted user grammars, keep raw syntax in SygusEnumerator and perform
    // rewrite-equivalence deduplication inside FilterFn!
    std::unordered_map<NtId, std::unordered_set<Term*, TermPtrHash, TermPtrEq>> syntax_rw_seen;
    std::unordered_map<uint64_t, TermVariable*> syntax_hole_canon;

    SygusEnumerator* enum_ptr = nullptr;
    EnumOptions eopts;
    eopts.max_size = opts_.max_size;
    eopts.enum_any_const_holes = opts_.repair_const;
    if (!preserve_syntax && opts_.rewrite_level != RewriteLevel::NONE) {
        eopts.rewriter = [this](Term* t) { return rewriter_.rewrite(t); };
    }

    auto make_filter = [&]() -> FilterFn {
        return [&](NtId nt, Term* t) -> bool {
            if (preserve_syntax && opts_.rewrite_level != RewriteLevel::NONE) {
                Term* rw_t = rewriter_.rewrite(t);
                if (enum_ptr) {
                    rw_t = canonicalize_holes_for_dedup(th_, rw_t, *enum_ptr, syntax_hole_canon);
                }
                if (!syntax_rw_seen[nt].insert(rw_t).second) {
                    return false;
                }
            }
            if (allow_obseq && !f_samples.empty()) {
                if (enum_ptr && !enum_ptr->collect_any_const_holes(t).empty()) {
                    return true; // never prune AnyConstant skeletons via ObsEq
                }
                return eval_cache.insert_lazy(nt, t, evaluator_, f_samples, sf.params).inserted;
            }
            return true;
        };
    };
    eopts.filter = make_filter();

    SygusEnumerator enumerator(th_, sf.grammar, std::move(eopts));
    enum_ptr = &enumerator;

    SygusRepairConst repair_const(th_, conj_, verifier, timeout_, opts_.sat_solver);
    std::unordered_set<Term*, TermPtrHash, TermPtrEq> rejected_cands;
    std::unordered_set<Term*, TermPtrHash, TermPtrEq> tried_ite_trees;

    bool saw_incomplete = false;
    uint32_t last_ite_try_size = 0;
    size_t last_ite_try_cex = 0;
    size_t last_ite_cond_count = 0;

    auto ingest_cex = [&](const VerifyResult& vr) -> bool {
        bool added_f_sample = false;
        if (!contains_point_vec(cex_points_, vr.cex_point)) {
            cex_points_.push_back(vr.cex_point);
            if (ite_cond_nt != kInvalidNt) {
                if (!vr.call_site_points.empty() && !vr.call_site_points[0].empty()) {
                    primary_f_inputs_per_cex.push_back(vr.call_site_points[0][0]);
                } else {
                    primary_f_inputs_per_cex.clear();
                    ite_cond_nt = kInvalidNt;
                }
            }
        }
        if (allow_obseq && !vr.call_site_points.empty()) {
            for (const SamplePoint& sp : vr.call_site_points[0]) {
                if (!contains_sample_point(f_samples, sp)) {
                    f_samples.add_point(sp);
                    added_f_sample = true;
                }
            }
        }
        return added_f_sample;
    };

    auto reset_for_new_examples = [&]() {
        eval_cache.clear();
        syntax_rw_seen.clear();
        enumerator.reset();
    };

    // Helper: attempt greedy ITE decision tree synthesis from already-cached terms.
    auto maybe_try_ite_tree = [&]() -> std::optional<SynthResult> {
        if (ite_cond_nt == kInvalidNt || cex_points_.size() < 2) return std::nullopt;
        const size_t cur_cond_count = enumerator.cached_terms(ite_cond_nt).size();
        if (cur_cond_count == 0) return std::nullopt;
        if (enumerator.current_size() == last_ite_try_size &&
            cex_points_.size() == last_ite_try_cex &&
            cur_cond_count == last_ite_cond_count) {
            return std::nullopt;
        }
        last_ite_try_size = enumerator.current_size();
        last_ite_try_cex = cex_points_.size();
        last_ite_cond_count = cur_cond_count;

        bool added_any_sample = false;
        // Allow up to 8 rounds of ITE-tree refinement as counterexamples arrive.
        for (int round = 0; round < 8; ++round) {
            if (is_timed_out()) break;
            ++stats_.ite_tree_attempts;
            Term* ite_cand = try_build_ite_tree(sf.grammar, enumerator, ite_cond_nt, primary_f_inputs_per_cex);
            if (!ite_cand) break;
            if (!tried_ite_trees.insert(ite_cand).second) break;

            Term* arr[1] = {ite_cand};
            if (!passes_counterexamples(arr, cex_points_)) break;
            if (!blocked_solutions.empty() && !is_distinct_from_blocked(arr, blocked_solutions, verifier)) {
                break;
            }
            VerifyResult vr = verifier.verify(arr, opts_.verify_timeout_ms);
            if (vr.status == LBool::UNSAT) {
                return finalize_solution(arr, verifier);
            }
            if (vr.status == LBool::SAT) {
                if (ingest_cex(vr)) added_any_sample = true;
                last_ite_try_cex = cex_points_.size();
                continue;
            }
            saw_incomplete = true;
            break;
        }
        if (added_any_sample && allow_obseq && enumerator.stats().pruned_filter > 0) {
            reset_for_new_examples();
        }
        return std::nullopt;
    };

    while (true) {
        if (is_timed_out()) {
            return SynthResult{SynthStatus::UNKNOWN, {}};
        }
        if (opts_.max_candidates > 0 && stats_.candidates_enumerated >= opts_.max_candidates) {
            return SynthResult{SynthStatus::UNKNOWN, {}};
        }

        uint32_t prev_size = enumerator.current_size();
        Term* cand = enumerator.next();
        if (!cand) {
            // Try ITE tree one last time before concluding exhaustion.
            if (auto ite_res = maybe_try_ite_tree(); ite_res.has_value()) {
                return *ite_res;
            }
            if (saw_incomplete || is_timed_out() || opts_.max_size > 0) {
                return SynthResult{SynthStatus::UNKNOWN, {}};
            }
            return SynthResult{SynthStatus::NO_SOLUTION, {}};
        }

        ++stats_.candidates_enumerated;

        // Trigger fast ITE decision tree synthesis whenever the condition NT cache grows or size advances!
        if (ite_cond_nt != kInvalidNt && cex_points_.size() >= 2 &&
            (enumerator.current_size() > prev_size ||
             enumerator.cached_terms(ite_cond_nt).size() > last_ite_cond_count)) {
            if (auto ite_res = maybe_try_ite_tree(); ite_res.has_value()) {
                return *ite_res;
            }
        }

        // Canonicalize hole variables for `rejected_cands` so refuted skeletons are skipped
        // even after `reset_for_new_examples()` allocates fresh hole variables.
        std::vector<TermVariable*> holes = enumerator.collect_any_const_holes(cand);
        Term* cand_key = holes.empty()
                             ? cand
                             : canonicalize_holes_with_list(th_, cand, holes, syntax_hole_canon);
        if (rejected_cands.count(cand_key)) continue;

        // Check for AnyConstant holes -> route to SygusRepairConst.
        if (!holes.empty()) {
            if (!opts_.repair_const || holes.size() > 3) {
                saw_incomplete = true;
                rejected_cands.insert(cand_key);
                continue;
            }
            ++stats_.repair_calls;
            Term* skel_arr[1] = {cand};
            std::vector<std::vector<TermVariable*>> hpf = {std::move(holes)};
            auto rres = repair_const.repair(
                skel_arr, hpf, cex_points_, blocked_solutions, opts_.repair_timeout_ms);
            if (rres.status == SygusRepairConst::RepairResult::Status::REPAIRED) {
                ++stats_.repair_successes;
                return finalize_solution(rres.concrete_bodies, verifier);
            }
            if (rres.status == SygusRepairConst::RepairResult::Status::UNKNOWN) {
                saw_incomplete = true;
            }
            rejected_cands.insert(cand_key);
            bool any_new_sample = false;
            for (const auto& nvr : rres.new_cexes) {
                if (ingest_cex(nvr)) any_new_sample = true;
            }
            if (any_new_sample && allow_obseq && enumerator.stats().pruned_filter > 0) {
                reset_for_new_examples();
            }
            continue;
        }

        Term* cand_arr[1] = {cand};

        // Fast arena-free counterexample pre-filter.
        if (!passes_counterexamples(cand_arr, cex_points_)) {
            ++stats_.prefilter_rejected;
            rejected_cands.insert(cand_key);
            continue;
        }

        // Check semantic distinctness for `check-synth-next`.
        if (!blocked_solutions.empty() &&
            !is_distinct_from_blocked(cand_arr, blocked_solutions, verifier)) {
            rejected_cands.insert(cand_key);
            continue;
        }

        // Full SMT verification via SynthVerifier.
        VerifyResult vr = verifier.verify(cand_arr, opts_.verify_timeout_ms);
        if (vr.status == LBool::UNSAT) {
            return finalize_solution(cand_arr, verifier);
        }
        if (vr.status == LBool::SAT) {
            rejected_cands.insert(cand_key);
            bool added_sample = ingest_cex(vr);
            // If we got our 2nd+ counterexample and already have cond/val terms, try ITE tree!
            if (ite_cond_nt != kInvalidNt && cex_points_.size() >= 2 &&
                enumerator.current_size() >= 3) {
                if (auto ite_res = maybe_try_ite_tree(); ite_res.has_value()) {
                    return *ite_res;
                }
            }
            if (added_sample && allow_obseq && enumerator.stats().pruned_filter > 0) {
                reset_for_new_examples();
            }
            continue;
        }

        // Verifier returned UNKNOWN.
        saw_incomplete = true;
        rejected_cands.insert(cand_key);
    }
}

SynthResult CegisEngine::solve_multi(SynthVerifier& verifier,
                                     const std::vector<std::vector<Term*>>& blocked_solutions) {
    const size_t n_funs = conj_.synth_funs.size();
    std::vector<std::unique_ptr<SygusEnumerator>> enums(n_funs);
    std::vector<std::unordered_map<NtId, std::unordered_set<Term*, TermPtrHash, TermPtrEq>>> rw_seens(n_funs);
    std::vector<std::unordered_map<uint64_t, TermVariable*>> hole_canons(n_funs);

    for (size_t i = 0; i < n_funs; ++i) {
        const auto& sf = conj_.synth_funs[i];
        const bool preserve_syntax = sf.has_user_grammar;
        EnumOptions eopts;
        eopts.max_size = opts_.max_size;
        eopts.enum_any_const_holes = opts_.repair_const;
        if (!preserve_syntax && opts_.rewrite_level != RewriteLevel::NONE) {
            eopts.rewriter = [this](Term* t) { return rewriter_.rewrite(t); };
        }
        if (preserve_syntax && opts_.rewrite_level != RewriteLevel::NONE) {
            eopts.filter = [this, i, &enums, &rw_seens, &hole_canons](NtId nt, Term* t) -> bool {
                Term* rw_t = rewriter_.rewrite(t);
                if (enums[i]) {
                    rw_t = canonicalize_holes_for_dedup(th_, rw_t, *enums[i], hole_canons[i]);
                }
                return rw_seens[i][nt].insert(rw_t).second;
            };
        }
        enums[i] = std::make_unique<SygusEnumerator>(th_, sf.grammar, std::move(eopts));
    }

    // Identify single-function independent constraints for O(1) per-function pruning
    // (valid when assumptions mention no synth-fun).
    std::unordered_map<const FunctionSymbol*, size_t> fn_to_idx;
    for (size_t i = 0; i < n_funs; ++i) fn_to_idx[conj_.synth_funs[i].fn] = i;

    std::unordered_set<size_t> assume_funs;
    for (Term* a : conj_.assumes) collect_mentioned_synth_funs(a, fn_to_idx, assume_funs);
    const bool assumes_pure = assume_funs.empty();

    std::vector<std::vector<Term*>> solo_constraints(n_funs);
    if (assumes_pure) {
        for (Term* c : conj_.constraints) {
            std::unordered_set<size_t> mentioned;
            collect_mentioned_synth_funs(c, fn_to_idx, mentioned);
            if (mentioned.size() == 1) {
                solo_constraints[*mentioned.begin()].push_back(c);
            }
        }
    }

    auto passes_solo_constraints = [&](size_t fi, Term* body) -> bool {
        if (solo_constraints[fi].empty() || cex_points_.empty()) return true;
        if (!enums[fi]->collect_any_const_holes(body).empty()) return true;
        FunctionSymbol* target_fn = conj_.synth_funs[fi].fn;
        const auto& params = conj_.synth_funs[fi].params;
        uint32_t rec_depth = 0;
        evaluator_.set_fun_evaluator(
            [&](FunctionSymbol* fn, std::span<const ConcreteValue> args) -> ConcreteValue {
                if (fn != target_fn || rec_depth >= kMaxFunEvalDepth || args.size() != params.size()) {
                    return ConcreteValue::invalid();
                }
                SamplePoint arg_pt(args.begin(), args.end());
                ++rec_depth;
                ConcreteValue v = evaluator_.eval_point(body, arg_pt, params);
                --rec_depth;
                return v;
            });
        struct ClearGuard {
            SygusEvaluator& ev;
            ~ClearGuard() { ev.set_fun_evaluator(nullptr); }
        } guard{evaluator_};

        for (const SamplePoint& pt : cex_points_) {
            bool assump_false = false;
            bool assump_uncertain = false;
            for (Term* a : conj_.assumes) {
                ConcreteValue av = evaluator_.eval_point(a, pt, conj_.vars);
                if (av.is_bool()) {
                    if (!av.as_bool()) { assump_false = true; break; }
                } else {
                    assump_uncertain = true;
                }
            }
            if (assump_false || assump_uncertain) continue;
            for (Term* c : solo_constraints[fi]) {
                ConcreteValue cv = evaluator_.eval_point(c, pt, conj_.vars);
                if (cv.is_bool() && !cv.as_bool()) return false;
            }
        }
        return true;
    };

    // Per-function pool indexed by exact size: by_size[fi][sz] -> list of candidate terms.
    std::vector<std::vector<std::vector<Term*>>> by_size(n_funs);
    std::vector<uint32_t> max_loaded_size(n_funs, 0);
    std::vector<uint32_t> min_nonempty_size(n_funs, std::numeric_limits<uint32_t>::max());
    std::vector<Term*> pending_peek(n_funs, nullptr);
    std::vector<uint32_t> pending_size(n_funs, 0);

    auto ensure_loaded = [&](size_t fi, uint32_t target_sz) {
        while (!enums[fi]->is_exhausted() || pending_peek[fi] != nullptr) {
            if (is_timed_out()) return;
            Term* t = pending_peek[fi];
            uint32_t sz = pending_size[fi];
            if (!t) {
                t = enums[fi]->next();
                if (!t) return;
                sz = enums[fi]->current_size();
            } else {
                pending_peek[fi] = nullptr;
            }
            if (sz > target_sz) {
                pending_peek[fi] = t;
                pending_size[fi] = sz;
                return;
            }
            if (sz >= by_size[fi].size()) by_size[fi].resize(sz + 1);
            by_size[fi][sz].push_back(t);
            if (sz > max_loaded_size[fi]) max_loaded_size[fi] = sz;
            if (sz < min_nonempty_size[fi]) min_nonempty_size[fi] = sz;
        }
    };

    // Bootstrap: load at least the first term of every function.
    uint32_t min_sum = 0;
    for (size_t i = 0; i < n_funs; ++i) {
        Term* first = enums[i]->next();
        if (!first) {
            if (opts_.max_size > 0 || is_timed_out()) {
                return SynthResult{SynthStatus::UNKNOWN, {}};
            }
            return SynthResult{SynthStatus::NO_SOLUTION, {}};
        }
        uint32_t sz = enums[i]->current_size();
        if (sz >= by_size[i].size()) by_size[i].resize(sz + 1);
        by_size[i][sz].push_back(first);
        max_loaded_size[i] = sz;
        min_nonempty_size[i] = sz;
        min_sum += sz;
    }

    SygusRepairConst repair_const(th_, conj_, verifier, timeout_, opts_.sat_solver);
    std::unordered_set<std::vector<Term*>, TermVecHash> rejected_tuples;
    bool saw_incomplete = false;

    // Detect homogeneous multi-function conjectures (identical parameter sorts, return sort,
    // and unrestricted grammars) so we can probe diagonal identical-function tuples `(t, ..., t)`
    // at each newly loaded size `s` before paying exponential Cartesian product cost up to `n * s`.
    bool can_probe_diagonal = (n_funs >= 2 && !conj_.synth_funs[0].has_user_grammar);
    for (size_t i = 1; i < n_funs && can_probe_diagonal; ++i) {
        const auto& sf0 = conj_.synth_funs[0];
        const auto& sfi = conj_.synth_funs[i];
        if (sfi.has_user_grammar || sfi.ret_sort != sf0.ret_sort ||
            sfi.params.size() != sf0.params.size()) {
            can_probe_diagonal = false;
            break;
        }
        for (size_t k = 0; k < sf0.params.size(); ++k) {
            if (sfi.params[k]->sort() != sf0.params[k]->sort()) {
                can_probe_diagonal = false;
                break;
            }
        }
    }
    uint32_t diag_probed_max_sz = 0;

    auto evaluate_tuple = [&](const std::vector<Term*>& tuple) -> std::optional<SynthResult> {
        ++stats_.candidates_enumerated;
        if (rejected_tuples.count(tuple)) return std::nullopt;

        // Collect AnyConstant holes across tuple.
        std::vector<std::vector<TermVariable*>> hpf(n_funs);
        size_t total_holes = 0;
        for (size_t k = 0; k < n_funs; ++k) {
            hpf[k] = enums[k]->collect_any_const_holes(tuple[k]);
            total_holes += hpf[k].size();
        }

        if (total_holes > 0) {
            if (!opts_.repair_const || total_holes > 3) {
                saw_incomplete = true;
                rejected_tuples.insert(tuple);
                return std::nullopt;
            }
            ++stats_.repair_calls;
            auto rres = repair_const.repair(
                tuple, hpf, cex_points_, blocked_solutions, opts_.repair_timeout_ms);
            if (rres.status == SygusRepairConst::RepairResult::Status::REPAIRED) {
                ++stats_.repair_successes;
                return finalize_solution(rres.concrete_bodies, verifier);
            }
            if (rres.status == SygusRepairConst::RepairResult::Status::UNKNOWN) {
                saw_incomplete = true;
            }
            for (const auto& nvr : rres.new_cexes) {
                if (!contains_point_vec(cex_points_, nvr.cex_point)) {
                    cex_points_.push_back(nvr.cex_point);
                }
            }
            rejected_tuples.insert(tuple);
            return std::nullopt;
        }

        if (!passes_counterexamples(tuple, cex_points_)) {
            ++stats_.prefilter_rejected;
            rejected_tuples.insert(tuple);
            return std::nullopt;
        }

        if (!blocked_solutions.empty() &&
            !is_distinct_from_blocked(tuple, blocked_solutions, verifier)) {
            rejected_tuples.insert(tuple);
            return std::nullopt;
        }

        VerifyResult vr = verifier.verify(tuple, opts_.verify_timeout_ms);
        if (vr.status == LBool::UNSAT) {
            return finalize_solution(tuple, verifier);
        }
        if (vr.status == LBool::SAT) {
            if (!contains_point_vec(cex_points_, vr.cex_point)) {
                cex_points_.push_back(std::move(vr.cex_point));
            }
        } else {
            saw_incomplete = true;
        }
        rejected_tuples.insert(tuple);
        return std::nullopt;
    };

    // Enumerate tuples in ascending total-size sum order (fair product search).
    for (uint32_t total_budget = min_sum;; ++total_budget) {
        if (is_timed_out()) {
            return SynthResult{SynthStatus::UNKNOWN, {}};
        }
        if (opts_.max_candidates > 0 && stats_.candidates_enumerated >= opts_.max_candidates) {
            return SynthResult{SynthStatus::UNKNOWN, {}};
        }

        // Load all candidates needed for `total_budget`.
        bool all_exhausted = true;
        uint32_t sum_max = 0;
        for (size_t i = 0; i < n_funs; ++i) {
            uint32_t other_min = min_sum - min_nonempty_size[i];
            uint32_t need = (total_budget >= other_min) ? (total_budget - other_min) : 0;
            ensure_loaded(i, need);
            if (!enums[i]->is_exhausted() || pending_peek[i] != nullptr) {
                all_exhausted = false;
            }
            sum_max += max_loaded_size[i];
        }
        if (all_exhausted && total_budget > sum_max) {
            if (saw_incomplete || is_timed_out() || opts_.max_size > 0) {
                return SynthResult{SynthStatus::UNKNOWN, {}};
            }
            return SynthResult{SynthStatus::NO_SOLUTION, {}};
        }

        // Fast diagonal probe on newly loaded sizes for homogeneous multi-function specs.
        if (can_probe_diagonal && max_loaded_size[0] > diag_probed_max_sz) {
            std::vector<Term*> diag_tuple(n_funs, nullptr);
            for (uint32_t sz = diag_probed_max_sz + 1; sz <= max_loaded_size[0]; ++sz) {
                if (sz >= by_size[0].size() || by_size[0][sz].empty()) continue;
                for (Term* cand : by_size[0][sz]) {
                    if (is_timed_out()) return SynthResult{SynthStatus::UNKNOWN, {}};
                    if (opts_.max_candidates > 0 &&
                        stats_.candidates_enumerated >= opts_.max_candidates) {
                        return SynthResult{SynthStatus::UNKNOWN, {}};
                    }
                    if (!passes_solo_constraints(0, cand)) continue;
                    diag_tuple[0] = cand;
                    bool solo_ok = true;
                    for (size_t k = 1; k < n_funs; ++k) {
                        Term* mapped = cand;
                        std::unordered_map<TermVariable*, Term*> rename;
                        for (size_t pi = 0; pi < conj_.synth_funs[0].params.size(); ++pi) {
                            if (conj_.synth_funs[0].params[pi] != conj_.synth_funs[k].params[pi]) {
                                rename[conj_.synth_funs[0].params[pi]] = conj_.synth_funs[k].params[pi];
                            }
                        }
                        if (!rename.empty()) mapped = substitute_term(th_, cand, rename);
                        if (!passes_solo_constraints(k, mapped)) {
                            solo_ok = false;
                            break;
                        }
                        diag_tuple[k] = mapped;
                    }
                    if (!solo_ok) continue;
                    if (auto res = evaluate_tuple(diag_tuple); res.has_value()) {
                        return *res;
                    }
                }
            }
            diag_probed_max_sz = max_loaded_size[0];
        }

        // Backtrack over size partitions `sum(sz_i) == total_budget` and candidate tuples.
        std::vector<Term*> cur_tuple(n_funs, nullptr);
        std::optional<SynthResult> found;

        std::function<void(size_t, uint32_t)> dfs = [&](size_t fi, uint32_t rem) {
            if (found.has_value() || is_timed_out()) return;
            if (opts_.max_candidates > 0 && stats_.candidates_enumerated >= opts_.max_candidates) return;

            if (fi == n_funs) {
                found = evaluate_tuple(cur_tuple);
                return;
            }

            uint32_t tail_min = 0;
            for (size_t k = fi + 1; k < n_funs; ++k) tail_min += min_nonempty_size[k];
            if (rem < tail_min) return;
            uint32_t max_sz = std::min<uint32_t>(rem - tail_min, max_loaded_size[fi]);

            uint32_t start_sz = (fi + 1 == n_funs) ? rem : min_nonempty_size[fi];
            if (start_sz > max_sz) return;

            for (uint32_t sz = start_sz; sz <= max_sz; ++sz) {
                if (sz >= by_size[fi].size() || by_size[fi][sz].empty()) continue;
                for (Term* cand : by_size[fi][sz]) {
                    if (!passes_solo_constraints(fi, cand)) continue;
                    cur_tuple[fi] = cand;
                    dfs(fi + 1, rem - sz);
                    if (found.has_value() || is_timed_out()) return;
                }
            }
        };

        dfs(0, total_budget);
        if (found.has_value()) {
            return *found;
        }
    }
}

} // namespace helix::sygus

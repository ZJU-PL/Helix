#include "chc/engines/symabs/chc_symabs.hpp"

#include "chc/chc_verifier.hpp"
#include "chc/engines/symabs/chc_symabs_alpha.hpp"
#include "chc/engines/symabs/chc_symabs_lbe.hpp"
#include "chc/engines/symabs/chc_symabs_witness.hpp"
#include "chc/engines/symabs/chc_symabs_wto.hpp"
#include "convert/smt_affine_term.hpp"
#include "logic/smtlib_constants.hpp"
#include "logic/term_utils.hpp"

#include <algorithm>
#include <map>
#include <optional>
#include <queue>
#include <unordered_set>

namespace helix::chc {

namespace {

bool is_guard_num_sort(const Sort* s) noexcept {
    if (!s) return false;
    const Sort* rs = s->real_sort();
    return rs->is_int_sort() || rs->is_real_sort();
}

bool guard_rational_reasonable(const Rational& r) noexcept {
    if (!r.is_rational()) return false;
    if (r.is_small()) return true;
    return r.numerator().bit_length() <= 64 && r.denominator().bit_length() <= 32;
}

Term* ensure_guard_sort(Theory& th, Term* t, Sort* target_sort) {
    if (!t || !target_sort) return t;
    Sort* s = t->sort()->real_sort();
    if (s->equals_sort(target_sort)) return t;
    if (s->is_int_sort() && target_sort->is_real_sort()) {
        Sort* ps[1] = {th.int_sort()};
        return th.term(th.get_function(smtlib::TO_REAL, ps), t);
    }
    return t;
}

struct CanonicalGuard {
    bool is_eq = false;
    bool is_strict = false; // True only for Real `<`
    bool is_int_only = true;
    std::vector<uint32_t> var_idxs;
    std::vector<Rational> coeffs;
    Rational rhs = Rational::zero();
    Term* term = nullptr;

    bool same_key(const CanonicalGuard& o) const noexcept {
        return is_eq == o.is_eq && is_strict == o.is_strict &&
               var_idxs == o.var_idxs && coeffs == o.coeffs && rhs == o.rhs;
    }
};

Term* build_canonical_guard_term(Theory& th, const RelSym& rs, const CanonicalGuard& g) {
    if (g.var_idxs.empty()) return nullptr;
    Sort* target = g.is_int_only ? th.int_sort() : th.real_sort();
    std::vector<Term*> summands;
    summands.reserve(g.var_idxs.size());
    for (size_t i = 0; i < g.var_idxs.size(); ++i) {
        if (g.var_idxs[i] >= rs.canonical_params.size()) return nullptr;
        Term* v = ensure_guard_sort(th, rs.canonical_params[g.var_idxs[i]], target);
        const Rational& c = g.coeffs[i];
        if (c.is_one()) {
            summands.push_back(v);
        } else if (c.is_mone()) {
            Sort* ps1[1] = {target};
            summands.push_back(th.term(th.get_function(smtlib::MINUS, ps1), v));
        } else {
            Sort* ps2[2] = {target, target};
            Term* ct = th.constant(c, target);
            summands.push_back(th.term(th.get_function(smtlib::MUL, ps2), ct, v));
        }
    }
    Term* lhs = summands[0];
    if (summands.size() > 1) {
        std::vector<Sort*> ps(summands.size(), target);
        lhs = th.term(th.get_function(smtlib::PLUS, ps), summands);
    }
    Term* rhs_t = th.constant(g.rhs, target);
    if (g.is_eq) return th.mk_eq(lhs, rhs_t);
    Sort* ps2[2] = {target, target};
    std::string_view op = g.is_strict ? smtlib::LT : smtlib::LEQ;
    return th.term(th.get_function(op, ps2), lhs, rhs_t);
}

bool try_canonicalize_guard_from_affine(Theory& th,
                                        const RelSym& rs,
                                        std::string_view op,
                                        const std::map<uint32_t, Rational>& raw_coeffs,
                                        const Rational& raw_const,
                                        CanonicalGuard& out) {
    if (raw_coeffs.empty() || raw_coeffs.size() > 2) return false;
    if (!guard_rational_reasonable(raw_const)) return false;

    // Clear denominators and normalize so leading variable has small positive integer coeff.
    BigInt lcm_den(1);
    bool is_int_only = true;
    for (const auto& [idx, c] : raw_coeffs) {
        if (idx >= rs.arity() || !guard_rational_reasonable(c)) return false;
        if (!rs.arg_sorts[idx]->real_sort()->is_int_sort()) is_int_only = false;
        BigInt d = c.denominator();
        BigInt g = BigInt::gcd(lcm_den, d);
        lcm_den = (lcm_den / g) * d;
        if (lcm_den.bit_length() > 16) return false;
    }
    BigInt g_num(0);
    std::vector<std::pair<uint32_t, BigInt>> scaled;
    scaled.reserve(raw_coeffs.size());
    for (const auto& [idx, c] : raw_coeffs) {
        BigInt n = c.numerator() * (lcm_den / c.denominator());
        if (n.is_zero()) continue;
        g_num = g_num.is_zero() ? n.abs() : BigInt::gcd(g_num, n.abs());
        scaled.emplace_back(idx, std::move(n));
    }
    if (scaled.empty() || g_num.is_zero()) return false;

    // Raw relation is: (sum raw_coeffs * x) + raw_const `op` 0
    // After multiplying by positive scale = lcm_den / g_num:
    //   (sum (n/g_num) * x) `op` (-raw_const * lcm_den / g_num)
    const bool lead_neg = scaled[0].second.is_negative();
    Rational scale = Rational::value_of(lcm_den, g_num);
    Rational rhs = raw_const.negate().mul(scale);
    if (!guard_rational_reasonable(rhs)) return false;

    out = CanonicalGuard{};
    out.is_int_only = is_int_only;
    out.var_idxs.reserve(scaled.size());
    out.coeffs.reserve(scaled.size());
    for (const auto& [idx, n] : scaled) {
        BigInt cn = n / g_num;
        if (lead_neg) cn = -cn;
        if (cn.abs() > BigInt(8)) return false;
        out.var_idxs.push_back(idx);
        out.coeffs.push_back(Rational::value_of(cn));
    }
    if (lead_neg) {
        rhs = rhs.negate();
        if (op == smtlib::LEQ) op = smtlib::GEQ;
        else if (op == smtlib::GEQ) op = smtlib::LEQ;
        else if (op == smtlib::LT) op = smtlib::GT;
        else if (op == smtlib::GT) op = smtlib::LT;
    }

    if (op == smtlib::EQUALS || op == smtlib::DISTINCT) {
        if (is_int_only && !rhs.is_integral()) return false;
        out.is_eq = true;
        out.is_strict = false;
        out.rhs = rhs;
    } else if (is_int_only) {
        // Canonicalize every Int inequality & its complement to the exact same `(<= expr bound)`.
        out.is_eq = false;
        out.is_strict = false;
        if (op == smtlib::LEQ || op == smtlib::GT) {
            out.rhs = rhs.floor();
        } else if (op == smtlib::LT || op == smtlib::GEQ) {
            Rational ceil_m1 = rhs.is_integral() ? rhs.sub(Rational::one()) : rhs.floor();
            out.rhs = ceil_m1;
        } else {
            return false;
        }
    } else {
        out.is_eq = false;
        if (op == smtlib::LEQ || op == smtlib::GT) {
            out.is_strict = false;
            out.rhs = rhs;
        } else if (op == smtlib::LT || op == smtlib::GEQ) {
            out.is_strict = true;
            out.rhs = rhs;
        } else {
            return false;
        }
    }

    out.term = build_canonical_guard_term(th, rs, out);
    return out.term != nullptr;
}

void collect_guard_arith_atoms(const Term* root, std::vector<const ApplicationTerm*>& out) {
    if (!root) return;
    std::unordered_set<const Term*> vis;
    std::vector<const Term*> stk{root};
    while (!stk.empty()) {
        const Term* cur = stk.back();
        stk.pop_back();
        if (!cur || !vis.insert(cur).second) continue;
        if (cur->is_annotated()) {
            stk.push_back(cur->as_annot()->subterm());
        } else if (cur->is_let()) {
            for (Term* v : cur->as_let()->values()) stk.push_back(v);
            stk.push_back(cur->as_let()->subterm());
        } else if (cur->is_application()) {
            const auto* app = cur->as_app();
            std::string_view fn = app->function()->name();
            if ((fn == smtlib::LEQ || fn == smtlib::LT || fn == smtlib::GEQ ||
                 fn == smtlib::GT || fn == smtlib::EQUALS || fn == smtlib::DISTINCT) &&
                app->num_params() == 2 && is_guard_num_sort(app->param(0)->sort())) {
                out.push_back(app);
            }
            for (Term* p : app->parameters()) stk.push_back(p);
        }
    }
}

// Build var -> param_idx map for `app`, extended with top-level direct var-to-var equalities
// from `constraint` (sound aliasing inside a conjunction).
std::unordered_map<TermVariable*, uint32_t> build_extended_var_map(const RelApp& app,
                                                                   Term* constraint) {
    std::unordered_map<TermVariable*, uint32_t> vmap;
    for (uint32_t i = 0; i < app.args.size(); ++i) {
        if (app.args[i] && app.args[i]->is_variable()) {
            vmap.emplace(app.args[i]->as_var(), i);
        }
    }
    if (!constraint) return vmap;
    std::vector<Term*> conjs;
    flatten_conjunction(constraint, conjs);
    bool changed = true;
    for (int round = 0; changed && round < 4; ++round) {
        changed = false;
        for (Term* c : conjs) {
            if (!c || !c->is_application()) continue;
            const auto* eq = c->as_app();
            if (eq->function()->name() != smtlib::EQUALS || eq->num_params() != 2) continue;
            Term* a = eq->param(0);
            Term* b = eq->param(1);
            if (!a || !b || !a->is_variable() || !b->is_variable()) continue;
            auto ita = vmap.find(a->as_var());
            auto itb = vmap.find(b->as_var());
            if (ita != vmap.end() && itb == vmap.end()) {
                vmap.emplace(b->as_var(), ita->second);
                changed = true;
            } else if (itb != vmap.end() && ita == vmap.end()) {
                vmap.emplace(a->as_var(), itb->second);
                changed = true;
            }
        }
    }
    return vmap;
}

void extract_guards_from_term_for_app(Theory& th,
                                      const RelSym& rs,
                                      const RelApp& app,
                                      Term* constraint,
                                      bool include_direct_const_args,
                                      std::vector<CanonicalGuard>& out) {
    auto push_unique = [&](CanonicalGuard&& g) {
        for (const auto& ex : out) {
            if (ex.same_key(g)) return;
        }
        out.push_back(std::move(g));
    };

    if (include_direct_const_args) {
        for (uint32_t i = 0; i < app.args.size() && i < rs.arity(); ++i) {
            Term* a = app.args[i];
            if (!a || a->is_variable() || !is_guard_num_sort(a->sort())) continue;
            SMTAffineTerm aff = SMTAffineTerm::from_term(a);
            if (!aff.is_constant()) continue;
            std::map<uint32_t, Rational> cm{{i, Rational::one()}};
            CanonicalGuard cg;
            if (try_canonicalize_guard_from_affine(
                    th, rs, smtlib::EQUALS, cm, aff.constant().negate(), cg)) {
                push_unique(std::move(cg));
            }
        }
    }

    if (!constraint) return;
    auto vmap = build_extended_var_map(app, constraint);
    std::vector<const ApplicationTerm*> atoms;
    collect_guard_arith_atoms(constraint, atoms);

    for (const ApplicationTerm* atom : atoms) {
        SMTAffineTerm diff = SMTAffineTerm::from_term(atom->param(0));
        diff.add(Rational::mone(), SMTAffineTerm::from_term(atom->param(1)));
        if (!guard_rational_reasonable(diff.constant())) continue;
        std::map<uint32_t, Rational> coeffs;
        bool ok = true;
        for (const auto& entry : diff.summands()) {
            Term* sym = entry.key;
            const Rational& coeff = entry.value;
            if (coeff.is_zero()) continue;
            if (!sym || !sym->is_variable()) {
                ok = false;
                break;
            }
            auto it = vmap.find(sym->as_var());
            if (it == vmap.end()) {
                ok = false;
                break;
            }
            auto [mit, ins] = coeffs.emplace(it->second, coeff);
            if (!ins) {
                mit->second = mit->second.add(coeff);
                if (mit->second.is_zero()) coeffs.erase(mit);
            }
        }
        if (!ok || coeffs.empty()) continue;
        CanonicalGuard cg;
        if (try_canonicalize_guard_from_affine(
                th, rs, atom->function()->name(), coeffs, diff.constant(), cg)) {
            push_unique(std::move(cg));
        }
    }
}

} // namespace

SymAbsDomainKind parse_symabs_domain(std::string_view name) noexcept {
    if (name == "interval") return SymAbsDomainKind::Interval;
    if (name == "zone") return SymAbsDomainKind::Zone;
    if (name == "octagon" || name == "oct") return SymAbsDomainKind::Octagon;
    if (name == "poly" || name == "polytemplate" || name == "template") {
        return SymAbsDomainKind::PolyTemplate;
    }
    return SymAbsDomainKind::Auto;
}

std::string_view symabs_domain_name(SymAbsDomainKind kind) noexcept {
    switch (kind) {
        case SymAbsDomainKind::Auto: return "auto";
        case SymAbsDomainKind::Interval: return "interval";
        case SymAbsDomainKind::Zone: return "zone";
        case SymAbsDomainKind::Octagon: return "octagon";
        case SymAbsDomainKind::PolyTemplate: return "poly";
    }
    return "auto";
}

bool ChcSymAbs::is_applicable(const ChcProblem& prob, std::string* out_reason) {
    if (prob.rels.empty() || prob.clauses.empty()) {
        if (out_reason) *out_reason = "no-active-relations";
        return false;
    }
    if (prob.has_quantifiers_in_constraints()) {
        if (out_reason) *out_reason = "quantified-constraint-not-supported";
        return false;
    }
    if (prob.has_bv()) {
        if (out_reason) *out_reason = "bv-not-supported";
        return false;
    }
    bool any_num_or_bool = false;
    for (const RelSym& rs : prob.rels) {
        if (rs.arg_sorts.empty()) {
            any_num_or_bool = true;
            break;
        }
        for (Sort* s : rs.arg_sorts) {
            if (!s) continue;
            const Sort* rs_s = s->real_sort();
            if (rs_s->is_int_sort() || rs_s->is_real_sort() || rs_s->is_bool_sort()) {
                any_num_or_bool = true;
                break;
            }
        }
        if (any_num_or_bool) break;
    }
    if (!any_num_or_bool) {
        if (out_reason) *out_reason = "no-numeric-or-bool-params";
        return false;
    }
    return true;
}

struct ChcSymAbsSession::Impl {
    const ChcProblem& orig_prob;
    SymAbsConfig cfg;
    SessionTimeoutProxy timeout_proxy;

    bool applicable = true;
    bool initialized = false;
    std::string inapp_reason;

    SymAbsLbeResult lbe;
    const ChcProblem* work_prob = nullptr;
    SymAbsWto wto;
    std::vector<RelAffineInvariant> owned_karr;
    const std::vector<RelAffineInvariant>* karr_ptr = nullptr;
    SymAbsThresholds thresholds;
    SymAbsPacking packing;

    SymAbsDomainKind cur_domain = SymAbsDomainKind::Interval;
    std::vector<RelDomainLayout> layouts;
    std::vector<PartitionedRelState> states;
    std::vector<std::vector<Term*>> rel_guards; // Demand-driven arithmetic partition guards per rel
    std::vector<uint32_t> head_widen_iters;
    std::vector<std::map<uint8_t, uint32_t>> part_widen_iters;
    std::vector<uint32_t> inner_reset_budget;
    std::vector<std::optional<ClauseAlphaContext>> clause_ctxs;
    std::vector<std::optional<PartitionedRelState>> fact_posts;

    bool facts_seeded = false;
    bool ascending_converged = false;
    bool narrowing_done = false;
    bool restarted_domain = false;
    bool guard_refined_domain = false;
    bool finished_domain = false;
    bool solved_sat = false;
    bool solved_unsat = false;
    uint32_t last_violated_query = UINT32_MAX;
    std::vector<PartitionedRelState> ascending_snapshot;
    ChcSolution cached_sat_solution;
    ChcCounterexample cached_cex;
    std::unique_ptr<SymAbsWitnessProber> witness_prober;
    std::unordered_map<uint32_t, std::vector<Term*>> cached_invariants;

    uint32_t total_iterations = 0;
    uint32_t total_alpha_calls = 0;

    Impl(const ChcProblem& p, const SymAbsConfig& c)
        : orig_prob(p), cfg(c) {
        applicable = ChcSymAbs::is_applicable(orig_prob, &inapp_reason);
        cur_domain = (cfg.domain == SymAbsDomainKind::Auto)
                         ? SymAbsDomainKind::Interval
                         : cfg.domain;
    }

    bool ensure_initialized() {
        if (initialized) return true;
        if (!applicable) return false;
        if (terminated()) return false;

        // 1. Optional controlled cutpoint LBE (respects active timeout_proxy)
        if (cfg.enable_lbe) {
            SymAbsLbeConfig lcfg;
            lcfg.max_lbe_dag_nodes = cfg.max_lbe_dag_nodes;
            lcfg.max_lbe_clauses = cfg.max_lbe_clauses;
            lbe = ChcSymAbsLbe::run(orig_prob, lcfg, &timeout_proxy);
            work_prob = lbe.problem ? lbe.problem.get() : &orig_prob;
        } else {
            work_prob = &orig_prob;
        }
        if (terminated()) return false;

        // 2. Bourdoncle WTO
        wto = SymAbsWto::build(*work_prob);

        // 3. Karr affine invariant pre-analysis (for thresholds, clustering & PolyTemplate)
        if (cfg.use_karr_seed) {
            if (cfg.precomputed_karr && !lbe.modified) {
                karr_ptr = cfg.precomputed_karr;
            } else if (!work_prob->has_bv() && work_prob->rels.size() <= 256) {
                owned_karr = KarrAffineAnalyzer::analyze(*work_prob, &timeout_proxy);
                karr_ptr = &owned_karr;
            }
        }
        if (terminated()) return false;

        // 4. Threshold mining & variable packing
        thresholds = SymAbsThresholds::mine(*work_prob, karr_ptr);
        packing = SymAbsPacking::build(*work_prob, cfg.max_oct_cluster,
                                       cfg.max_extra_templates, karr_ptr);

        init_domain(cur_domain);
        initialized = true;
        return true;
    }

    void init_domain(SymAbsDomainKind dom, bool keep_guards = false) {
        cur_domain = (dom == SymAbsDomainKind::Auto) ? SymAbsDomainKind::Interval : dom;
        const size_t R = work_prob->rels.size();
        const size_t C = work_prob->clauses.size();

        if (!keep_guards || rel_guards.size() != R) {
            rel_guards.assign(R, {});
        }
        layouts.clear();
        layouts.reserve(R);
        states.clear();
        states.reserve(R);
        for (size_t r = 0; r < R; ++r) {
            layouts.push_back(RelDomainLayout::build(
                work_prob->rels[r], packing.rels[r], cur_domain,
                cfg.max_partition_bits, rel_guards[r]));
            states.push_back(PartitionedRelState::bottom(layouts.back()));
        }
        head_widen_iters.assign(R, 0);
        part_widen_iters.clear();
        part_widen_iters.resize(R);
        inner_reset_budget.assign(R, 2u);
        clause_ctxs.clear();
        clause_ctxs.resize(C);
        fact_posts.clear();
        fact_posts.resize(C);

        facts_seeded = false;
        ascending_converged = false;
        narrowing_done = false;
        restarted_domain = false;
        if (!keep_guards) guard_refined_domain = false;
        finished_domain = false;
        solved_sat = false;
        last_violated_query = UINT32_MAX;
        ascending_snapshot.clear();
        if (!keep_guards) cached_invariants.clear();
    }

    // Softly refresh threshold-widening budgets of strict inner WTO heads when an outer loop
    // head ascends (never resetting below `widening_delay`, preserving Mine's unclosed-left
    // invariant and strictly capping resets to `inner_reset_budget`).
    void refresh_inner_threshold_budgets(const std::vector<WtoElement>& elems) {
        for (const WtoElement& el : elems) {
            if (!el.is_component) continue;
            const uint32_t ih = el.head;
            if (ih < inner_reset_budget.size() && inner_reset_budget[ih] > 0) {
                bool refreshed = false;
                if (head_widen_iters[ih] > cfg.widening_delay) {
                    head_widen_iters[ih] = cfg.widening_delay;
                    refreshed = true;
                }
                for (auto& [mask, cnt] : part_widen_iters[ih]) {
                    (void)mask;
                    if (cnt > cfg.widening_delay) {
                        cnt = cfg.widening_delay;
                        refreshed = true;
                    }
                }
                if (refreshed) --inner_reset_budget[ih];
            }
            if (!el.body.empty()) refresh_inner_threshold_budgets(el.body);
        }
    }

    bool domain_has_new_templates(SymAbsDomainKind cand) const noexcept {
        if (cand == SymAbsDomainKind::Zone || cand == SymAbsDomainKind::Octagon) {
            for (const auto& rp : packing.rels) {
                for (const auto& cl : rp.clusters) {
                    if (cl.size() >= 2) return true;
                }
            }
            return false;
        }
        if (cand == SymAbsDomainKind::PolyTemplate) {
            for (const auto& rp : packing.rels) {
                if (!rp.extra_templates.empty()) return true;
            }
            return false;
        }
        return true;
    }

    bool escalate() {
        if (!applicable || solved_sat || solved_unsat) return false;
        if (!ensure_initialized()) return false;
        SymAbsDomainKind next = cur_domain;
        while (true) {
            if (next == SymAbsDomainKind::Interval) next = SymAbsDomainKind::Zone;
            else if (next == SymAbsDomainKind::Zone) next = SymAbsDomainKind::Octagon;
            else if (next == SymAbsDomainKind::Octagon) next = SymAbsDomainKind::PolyTemplate;
            else return false;

            if (domain_has_new_templates(next)) {
                init_domain(next);
                return true;
            }
        }
    }

    bool terminated() const noexcept {
        return timeout_proxy.is_termination_requested();
    }

    ClauseAlphaContext& get_clause_ctx(uint32_t ci) {
        if (!clause_ctxs[ci].has_value()) {
            const uint32_t h = work_prob->clauses[ci].head->rel_id;
            clause_ctxs[ci] = ClauseAlphaContext::build(
                *work_prob, ci, layouts[h], &timeout_proxy, cfg.sat_solver);
        }
        return *clause_ctxs[ci];
    }

    // Evaluate all incoming clauses to `rel_id` and return their joined postcondition.
    bool eval_incoming(uint32_t rel_id,
                       bool is_narrowing,
                       bool use_head_hint,
                       PartitionedRelState& out_cand) {
        out_cand = PartitionedRelState::bottom(layouts[rel_id]);
        for (uint32_t ci : wto.incoming[rel_id]) {
            if (terminated()) return false;
            const HornClause& c = work_prob->clauses[ci];
            if (c.body.empty()) {
                if (!fact_posts[ci].has_value()) {
                    ClauseAlphaContext& ctx = get_clause_ctx(ci);
                    AlphaClauseResult ar = compute_clause_post(
                        *work_prob, ctx, layouts, states, nullptr, &timeout_proxy);
                    total_alpha_calls += ar.symba_calls;
                    if (!ar.ok) return false;
                    fact_posts[ci] = std::move(ar.post);
                }
                if (!fact_posts[ci]->is_bottom()) {
                    out_cand = PartitionedRelState::join(layouts[rel_id], out_cand, *fact_posts[ci]);
                }
                continue;
            }
            const PartitionedRelState* hint =
                (!is_narrowing && use_head_hint && !states[rel_id].is_bottom())
                    ? &states[rel_id]
                    : nullptr;
            ClauseAlphaContext& ctx = get_clause_ctx(ci);
            AlphaClauseResult ar = compute_clause_post(
                *work_prob, ctx, layouts, states, hint, &timeout_proxy);
            total_alpha_calls += ar.symba_calls;
            if (!ar.ok) return false;
            if (!ar.infeasible && !ar.post.is_bottom()) {
                out_cand = PartitionedRelState::join(layouts[rel_id], out_cand, ar.post);
            }
        }
        if (!out_cand.is_bottom()) {
            out_cand.close_all(layouts[rel_id]);
        }
        return true;
    }

    // Stabilize a Bourdoncle WTO element list. Returns false if aborted by timeout/iter cap.
    bool stabilize_list(const std::vector<WtoElement>& elems,
                        uint32_t max_iters,
                        bool* out_changed = nullptr) {
        for (const WtoElement& el : elems) {
            if (terminated()) return false;
            if (max_iters > 0 && total_iterations >= max_iters) return false;

            if (!el.is_component) {
                ++total_iterations;
                PartitionedRelState cand;
                if (!eval_incoming(el.head, /*is_narrowing=*/false, /*use_head_hint=*/true, cand)) {
                    return false;
                }
                if (!cand.is_leq(states[el.head])) {
                    states[el.head] = PartitionedRelState::join(layouts[el.head], states[el.head], cand);
                    states[el.head].close_all(layouts[el.head]);
                    if (out_changed) *out_changed = true;
                }
                continue;
            }

            // Component(head, body): iterate until BOTH head AND body are stable.
            // In CHC hypergraphs, an SCC may have entry edges entering a body node rather
            // than `head`, so `states[head]` can initially be BOTTOM while `el.body` is
            // reachable; therefore we must evaluate `el.body` at least once on `first_pass`
            // even if `states[head]` is currently BOTTOM.
            const uint32_t h = el.head;
            bool first_pass = true;
            while (true) {
                if (terminated()) return false;
                if (max_iters > 0 && total_iterations >= max_iters) return false;
                ++total_iterations;

                PartitionedRelState cand;
                if (!eval_incoming(h, /*is_narrowing=*/false, /*use_head_hint=*/true, cand)) {
                    return false;
                }

                const bool stable = cand.is_leq(states[h]);
                if (stable) {
                    if (first_pass && !el.body.empty()) {
                        first_pass = false;
                        bool body_changed = false;
                        if (!stabilize_list(el.body, max_iters, &body_changed)) return false;
                        if (body_changed) {
                            if (out_changed) *out_changed = true;
                            continue;
                        }
                    }
                    break;
                }

                // Per-partition delayed threshold widening (never consumes delay on BOTTOM;
                // preserves Mine 2006 unclosed-left discipline once widening starts).
                const bool was_bottom = states[h].is_bottom();
                states[h] = PartitionedRelState::widen_with_counters(
                    layouts[h], states[h], cand, &thresholds,
                    cfg.widening_delay, cfg.max_threshold_widening_steps,
                    head_widen_iters[h], part_widen_iters[h]);
                if (out_changed) *out_changed = true;
                first_pass = false;

                if (!el.body.empty()) {
                    if (!was_bottom) refresh_inner_threshold_budgets(el.body);
                    if (!stabilize_list(el.body, max_iters, out_changed)) return false;
                }
            }
        }
        return true;
    }

    // Collect WTO vertices in traversal order (for narrowing passes).
    void collect_wto_order(const std::vector<WtoElement>& elems, std::vector<uint32_t>& out) const {
        for (const WtoElement& el : elems) {
            out.push_back(el.head);
            if (el.is_component) collect_wto_order(el.body, out);
        }
    }

    ChcSolution build_work_solution(const std::vector<PartitionedRelState>& st) const {
        Theory& th = *work_prob->th;
        ChcSolution sol;
        for (size_t r = 0; r < work_prob->rels.size(); ++r) {
            const RelSym& rs = work_prob->rels[r];
            Term* inv = st[r].concretize(th, rs, layouts[r]);
            sol.set(rs.id, rs.fn, rs.canonical_params, inv);
        }
        return sol;
    }

    // Independently check that `sol` satisfies every non-query Horn clause of `work_prob`.
    bool verify_non_query_inductiveness(const ChcSolution& sol) {
        Theory& th = *work_prob->th;
        for (const HornClause& c : work_prob->clauses) {
            if (c.is_query()) continue;
            if (terminated()) return false;
            std::vector<Term*> parts;
            if (c.constraint && c.constraint != th.true_term()) parts.push_back(c.constraint);
            for (const RelApp& b : c.body) {
                Term* bt = sol.substitute_app(th, *work_prob, b);
                if (bt == th.false_term()) {
                    parts.clear();
                    parts.push_back(th.false_term());
                    break;
                }
                if (bt != th.true_term()) parts.push_back(bt);
            }
            if (parts.size() == 1 && parts[0] == th.false_term()) continue;
            Term* ht = sol.substitute_app(th, *work_prob, *c.head);
            if (ht == th.true_term()) continue;
            parts.push_back(th.mk_not(ht));

            if (work_prob->has_datatypes()) {
                std::vector<Term*> dt_ax;
                ChcVerifier::collect_dt_size_axioms(th, parts, dt_ax);
                for (Term* ax : dt_ax) parts.push_back(ax);
            }

            ChcWorkerSolver worker(th, WorkerMode::Standard, 0, &timeout_proxy, cfg.sat_solver);
            for (Term* p : parts) worker.assert_formula(p);
            LBool r = worker.check_sat();
            if (r != LBool::UNSAT) return false;
        }
        return true;
    }

    // Check all query clauses under `sol`. Returns true iff every query is UNSAT.
    // On any SAT query, mines extra linear templates for PolyTemplate escalation.
    bool check_queries(const ChcSolution& sol) {
        Theory& th = *work_prob->th;
        bool all_unsat = true;
        for (uint32_t ci : wto.query_clauses) {
            if (terminated()) return false;
            const HornClause& c = work_prob->clauses[ci];
            std::vector<Term*> parts;
            if (c.constraint && c.constraint != th.true_term()) parts.push_back(c.constraint);
            for (const RelApp& b : c.body) {
                Term* bt = sol.substitute_app(th, *work_prob, b);
                if (bt == th.false_term()) {
                    parts.clear();
                    parts.push_back(th.false_term());
                    break;
                }
                if (bt != th.true_term()) parts.push_back(bt);
            }
            if (parts.size() == 1 && parts[0] == th.false_term()) continue;
            if (work_prob->has_datatypes()) {
                std::vector<Term*> dt_ax;
                ChcVerifier::collect_dt_size_axioms(th, parts, dt_ax);
                for (Term* ax : dt_ax) parts.push_back(ax);
            }
            ChcWorkerSolver worker(th, WorkerMode::Standard, 0, &timeout_proxy, cfg.sat_solver);
            for (Term* p : parts) worker.assert_formula(p);
            LBool r = worker.check_sat();
            if (r != LBool::UNSAT) {
                all_unsat = false;
                last_violated_query = ci;
                // Mine extra linear templates from violated query guard for PolyTemplate escalation.
                if (cfg.max_extra_templates > 0 && c.constraint) {
                    for (const RelApp& b : c.body) {
                        std::unordered_map<TermVariable*, uint32_t> vmap;
                        for (uint32_t pi = 0; pi < b.args.size(); ++pi) {
                            if (b.args[pi] && b.args[pi]->is_variable()) {
                                vmap.emplace(b.args[pi]->as_var(), pi);
                            }
                        }
                        SymAbsPacking::add_extra_templates_from_term(
                            *work_prob, b.rel_id, c.constraint, vmap,
                            packing.rels[b.rel_id].extra_templates, cfg.max_extra_templates);
                    }
                }
                break;
            }
        }
        return all_unsat;
    }

    // Export compact, globally 1-inductive invariants on all original relations
    // (back-translating through LBE when LBE eliminated intermediate predicates so
    // the full exported invariant set remains jointly 1-inductive on `orig_prob`).
    void extract_inductive_hints(const std::vector<PartitionedRelState>& st,
                                 const ChcSolution& work_sol) {
        cached_invariants.clear();
        Theory& th = *orig_prob.th;
        ChcSolution orig_sol = lbe.modified
                                   ? lbe.back_translators.translate_solution(th, work_sol)
                                   : work_sol;
        for (size_t r = 0; r < orig_prob.rels.size(); ++r) {
            std::vector<Term*> atoms;
            if (!lbe.eliminated_rels.count(static_cast<uint32_t>(r)) && r < st.size()) {
                st[r].collect_inductive_atoms(th, work_prob->rels[r], layouts[r], atoms);
            } else if (const RelInvariant* inv = orig_sol.find(static_cast<uint32_t>(r));
                       inv && inv->body) {
                flatten_conjunction(inv->body, atoms);
            }
            std::vector<Term*> clean;
            std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen;
            for (Term* a : atoms) {
                if (clean.size() >= 16u) break;
                if (!a || a == th.true_term() || term_has_leaked_aux_symbol(a)) continue;
                if (dag_size(a) > 32u) continue;
                if (seen.insert(a).second) clean.push_back(a);
            }
            if (!clean.empty()) {
                cached_invariants[static_cast<uint32_t>(r)] = std::move(clean);
            }
        }
    }

    // Demand-driven semantic guard splitting (Method 4): triggered ONLY when an unpartitioned
    // pass converged to a verified post-fixpoint that failed safety query `violated_qci`.
    // Uses two general semantic rules without static guessing:
    //   Rule 1 (Phase-Separating Branch Guards): on WTO heads in the query's backward cone,
    //     select recursive inequality guards `g` that are non-trivial on converged `I[h]`
    //     yet strictly one-sided on `h`'s cross-SCC entry states `entry[h]`.
    //   Rule 2 (Query-Precondition Guards): on predicates in the violated query (and up to
    //     3 copy-propagation hops upstream), select non-trivial query atoms prioritizing
    //     preserved (invariant) and branch-tested input parameters.
    bool mine_demand_guards(uint32_t violated_qci, const ChcSolution& work_sol) {
        if (violated_qci >= work_prob->clauses.size() || cfg.max_partition_bits == 0) {
            return false;
        }
        const size_t R = work_prob->rels.size();
        const HornClause& qclause = work_prob->clauses[violated_qci];
        if (qclause.body.empty()) return false;

        // 1. Reverse BFS to collect predicates in the backward-reachable cone of the violated query.
        std::vector<bool> in_cone(R, false);
        std::queue<uint32_t> bfs;
        for (const RelApp& b : qclause.body) {
            if (b.rel_id < R && !in_cone[b.rel_id]) {
                in_cone[b.rel_id] = true;
                bfs.push(b.rel_id);
            }
        }
        while (!bfs.empty()) {
            uint32_t cur = bfs.front();
            bfs.pop();
            for (uint32_t ci : wto.incoming[cur]) {
                for (const RelApp& b : work_prob->clauses[ci].body) {
                    if (b.rel_id < R && !in_cone[b.rel_id]) {
                        in_cone[b.rel_id] = true;
                        bfs.push(b.rel_id);
                    }
                }
            }
        }

        Theory& th = *work_prob->th;
        const size_t max_total_bits = std::min<size_t>(cfg.max_partition_bits, 6u);
        const size_t max_guard_bits = std::min<size_t>(max_total_bits, 2u);
        constexpr size_t kMaxTemplatesForGuard = 64u;
        constexpr size_t kMaxGuardedRels = 4u;

        auto rel_eligible = [&](uint32_t r) -> bool {
            if (r >= R || !in_cone[r]) return false;
            if (states[r].is_bottom()) return false;
            if (layouts[r].templates.size() > kMaxTemplatesForGuard) return false;
            if (layouts[r].bool_params.size() >= max_total_bits) return false;
            if (rel_guards[r].size() >= max_guard_bits) return false;
            if (layouts[r].bool_params.size() + rel_guards[r].size() >= max_total_bits) {
                return false;
            }
            return true;
        };

        auto guard_already_present = [&](uint32_t r, Term* g) -> bool {
            for (Term* ex : rel_guards[r]) {
                if (ex == g) return true;
            }
            return false;
        };

        // Check `(state_formula /\ g)` and `(state_formula /\ !g)` satisfiability.
        auto test_split = [&](Term* state_formula, Term* g, bool& pos_sat, bool& neg_sat) -> bool {
            if (terminated()) return false;
            ChcWorkerSolver w(th, WorkerMode::Standard, 0, &timeout_proxy, cfg.sat_solver);
            if (state_formula && state_formula != th.true_term()) {
                w.assert_formula(state_formula);
            }
            w.push(1);
            w.assert_formula(g);
            LBool rp = w.check_sat();
            w.pop(1);
            if (rp == LBool::UNKNOWN) return false;
            w.push(1);
            w.assert_formula(th.mk_not(g));
            LBool rn = w.check_sat();
            w.pop(1);
            if (rn == LBool::UNKNOWN) return false;
            pos_sat = (rp == LBool::SAT);
            neg_sat = (rn == LBool::SAT);
            return true;
        };

        // Helper: test whether `g` is non-trivial on converged invariant `I[r]`.
        auto is_nontrivial_on_inv = [&](uint32_t r, Term* g) -> bool {
            const RelInvariant* inv = work_sol.find(r);
            Term* inv_t = (inv && inv->body) ? inv->body : th.true_term();
            bool ps = false, ns = false;
            if (!test_split(inv_t, g, ps, ns)) return false;
            return ps && ns;
        };

        bool added_any = false;
        size_t guarded_rels_count = 0;

        // 2. Rule 1: Phase-Separating Branch Guards on WTO loop heads in the backward cone.
        for (uint32_t h = 0; h < R && guarded_rels_count < kMaxGuardedRels; ++h) {
            if (terminated()) break;
            if (!wto.is_wto_head[h] || !rel_eligible(h)) continue;

            // Compute cross-SCC entry state for `h` (incoming clauses whose bodies all lie
            // outside `h`'s SCC) and collect inequality guards from recursive clauses of `h`.
            const int hscc = (h < wto.scc_id.size()) ? wto.scc_id[h] : -1;
            PartitionedRelState entry_st = PartitionedRelState::bottom(layouts[h]);
            std::vector<CanonicalGuard> rec_cands;

            for (uint32_t ci : wto.incoming[h]) {
                if (terminated()) break;
                const HornClause& c = work_prob->clauses[ci];
                bool is_entry = true;
                for (const RelApp& b : c.body) {
                    if (b.rel_id < wto.scc_id.size() && wto.scc_id[b.rel_id] == hscc && hscc >= 0) {
                        is_entry = false;
                        break;
                    }
                }
                if (is_entry) {
                    if (c.body.empty()) {
                        if (fact_posts[ci].has_value() && !fact_posts[ci]->is_bottom()) {
                            entry_st = PartitionedRelState::join(layouts[h], entry_st, *fact_posts[ci]);
                        }
                    } else {
                        ClauseAlphaContext& ctx = get_clause_ctx(ci);
                        AlphaClauseResult ar = compute_clause_post(
                            *work_prob, ctx, layouts, states, nullptr, &timeout_proxy);
                        total_alpha_calls += ar.symba_calls;
                        if (ar.ok && !ar.infeasible && !ar.post.is_bottom()) {
                            entry_st = PartitionedRelState::join(layouts[h], entry_st, ar.post);
                        }
                    }
                } else {
                    // Recursive clause into `h`: extract branch inequality guards over `h`
                    // from both head args (e.g. `mc91`) and any same-rel body args (e.g. `s_split`).
                    extract_guards_from_term_for_app(
                        th, work_prob->rels[h], *c.head, c.constraint, false, rec_cands);
                    for (const RelApp& b : c.body) {
                        if (b.rel_id == h) {
                            extract_guards_from_term_for_app(
                                th, work_prob->rels[h], b, c.constraint, false, rec_cands);
                        }
                    }
                }
            }

            if (entry_st.is_bottom() || rec_cands.empty()) continue;
            entry_st.close_all(layouts[h]);
            Term* entry_t = entry_st.concretize(th, work_prob->rels[h], layouts[h]);

            // Prefer unary inequalities over binary inequalities.
            std::stable_sort(rec_cands.begin(), rec_cands.end(),
                             [](const CanonicalGuard& a, const CanonicalGuard& b) {
                                 if (a.var_idxs.size() != b.var_idxs.size()) {
                                     return a.var_idxs.size() < b.var_idxs.size();
                                 }
                                 return a.is_eq < b.is_eq;
                             });

            size_t checked = 0;
            bool added_for_h = false;
            for (const CanonicalGuard& cg : rec_cands) {
                if (terminated() || checked >= 20u) break;
                if (!rel_eligible(h)) break;
                // Rule 1 focuses strictly on inequality phase boundaries (not point equalities).
                if (cg.is_eq) continue;
                if (guard_already_present(h, cg.term)) continue;
                ++checked;

                if (!is_nontrivial_on_inv(h, cg.term)) continue;

                bool ep = false, en = false;
                if (!test_split(entry_t, cg.term, ep, en)) continue;
                if (ep != en) {
                    // Strictly one-sided on entry states, straddles converged fixpoint -> phase split!
                    rel_guards[h].push_back(cg.term);
                    added_any = true;
                    added_for_h = true;
                    // One clean phase boundary per WTO head is usually optimal; cap Rule 1 at 1 bit
                    // per head so Rule 2 still has budget if needed, or at most 2 if multi-phase.
                    if (rel_guards[h].size() >= 1u) break;
                }
            }
            if (added_for_h) ++guarded_rels_count;
        }

        // 3. Rule 2: Query-Precondition Guards (direct from violated query + up to 3 copy hops
        //    backward into recursive predicates). Only runs if Rule 1 found nothing yet, OR to
        //    fill remaining guard budget on query-adjacent relations.
        if (!added_any && !terminated()) {
            // Collect per-relation (guard) candidates seeded from `qclause` and propagated backward.
            std::vector<std::vector<CanonicalGuard>> q_cands(R);
            auto add_q_cand = [&](uint32_t r, CanonicalGuard&& g) {
                if (r >= R) return;
                for (const auto& ex : q_cands[r]) {
                    if (ex.same_key(g)) return;
                }
                q_cands[r].push_back(std::move(g));
            };

            std::queue<std::pair<uint32_t, uint32_t>> prop_q; // (rel_id, depth)
            for (const RelApp& b : qclause.body) {
                if (b.rel_id >= R) continue;
                std::vector<CanonicalGuard> loc;
                extract_guards_from_term_for_app(
                    th, work_prob->rels[b.rel_id], b, qclause.constraint, true, loc);
                if (!loc.empty()) {
                    for (auto& g : loc) add_q_cand(b.rel_id, std::move(g));
                    prop_q.emplace(b.rel_id, 0u);
                }
            }

            // Propagate guards up to 3 copy-pass-through hops backward into recursive predicates.
            while (!prop_q.empty()) {
                auto [dst_r, depth] = prop_q.front();
                prop_q.pop();
                if (depth >= 3u) continue;
                for (uint32_t ci : wto.incoming[dst_r]) {
                    const HornClause& c = work_prob->clauses[ci];
                    if (c.body.empty()) continue;
                    auto hmap = build_extended_var_map(*c.head, c.constraint);
                    // Invert hmap: dst param idx -> variables equated to it.
                    for (const RelApp& b : c.body) {
                        if (b.rel_id >= R || b.rel_id == dst_r) continue;
                        auto bmap = build_extended_var_map(b, c.constraint);
                        // Build dst_param -> src_param mapping via shared variables.
                        std::unordered_map<uint32_t, uint32_t> pmap;
                        for (const auto& [tv, dst_p] : hmap) {
                            auto bit = bmap.find(tv);
                            if (bit != bmap.end()) pmap.emplace(dst_p, bit->second);
                        }
                        if (pmap.empty()) continue;
                        bool pushed = false;
                        for (const CanonicalGuard& dg : q_cands[dst_r]) {
                            std::map<uint32_t, Rational> cm;
                            bool ok = true;
                            for (size_t i = 0; i < dg.var_idxs.size(); ++i) {
                                auto pit = pmap.find(dg.var_idxs[i]);
                                if (pit == pmap.end()) {
                                    ok = false;
                                    break;
                                }
                                cm[pit->second] = dg.coeffs[i];
                            }
                            if (!ok) continue;
                            std::string_view op =
                                dg.is_eq ? smtlib::EQUALS
                                         : (dg.is_strict ? smtlib::LT : smtlib::LEQ);
                            CanonicalGuard sg;
                            if (try_canonicalize_guard_from_affine(
                                    th, work_prob->rels[b.rel_id], op, cm, dg.rhs.negate(), sg)) {
                                size_t before = q_cands[b.rel_id].size();
                                add_q_cand(b.rel_id, std::move(sg));
                                if (q_cands[b.rel_id].size() > before) pushed = true;
                            }
                        }
                        if (pushed) prop_q.emplace(b.rel_id, depth + 1u);
                    }
                }
            }

            // Classify parameter roles (preserved invariant params & branch-tested input params)
            // on each relation with query candidates.
            auto analyze_param_roles = [&](uint32_t r,
                                           std::vector<bool>& preserved,
                                           std::vector<bool>& tested) {
                const uint32_t arity = work_prob->rels[r].arity();
                preserved.assign(arity, false);
                tested.assign(arity, false);
                bool has_self_rec = false;
                std::vector<bool> still_preserved(arity, true);
                for (uint32_t ci : wto.incoming[r]) {
                    const HornClause& c = work_prob->clauses[ci];
                    bool clause_has_self = false;
                    for (const RelApp& b : c.body) {
                        if (b.rel_id != r) continue;
                        clause_has_self = true;
                        has_self_rec = true;
                        for (uint32_t p = 0; p < arity && p < b.args.size() && p < c.head->args.size(); ++p) {
                            if (b.args[p] != c.head->args[p]) still_preserved[p] = false;
                        }
                    }
                    if (clause_has_self) {
                        std::vector<CanonicalGuard> rguards;
                        extract_guards_from_term_for_app(
                            th, work_prob->rels[r], *c.head, c.constraint, false, rguards);
                        for (const RelApp& b : c.body) {
                            if (b.rel_id == r) {
                                extract_guards_from_term_for_app(
                                    th, work_prob->rels[r], b, c.constraint, false, rguards);
                            }
                        }
                        for (const CanonicalGuard& rg : rguards) {
                            for (uint32_t p : rg.var_idxs) {
                                if (p < arity) tested[p] = true;
                            }
                        }
                    }
                }
                if (has_self_rec) preserved = std::move(still_preserved);
            };

            // Prioritize WTO heads first (recursive relations), then query body relations.
            std::vector<uint32_t> order;
            for (uint32_t r = 0; r < R; ++r) {
                if (!q_cands[r].empty() && wto.is_wto_head[r]) order.push_back(r);
            }
            for (uint32_t r = 0; r < R; ++r) {
                if (!q_cands[r].empty() && !wto.is_wto_head[r]) order.push_back(r);
            }

            // Pass A: pick Tier 0 (preserved params) and Tier 1 (guard-tested input params).
            // Pass B (only if Pass A found nothing): fall back to Tier 2 (other non-trivial query atoms).
            for (int max_tier : {1, 2}) {
                if (added_any || terminated()) break;
                for (uint32_t r : order) {
                    if (terminated() || guarded_rels_count >= kMaxGuardedRels) break;
                    if (!rel_eligible(r)) continue;
                    std::vector<bool> preserved, tested;
                    analyze_param_roles(r, preserved, tested);

                    struct Scored {
                        int tier = 2;
                        size_t nvars = 1;
                        size_t idx = 0;
                    };
                    std::vector<Scored> scored;
                    for (size_t i = 0; i < q_cands[r].size(); ++i) {
                        const CanonicalGuard& g = q_cands[r][i];
                        bool all_pres = !g.var_idxs.empty();
                        bool all_test = !g.var_idxs.empty();
                        for (uint32_t p : g.var_idxs) {
                            if (p >= preserved.size() || !preserved[p]) all_pres = false;
                            if (p >= tested.size() || !tested[p]) all_test = false;
                        }
                        int tier = all_pres ? 0 : (all_test ? 1 : 2);
                        if (tier <= max_tier) {
                            scored.push_back({tier, g.var_idxs.size(), i});
                        }
                    }
                    std::stable_sort(scored.begin(), scored.end(),
                                     [](const Scored& a, const Scored& b) {
                                         if (a.tier != b.tier) return a.tier < b.tier;
                                         return a.nvars < b.nvars;
                                     });

                    size_t checked = 0;
                    bool added_for_r = false;
                    for (const Scored& sc : scored) {
                        if (terminated() || checked >= 16u || !rel_eligible(r)) break;
                        const CanonicalGuard& g = q_cands[r][sc.idx];
                        if (guard_already_present(r, g.term)) continue;
                        ++checked;
                        if (!is_nontrivial_on_inv(r, g.term)) continue;
                        rel_guards[r].push_back(g.term);
                        added_any = true;
                        added_for_r = true;
                    }
                    if (added_for_r) ++guarded_rels_count;
                }
            }
        }

        return added_any;
    }

    SymAbsResult run_impl(uint32_t max_iters, const TimeoutHandler* active_timeout) {
        SessionTimeoutGuard guard(timeout_proxy, active_timeout);
        SymAbsResult res;
        res.final_domain = cur_domain;

        if (!applicable) {
            res.status = LBool::UNKNOWN;
            res.reason_unknown = inapp_reason;
            return res;
        }
        if (!ensure_initialized()) {
            res.status = LBool::UNKNOWN;
            res.reason_unknown = terminated() ? "timeout" : inapp_reason;
            return res;
        }
        if (solved_sat) {
            res.status = LBool::SAT;
            res.solution = cached_sat_solution;
            res.iterations = total_iterations;
            res.alpha_calls = total_alpha_calls;
            return res;
        }
        if (solved_unsat) {
            res.status = LBool::UNSAT;
            res.cex = cached_cex;
            res.iterations = total_iterations;
            res.alpha_calls = total_alpha_calls;
            return res;
        }
        if (finished_domain) {
            res.status = LBool::UNKNOWN;
            res.iterations = total_iterations;
            res.alpha_calls = total_alpha_calls;
            res.inductive_invariants = cached_invariants;
            res.reason_unknown = "imprecise-abstract-domain";
            return res;
        }

        // 1..5 wrapped in a loop allowing at most 1 Halbwachs-Henry guided restart when
        // descending narrowing strictly tightened bounds yet safety query still failed.
        while (true) {
            // 1. Seed initial states from fact clauses once per pass (reuses cached fact_posts!).
            if (!facts_seeded) {
                for (uint32_t ci : wto.fact_clauses) {
                    if (terminated()) {
                        res.reason_unknown = "timeout";
                        res.iterations = total_iterations;
                        res.alpha_calls = total_alpha_calls;
                        return res;
                    }
                    const uint32_t h = work_prob->clauses[ci].head->rel_id;
                    if (!fact_posts[ci].has_value()) {
                        ClauseAlphaContext& ctx = get_clause_ctx(ci);
                        AlphaClauseResult ar = compute_clause_post(
                            *work_prob, ctx, layouts, states, nullptr, &timeout_proxy);
                        total_alpha_calls += ar.symba_calls;
                        if (!ar.ok) {
                            res.reason_unknown = "timeout";
                            res.iterations = total_iterations;
                            res.alpha_calls = total_alpha_calls;
                            return res;
                        }
                        fact_posts[ci] = ar.post;
                    }
                    if (!fact_posts[ci]->is_bottom()) {
                        states[h] = PartitionedRelState::join(layouts[h], states[h], *fact_posts[ci]);
                        states[h].close_all(layouts[h]);
                    }
                }
                facts_seeded = true;
            }

            // 2. Bourdoncle WTO ascending fixpoint iteration.
            if (!ascending_converged) {
                if (!stabilize_list(wto.elements, max_iters)) {
                    res.iterations = total_iterations;
                    res.alpha_calls = total_alpha_calls;
                    res.reason_unknown = terminated() ? "timeout" : "iteration-limit";
                    // CRITICAL SOUNDNESS: NEVER export inductive_invariants before convergence!
                    return res;
                }
                // Close all converged states (preserves concretization gamma(I) identically).
                for (size_t r = 0; r < states.size(); ++r) {
                    if (!states[r].is_bottom()) states[r].close_all(layouts[r]);
                }
                ascending_snapshot = states;
                ascending_converged = true;
            }

            // 3. Descending narrowing passes (bounded, early-exit on fixpoint, post-verified).
            bool narrowed_changed = false;
            if (!narrowing_done && cfg.narrowing_iters > 0 && !terminated()) {
                std::vector<uint32_t> order;
                collect_wto_order(wto.elements, order);
                bool aborted_narrow = false;
                for (uint32_t pass = 0; pass < cfg.narrowing_iters && !terminated(); ++pass) {
                    bool pass_changed = false;
                    for (uint32_t r : order) {
                        if (terminated()) {
                            aborted_narrow = true;
                            break;
                        }
                        if (states[r].is_bottom()) continue;
                        PartitionedRelState cand;
                        if (!eval_incoming(r, /*is_narrowing=*/true, /*use_head_hint=*/false, cand)) {
                            aborted_narrow = true;
                            break;
                        }
                        PartitionedRelState nxt = PartitionedRelState::narrow(layouts[r], states[r], cand);
                        if (!nxt.equals(states[r])) {
                            states[r] = std::move(nxt);
                            pass_changed = true;
                            narrowed_changed = true;
                        }
                    }
                    if (aborted_narrow || !pass_changed) break;
                }
                if (!aborted_narrow) {
                    narrowing_done = true;
                } else {
                    // Restore verified ascending post-fixpoint before resuming or exiting!
                    states = ascending_snapshot;
                    res.iterations = total_iterations;
                    res.alpha_calls = total_alpha_calls;
                    res.reason_unknown = "timeout";
                    return res;
                }
            }

            // 4. Verify post-fixpoint inductiveness (reverts to ascending snapshot if narrowing
            //    lost inductiveness due to incomplete nonlinear queries).
            ChcSolution work_sol = build_work_solution(states);
            bool inductive_ok = verify_non_query_inductiveness(work_sol);
            if (!inductive_ok && narrowed_changed && !terminated()) {
                states = ascending_snapshot;
                narrowed_changed = false;
                work_sol = build_work_solution(states);
                inductive_ok = verify_non_query_inductiveness(work_sol);
            }

            if (!inductive_ok) {
                res.iterations = total_iterations;
                res.alpha_calls = total_alpha_calls;
                res.reason_unknown = terminated() ? "timeout" : "inductiveness-unverified";
                return res;
            }

            // 5. Check safety queries!
            if (check_queries(work_sol)) {
                ChcSolution orig_sol = lbe.modified
                                           ? lbe.back_translators.translate_solution(*orig_prob.th, work_sol)
                                           : work_sol;
                bool verified = true;
                std::string verr;
                if (cfg.verify_solution) {
                    verified = ChcVerifier::verify_solution(
                        orig_prob, orig_sol, verr, &timeout_proxy, cfg.sat_solver);
                }
                if (verified) {
                    solved_sat = true;
                    finished_domain = true;
                    cached_sat_solution = orig_sol;
                    res.status = LBool::SAT;
                    res.solution = std::move(orig_sol);
                    res.iterations = total_iterations;
                    res.alpha_calls = total_alpha_calls;
                    return res;
                }
                res.reason_unknown = "verification-failed: " + verr;
                break;
            }

            // 5a. Halbwachs-Henry 1-shot Guided Restart: if narrowing strictly tightened bounds
            //     yet query still failed (e.g., an upstream loop narrowed cleanly after widening
            //     overshot into a downstream loop), inject all finite narrowed bounds as landmarks
            //     and perform one fast guided restart (reusing cached workers & fact posts!).
            if (cfg.enable_guided_restart && narrowed_changed && !restarted_domain && !terminated() &&
                (max_iters == 0 || total_iterations < max_iters)) {
                restarted_domain = true;
                for (size_t r = 0; r < states.size(); ++r) {
                    std::vector<std::pair<uint32_t, Rational>> u_marks;
                    std::vector<Rational> r_marks;
                    states[r].collect_finite_landmarks(layouts[r], u_marks, r_marks);
                    for (const auto& [pidx, val] : u_marks) {
                        thresholds.add_landmark(static_cast<uint32_t>(r), pidx, val);
                    }
                    for (const auto& val : r_marks) {
                        thresholds.add_landmark(static_cast<uint32_t>(r), UINT32_MAX, val);
                    }
                }
                // Save current verified hints in case the restart hits timeout/iteration limit.
                extract_inductive_hints(states, work_sol);
                for (size_t r = 0; r < states.size(); ++r) {
                    states[r] = PartitionedRelState::bottom(layouts[r]);
                    head_widen_iters[r] = 0;
                    part_widen_iters[r].clear();
                    inner_reset_budget[r] = 2u;
                }
                facts_seeded = false;
                ascending_converged = false;
                narrowing_done = false;
                continue;
            }

            // 5b. Demand-Driven Guard Partitioning (Method 4): when the unpartitioned pass
            //     converged to a verified post-fixpoint that still fails safety queries, mine
            //     semantic phase-separating or query-precondition guards and re-run once.
            //     In Auto mode, skip guard refinement on weak Interval when Zone adds relational
            //     templates so pure relational problems escalate to Zone with zero overhead.
            const bool skip_guard_on_auto_interval =
                (cfg.domain == SymAbsDomainKind::Auto &&
                 cur_domain == SymAbsDomainKind::Interval &&
                 domain_has_new_templates(SymAbsDomainKind::Zone));
            if (!skip_guard_on_auto_interval &&
                cfg.max_partition_bits > 0 &&
                !guard_refined_domain &&
                last_violated_query != UINT32_MAX &&
                !terminated() &&
                (max_iters == 0 || total_iterations < max_iters)) {
                guard_refined_domain = true;
                // Preserve verified unpartitioned hints in case the partitioned pass times out.
                extract_inductive_hints(states, work_sol);
                if (mine_demand_guards(last_violated_query, work_sol)) {
                    // Add guard thresholds as landmarks and rebuild layouts/workers cleanly.
                    init_domain(cur_domain, /*keep_guards=*/true);
                    continue;
                }
            }

            // 5c. Bidirectional Pos/Neg concrete witness propagation (meet-in-the-middle on
            //     `orig_prob` pruned by the sharpest verified over-approximation `orig_sol`):
            //     invoked ONLY after invariant refinement on this domain failed to prove safety
            //     (and skipped on weak Interval in Auto mode when Zone adds relational templates),
            //     so SAT problems solved on this domain incur zero probing overhead and UNSAT
            //     problems benefit from guard-partitioned invariants pruning spurious Neg seeds.
            if (!skip_guard_on_auto_interval && !terminated()) {
                ChcSolution orig_sol = lbe.modified
                                           ? lbe.back_translators.translate_solution(*orig_prob.th, work_sol)
                                           : work_sol;
                if (!witness_prober) {
                    witness_prober = std::make_unique<SymAbsWitnessProber>(orig_prob, cfg.sat_solver);
                }
                ChcCounterexample found_cex;
                if (witness_prober->probe(orig_sol, /*max_steps=*/64u, /*max_probes=*/384u,
                                          cfg.verify_solution, &timeout_proxy, found_cex)) {
                    solved_unsat = true;
                    finished_domain = true;
                    cached_cex = found_cex;
                    res.status = LBool::UNSAT;
                    res.cex = std::move(found_cex);
                    res.iterations = total_iterations;
                    res.alpha_calls = total_alpha_calls;
                    return res;
                }
            }

            res.reason_unknown = terminated() ? "timeout" : "imprecise-abstract-domain";
            // 6. Safety not yet proven, but we HAVE a verified globally 1-inductive invariant!
            if (!terminated()) {
                extract_inductive_hints(states, work_sol);
                finished_domain = true;
                res.inductive_invariants = cached_invariants;
            }
            break;
        }
        res.iterations = total_iterations;
        res.alpha_calls = total_alpha_calls;
        return res;
    }
};

ChcSymAbsSession::ChcSymAbsSession(const ChcProblem& prob, const SymAbsConfig& cfg)
    : impl_(std::make_unique<Impl>(prob, cfg)) {}

ChcSymAbsSession::~ChcSymAbsSession() = default;

SymAbsResult ChcSymAbsSession::run(uint32_t max_iterations, const TimeoutHandler* timeout) {
    return impl_->run_impl(max_iterations, timeout);
}

bool ChcSymAbsSession::escalate_domain() {
    return impl_->escalate();
}

SymAbsDomainKind ChcSymAbsSession::current_domain() const noexcept {
    return impl_->cur_domain;
}

SymAbsResult ChcSymAbs::solve(const ChcProblem& prob,
                              const SymAbsConfig& cfg,
                              const TimeoutHandler* timeout) {
    ChcSymAbsSession sess(prob, cfg);
    SymAbsResult best = sess.run(cfg.max_iterations, timeout);
    if (best.status == LBool::SAT || best.status == LBool::UNSAT ||
        cfg.domain != SymAbsDomainKind::Auto) {
        return best;
    }
    if (timeout && timeout->is_termination_requested()) {
        return best;
    }
    if (best.reason_unknown == "no-active-relations" ||
        best.reason_unknown == "quantified-constraint-not-supported" ||
        best.reason_unknown == "bv-not-supported" ||
        best.reason_unknown == "no-numeric-or-bool-params") {
        return best;
    }

    // Auto domain escalation: Interval -> Zone -> Octagon -> PolyTemplate
    while (sess.escalate_domain()) {
        if (timeout && timeout->is_termination_requested()) break;
        if (cfg.max_iterations > 0 && best.iterations >= cfg.max_iterations) break;
        SymAbsResult cur = sess.run(cfg.max_iterations, timeout);
        best.iterations = cur.iterations;
        best.alpha_calls = cur.alpha_calls;
        best.final_domain = cur.final_domain;
        if (!cur.inductive_invariants.empty()) {
            best.inductive_invariants = std::move(cur.inductive_invariants);
        }
        if (cur.status == LBool::SAT) {
            best.status = LBool::SAT;
            best.solution = std::move(cur.solution);
            best.reason_unknown.clear();
            return best;
        }
        if (cur.status == LBool::UNSAT) {
            best.status = LBool::UNSAT;
            best.cex = std::move(cur.cex);
            best.reason_unknown.clear();
            return best;
        }
        if (!cur.reason_unknown.empty()) {
            best.reason_unknown = cur.reason_unknown;
        }
    }
    return best;
}

} // namespace helix::chc

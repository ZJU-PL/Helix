#include "opt/maxsmt.hpp"
#include "logic/smtlib_constants.hpp"

#include <algorithm>
#include <unordered_map>
#include <unordered_set>

namespace helix::opt {

namespace {

inline std::string opt_reason_to_string(ReasonUnknown r) {
    switch (r) {
        case ReasonUnknown::NONE: return "";
        case ReasonUnknown::MEMOUT: return "memout";
        case ReasonUnknown::TIMEOUT: return "timeout";
        case ReasonUnknown::INCOMPLETE: return "incomplete";
        case ReasonUnknown::CANCELLED: return "cancelled";
        case ReasonUnknown::CRASHED: return "crashed";
        case ReasonUnknown::RESOURCE_OUT: return "resource out";
    }
    return "unknown";
}

} // namespace

void capture_solver_model(HelixSolver& s,
                          std::vector<std::pair<FunctionSymbol*, Term*>>& out_consts,
                          std::string& out_model_str,
                          std::vector<ModelBuilder::FuncInterpData>& out_fis,
                          std::vector<std::pair<Sort*, std::vector<Term*>>>& out_univs,
                          std::vector<ModelBuilder::DivZeroEntry>& out_dz) {
    out_consts.clear();
    out_model_str = s.get_model_string();
    Theory& th = s.theory();
    std::vector<FunctionSymbol*> cfuns;
    std::vector<Term*> cterms;
    for (FunctionSymbol* f : th.all_declared_funs_order()) {
        if (f->num_params() != 0 || !f->is_uninterpreted() || f->is_defined() ||
            f->is_constructor() || f->is_selector() || f->is_tester()) continue;
        cfuns.push_back(f);
        cterms.push_back(th.term(f));
    }
    if (!cterms.empty()) {
        auto vals = s.get_value(cterms);
        out_consts.reserve(vals.size());
        for (size_t i = 0; i < vals.size(); ++i) {
            out_consts.emplace_back(cfuns[i], vals[i].value);
        }
    }
    out_fis = s.get_model_func_interps();
    out_univs = s.get_model_sort_universes();
    out_dz = s.get_model_div_zero_interps();
}

namespace {

struct ScopedPop {
    HelixSolver& s;
    bool active = true;
    explicit ScopedPop(HelixSolver& solver) : s(solver) { s.push(1); }
    ~ScopedPop() {
        if (active) s.pop(1);
    }
};

Term* mk_fresh_bool(Theory& th, std::string_view prefix, uint64_t& ctr) {
    std::string nm;
    do {
        nm = std::string(prefix) + std::to_string(ctr++);
    } while (th.lookup_declared_fun(nm));
    FunctionSymbol* fn = th.get_or_create_fresh_aux_fun(nm, {}, th.bool_sort());
    return th.term(fn);
}

Rational eval_penalty(HelixSolver& s, const std::vector<SoftConstraint>& softs) {
    if (softs.empty()) return Rational::zero();
    std::vector<Term*> ts;
    ts.reserve(softs.size());
    for (const auto& sc : softs) ts.push_back(sc.formula);
    auto vals = s.get_value(ts);
    Term* t_true = s.theory().true_term();
    Rational cost = Rational::zero();
    for (size_t i = 0; i < softs.size(); ++i) {
        if (vals[i].value != t_true) {
            cost = cost.add(softs[i].weight);
        }
    }
    return cost;
}

Term* build_cost_term(Theory& th, const std::vector<SoftConstraint>& softs) {
    bool all_int = true;
    for (const auto& sc : softs) {
        if (!sc.weight.is_integral()) {
            all_int = false;
            break;
        }
    }
    Sort* s = all_int ? th.int_sort() : th.real_sort();
    Term* zero = th.constant(Rational::zero(), s);
    if (softs.empty()) return zero;
    std::vector<Term*> parts;
    parts.reserve(softs.size());
    for (const auto& sc : softs) {
        Term* w = th.constant(sc.weight, s);
        parts.push_back(th.mk_ite(sc.formula, zero, w));
    }
    if (parts.size() == 1) return parts[0];
    Sort* s2[2] = {s, s};
    return th.term(th.get_function(smtlib::PLUS, s2), parts);
}

void assert_cost_le(HelixSolver& s, Term* cost_term, const Rational& bound) {
    Theory& th = s.theory();
    Sort* st = cost_term->sort();
    Sort* s2[2] = {st, st};
    Term* bterm = th.constant(bound, st);
    s.assert_term(th.term(th.get_function(smtlib::LEQ, s2), cost_term, bterm));
}

void assert_cost_lt(HelixSolver& s, Term* cost_term, const Rational& bound) {
    Theory& th = s.theory();
    Sort* st = cost_term->sort();
    Sort* s2[2] = {st, st};
    Term* bterm = th.constant(bound, st);
    s.assert_term(th.term(th.get_function(smtlib::LT, s2), cost_term, bterm));
}

std::vector<SoftConstraint> merge_softs(const std::vector<SoftConstraint>& raw) {
    std::vector<SoftConstraint> out;
    std::unordered_map<Term*, size_t, TermPtrHash, TermPtrEq> idx;
    for (const auto& sc : raw) {
        if (sc.weight.is_zero()) continue;
        if (sc.weight.is_negative()) {
            throw SMTLIBException("Soft constraint weight must be non-negative");
        }
        auto it = idx.find(sc.formula);
        if (it == idx.end()) {
            idx.emplace(sc.formula, out.size());
            out.push_back(sc);
        } else {
            out[it->second].weight = out[it->second].weight.add(sc.weight);
        }
    }
    return out;
}

MaxSmtResult solve_linear(HelixSolver& s,
                          const std::vector<SoftConstraint>& softs,
                          bool commit_optimal) {
    MaxSmtResult res;
    Theory& th = s.theory();
    Term* cost_term = build_cost_term(th, softs);
    Rational best = Rational::zero();
    bool have_model = false;

    {
        ScopedPop scope(s);
        while (true) {
            LBool r = s.check_sat();
            if (r == LBool::UNKNOWN) {
                if (!have_model) {
                    res.status = LBool::UNKNOWN;
                    res.reason_unknown = opt_reason_to_string(s.reason_unknown());
                    return res;
                }
                res.status = LBool::UNKNOWN;
                res.lower = OptValue::zero();
                res.upper = OptValue::from_rational(best);
                res.reason_unknown = opt_reason_to_string(s.reason_unknown());
                return res;
            }
            if (r == LBool::UNSAT) {
                if (!have_model) {
                    res.status = LBool::UNSAT;
                    return res;
                }
                res.status = LBool::SAT;
                res.lower = OptValue::from_rational(best);
                res.upper = OptValue::from_rational(best);
                break;
            }
            Rational cur = eval_penalty(s, softs);
            if (!have_model || cur < best) {
                best = cur;
                have_model = true;
                capture_solver_model(s, res.const_model, res.model_string,
                                     res.func_interps, res.sort_universes, res.div_zero_interps);
            }
            if (best.is_zero()) {
                res.status = LBool::SAT;
                res.lower = OptValue::zero();
                res.upper = OptValue::zero();
                break;
            }
            assert_cost_lt(s, cost_term, best);
        }
    }

    if (commit_optimal && res.status == LBool::SAT) {
        assert_cost_le(s, cost_term, best);
    }
    return res;
}

MaxSmtResult solve_maxres(HelixSolver& s,
                          const std::vector<SoftConstraint>& softs,
                          bool commit_optimal) {
    MaxSmtResult res;
    Theory& th = s.theory();

    struct ActiveSoft {
        Term* lit = nullptr;
        Rational weight;
    };

    // Total cost of all currently active softs plus accumulated lower bound.
    Rational lower = Rational::zero();
    Rational upper = Rational::zero();
    bool have_model = false;
    uint64_t aux_ctr = 0;

    std::vector<ActiveSoft> active;
    active.reserve(softs.size());

    {
        ScopedPop scope(s);

        // Bind each soft formula to a fresh Boolean assumption literal r_i => f_i.
        for (const auto& sc : softs) {
            upper = upper.add(sc.weight);
            Term* r = mk_fresh_bool(th, "@maxres_r_", aux_ctr);
            s.assert_term(th.mk_implies(r, sc.formula));
            active.push_back({r, sc.weight});
        }

        while (true) {
            std::vector<Term*> assumps;
            assumps.reserve(active.size());
            for (const auto& a : active) assumps.push_back(a.lit);

            LBool r = s.check_sat_assuming(assumps);
            if (r == LBool::UNKNOWN) {
                if (!have_model) {
                    res.status = LBool::UNKNOWN;
                    res.reason_unknown = opt_reason_to_string(s.reason_unknown());
                    return res;
                }
                res.status = LBool::UNKNOWN;
                res.lower = OptValue::from_rational(lower);
                res.upper = OptValue::from_rational(upper);
                res.reason_unknown = opt_reason_to_string(s.reason_unknown());
                return res;
            }
            if (r == LBool::SAT) {
                Rational cur = eval_penalty(s, softs);
                if (!have_model || cur < upper) {
                    upper = cur;
                    have_model = true;
                    capture_solver_model(s, res.const_model, res.model_string,
                                         res.func_interps, res.sort_universes, res.div_zero_interps);
                }
                // All active assumptions hold simultaneously, so cost <= lower.
                if (have_model && lower >= upper) {
                    res.status = LBool::SAT;
                    res.lower = OptValue::from_rational(upper);
                    res.upper = OptValue::from_rational(upper);
                    break;
                }
                // Fallback safety: if an exact-weight check couldn't close (e.g. non-tight model),
                // finalize with lower = cur if cur == lower.
                lower = upper;
                res.status = LBool::SAT;
                res.lower = OptValue::from_rational(upper);
                res.upper = OptValue::from_rational(upper);
                break;
            }

            // UNSAT: extract subset core over active assumptions.
            std::vector<Term*> core = s.get_unsat_assumptions();
            if (core.empty()) {
                res.status = LBool::UNSAT;
                return res;
            }

            // Map core literals back to indices in `active`.
            std::unordered_map<Term*, size_t, TermPtrHash, TermPtrEq> lit_to_idx;
            lit_to_idx.reserve(active.size() * 2);
            for (size_t i = 0; i < active.size(); ++i) lit_to_idx[active[i].lit] = i;

            std::vector<size_t> core_idxs;
            core_idxs.reserve(core.size());
            std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen_core;
            for (Term* ct : core) {
                if (!seen_core.insert(ct).second) continue;
                auto it = lit_to_idx.find(ct);
                if (it != lit_to_idx.end()) core_idxs.push_back(it->second);
            }
            if (core_idxs.empty()) {
                res.status = LBool::UNSAT;
                return res;
            }

            // Unit core: literal is unconditionally falsified -> pay its full weight.
            if (core_idxs.size() == 1) {
                size_t ci = core_idxs[0];
                lower = lower.add(active[ci].weight);
                active.erase(active.begin() + static_cast<ptrdiff_t>(ci));
                if (have_model && lower >= upper) {
                    res.status = LBool::SAT;
                    res.lower = OptValue::from_rational(upper);
                    res.upper = OptValue::from_rational(upper);
                    break;
                }
                continue;
            }

            // Multi-literal core: find minimum weight w_min and apply exact MaxRes compensation.
            Rational w_min = active[core_idxs[0]].weight;
            for (size_t i = 1; i < core_idxs.size(); ++i) {
                if (active[core_idxs[i]].weight < w_min) {
                    w_min = active[core_idxs[i]].weight;
                }
            }
            lower = lower.add(w_min);

            std::vector<Term*> core_lits;
            core_lits.reserve(core_idxs.size());
            for (size_t ci : core_idxs) {
                core_lits.push_back(active[ci].lit);
                active[ci].weight = active[ci].weight.sub(w_min);
            }

            // Erase exhausted active entries (descending order).
            std::sort(core_idxs.begin(), core_idxs.end(), std::greater<size_t>());
            for (size_t ci : core_idxs) {
                if (active[ci].weight.is_zero()) {
                    active.erase(active.begin() + static_cast<ptrdiff_t>(ci));
                }
            }

            // MaxRes (Narodytska & Bacchus 2014):
            // Given core (s_0 & s_1 & ... & s_{k-1}) unsat, let q_j = s_0 & ... & s_j.
            // Introduce k-1 fresh softs d_j (weight w_min) with d_j => (s_j | q_{j-1}) for j = 1..k-1.
            // Total falsified count across {d_1..d_{k-1}} equals (falsified count in core) - 1.
            Term* prev_q = core_lits[0];
            for (size_t j = 1; j < core_lits.size(); ++j) {
                Term* dj = mk_fresh_bool(th, "@maxres_d_", aux_ctr);
                s.assert_term(th.mk_implies(dj, th.mk_or(std::vector<Term*>{core_lits[j], prev_q})));
                active.push_back({dj, w_min});
                if (j + 1 < core_lits.size()) {
                    Term* next_q = mk_fresh_bool(th, "@maxres_q_", aux_ctr);
                    s.assert_term(th.mk_implies(next_q, prev_q));
                    s.assert_term(th.mk_implies(next_q, core_lits[j]));
                    s.assert_term(th.mk_or(std::vector<Term*>{th.mk_not(prev_q), th.mk_not(core_lits[j]), next_q}));
                    prev_q = next_q;
                }
            }
        }
    }

    if (commit_optimal && res.status == LBool::SAT) {
        Term* cost_term = build_cost_term(th, softs);
        assert_cost_le(s, cost_term, res.upper.finite);
    }
    return res;
}

} // namespace

MaxSmtResult solve_maxsmt(HelixSolver& base_solver,
                          const std::vector<SoftConstraint>& raw_softs,
                          std::string_view engine,
                          bool commit_optimal,
                          const OptValue* max_cost_bound) {
    auto softs = merge_softs(raw_softs);
    if (softs.empty()) {
        MaxSmtResult res;
        LBool r = base_solver.check_sat();
        res.status = r;
        if (r == LBool::SAT) {
            res.lower = OptValue::zero();
            res.upper = OptValue::zero();
            capture_solver_model(base_solver, res.const_model, res.model_string,
                                 res.func_interps, res.sort_universes, res.div_zero_interps);
        } else if (r == LBool::UNKNOWN) {
            res.reason_unknown = opt_reason_to_string(base_solver.reason_unknown());
        }
        return res;
    }

    if (max_cost_bound && max_cost_bound->is_finite()) {
        ScopedPop sc(base_solver);
        Term* cost_term = build_cost_term(base_solver.theory(), softs);
        assert_cost_le(base_solver, cost_term, max_cost_bound->finite);
        return (engine == "linear") ? solve_linear(base_solver, softs, false)
                                    : solve_maxres(base_solver, softs, false);
    }

    if (engine == "linear") {
        return solve_linear(base_solver, softs, commit_optimal);
    }
    return solve_maxres(base_solver, softs, commit_optimal);
}

} // namespace helix::opt

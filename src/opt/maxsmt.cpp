#include "opt/maxsmt.hpp"
#include "logic/smtlib_constants.hpp"

#include <algorithm>
#include <functional>
#include <memory>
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

// Lazy balanced binary-tree Totalizer encoding `sum(inputs) >= k` (outputs[k-1]).
// Only emits forward implication clauses `L[a] & R[b] => O[a+b+1]` lazily as `bound` grows.
struct Totalizer {
    struct Node {
        std::unique_ptr<Node> left;
        std::unique_ptr<Node> right;
        std::vector<Term*> outputs; // outputs[j] represents "at least j+1 inputs are TRUE"
        size_t num_inputs = 0;
        size_t emitted_bound = 0;
        std::unordered_set<uint64_t> emitted_pairs;
    };

    HelixSolver& solver;
    Theory& th;
    uint64_t& aux_ctr;
    std::unique_ptr<Node> root;

    Totalizer(HelixSolver& s, const std::vector<Term*>& inputs, uint64_t& ctr)
        : solver(s), th(s.theory()), aux_ctr(ctr) {
        root = build(inputs, 0, inputs.size());
    }

    size_t size() const noexcept { return root ? root->num_inputs : 0; }

    Term* output(size_t idx) {
        ensure_bound(idx + 1);
        return root->outputs[idx];
    }

    void ensure_bound(size_t bound) {
        if (!root) return;
        size_t clamped = std::min(bound, root->num_inputs);
        increase_node(root.get(), clamped);
    }

private:
    std::unique_ptr<Node> build(const std::vector<Term*>& inputs, size_t lo, size_t hi) {
        auto n = std::make_unique<Node>();
        size_t len = hi - lo;
        n->num_inputs = len;
        if (len == 1) {
            n->outputs.push_back(inputs[lo]);
            n->emitted_bound = 1;
            return n;
        }
        size_t mid = lo + len / 2;
        n->left = build(inputs, lo, mid);
        n->right = build(inputs, mid, hi);
        return n;
    }

    void increase_node(Node* n, size_t bound) {
        if (!n || bound <= n->emitted_bound || n->num_inputs <= 1) return;
        size_t target = std::min(bound, n->num_inputs);
        while (n->outputs.size() < target) {
            n->outputs.push_back(mk_fresh_bool(th, "@tot_o_", aux_ctr));
        }
        size_t l_max = std::min(n->left->num_inputs, target);
        size_t r_max = std::min(n->right->num_inputs, target);
        increase_node(n->left.get(), l_max);
        increase_node(n->right.get(), r_max);

        for (size_t a = 0; a <= l_max; ++a) {
            for (size_t b = 0; b <= r_max; ++b) {
                size_t sum = a + b;
                if (sum == 0 || sum > target) continue;
                uint64_t key = (static_cast<uint64_t>(a) << 32) | static_cast<uint64_t>(b);
                if (!n->emitted_pairs.insert(key).second) continue;
                Term* out_lit = n->outputs[sum - 1];
                if (a > 0 && b == 0) {
                    solver.assert_term(th.mk_implies(n->left->outputs[a - 1], out_lit));
                } else if (a == 0 && b > 0) {
                    solver.assert_term(th.mk_implies(n->right->outputs[b - 1], out_lit));
                } else {
                    solver.assert_term(th.mk_or(std::vector<Term*>{
                        th.mk_not(n->left->outputs[a - 1]),
                        th.mk_not(n->right->outputs[b - 1]),
                        out_lit,
                    }));
                }
            }
        }
        n->emitted_bound = target;
    }
};

// Lightweight subset trimming for small-to-medium cores so MaxRes/RC2 add fewer clauses.
std::vector<Term*> trim_core(HelixSolver& s, std::vector<Term*> core) {
    if (core.size() <= 2 || core.size() > 12) return core;
    std::vector<Term*> trial;
    trial.reserve(core.size());
    size_t i = 0;
    uint32_t budget = 12;
    while (i < core.size() && core.size() > 1 && budget > 0) {
        trial.clear();
        for (size_t j = 0; j < core.size(); ++j) {
            if (j != i) trial.push_back(core[j]);
        }
        --budget;
        if (s.check_sat_assuming(trial) == LBool::UNSAT) {
            core = trial;
        } else {
            ++i;
        }
    }
    return core;
}

template <typename ActiveVec>
bool max_weight_below(const ActiveVec& active, bool has_cap, const Rational& cap, Rational& out) {
    bool found = false;
    for (const auto& a : active) {
        if (has_cap && !(a.weight < cap)) continue;
        if (!found || a.weight > out) {
            out = a.weight;
            found = true;
        }
    }
    return found;
}

template <typename ActiveVec>
Rational min_weight_of(const ActiveVec& active) {
    Rational m = active[0].weight;
    for (size_t i = 1; i < active.size(); ++i) {
        if (active[i].weight < m) m = active[i].weight;
    }
    return m;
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

// Stratified core-guided MaxRes with disjoint-core batching and lightweight core trimming.
MaxSmtResult solve_maxres(HelixSolver& s,
                          const std::vector<SoftConstraint>& softs,
                          bool commit_optimal) {
    MaxSmtResult res;
    Theory& th = s.theory();

    struct ActiveSoft {
        Term* lit = nullptr;
        Rational weight;
    };

    Rational lower = Rational::zero();
    Rational upper = Rational::zero();
    bool have_model = false;
    uint64_t aux_ctr = 0;

    std::vector<ActiveSoft> active;
    active.reserve(softs.size());

    {
        ScopedPop scope(s);

        for (const auto& sc : softs) {
            upper = upper.add(sc.weight);
            Term* r = mk_fresh_bool(th, "@maxres_r_", aux_ctr);
            s.assert_term(th.mk_implies(r, sc.formula));
            active.push_back({r, sc.weight});
        }

        Rational cur_weight = Rational::zero();
        bool stratified = max_weight_below(active, false, Rational::zero(), cur_weight);

        while (!active.empty()) {
            if (have_model && lower >= upper) {
                res.status = LBool::SAT;
                res.lower = OptValue::from_rational(upper);
                res.upper = OptValue::from_rational(upper);
                break;
            }

            if (stratified) {
                Rational min_w = min_weight_of(active);
                if (cur_weight < min_w) cur_weight = min_w;
            }

            // Collect soft assumptions at or above the current stratification tier.
            std::vector<size_t> tier_indices;
            std::vector<Term*> tier_assumps;
            tier_indices.reserve(active.size());
            tier_assumps.reserve(active.size());
            for (size_t i = 0; i < active.size(); ++i) {
                if (!stratified || !(active[i].weight < cur_weight)) {
                    tier_indices.push_back(i);
                    tier_assumps.push_back(active[i].lit);
                }
            }
            if (tier_assumps.empty()) {
                if (!max_weight_below(active, true, cur_weight, cur_weight)) {
                    stratified = false;
                }
                continue;
            }

            // Disjoint core batching: harvest multiple disjoint cores within this tier before transforming.
            std::vector<std::vector<Term*>> batch_cores;
            std::unordered_set<Term*, TermPtrHash, TermPtrEq> blocked_lits;
            bool aborted = false;

            while (true) {
                std::vector<Term*> assumps;
                assumps.reserve(tier_assumps.size());
                for (Term* t : tier_assumps) {
                    if (!blocked_lits.count(t)) assumps.push_back(t);
                }
                if (assumps.empty()) break;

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
                    if (have_model && lower >= upper) {
                        res.status = LBool::SAT;
                        res.lower = OptValue::from_rational(upper);
                        res.upper = OptValue::from_rational(upper);
                        aborted = true;
                        break;
                    }
                    if (batch_cores.empty()) {
                        // All literals in this tier are simultaneously satisfiable.
                        if (assumps.size() == active.size()) {
                            res.status = LBool::SAT;
                            res.lower = OptValue::from_rational(upper);
                            res.upper = OptValue::from_rational(upper);
                            aborted = true;
                        } else {
                            Rational next_w;
                            if (max_weight_below(active, true, cur_weight, next_w)) {
                                cur_weight = next_w;
                            } else {
                                res.status = LBool::SAT;
                                res.lower = OptValue::from_rational(upper);
                                res.upper = OptValue::from_rational(upper);
                                aborted = true;
                            }
                        }
                    }
                    break;
                }

                // UNSAT: extract core and optionally trim small cores.
                std::vector<Term*> core = s.get_unsat_assumptions();
                if (core.empty()) {
                    res.status = LBool::UNSAT;
                    return res;
                }
                if (core.size() > 2 && core.size() <= 12) {
                    core = trim_core(s, std::move(core));
                }
                std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen;
                std::vector<Term*> dedup;
                for (Term* ct : core) {
                    if (seen.insert(ct).second) {
                        dedup.push_back(ct);
                        blocked_lits.insert(ct);
                    }
                }
                batch_cores.push_back(std::move(dedup));
                // Hard cap per round to keep solving responsive on dense formulas.
                if (batch_cores.size() >= 64) break;
            }

            if (aborted && res.status == LBool::SAT) break;
            if (batch_cores.empty()) continue;

            // Transform every harvested disjoint core via exact MaxRes compensation.
            std::unordered_map<Term*, size_t, TermPtrHash, TermPtrEq> lit_to_idx;
            auto rebuild_map = [&]() {
                lit_to_idx.clear();
                lit_to_idx.reserve(active.size() * 2 + 1);
                for (size_t i = 0; i < active.size(); ++i) lit_to_idx[active[i].lit] = i;
            };
            rebuild_map();

            for (const auto& core_lits : batch_cores) {
                std::vector<size_t> core_idxs;
                core_idxs.reserve(core_lits.size());
                for (Term* ct : core_lits) {
                    auto it = lit_to_idx.find(ct);
                    if (it != lit_to_idx.end()) core_idxs.push_back(it->second);
                }
                if (core_idxs.empty()) continue;

                if (core_idxs.size() == 1) {
                    size_t ci = core_idxs[0];
                    lower = lower.add(active[ci].weight);
                    active.erase(active.begin() + static_cast<ptrdiff_t>(ci));
                    rebuild_map();
                    continue;
                }

                Rational w_min = active[core_idxs[0]].weight;
                for (size_t i = 1; i < core_idxs.size(); ++i) {
                    if (active[core_idxs[i]].weight < w_min) {
                        w_min = active[core_idxs[i]].weight;
                    }
                }
                lower = lower.add(w_min);

                std::vector<Term*> lits;
                lits.reserve(core_idxs.size());
                for (size_t ci : core_idxs) {
                    lits.push_back(active[ci].lit);
                    active[ci].weight = active[ci].weight.sub(w_min);
                }

                std::sort(core_idxs.begin(), core_idxs.end(), std::greater<size_t>());
                for (size_t ci : core_idxs) {
                    if (active[ci].weight.is_zero()) {
                        active.erase(active.begin() + static_cast<ptrdiff_t>(ci));
                    }
                }

                // Narodytska & Bacchus 2014 compensation clauses.
                Term* prev_q = lits[0];
                for (size_t j = 1; j < lits.size(); ++j) {
                    Term* dj = mk_fresh_bool(th, "@maxres_d_", aux_ctr);
                    s.assert_term(th.mk_implies(dj, th.mk_or(std::vector<Term*>{lits[j], prev_q})));
                    active.push_back({dj, w_min});
                    if (j + 1 < lits.size()) {
                        Term* next_q = mk_fresh_bool(th, "@maxres_q_", aux_ctr);
                        s.assert_term(th.mk_implies(next_q, prev_q));
                        s.assert_term(th.mk_implies(next_q, lits[j]));
                        s.assert_term(th.mk_or(std::vector<Term*>{th.mk_not(prev_q), th.mk_not(lits[j]), next_q}));
                        prev_q = next_q;
                    }
                }
                rebuild_map();
            }
        }

        if (res.status != LBool::SAT && res.status != LBool::UNSAT) {
            if (have_model && lower >= upper) {
                res.status = LBool::SAT;
                res.lower = OptValue::from_rational(upper);
                res.upper = OptValue::from_rational(upper);
            } else if (active.empty()) {
                LBool fr = s.check_sat();
                if (fr == LBool::SAT) {
                    Rational cur = eval_penalty(s, softs);
                    capture_solver_model(s, res.const_model, res.model_string,
                                         res.func_interps, res.sort_universes, res.div_zero_interps);
                    res.status = LBool::SAT;
                    res.lower = OptValue::from_rational(cur);
                    res.upper = OptValue::from_rational(cur);
                } else {
                    res.status = fr;
                    if (fr == LBool::UNKNOWN) res.reason_unknown = opt_reason_to_string(s.reason_unknown());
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

// Stratified RC2 (Ignatiev, Morgado, Marques-Silva 2019) using lazy balanced Totalizers.
MaxSmtResult solve_rc2(HelixSolver& s,
                       const std::vector<SoftConstraint>& softs,
                       bool commit_optimal) {
    MaxSmtResult res;
    Theory& th = s.theory();

    struct ActiveSoft {
        Term* lit = nullptr;     // assumption literal (must be TRUE to avoid penalty)
        Rational weight;
        Totalizer* tot = nullptr; // non-null if lit == not tot->output(out_idx)
        size_t out_idx = 0;
    };

    Rational lower = Rational::zero();
    Rational upper = Rational::zero();
    bool have_model = false;
    uint64_t aux_ctr = 0;

    std::vector<std::unique_ptr<Totalizer>> totalizers;
    std::vector<ActiveSoft> active;
    active.reserve(softs.size());

    {
        ScopedPop scope(s);

        for (const auto& sc : softs) {
            upper = upper.add(sc.weight);
            Term* r = mk_fresh_bool(th, "@rc2_r_", aux_ctr);
            s.assert_term(th.mk_implies(r, sc.formula));
            active.push_back({r, sc.weight, nullptr, 0});
        }

        Rational cur_weight = Rational::zero();
        bool stratified = max_weight_below(active, false, Rational::zero(), cur_weight);

        while (!active.empty()) {
            if (have_model && lower >= upper) {
                res.status = LBool::SAT;
                res.lower = OptValue::from_rational(upper);
                res.upper = OptValue::from_rational(upper);
                break;
            }

            if (stratified) {
                Rational min_w = min_weight_of(active);
                if (cur_weight < min_w) cur_weight = min_w;
            }

            std::vector<Term*> assumps;
            assumps.reserve(active.size());
            for (const auto& a : active) {
                if (!stratified || !(a.weight < cur_weight)) {
                    assumps.push_back(a.lit);
                }
            }
            if (assumps.empty()) {
                if (!max_weight_below(active, true, cur_weight, cur_weight)) {
                    stratified = false;
                }
                continue;
            }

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
                if ((have_model && lower >= upper) || assumps.size() == active.size()) {
                    res.status = LBool::SAT;
                    res.lower = OptValue::from_rational(upper);
                    res.upper = OptValue::from_rational(upper);
                    break;
                }
                Rational next_w;
                if (max_weight_below(active, true, cur_weight, next_w)) {
                    cur_weight = next_w;
                } else {
                    res.status = LBool::SAT;
                    res.lower = OptValue::from_rational(upper);
                    res.upper = OptValue::from_rational(upper);
                    break;
                }
                continue;
            }

            std::vector<Term*> core = s.get_unsat_assumptions();
            if (core.empty()) {
                res.status = LBool::UNSAT;
                return res;
            }
            if (core.size() > 2 && core.size() <= 12) {
                core = trim_core(s, std::move(core));
            }

            std::unordered_map<Term*, size_t, TermPtrHash, TermPtrEq> lit_to_idx;
            lit_to_idx.reserve(active.size() * 2 + 1);
            for (size_t i = 0; i < active.size(); ++i) lit_to_idx[active[i].lit] = i;

            std::vector<size_t> core_idxs;
            std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen;
            for (Term* ct : core) {
                if (!seen.insert(ct).second) continue;
                auto it = lit_to_idx.find(ct);
                if (it != lit_to_idx.end()) core_idxs.push_back(it->second);
            }
            if (core_idxs.empty()) {
                res.status = LBool::UNSAT;
                return res;
            }

            Rational w_min = active[core_idxs[0]].weight;
            for (size_t i = 1; i < core_idxs.size(); ++i) {
                if (active[core_idxs[i]].weight < w_min) w_min = active[core_idxs[i]].weight;
            }
            lower = lower.add(w_min);

            // Snapshot core metadata before mutating `active`.
            struct CoreItem {
                Term* lit;
                Totalizer* tot;
                size_t out_idx;
            };
            std::vector<CoreItem> items;
            items.reserve(core_idxs.size());
            for (size_t ci : core_idxs) {
                items.push_back({active[ci].lit, active[ci].tot, active[ci].out_idx});
                active[ci].weight = active[ci].weight.sub(w_min);
            }

            std::sort(core_idxs.begin(), core_idxs.end(), std::greater<size_t>());
            for (size_t ci : core_idxs) {
                if (active[ci].weight.is_zero()) {
                    active.erase(active.begin() + static_cast<ptrdiff_t>(ci));
                }
            }

            // Relax every totalizer output that participated in the core (O[k] -> O[k+1]).
            for (const auto& ci : items) {
                if (ci.tot && ci.out_idx + 1 < ci.tot->size()) {
                    size_t next_idx = ci.out_idx + 1;
                    Term* relaxed = th.mk_not(ci.tot->output(next_idx));
                    // Merge into existing active entry for the same relaxed literal if present.
                    bool merged = false;
                    for (auto& a : active) {
                        if (a.lit == relaxed) {
                            a.weight = a.weight.add(w_min);
                            merged = true;
                            break;
                        }
                    }
                    if (!merged) {
                        active.push_back({relaxed, w_min, ci.tot, next_idx});
                    }
                }
            }

            // For multi-literal cores, introduce a lazy balanced Totalizer over violated literals.
            if (items.size() >= 2) {
                std::vector<Term*> violated;
                violated.reserve(items.size());
                for (const auto& ci : items) violated.push_back(th.mk_not(ci.lit));
                auto tot = std::make_unique<Totalizer>(s, violated, aux_ctr);
                Term* next_assump = th.mk_not(tot->output(1)); // sum(violated) <= 1
                Totalizer* raw_tot = tot.get();
                totalizers.push_back(std::move(tot));
                active.push_back({next_assump, w_min, raw_tot, 1});
            }
        }

        if (res.status != LBool::SAT && res.status != LBool::UNSAT) {
            if (have_model && lower >= upper) {
                res.status = LBool::SAT;
                res.lower = OptValue::from_rational(upper);
                res.upper = OptValue::from_rational(upper);
            } else if (active.empty()) {
                LBool fr = s.check_sat();
                if (fr == LBool::SAT) {
                    Rational cur = eval_penalty(s, softs);
                    capture_solver_model(s, res.const_model, res.model_string,
                                         res.func_interps, res.sort_universes, res.div_zero_interps);
                    res.status = LBool::SAT;
                    res.lower = OptValue::from_rational(cur);
                    res.upper = OptValue::from_rational(cur);
                } else {
                    res.status = fr;
                    if (fr == LBool::UNKNOWN) res.reason_unknown = opt_reason_to_string(s.reason_unknown());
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
        if (engine == "linear") return solve_linear(base_solver, softs, false);
        if (engine == "rc2") return solve_rc2(base_solver, softs, false);
        return solve_maxres(base_solver, softs, false);
    }

    if (engine == "linear") return solve_linear(base_solver, softs, commit_optimal);
    if (engine == "rc2") return solve_rc2(base_solver, softs, commit_optimal);
    return solve_maxres(base_solver, softs, commit_optimal);
}

} // namespace helix::opt

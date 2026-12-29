#include "fmb/fmb_solver.hpp"

#include "fmb/fmb_analysis.hpp"
#include "fmb/fmb_problem.hpp"
#include "logic/print_term.hpp"
#include "logic/smtlib_constants.hpp"
#include "logic/term_utils.hpp"
#include "sat/cadical_solver.hpp"

#include <algorithm>
#include <numeric>
#include <sstream>

namespace helix::fmb {

namespace {

inline Term* unwrap_annot(Term* t) noexcept {
    while (t && t->is_annotated()) t = t->as_annot()->subterm();
    return t;
}

int cadical_timeout_cb(void* state) {
    auto* th = static_cast<TimeoutHandler*>(state);
    return (th && th->is_termination_requested()) ? 1 : 0;
}

uint64_t flat_table_index(const std::vector<uint32_t>& coords,
                          const std::vector<uint32_t>& sizes) {
    uint64_t idx = 0;
    for (size_t i = 0; i < coords.size(); ++i) {
        idx = idx * sizes[i] + coords[i];
    }
    return idx;
}

uint64_t checked_product(const std::vector<uint32_t>& sizes, uint64_t cap) {
    uint64_t prod = 1;
    for (uint32_t s : sizes) {
        if (s == 0) return 0;
        if (prod > cap / s) return cap + 1;
        prod *= s;
    }
    return prod;
}

struct SmallUF {
    std::vector<uint32_t> p;
    explicit SmallUF(size_t n) : p(n) { std::iota(p.begin(), p.end(), 0u); }
    uint32_t find(uint32_t x) {
        while (p[x] != x) {
            p[x] = p[p[x]];
            x = p[x];
        }
        return x;
    }
    void unite(uint32_t a, uint32_t b) {
        a = find(a);
        b = find(b);
        if (a != b) p[b] = a;
    }
};

// Emit at-most-one constraint over `vars[0..n-1]`: pairwise for n <= 5, sequential counter for n >= 6.
void add_amo(CadicalSolver& sat, const int32_t* vars, uint32_t n) {
    if (n <= 1) return;
    if (n <= 5) {
        for (uint32_t r1 = 0; r1 < n; ++r1) {
            for (uint32_t r2 = r1 + 1; r2 < n; ++r2) {
                sat.add(-vars[r1]);
                sat.add(-vars[r2]);
                sat.add(0);
            }
        }
        return;
    }
    // Sinz sequential counter: O(3n) clauses instead of O(n^2)
    std::vector<int32_t> s(n - 1);
    for (uint32_t i = 0; i + 1 < n; ++i) s[i] = sat.new_var();
    sat.add(-vars[0]);
    sat.add(s[0]);
    sat.add(0);
    for (uint32_t i = 1; i + 1 < n; ++i) {
        sat.add(-vars[i]);
        sat.add(s[i]);
        sat.add(0);
        sat.add(-s[i - 1]);
        sat.add(s[i]);
        sat.add(0);
        sat.add(-vars[i]);
        sat.add(-s[i - 1]);
        sat.add(0);
    }
    sat.add(-vars[n - 1]);
    sat.add(-s[n - 2]);
    sat.add(0);
}

} // namespace

bool FmbSolver::eval_elem(Theory& th,
                          Term* t,
                          std::unordered_map<TermVariable*, uint32_t>& env_elem,
                          std::unordered_map<TermVariable*, bool>& env_bool,
                          uint64_t& budget,
                          uint32_t& out_elem,
                          TimeoutHandler* timeout) const {
    if (!t || budget == 0) return false;
    if ((budget & 4095ULL) == 0 && timeout && timeout->is_termination_requested()) return false;
    --budget;
    t = unwrap_annot(t);
    if (t->is_constant()) {
        auto* c = t->as_const();
        if (c->is_bitvec() && is_small_bv_sort(c->sort())) {
            const uint32_t w = c->sort()->real_sort()->bitvec_width();
            out_elem = static_cast<uint32_t>(c->as_bigint().to_u64()) & ((1u << w) - 1u);
            return true;
        }
        return false;
    }
    if (t->is_variable()) {
        auto it = env_elem.find(t->as_var());
        if (it == env_elem.end()) return false;
        out_elem = it->second;
        return true;
    }
    if (t->is_match()) {
        auto* mt = t->as_match();
        Term* scrut = mt->data_term();
        if (!is_enum_dt_sort(scrut->sort())) return false;
        uint32_t scrut_elem = 0;
        if (!eval_elem(th, scrut, env_elem, env_bool, budget, scrut_elem, timeout)) return false;
        const auto& ctors = scrut->sort()->real_sort()->symbol()->dt_constructors();
        if (scrut_elem >= ctors.size()) return false;
        const std::string_view matched_name = ctors[scrut_elem].name;
        for (const auto& mc : mt->cases()) {
            if (!mc.constructor) {
                if (mc.vars.size() > 1) return false;
                bool had_prev = false;
                uint32_t prev_val = 0;
                if (!mc.vars.empty()) {
                    auto it = env_elem.find(mc.vars[0]);
                    if (it != env_elem.end()) { had_prev = true; prev_val = it->second; }
                    env_elem[mc.vars[0]] = scrut_elem;
                }
                bool ok = eval_elem(th, mc.body, env_elem, env_bool, budget, out_elem, timeout);
                if (!mc.vars.empty()) {
                    if (had_prev) env_elem[mc.vars[0]] = prev_val;
                    else env_elem.erase(mc.vars[0]);
                }
                return ok;
            }
            if (mc.constructor->name() == matched_name) {
                return eval_elem(th, mc.body, env_elem, env_bool, budget, out_elem, timeout);
            }
        }
        return false;
    }
    if (t->is_let()) {
        auto* lt = t->as_let();
        auto vars = lt->variables();
        auto vals = lt->values();
        // SMT-LIB 2 `let` uses PARALLEL binding: evaluate ALL values in the outer env first!
        std::vector<std::pair<TermVariable*, uint32_t>> new_e;
        std::vector<std::pair<TermVariable*, bool>> new_b;
        for (size_t i = 0; i < vars.size(); ++i) {
            if (vars[i]->sort()->real_sort()->is_bool_sort()) {
                bool bv = false;
                if (!eval_bool(th, vals[i], env_elem, env_bool, budget, bv, timeout)) return false;
                new_b.emplace_back(vars[i], bv);
            } else {
                uint32_t ev = 0;
                if (!eval_elem(th, vals[i], env_elem, env_bool, budget, ev, timeout)) return false;
                new_e.emplace_back(vars[i], ev);
            }
        }
        std::vector<std::pair<TermVariable*, std::pair<bool, uint32_t>>> saved_e;
        std::vector<std::pair<TermVariable*, std::pair<bool, bool>>> saved_b;
        for (const auto& [v, ev] : new_e) {
            auto it = env_elem.find(v);
            saved_e.emplace_back(v, it == env_elem.end() ? std::make_pair(false, 0u)
                                                         : std::make_pair(true, it->second));
            env_elem[v] = ev;
        }
        for (const auto& [v, bv] : new_b) {
            auto it = env_bool.find(v);
            saved_b.emplace_back(v, it == env_bool.end() ? std::make_pair(false, false)
                                                         : std::make_pair(true, it->second));
            env_bool[v] = bv;
        }
        bool ok = eval_elem(th, lt->subterm(), env_elem, env_bool, budget, out_elem, timeout);
        for (const auto& [k, pr] : saved_e) {
            if (pr.first) env_elem[k] = pr.second;
            else env_elem.erase(k);
        }
        for (const auto& [k, pr] : saved_b) {
            if (pr.first) env_bool[k] = pr.second;
            else env_bool.erase(k);
        }
        return ok;
    }
    if (t->is_application()) {
        auto* app = t->as_app();
        FunctionSymbol* fn = app->function();
        // Zero-allocation evaluation of user `define-fun` directly via env bindings!
        if (fn->is_defined() && fn->definition()) {
            auto dvars = fn->definition_vars();
            std::vector<std::pair<TermVariable*, std::pair<bool, uint32_t>>> saved_e;
            std::vector<std::pair<TermVariable*, std::pair<bool, bool>>> saved_b;
            std::vector<std::pair<TermVariable*, uint32_t>> new_e;
            std::vector<std::pair<TermVariable*, bool>> new_b;
            for (size_t i = 0; i < dvars.size() && i < app->num_params(); ++i) {
                if (dvars[i]->sort()->real_sort()->is_bool_sort()) {
                    bool bv = false;
                    if (!eval_bool(th, app->parameters()[i], env_elem, env_bool, budget, bv, timeout)) return false;
                    new_b.emplace_back(dvars[i], bv);
                } else {
                    uint32_t ev = 0;
                    if (!eval_elem(th, app->parameters()[i], env_elem, env_bool, budget, ev, timeout)) return false;
                    new_e.emplace_back(dvars[i], ev);
                }
            }
            for (const auto& [v, ev] : new_e) {
                auto it = env_elem.find(v);
                saved_e.emplace_back(v, it == env_elem.end() ? std::make_pair(false, 0u)
                                                             : std::make_pair(true, it->second));
                env_elem[v] = ev;
            }
            for (const auto& [v, bv] : new_b) {
                auto it = env_bool.find(v);
                saved_b.emplace_back(v, it == env_bool.end() ? std::make_pair(false, false)
                                                             : std::make_pair(true, it->second));
                env_bool[v] = bv;
            }
            bool ok = eval_elem(th, fn->definition(), env_elem, env_bool, budget, out_elem, timeout);
            for (const auto& [k, pr] : saved_e) {
                if (pr.first) env_elem[k] = pr.second;
                else env_elem.erase(k);
            }
            for (const auto& [k, pr] : saved_b) {
                if (pr.first) env_bool[k] = pr.second;
                else env_bool.erase(k);
            }
            return ok;
        }
        if (fn->name() == smtlib::ITE && app->num_params() == 3) {
            bool cond = false;
            if (!eval_bool(th, app->parameters()[0], env_elem, env_bool, budget, cond, timeout)) return false;
            return eval_elem(th, cond ? app->parameters()[1] : app->parameters()[2],
                             env_elem, env_bool, budget, out_elem, timeout);
        }
        if (fn->is_constructor() && app->num_params() == 0 && is_enum_dt_sort(app->sort())) {
            const auto& ctors = app->sort()->real_sort()->symbol()->dt_constructors();
            for (uint32_t ci = 0; ci < ctors.size(); ++ci) {
                if (ctors[ci].name == fn->name()) {
                    out_elem = ci;
                    return true;
                }
            }
            return false;
        }
        if (fn->is_intern() && is_supported_small_bv_fun(fn, app->num_params())) {
            std::vector<uint32_t> arg_vals(app->num_params());
            std::vector<uint32_t> arg_widths(app->num_params());
            for (size_t i = 0; i < app->num_params(); ++i) {
                if (!eval_elem(th, app->parameters()[i], env_elem, env_bool, budget, arg_vals[i], timeout)) {
                    return false;
                }
                arg_widths[i] = app->parameters()[i]->sort()->real_sort()->bitvec_width();
            }
            return eval_small_bv_fun(fn, arg_vals, arg_widths,
                                     app->sort()->real_sort()->bitvec_width(), out_elem);
        }
        if (fn->is_model_value()) {
            auto uit = model_.universes.find(t->sort()->real_sort());
            if (uit != model_.universes.end()) {
                for (uint32_t idx = 0; idx < uit->second.size(); ++idx) {
                    if (uit->second[idx] == t) {
                        out_elem = idx;
                        return true;
                    }
                }
            }
            return false;
        }
        auto fit = model_.fun_tables.find(fn);
        if (fit == model_.fun_tables.end()) return false;
        const auto& tbl = fit->second;
        if (tbl.arg_sizes.size() != app->num_params()) return false;
        std::vector<uint32_t> coords(app->num_params());
        for (size_t i = 0; i < app->num_params(); ++i) {
            if (tbl.arg_is_bool[i]) {
                bool bv = false;
                if (!eval_bool(th, app->parameters()[i], env_elem, env_bool, budget, bv, timeout)) return false;
                coords[i] = bv ? 1u : 0u;
            } else {
                if (!eval_elem(th, app->parameters()[i], env_elem, env_bool, budget, coords[i], timeout)) {
                    return false;
                }
            }
            if (coords[i] >= tbl.arg_sizes[i]) return false;
        }
        uint64_t idx = flat_table_index(coords, tbl.arg_sizes);
        out_elem = (idx < tbl.values.size()) ? tbl.values[idx] : tbl.default_val;
        return true;
    }
    return false;
}

bool FmbSolver::eval_bool(Theory& th,
                          Term* t,
                          std::unordered_map<TermVariable*, uint32_t>& env_elem,
                          std::unordered_map<TermVariable*, bool>& env_bool,
                          uint64_t& budget,
                          bool& out_val,
                          TimeoutHandler* timeout) const {
    if (!t || budget == 0) return false;
    if ((budget & 4095ULL) == 0 && timeout && timeout->is_termination_requested()) return false;
    --budget;
    t = unwrap_annot(t);
    if (t == th.true_term()) { out_val = true; return true; }
    if (t == th.false_term()) { out_val = false; return true; }
    if (t->is_variable()) {
        auto it = env_bool.find(t->as_var());
        if (it == env_bool.end()) return false;
        out_val = it->second;
        return true;
    }
    if (t->is_match()) {
        auto* mt = t->as_match();
        Term* scrut = mt->data_term();
        if (!is_enum_dt_sort(scrut->sort())) return false;
        uint32_t scrut_elem = 0;
        if (!eval_elem(th, scrut, env_elem, env_bool, budget, scrut_elem, timeout)) return false;
        const auto& ctors = scrut->sort()->real_sort()->symbol()->dt_constructors();
        if (scrut_elem >= ctors.size()) return false;
        const std::string_view matched_name = ctors[scrut_elem].name;
        for (const auto& mc : mt->cases()) {
            if (!mc.constructor) {
                if (mc.vars.size() > 1) return false;
                bool had_prev = false;
                uint32_t prev_val = 0;
                if (!mc.vars.empty()) {
                    auto it = env_elem.find(mc.vars[0]);
                    if (it != env_elem.end()) { had_prev = true; prev_val = it->second; }
                    env_elem[mc.vars[0]] = scrut_elem;
                }
                bool ok = eval_bool(th, mc.body, env_elem, env_bool, budget, out_val, timeout);
                if (!mc.vars.empty()) {
                    if (had_prev) env_elem[mc.vars[0]] = prev_val;
                    else env_elem.erase(mc.vars[0]);
                }
                return ok;
            }
            if (mc.constructor->name() == matched_name) {
                return eval_bool(th, mc.body, env_elem, env_bool, budget, out_val, timeout);
            }
        }
        return false;
    }
    if (t->is_let()) {
        auto* lt = t->as_let();
        auto vars = lt->variables();
        auto vals = lt->values();
        // SMT-LIB 2 `let` uses PARALLEL binding: evaluate ALL values in the outer env first!
        std::vector<std::pair<TermVariable*, uint32_t>> new_e;
        std::vector<std::pair<TermVariable*, bool>> new_b;
        for (size_t i = 0; i < vars.size(); ++i) {
            if (vars[i]->sort()->real_sort()->is_bool_sort()) {
                bool bv = false;
                if (!eval_bool(th, vals[i], env_elem, env_bool, budget, bv, timeout)) return false;
                new_b.emplace_back(vars[i], bv);
            } else {
                uint32_t ev = 0;
                if (!eval_elem(th, vals[i], env_elem, env_bool, budget, ev, timeout)) return false;
                new_e.emplace_back(vars[i], ev);
            }
        }
        std::vector<std::pair<TermVariable*, std::pair<bool, uint32_t>>> saved_e;
        std::vector<std::pair<TermVariable*, std::pair<bool, bool>>> saved_b;
        for (const auto& [v, ev] : new_e) {
            auto it = env_elem.find(v);
            saved_e.emplace_back(v, it == env_elem.end() ? std::make_pair(false, 0u)
                                                         : std::make_pair(true, it->second));
            env_elem[v] = ev;
        }
        for (const auto& [v, bv] : new_b) {
            auto it = env_bool.find(v);
            saved_b.emplace_back(v, it == env_bool.end() ? std::make_pair(false, false)
                                                         : std::make_pair(true, it->second));
            env_bool[v] = bv;
        }
        bool ok = eval_bool(th, lt->subterm(), env_elem, env_bool, budget, out_val, timeout);
        for (const auto& [k, pr] : saved_e) {
            if (pr.first) env_elem[k] = pr.second;
            else env_elem.erase(k);
        }
        for (const auto& [k, pr] : saved_b) {
            if (pr.first) env_bool[k] = pr.second;
            else env_bool.erase(k);
        }
        return ok;
    }
    if (t->is_quantified()) {
        auto* q = t->as_quant();
        const bool is_forall = q->is_forall();
        auto vars = q->variables();
        std::vector<uint32_t> dom_sizes(vars.size());
        for (size_t i = 0; i < vars.size(); ++i) {
            Sort* rs = vars[i]->sort()->real_sort();
            if (rs->is_bool_sort()) {
                dom_sizes[i] = 2;
            } else if (auto uit = model_.universes.find(rs);
                       uit != model_.universes.end() && !uit->second.empty()) {
                dom_sizes[i] = static_cast<uint32_t>(uit->second.size());
            } else if (is_small_bv_sort(rs)) {
                dom_sizes[i] = 1u << rs->bitvec_width();
            } else if (is_enum_dt_sort(rs)) {
                dom_sizes[i] = static_cast<uint32_t>(rs->symbol()->dt_constructors().size());
            } else {
                return false;
            }
        }
        std::vector<uint32_t> tuple(vars.size(), 0u);
        std::vector<std::pair<TermVariable*, std::pair<bool, uint32_t>>> saved_e;
        std::vector<std::pair<TermVariable*, std::pair<bool, bool>>> saved_b;
        for (TermVariable* v : vars) {
            if (v->sort()->real_sort()->is_bool_sort()) {
                auto it = env_bool.find(v);
                saved_b.emplace_back(v, it == env_bool.end() ? std::make_pair(false, false)
                                                             : std::make_pair(true, it->second));
            } else {
                auto it = env_elem.find(v);
                saved_e.emplace_back(v, it == env_elem.end() ? std::make_pair(false, 0u)
                                                             : std::make_pair(true, it->second));
            }
        }
        bool result = is_forall;
        bool ok = true;
        while (true) {
            if (budget == 0) { ok = false; break; }
            if ((budget & 4095ULL) == 0 && timeout && timeout->is_termination_requested()) {
                ok = false;
                break;
            }
            for (size_t i = 0; i < vars.size(); ++i) {
                if (vars[i]->sort()->real_sort()->is_bool_sort()) {
                    env_bool[vars[i]] = (tuple[i] != 0);
                } else {
                    env_elem[vars[i]] = tuple[i];
                }
            }
            bool body_val = false;
            if (!eval_bool(th, q->subformula(), env_elem, env_bool, budget, body_val, timeout)) {
                ok = false;
                break;
            }
            if (is_forall && !body_val) { result = false; break; }
            if (!is_forall && body_val) { result = true; break; }

            size_t pos = vars.size();
            while (pos > 0) {
                --pos;
                if (++tuple[pos] < dom_sizes[pos]) break;
                tuple[pos] = 0;
            }
            if (pos == 0 && tuple[0] == 0) break;
        }
        for (const auto& [k, pr] : saved_e) {
            if (pr.first) env_elem[k] = pr.second;
            else env_elem.erase(k);
        }
        for (const auto& [k, pr] : saved_b) {
            if (pr.first) env_bool[k] = pr.second;
            else env_bool.erase(k);
        }
        if (!ok) return false;
        out_val = result;
        return true;
    }
    if (t->is_application()) {
        auto* app = t->as_app();
        FunctionSymbol* fn = app->function();
        if (fn->is_defined() && fn->definition()) {
            auto dvars = fn->definition_vars();
            std::vector<std::pair<TermVariable*, std::pair<bool, uint32_t>>> saved_e;
            std::vector<std::pair<TermVariable*, std::pair<bool, bool>>> saved_b;
            std::vector<std::pair<TermVariable*, uint32_t>> new_e;
            std::vector<std::pair<TermVariable*, bool>> new_b;
            for (size_t i = 0; i < dvars.size() && i < app->num_params(); ++i) {
                if (dvars[i]->sort()->real_sort()->is_bool_sort()) {
                    bool bv = false;
                    if (!eval_bool(th, app->parameters()[i], env_elem, env_bool, budget, bv, timeout)) return false;
                    new_b.emplace_back(dvars[i], bv);
                } else {
                    uint32_t ev = 0;
                    if (!eval_elem(th, app->parameters()[i], env_elem, env_bool, budget, ev, timeout)) return false;
                    new_e.emplace_back(dvars[i], ev);
                }
            }
            for (const auto& [v, ev] : new_e) {
                auto it = env_elem.find(v);
                saved_e.emplace_back(v, it == env_elem.end() ? std::make_pair(false, 0u)
                                                             : std::make_pair(true, it->second));
                env_elem[v] = ev;
            }
            for (const auto& [v, bv] : new_b) {
                auto it = env_bool.find(v);
                saved_b.emplace_back(v, it == env_bool.end() ? std::make_pair(false, false)
                                                             : std::make_pair(true, it->second));
                env_bool[v] = bv;
            }
            bool ok = eval_bool(th, fn->definition(), env_elem, env_bool, budget, out_val, timeout);
            for (const auto& [k, pr] : saved_e) {
                if (pr.first) env_elem[k] = pr.second;
                else env_elem.erase(k);
            }
            for (const auto& [k, pr] : saved_b) {
                if (pr.first) env_bool[k] = pr.second;
                else env_bool.erase(k);
            }
            return ok;
        }
        if (fn->is_tester() && app->num_params() == 1 && fn->indices().size() == 1 &&
            is_enum_dt_sort(app->parameters()[0]->sort())) {
            uint32_t elem = 0;
            if (!eval_elem(th, app->parameters()[0], env_elem, env_bool, budget, elem, timeout)) return false;
            const auto& ctors = app->parameters()[0]->sort()->real_sort()->symbol()->dt_constructors();
            for (uint32_t ci = 0; ci < ctors.size(); ++ci) {
                if (ctors[ci].name == fn->indices()[0]) {
                    out_val = (elem == ci);
                    return true;
                }
            }
            return false;
        }
        const std::string_view nm = fn->name();
        if (fn->is_intern()) {
            if (nm == smtlib::NOT && app->num_params() == 1) {
                bool v = false;
                if (!eval_bool(th, app->parameters()[0], env_elem, env_bool, budget, v, timeout)) return false;
                out_val = !v;
                return true;
            }
            if (nm == smtlib::AND) {
                for (Term* p : app->parameters()) {
                    bool v = false;
                    if (!eval_bool(th, p, env_elem, env_bool, budget, v, timeout)) return false;
                    if (!v) { out_val = false; return true; }
                }
                out_val = true;
                return true;
            }
            if (nm == smtlib::OR) {
                for (Term* p : app->parameters()) {
                    bool v = false;
                    if (!eval_bool(th, p, env_elem, env_bool, budget, v, timeout)) return false;
                    if (v) { out_val = true; return true; }
                }
                out_val = false;
                return true;
            }
            if (nm == smtlib::IMPLIES) {
                for (size_t i = 0; i + 1 < app->num_params(); ++i) {
                    bool v = false;
                    if (!eval_bool(th, app->parameters()[i], env_elem, env_bool, budget, v, timeout)) return false;
                    if (!v) { out_val = true; return true; }
                }
                return eval_bool(th, app->parameters()[app->num_params() - 1], env_elem, env_bool, budget, out_val, timeout);
            }
            if (nm == smtlib::XOR) {
                bool acc = false;
                for (Term* p : app->parameters()) {
                    bool v = false;
                    if (!eval_bool(th, p, env_elem, env_bool, budget, v, timeout)) return false;
                    acc ^= v;
                }
                out_val = acc;
                return true;
            }
            if (nm == smtlib::ITE && app->num_params() == 3) {
                bool cond = false;
                if (!eval_bool(th, app->parameters()[0], env_elem, env_bool, budget, cond, timeout)) return false;
                return eval_bool(th, cond ? app->parameters()[1] : app->parameters()[2],
                                 env_elem, env_bool, budget, out_val, timeout);
            }
            if (nm == smtlib::EQUALS && app->num_params() >= 2) {
                if (app->parameters()[0]->sort()->real_sort()->is_bool_sort()) {
                    bool first = false;
                    if (!eval_bool(th, app->parameters()[0], env_elem, env_bool, budget, first, timeout)) return false;
                    for (size_t i = 1; i < app->num_params(); ++i) {
                        bool vi = false;
                        if (!eval_bool(th, app->parameters()[i], env_elem, env_bool, budget, vi, timeout)) return false;
                        if (vi != first) { out_val = false; return true; }
                    }
                    out_val = true;
                    return true;
                } else {
                    uint32_t first = 0;
                    if (!eval_elem(th, app->parameters()[0], env_elem, env_bool, budget, first, timeout)) return false;
                    for (size_t i = 1; i < app->num_params(); ++i) {
                        uint32_t vi = 0;
                        if (!eval_elem(th, app->parameters()[i], env_elem, env_bool, budget, vi, timeout)) return false;
                        if (vi != first) { out_val = false; return true; }
                    }
                    out_val = true;
                    return true;
                }
            }
            if (nm == smtlib::DISTINCT && app->num_params() >= 2) {
                if (app->parameters()[0]->sort()->real_sort()->is_bool_sort()) {
                    std::vector<bool> vals(app->num_params());
                    for (size_t i = 0; i < app->num_params(); ++i) {
                        bool b = false;
                        if (!eval_bool(th, app->parameters()[i], env_elem, env_bool, budget, b, timeout)) return false;
                        vals[i] = b;
                    }
                    for (size_t i = 0; i < vals.size(); ++i)
                        for (size_t j = i + 1; j < vals.size(); ++j)
                            if (vals[i] == vals[j]) { out_val = false; return true; }
                    out_val = true;
                    return true;
                } else {
                    std::vector<uint32_t> vals(app->num_params());
                    for (size_t i = 0; i < app->num_params(); ++i) {
                        if (!eval_elem(th, app->parameters()[i], env_elem, env_bool, budget, vals[i], timeout)) return false;
                    }
                    for (size_t i = 0; i < vals.size(); ++i)
                        for (size_t j = i + 1; j < vals.size(); ++j)
                            if (vals[i] == vals[j]) { out_val = false; return true; }
                    out_val = true;
                    return true;
                }
            }
            if (is_supported_small_bv_pred(fn, app->num_params())) {
                std::vector<uint32_t> arg_vals(app->num_params());
                std::vector<uint32_t> arg_widths(app->num_params());
                for (size_t i = 0; i < app->num_params(); ++i) {
                    if (!eval_elem(th, app->parameters()[i], env_elem, env_bool, budget, arg_vals[i], timeout)) {
                        return false;
                    }
                    arg_widths[i] = app->parameters()[i]->sort()->real_sort()->bitvec_width();
                }
                return eval_small_bv_pred(fn, arg_vals, arg_widths, out_val);
            }
            return false;
        }

        auto pit = model_.pred_tables.find(fn);
        if (pit == model_.pred_tables.end()) return false;
        const auto& tbl = pit->second;
        if (tbl.arg_sizes.size() != app->num_params()) return false;
        std::vector<uint32_t> coords(app->num_params());
        for (size_t i = 0; i < app->num_params(); ++i) {
            if (tbl.arg_is_bool[i]) {
                bool bv = false;
                if (!eval_bool(th, app->parameters()[i], env_elem, env_bool, budget, bv, timeout)) return false;
                coords[i] = bv ? 1u : 0u;
            } else {
                if (!eval_elem(th, app->parameters()[i], env_elem, env_bool, budget, coords[i], timeout)) {
                    return false;
                }
            }
            if (coords[i] >= tbl.arg_sizes[i]) return false;
        }
        uint64_t idx = flat_table_index(coords, tbl.arg_sizes);
        out_val = (idx < tbl.values.size()) ? (tbl.values[idx] != 0) : tbl.default_val;
        return true;
    }
    return false;
}

bool FmbSolver::extract_and_verify_model(Theory& th,
                                         const FmbProblem& prob,
                                         const FmbSignature& sig,
                                         const std::vector<uint32_t>& sub_sizes,
                                         const CadicalSolver& sat,
                                         const std::vector<std::vector<int32_t>>& fun_vars,
                                         const std::vector<std::vector<int32_t>>& pred_vars,
                                         std::span<Term* const> orig_assertions,
                                         TimeoutHandler* timeout) {
    model_.clear();
    if (timeout && timeout->is_termination_requested()) return false;

    // 1. Determine final cardinality per original SMT sort = max size across all its subsorts
    //    (or exact `fixed_card` for Bool proxy, Enum DT, and small BitVec sorts).
    const size_t num_orig = prob.sorts.size();
    std::vector<uint32_t> orig_sizes(num_orig, 1u);
    for (size_t os = 0; os < num_orig; ++os) {
        if (prob.sorts[os].fixed_card > 0) {
            orig_sizes[os] = prob.sorts[os].fixed_card;
        }
    }
    for (SortId sub = 0; sub < sig.num_subsorts; ++sub) {
        SortId os = sig.sub_to_orig[sub];
        if (prob.sorts[os].fixed_card == 0) {
            orig_sizes[os] = std::max(orig_sizes[os], sub_sizes[sub]);
        }
    }

    // Check if multiple distinct uninterpreted sorts share the same base name (e.g. `(Set A)` vs `(Set B)`).
    std::unordered_map<std::string, uint32_t> sort_name_freq;
    for (size_t os = 0; os < num_orig; ++os) {
        if (prob.sorts[os].kind == FmbSortKind::Uninterpreted) ++sort_name_freq[prob.sorts[os].name];
    }

    for (size_t os = 0; os < num_orig; ++os) {
        const auto& sinfo = prob.sorts[os];
        if (sinfo.kind == FmbSortKind::BoolProxy) continue; // Bool is built-in
        Sort* s = sinfo.orig_sort;
        if (sinfo.kind == FmbSortKind::EnumDt) {
            SortSymbol* ss = s->real_sort()->symbol();
            const uint32_t nc = static_cast<uint32_t>(ss->dt_constructors().size());
            std::vector<Term*> elems;
            elems.reserve(nc);
            for (uint32_t ci = 0; ci < nc; ++ci) {
                elems.push_back(th.term(th.instantiate_dt_constructor(ss, ci, s->real_sort()->args())));
            }
            model_.universes[s->real_sort()] = std::move(elems);
            continue;
        }
        if (sinfo.kind == FmbSortKind::BitVec) {
            const uint32_t w = sinfo.bv_width;
            const uint32_t card = 1u << w;
            std::vector<Term*> elems;
            elems.reserve(card);
            for (uint32_t v = 0; v < card; ++v) {
                elems.push_back(th.bitvec_const(BigInt(v), w));
            }
            model_.universes[s->real_sort()] = std::move(elems);
            continue;
        }
        const bool need_disambig = (sort_name_freq[sinfo.name] > 1) || (s->real_sort()->num_args() > 0);
        std::vector<Term*> elems;
        elems.reserve(orig_sizes[os]);
        for (uint32_t e = 0; e < orig_sizes[os]; ++e) {
            std::string mv_name = need_disambig
                                      ? ("@fmb_" + sinfo.name + "_s" + std::to_string(os) + "_" + std::to_string(e))
                                      : ("@fmb_" + sinfo.name + "_" + std::to_string(e));
            elems.push_back(th.term(th.get_or_create_model_value(mv_name, s)));
        }
        model_.universes[s->real_sort()] = elems;
        model_.universe_order.emplace_back(s, std::move(elems));
    }

    // 2. Decode non-eliminated functions + pinned theory tables into `all_decoded`, then reconstruct
    //    eliminated user function definitions in reverse elimination order!
    struct DecodedFun {
        std::vector<uint32_t> arg_sizes;
        std::vector<uint32_t> values;
        bool valid = false;
    };
    std::vector<DecodedFun> all_decoded(prob.funs.size());

    for (FunId fi = 0; fi < prob.funs.size(); ++fi) {
        if ((fi & 255u) == 0u && timeout && timeout->is_termination_requested()) {
            model_.clear();
            return false;
        }
        const FmbFunInfo& finfo = prob.funs[fi];
        if (finfo.is_eliminated) continue;

        const size_t arity = finfo.arg_sorts.size();
        if (!finfo.pinned_table.empty()) {
            DecodedFun df;
            df.arg_sizes.resize(arity);
            for (size_t ai = 0; ai < arity; ++ai) {
                const SortId os = finfo.arg_sorts[ai];
                df.arg_sizes[ai] = prob.sorts[os].is_bool_proxy ? 2u : orig_sizes[os];
            }
            df.values = finfo.pinned_table;
            df.valid = true;
            all_decoded[fi] = std::move(df);
            continue;
        }
        if (finfo.is_skolem || finfo.is_theory_const || finfo.is_theory_op || !finfo.orig_sym) continue;

        FmbModel::FunTable tbl;
        tbl.sym = finfo.orig_sym;
        tbl.arg_sizes.resize(arity);
        tbl.arg_is_bool.resize(arity);
        std::vector<uint32_t> sub_arg_sizes(arity);
        for (size_t ai = 0; ai < arity; ++ai) {
            const SortId os = finfo.arg_sorts[ai];
            tbl.arg_is_bool[ai] = prob.sorts[os].is_bool_proxy ? 1u : 0u;
            tbl.arg_sizes[ai] = prob.sorts[os].is_bool_proxy ? 2u : orig_sizes[os];
            sub_arg_sizes[ai] = sub_sizes[sig.fun_arg_subs[fi][ai]];
        }
        const uint32_t sub_ret_sz = sub_sizes[sig.fun_ret_sub[fi]];
        const uint64_t total_entries = checked_product(tbl.arg_sizes, 1000000ULL);
        if (total_entries > 1000000ULL) return false;
        tbl.values.resize(static_cast<size_t>(total_entries), 0u);

        std::vector<uint32_t> coords(arity, 0u);
        for (uint64_t idx = 0; idx < total_entries; ++idx) {
            if ((idx & 4095ULL) == 0 && timeout && timeout->is_termination_requested()) {
                model_.clear();
                return false;
            }
            std::vector<uint32_t> sub_coords(arity);
            for (size_t ai = 0; ai < arity; ++ai) {
                sub_coords[ai] = (coords[ai] < sub_arg_sizes[ai]) ? coords[ai] : 0u;
            }
            uint64_t sub_in_idx = flat_table_index(sub_coords, sub_arg_sizes);
            uint32_t res_val = 0;
            for (uint32_t r = 0; r < sub_ret_sz; ++r) {
                uint64_t var_idx = sub_in_idx * sub_ret_sz + r;
                if (var_idx < fun_vars[fi].size() && sat.value(fun_vars[fi][var_idx]) > 0) {
                    res_val = r;
                    break;
                }
            }
            tbl.values[static_cast<size_t>(idx)] = res_val;

            size_t pos = arity;
            while (pos > 0) {
                --pos;
                if (++coords[pos] < tbl.arg_sizes[pos]) break;
                coords[pos] = 0;
            }
        }
        tbl.default_val = tbl.values.empty() ? 0u : tbl.values[0];
        all_decoded[fi].arg_sizes = tbl.arg_sizes;
        all_decoded[fi].values = tbl.values;
        all_decoded[fi].valid = true;
        model_.fun_order.push_back(finfo.orig_sym);
        model_.fun_tables[finfo.orig_sym] = std::move(tbl);
    }

    // 2b. Reconstruct eliminated user functions in reverse elimination order!
    auto eval_elim_expr = [&](auto& self, const FmbElimFunExpr& e,
                              const std::vector<uint32_t>& params, uint32_t& out) -> bool {
        if (e.is_param) {
            if (e.idx >= params.size()) return false;
            out = params[e.idx];
            return true;
        }
        const FunId g = e.idx;
        if (g >= all_decoded.size() || !all_decoded[g].valid) return false;
        const auto& dt = all_decoded[g];
        if (dt.arg_sizes.size() != e.args.size()) return false;
        std::vector<uint32_t> gcoords(e.args.size());
        for (size_t i = 0; i < e.args.size(); ++i) {
            if (!self(self, e.args[i], params, gcoords[i])) return false;
            if (gcoords[i] >= dt.arg_sizes[i]) return false;
        }
        const uint64_t gidx = flat_table_index(gcoords, dt.arg_sizes);
        if (gidx >= dt.values.size()) return false;
        out = dt.values[static_cast<size_t>(gidx)];
        return true;
    };

    for (size_t ei = prob.elim_fun_defs.size(); ei > 0; --ei) {
        if (timeout && timeout->is_termination_requested()) {
            model_.clear();
            return false;
        }
        const FmbElimFunDef& def = prob.elim_fun_defs[ei - 1];
        const FunId fi = def.fun_id;
        if (fi >= prob.funs.size()) return false;
        const FmbFunInfo& finfo = prob.funs[fi];
        const size_t arity = finfo.arg_sorts.size();

        FmbModel::FunTable tbl;
        tbl.sym = finfo.orig_sym;
        tbl.arg_sizes.resize(arity);
        tbl.arg_is_bool.resize(arity);
        for (size_t ai = 0; ai < arity; ++ai) {
            const SortId os = finfo.arg_sorts[ai];
            tbl.arg_is_bool[ai] = prob.sorts[os].is_bool_proxy ? 1u : 0u;
            tbl.arg_sizes[ai] = prob.sorts[os].is_bool_proxy ? 2u : orig_sizes[os];
        }
        const uint64_t total_entries = checked_product(tbl.arg_sizes, 1000000ULL);
        if (total_entries > 1000000ULL) return false;
        tbl.values.resize(static_cast<size_t>(total_entries), 0u);

        std::vector<uint32_t> coords(arity, 0u);
        for (uint64_t idx = 0; idx < total_entries; ++idx) {
            if ((idx & 4095ULL) == 0 && timeout && timeout->is_termination_requested()) {
                model_.clear();
                return false;
            }
            uint32_t rv = 0;
            if (!eval_elim_expr(eval_elim_expr, def.rhs, coords, rv)) return false;
            tbl.values[static_cast<size_t>(idx)] = rv;

            size_t pos = arity;
            while (pos > 0) {
                --pos;
                if (++coords[pos] < tbl.arg_sizes[pos]) break;
                coords[pos] = 0;
            }
        }
        tbl.default_val = tbl.values.empty() ? 0u : tbl.values[0];
        all_decoded[fi].arg_sizes = tbl.arg_sizes;
        all_decoded[fi].values = tbl.values;
        all_decoded[fi].valid = true;
        if (!finfo.is_skolem && !finfo.is_theory_const && !finfo.is_theory_op && finfo.orig_sym) {
            model_.fun_order.push_back(finfo.orig_sym);
            model_.fun_tables[finfo.orig_sym] = std::move(tbl);
        }
    }

    // 3. Decode original (non-aux, non-theory) predicates, respecting monotonicity extension policies.
    for (PredId pi = 0; pi < prob.preds.size(); ++pi) {
        if ((pi & 255u) == 0u && timeout && timeout->is_termination_requested()) {
            model_.clear();
            return false;
        }
        const FmbPredInfo& pinfo = prob.preds[pi];
        if (pinfo.is_aux || pinfo.is_theory_op || !pinfo.orig_sym) continue;

        FmbModel::PredTable tbl;
        tbl.sym = pinfo.orig_sym;
        const size_t arity = pinfo.arg_sorts.size();
        tbl.arg_sizes.resize(arity);
        tbl.arg_is_bool.resize(arity);
        std::vector<uint32_t> sub_arg_sizes(arity);
        for (size_t ai = 0; ai < arity; ++ai) {
            const SortId os = pinfo.arg_sorts[ai];
            tbl.arg_is_bool[ai] = prob.sorts[os].is_bool_proxy ? 1u : 0u;
            tbl.arg_sizes[ai] = prob.sorts[os].is_bool_proxy ? 2u : orig_sizes[os];
            sub_arg_sizes[ai] = sub_sizes[sig.pred_arg_subs[pi][ai]];
        }
        const uint64_t total_entries = checked_product(tbl.arg_sizes, 1000000ULL);
        if (total_entries > 1000000ULL) return false;
        tbl.values.resize(static_cast<size_t>(total_entries), 0u);

        std::vector<uint32_t> coords(arity, 0u);
        for (uint64_t idx = 0; idx < total_entries; ++idx) {
            if ((idx & 4095ULL) == 0 && timeout && timeout->is_termination_requested()) {
                model_.clear();
                return false;
            }
            int8_t forced = 0;
            std::vector<uint32_t> sub_coords(arity);
            for (size_t ai = 0; ai < arity; ++ai) {
                if (coords[ai] < sub_arg_sizes[ai]) {
                    sub_coords[ai] = coords[ai];
                } else {
                    SortId sub = sig.pred_arg_subs[pi][ai];
                    int8_t pol = (sub < sig.pred_ext_policy.size() && pi < sig.pred_ext_policy[sub].size())
                                     ? sig.pred_ext_policy[sub][pi]
                                     : 0;
                    if (pol != 0 && forced == 0) forced = pol;
                    sub_coords[ai] = 0u;
                }
            }
            bool val = false;
            if (forced > 0) {
                val = true;
            } else if (forced < 0) {
                val = false;
            } else {
                uint64_t sub_idx = flat_table_index(sub_coords, sub_arg_sizes);
                val = (sub_idx < pred_vars[pi].size() && sat.value(pred_vars[pi][sub_idx]) > 0);
            }
            tbl.values[static_cast<size_t>(idx)] = val ? 1u : 0u;

            size_t pos = arity;
            while (pos > 0) {
                --pos;
                if (++coords[pos] < tbl.arg_sizes[pos]) break;
                coords[pos] = 0;
            }
        }
        tbl.default_val = !tbl.values.empty() && tbl.values[0] != 0;
        model_.pred_order.push_back(pinfo.orig_sym);
        model_.pred_tables[pinfo.orig_sym] = std::move(tbl);
    }

    model_.valid = true;

    // 4. Mandatory Exhaustive Self-Verification against EVERY original assertion!
    uint64_t budget = cfg_.max_verify_tuples;
    for (Term* a : orig_assertions) {
        if (!a) continue;
        if (timeout && timeout->is_termination_requested()) {
            model_.clear();
            return false;
        }
        std::unordered_map<TermVariable*, uint32_t> ee;
        std::unordered_map<TermVariable*, bool> eb;
        bool val = false;
        if (!eval_bool(th, a, ee, eb, budget, val, timeout) || !val) {
            model_.clear();
            return false;
        }
    }

    stats_.model_verified = true;
    return true;
}

FmbSolver::TupleOutcome FmbSolver::try_domain_tuple(Theory& th,
                                                    const FmbProblem& prob,
                                                    const FmbSignature& sig,
                                                    const std::vector<uint32_t>& dim_lo,
                                                    const std::vector<uint32_t>& dim_sizes,
                                                    const std::vector<uint32_t>& sub_sizes,
                                                    std::span<Term* const> orig_assertions,
                                                    TimeoutHandler* timeout,
                                                    std::vector<uint32_t>& out_alo_dims,
                                                    std::vector<uint32_t>& out_inst_dims,
                                                    bool use_inst_act,
                                                    int64_t conflict_limit) {
    out_alo_dims.clear();
    out_inst_dims.clear();
    ++stats_.tuples_tried;
    if (timeout && timeout->is_termination_requested()) return TupleOutcome::AbortedOrCapped;

    CadicalSolver sat;
    if (timeout) {
        sat.set_terminate(timeout, cadical_timeout_cb);
    }
    sat.set_conflict_limit(conflict_limit);

    // Two assumption families for 100% sound multi-sorted UNSAT-core nogoods:
    //   1. `alo_act[sub]`: guards ALO (totality) clauses of functions returning `sub`.
    //      If `alo_act[sub]` fails, growing `dim(sub) > cur[dim(sub)]` can fix the conflict.
    //   2. `inst_act[d]`: when enabled (`use_inst_act`), for non-monotonic dim `d` with
    //      `dim_sizes[d] > dim_lo[d]`, guards ground clause instances instantiating a variable
    //      of dim `d` to an element `>= dim_lo[d]`.
    std::vector<int32_t> alo_act(sig.num_subsorts);
    for (SortId sub = 0; sub < sig.num_subsorts; ++sub) {
        alo_act[sub] = sat.new_var();
    }
    std::vector<int32_t> inst_act(sig.num_dims, 0);
    if (use_inst_act) {
        for (uint32_t d = 0; d < sig.num_dims; ++d) {
            if (!sig.dim_is_monotonic[d] && dim_sizes[d] > dim_lo[d]) {
                inst_act[d] = sat.new_var();
            }
        }
    }

    // Track exact constant pin / upper bound per 0-ary function (for fast constant-bound grounding pruning!).
    std::vector<int32_t> const_exact_pin(prob.funs.size(), -1);
    std::vector<uint32_t> const_ub(prob.funs.size(), UINT32_MAX);

    // 1. Allocate SAT variables for every non-eliminated, non-pinned function cell `f(a_1..a_k) = r`
    //    and non-pinned predicate cell `p(a_1..a_k)`.
    std::vector<std::vector<int32_t>> fun_vars(prob.funs.size());
    std::vector<std::vector<uint32_t>> fun_arg_sz(prob.funs.size());
    for (FunId fi = 0; fi < prob.funs.size(); ++fi) {
        if ((fi & 63u) == 0u && timeout && timeout->is_termination_requested()) {
            return TupleOutcome::AbortedOrCapped;
        }
        const auto& finfo = prob.funs[fi];
        if (finfo.is_eliminated) continue;
        const auto& arg_subs = sig.fun_arg_subs[fi];
        fun_arg_sz[fi].resize(arg_subs.size());
        for (size_t ai = 0; ai < arg_subs.size(); ++ai) {
            fun_arg_sz[fi][ai] = sub_sizes[arg_subs[ai]];
        }
        // Pinned constants (Bool proxy, Enum DT constructors, BV constants) and small-BV theory ops
        // are evaluated statically via `pinned_table` with ZERO SAT variables!
        if (!finfo.pinned_table.empty()) {
            if (finfo.pinned_val >= 0 && arg_subs.empty()) {
                const_exact_pin[fi] = finfo.pinned_val;
                const_ub[fi] = static_cast<uint32_t>(finfo.pinned_val);
            }
            continue;
        }
        const SortId ret_sub = sig.fun_ret_sub[fi];
        const uint32_t ret_sz = sub_sizes[ret_sub];
        const uint64_t in_count = checked_product(fun_arg_sz[fi], cfg_.max_ground_clauses);
        if (in_count > cfg_.max_ground_clauses || in_count * ret_sz > cfg_.max_ground_clauses) {
            return TupleOutcome::AbortedOrCapped;
        }
        fun_vars[fi].resize(static_cast<size_t>(in_count * ret_sz));
        for (size_t k = 0; k < fun_vars[fi].size(); ++k) {
            if ((k & 4095u) == 0u && timeout && timeout->is_termination_requested()) {
                return TupleOutcome::AbortedOrCapped;
            }
            fun_vars[fi][k] = sat.new_var();
        }
        // Totality (ALO, guarded by `alo_act[ret_sub]`) + Functionality (AMO, unconditional).
        for (uint64_t in_idx = 0; in_idx < in_count; ++in_idx) {
            if ((in_idx & 1023ULL) == 0 && timeout && timeout->is_termination_requested()) {
                return TupleOutcome::AbortedOrCapped;
            }
            sat.add(-alo_act[ret_sub]);
            for (uint32_t r = 0; r < ret_sz; ++r) {
                sat.add(fun_vars[fi][in_idx * ret_sz + r]);
            }
            sat.add(0);
            add_amo(sat, fun_vars[fi].data() + in_idx * ret_sz, ret_sz);
        }
    }

    std::vector<std::vector<int32_t>> pred_vars(prob.preds.size());
    std::vector<std::vector<uint32_t>> pred_arg_sz(prob.preds.size());
    for (PredId pi = 0; pi < prob.preds.size(); ++pi) {
        if ((pi & 63u) == 0u && timeout && timeout->is_termination_requested()) {
            return TupleOutcome::AbortedOrCapped;
        }
        const auto& arg_subs = sig.pred_arg_subs[pi];
        pred_arg_sz[pi].resize(arg_subs.size());
        for (size_t ai = 0; ai < arg_subs.size(); ++ai) {
            pred_arg_sz[pi][ai] = sub_sizes[arg_subs[ai]];
        }
        if (!prob.preds[pi].pinned_table.empty()) continue;
        const uint64_t in_count = checked_product(pred_arg_sz[pi], cfg_.max_ground_clauses);
        if (in_count > cfg_.max_ground_clauses) return TupleOutcome::AbortedOrCapped;
        pred_vars[pi].resize(static_cast<size_t>(in_count));
        for (size_t k = 0; k < pred_vars[pi].size(); ++k) {
            if ((k & 4095u) == 0u && timeout && timeout->is_termination_requested()) {
                return TupleOutcome::AbortedOrCapped;
            }
            pred_vars[pi][k] = sat.new_var();
        }
    }

    // 2. Clique-First Full Paradox Symmetry Breaking per uninterpreted subsort!
    //    NEVER apply symmetry breaking to fixed-cardinality sorts (Bool proxy, Enum DT, BitVec),
    //    whose domain elements are distinguishable theory constants!
    if (cfg_.enable_symmetry_breaking) {
        for (SortId sub = 0; sub < sig.num_subsorts; ++sub) {
            if ((sub & 63u) == 0u && timeout && timeout->is_termination_requested()) {
                return TupleOutcome::AbortedOrCapped;
            }
            const uint32_t sz = sub_sizes[sub];
            if (prob.sorts[sig.sub_to_orig[sub]].fixed_card > 0) continue;
            const auto& consts = sig.sub_constants[sub];
            const uint32_t clique_k = std::min<uint32_t>(sig.sub_clique_size[sub], sz);

            if (sz == 1) {
                for (FunId cf : consts) {
                    const_exact_pin[cf] = 0;
                    const_ub[cf] = 0;
                }
                continue;
            }

            // 2a. Pin leading pairwise-distinct clique constants `c_0 = 0, c_1 = 1, ..., c_{k-1} = k-1`!
            for (uint32_t ci = 0; ci < clique_k && ci < consts.size(); ++ci) {
                FunId cf = consts[ci];
                const_exact_pin[cf] = static_cast<int32_t>(ci);
                const_ub[cf] = ci;
                sat.add(fun_vars[cf][ci]);
                sat.add(0);
                for (uint32_t r = 0; r < sz; ++r) {
                    if (r != ci) {
                        sat.add(-fun_vars[cf][r]);
                        sat.add(0);
                    }
                }
            }

            // 2b. Full Paradox canonical symmetry breaking on remaining constants `i >= clique_k`:
            //   - `c_i <= min(i, sz - 1)`
            //   - `(c_i = d) => (∨_{j < i} c_j = d - 1)` for `d` in `[max(clique_k, 1) .. min(i, sz - 1)]`
            for (size_t ci = clique_k; ci < consts.size() && ci + 1 < sz; ++ci) {
                FunId cf = consts[ci];
                const uint32_t ub = static_cast<uint32_t>(ci);
                const_ub[cf] = ub;
                for (uint32_t forbid = ub + 1; forbid < sz; ++forbid) {
                    sat.add(-fun_vars[cf][forbid]);
                    sat.add(0);
                }
                const uint32_t start_d = std::max<uint32_t>(clique_k, 1u);
                for (uint32_t d = start_d; d <= ub; ++d) {
                    sat.add(-fun_vars[cf][d]);
                    for (size_t prev = 0; prev < ci; ++prev) {
                        sat.add(fun_vars[consts[prev]][d - 1]);
                    }
                    sat.add(0);
                }
            }

            // 2c. Full symmetric-prefix unary OR binary endofunction symmetry breaking:
            // After breaking symmetry on `p = consts.size()` constants (`c_0..c_{p-1} <= p-1`),
            // elements `base..sz-1` (where `base = max(1, p)`) remain completely symmetric, so
            // for `h(i) = f(i)` (unary endo) or `h(i) = g(0, i)` (binary endo when no unary endo):
            //   - `h(i) <= base + i` for every `i` with `base + i < sz`
            //   - When `p >= 2`, for `i < p` and `d ∈ [p + 1 .. min(p + i, sz - 1)]`,
            //     `d - 1 >= p > i` is untouched by constants & args `0..i`, so
            //     `(h(i) = d) => (∨_{j < i} h(j) = d - 1)` is 100% sound!
            if (sz >= 3) {
                const uint32_t p = static_cast<uint32_t>(consts.size());
                const uint32_t base = std::max<uint32_t>(1u, p);
                FunId ef = sig.sub_unary_endo[sub];
                if (ef == kInvalidFun) ef = sig.sub_binary_endo[sub];
                if (ef != kInvalidFun && !fun_vars[ef].empty()) {
                    // For unary `f(i)`, input index is `i`. For binary `g(0, i)`, row-major index is `0 * sz + i = i`!
                    for (uint32_t i = 0; base + i + 1 < sz; ++i) {
                        const uint32_t ub = base + i;
                        for (uint32_t forbid = ub + 1; forbid < sz; ++forbid) {
                            sat.add(-fun_vars[ef][static_cast<size_t>(i) * sz + forbid]);
                            sat.add(0);
                        }
                    }
                    if (p >= 2u) {
                        for (uint32_t i = 1u; i < p; ++i) {
                            const uint32_t max_d = std::min<uint32_t>(p + i, sz - 1u);
                            for (uint32_t d = p + 1u; d <= max_d; ++d) {
                                sat.add(-fun_vars[ef][static_cast<size_t>(i) * sz + d]);
                                for (uint32_t j = 0; j < i; ++j) {
                                    sat.add(fun_vars[ef][static_cast<size_t>(j) * sz + (d - 1u)]);
                                }
                                sat.add(0);
                            }
                        }
                    }
                }
            }
        }
    }

    // 3. Ground flattened clauses: eager for small clauses (`ninst <= 1024`), and CEGAR lazy
    //    grounding (with function-guided branching-factor-1 DFS violation search) for heavy
    //    high-arity clauses so 30+ sort benchmarks never blow `max_ground_clauses`!
    struct DeferredClause {
        std::vector<const FmbFlatLit*> active_lits;
        std::vector<uint32_t> var_to_rep_idx;
        std::vector<uint32_t> rep_lo;
        std::vector<uint32_t> rep_hi;
        std::vector<uint32_t> rep_dim;
        bool clause_has_inst_act = false;
        // Precomputed DFS order & optional defining negative EqFun literal per rep (branching factor 1!)
        std::vector<uint32_t> dfs_order;
        std::vector<const FmbFlatLit*> def_lit; // def_lit[r] = `f(args) != r` whose args precede `r` in dfs_order
        // Literals whose reps are all assigned at DFS depth `d` (for instant early-exit pruning!)
        std::vector<std::vector<const FmbFlatLit*>> check_at_depth;
    };
    constexpr uint64_t kEagerClauseThresh = 1024ULL;
    std::vector<DeferredClause> deferred_clauses;

    uint64_t emitted = 0;
    std::vector<int32_t> sat_clause;
    std::vector<uint32_t> tmp_coords;

    auto emit_ground_instance = [&](const std::vector<const FmbFlatLit*>& active_lits,
                                    const std::vector<uint32_t>& var_to_rep_idx,
                                    const std::vector<uint32_t>& rep_dim,
                                    const std::vector<uint32_t>& rep_val,
                                    bool clause_has_inst_act,
                                    bool& out_empty_clause) -> bool {
        sat_clause.clear();
        for (const FmbFlatLit* lp : active_lits) {
            if (lp->kind == FmbFlatLit::Kind::EqVar) {
                uint32_t vx = rep_val[var_to_rep_idx[lp->lhs]];
                uint32_t vy = rep_val[var_to_rep_idx[lp->rhs]];
                if (vx == vy) return false; // tautology
            } else if (lp->kind == FmbFlatLit::Kind::EqFun) {
                FunId fi = lp->sym;
                tmp_coords.resize(lp->args.size());
                for (size_t ai = 0; ai < lp->args.size(); ++ai) {
                    tmp_coords[ai] = rep_val[var_to_rep_idx[lp->args[ai]]];
                }
                uint64_t in_idx = flat_table_index(tmp_coords, fun_arg_sz[fi]);
                uint32_t r = rep_val[var_to_rep_idx[lp->lhs]];
                if (!prob.funs[fi].pinned_table.empty()) {
                    const uint32_t val = prob.funs[fi].pinned_table[static_cast<size_t>(in_idx)];
                    const bool lit_true = lp->positive ? (val == r) : (val != r);
                    if (lit_true) return false; // tautology
                    continue;                   // statically false literal
                }
                uint32_t ret_sz = sub_sizes[sig.fun_ret_sub[fi]];
                int32_t svar = fun_vars[fi][in_idx * ret_sz + r];
                sat_clause.push_back(lp->positive ? svar : -svar);
            } else {
                PredId pi = lp->sym;
                tmp_coords.resize(lp->args.size());
                for (size_t ai = 0; ai < lp->args.size(); ++ai) {
                    tmp_coords[ai] = rep_val[var_to_rep_idx[lp->args[ai]]];
                }
                uint64_t in_idx = flat_table_index(tmp_coords, pred_arg_sz[pi]);
                if (!prob.preds[pi].pinned_table.empty()) {
                    const bool pv = (prob.preds[pi].pinned_table[static_cast<size_t>(in_idx)] != 0);
                    const bool lit_true = lp->positive ? pv : !pv;
                    if (lit_true) return false; // tautology
                    continue;                   // statically false literal
                }
                int32_t svar = pred_vars[pi][in_idx];
                sat_clause.push_back(lp->positive ? svar : -svar);
            }
        }
        if (clause_has_inst_act) {
            for (size_t ri = 0; ri < rep_val.size(); ++ri) {
                uint32_t d = rep_dim[ri];
                if (inst_act[d] != 0 && rep_val[ri] >= dim_lo[d]) {
                    int32_t guard = -inst_act[d];
                    if (std::find(sat_clause.begin(), sat_clause.end(), guard) == sat_clause.end()) {
                        sat_clause.push_back(guard);
                    }
                }
            }
        }
        if (sat_clause.empty()) {
            out_empty_clause = true;
            return false;
        }
        for (int32_t l : sat_clause) sat.add(l);
        sat.add(0);
        ++emitted;
        return true;
    };

    for (size_t ci = 0; ci < prob.clauses.size(); ++ci) {
        if (timeout && timeout->is_termination_requested()) return TupleOutcome::AbortedOrCapped;
        const FmbFlatClause& cl = prob.clauses[ci];
        const auto& vsubs = sig.clause_var_subs[ci];
        const size_t nvars = cl.var_sorts.size();

        SmallUF vuf(nvars);
        std::vector<const FmbFlatLit*> active_lits;
        active_lits.reserve(cl.lits.size());
        bool clause_taut = false;
        for (const FmbFlatLit& lit : cl.lits) {
            if (lit.kind == FmbFlatLit::Kind::EqVar && !lit.positive) {
                vuf.unite(lit.lhs, lit.rhs);
            } else {
                active_lits.push_back(&lit);
            }
        }
        for (const FmbFlatLit* lp : active_lits) {
            if (lp->kind == FmbFlatLit::Kind::EqVar && lp->positive &&
                vuf.find(lp->lhs) == vuf.find(lp->rhs)) {
                clause_taut = true;
                break;
            }
        }
        if (clause_taut) continue;

        std::vector<uint32_t> var_to_rep_idx(nvars, 0u);
        std::vector<uint32_t> rep_lo;
        std::vector<uint32_t> rep_hi; // exclusive upper bound
        std::vector<uint32_t> rep_dim;
        std::unordered_map<uint32_t, uint32_t> rep_map;
        bool clause_has_inst_act = false;
        for (size_t v = 0; v < nvars; ++v) {
            uint32_t r = vuf.find(static_cast<uint32_t>(v));
            auto it = rep_map.find(r);
            if (it == rep_map.end()) {
                uint32_t idx = static_cast<uint32_t>(rep_hi.size());
                rep_map[r] = idx;
                rep_lo.push_back(0u);
                rep_hi.push_back(sub_sizes[vsubs[r]]);
                uint32_t d = sig.sub_to_dim[vsubs[r]];
                rep_dim.push_back(d);
                if (inst_act[d] != 0) clause_has_inst_act = true;
                var_to_rep_idx[v] = idx;
            } else {
                var_to_rep_idx[v] = it->second;
            }
        }

        // Propagate exact/symmetry-breaking constant bounds from negative 0-ary `c() != v`:
        // any instantiation where `v` violates `c()`'s forced range makes `c() != v` TRUE (tautology)!
        bool range_empty = false;
        for (const FmbFlatLit* lp : active_lits) {
            if (lp->kind == FmbFlatLit::Kind::EqFun && !lp->positive && lp->args.empty()) {
                FunId cf = lp->sym;
                uint32_t ridx = var_to_rep_idx[lp->lhs];
                if (const_exact_pin[cf] >= 0) {
                    uint32_t pv = static_cast<uint32_t>(const_exact_pin[cf]);
                    rep_lo[ridx] = std::max(rep_lo[ridx], pv);
                    rep_hi[ridx] = std::min(rep_hi[ridx], pv + 1);
                } else if (const_ub[cf] != UINT32_MAX) {
                    rep_hi[ridx] = std::min(rep_hi[ridx], const_ub[cf] + 1);
                }
                if (rep_lo[ridx] >= rep_hi[ridx]) {
                    range_empty = true;
                    break;
                }
            }
        }
        if (range_empty) continue;

        const size_t nreps = rep_hi.size();
        std::vector<uint32_t> rep_span(nreps);
        for (size_t i = 0; i < nreps; ++i) rep_span[i] = rep_hi[i] - rep_lo[i];
        const uint64_t ninst = checked_product(rep_span, cfg_.max_ground_clauses);
        if (nreps == 0 && emitted > cfg_.max_ground_clauses + 65536ULL) {
            return TupleOutcome::AbortedOrCapped;
        }
        if (nreps > 0 && (ninst > kEagerClauseThresh || emitted + ninst > cfg_.max_ground_clauses)) {
            // Defer heavy clause for CEGAR function-guided lazy grounding!
            DeferredClause dc;
            dc.active_lits = std::move(active_lits);
            dc.var_to_rep_idx = std::move(var_to_rep_idx);
            dc.rep_lo = std::move(rep_lo);
            dc.rep_hi = std::move(rep_hi);
            dc.rep_dim = std::move(rep_dim);
            dc.clause_has_inst_act = clause_has_inst_act;
            dc.def_lit.assign(nreps, nullptr);

            // Build function-guided DFS order: place any rep whose negative `f(args) != r` args are
            // already placed FIRST (branching factor 1!), else smallest domain span!
            std::vector<uint8_t> placed(nreps, 0);
            std::vector<uint32_t> rep_depth(nreps, 0);
            dc.dfs_order.reserve(nreps);
            for (size_t step = 0; step < nreps; ++step) {
                uint32_t pick = UINT32_MAX;
                const FmbFlatLit* pick_def = nullptr;
                for (const FmbFlatLit* lp : dc.active_lits) {
                    if (lp->kind != FmbFlatLit::Kind::EqFun || lp->positive) continue;
                    uint32_t r = dc.var_to_rep_idx[lp->lhs];
                    if (placed[r]) continue;
                    bool all_args_placed = true;
                    for (VarId a : lp->args) {
                        uint32_t ar = dc.var_to_rep_idx[a];
                        if (ar == r || !placed[ar]) { all_args_placed = false; break; }
                    }
                    if (all_args_placed) {
                        pick = r;
                        pick_def = lp;
                        break;
                    }
                }
                if (pick == UINT32_MAX) {
                    uint32_t best_span = UINT32_MAX;
                    for (uint32_t r = 0; r < nreps; ++r) {
                        if (placed[r]) continue;
                        uint32_t sp = dc.rep_hi[r] - dc.rep_lo[r];
                        if (sp < best_span) {
                            best_span = sp;
                            pick = r;
                        }
                    }
                }
                if (pick == UINT32_MAX) return TupleOutcome::AbortedOrCapped;
                placed[pick] = 1;
                rep_depth[pick] = static_cast<uint32_t>(step);
                dc.dfs_order.push_back(pick);
                dc.def_lit[pick] = pick_def;
            }
            dc.check_at_depth.resize(nreps);
            for (const FmbFlatLit* lp : dc.active_lits) {
                uint32_t max_d = 0;
                if (lp->kind == FmbFlatLit::Kind::EqVar) {
                    max_d = std::max(rep_depth[dc.var_to_rep_idx[lp->lhs]],
                                     rep_depth[dc.var_to_rep_idx[lp->rhs]]);
                } else if (lp->kind == FmbFlatLit::Kind::EqFun) {
                    max_d = rep_depth[dc.var_to_rep_idx[lp->lhs]];
                    for (VarId a : lp->args) max_d = std::max(max_d, rep_depth[dc.var_to_rep_idx[a]]);
                } else {
                    for (VarId a : lp->args) max_d = std::max(max_d, rep_depth[dc.var_to_rep_idx[a]]);
                }
                dc.check_at_depth[max_d].push_back(lp);
            }
            deferred_clauses.push_back(std::move(dc));
            continue;
        }

        std::vector<uint32_t> rep_val = rep_lo;
        for (uint64_t inst = 0; inst < ninst; ++inst) {
            if ((inst & 4095ULL) == 0 && timeout && timeout->is_termination_requested()) {
                return TupleOutcome::AbortedOrCapped;
            }
            bool empty_cl = false;
            emit_ground_instance(active_lits, var_to_rep_idx, rep_dim, rep_val, clause_has_inst_act, empty_cl);
            if (empty_cl) return TupleOutcome::NoLargerModel;

            size_t pos = nreps;
            while (pos > 0) {
                --pos;
                if (++rep_val[pos] < rep_hi[pos]) break;
                rep_val[pos] = rep_lo[pos];
            }
        }
    }

    // 4. Solve (with CEGAR lazy refinement loop if any high-arity clauses were deferred!).
    constexpr uint32_t kMaxCegarRounds = 32;
    std::vector<std::vector<uint32_t>> cand_fun_val;
    std::vector<std::vector<uint8_t>> cand_pred_val;
    if (!deferred_clauses.empty()) {
        cand_fun_val.resize(prob.funs.size());
        cand_pred_val.resize(prob.preds.size());
        for (FunId fi = 0; fi < prob.funs.size(); ++fi) {
            if (!prob.funs[fi].pinned_table.empty()) {
                cand_fun_val[fi] = prob.funs[fi].pinned_table;
            }
        }
        for (PredId pi = 0; pi < prob.preds.size(); ++pi) {
            if (!prob.preds[pi].pinned_table.empty()) {
                cand_pred_val[pi] = prob.preds[pi].pinned_table;
            }
        }
    }

    for (uint32_t cegar_round = 0; cegar_round <= kMaxCegarRounds; ++cegar_round) {
        if (timeout && timeout->is_termination_requested()) return TupleOutcome::AbortedOrCapped;
        // Assume `inst_act` BEFORE `alo_act` so ground propagation resolves before blaming totality!
        for (uint32_t d = 0; d < sig.num_dims; ++d) {
            if (inst_act[d] != 0) sat.assume(inst_act[d]);
        }
        for (SortId sub = 0; sub < sig.num_subsorts; ++sub) {
            sat.assume(alo_act[sub]);
        }
        const int res = sat.solve();
        if (res == 20) {
            stats_.ground_clauses_emitted += emitted;
            std::vector<uint8_t> alo_seen(sig.num_dims, 0);
            for (SortId sub = 0; sub < sig.num_subsorts; ++sub) {
                if (sat.failed(alo_act[sub])) {
                    uint32_t d = sig.sub_to_dim[sub];
                    if (sig.dim_max_size[d] == 0 || sig.dim_max_size[d] > sig.dim_min_size[d]) {
                        if (!alo_seen[d]) {
                            alo_seen[d] = 1;
                            out_alo_dims.push_back(d);
                        }
                    }
                }
            }
            for (uint32_t d = 0; d < sig.num_dims; ++d) {
                if (inst_act[d] != 0 && sat.failed(inst_act[d])) {
                    out_inst_dims.push_back(d);
                }
            }
            if (out_alo_dims.empty() && out_inst_dims.empty()) {
                return TupleOutcome::NoLargerModel;
            }
            return TupleOutcome::UnsatWithCore;
        }
        if (res != 10) {
            stats_.ground_clauses_emitted += emitted;
            return TupleOutcome::AbortedOrCapped;
        }

        if (deferred_clauses.empty()) {
            stats_.ground_clauses_emitted += emitted;
            if (extract_and_verify_model(th, prob, sig, sub_sizes, sat,
                                         fun_vars, pred_vars, orig_assertions, timeout)) {
                return TupleOutcome::SatVerified;
            }
            return TupleOutcome::AbortedOrCapped;
        }

        // Decode candidate function/predicate tables ONCE for blazing-fast DFS violation search!
        for (FunId fi = 0; fi < prob.funs.size(); ++fi) {
            if ((fi & 63u) == 0u && timeout && timeout->is_termination_requested()) {
                return TupleOutcome::AbortedOrCapped;
            }
            if (prob.funs[fi].is_eliminated || !prob.funs[fi].pinned_table.empty()) continue;
            const uint32_t ret_sz = sub_sizes[sig.fun_ret_sub[fi]];
            const size_t in_cnt = fun_vars[fi].size() / ret_sz;
            auto& tbl = cand_fun_val[fi];
            tbl.assign(in_cnt, 0u);
            for (size_t in_i = 0; in_i < in_cnt; ++in_i) {
                for (uint32_t r = 0; r < ret_sz; ++r) {
                    if (sat.value(fun_vars[fi][in_i * ret_sz + r]) > 0) {
                        tbl[in_i] = r;
                        break;
                    }
                }
            }
        }
        for (PredId pi = 0; pi < prob.preds.size(); ++pi) {
            if ((pi & 63u) == 0u && timeout && timeout->is_termination_requested()) {
                return TupleOutcome::AbortedOrCapped;
            }
            if (!prob.preds[pi].pinned_table.empty()) continue;
            auto& tbl = cand_pred_val[pi];
            tbl.resize(pred_vars[pi].size());
            for (size_t i = 0; i < pred_vars[pi].size(); ++i) {
                tbl[i] = (sat.value(pred_vars[pi][i]) > 0) ? 1u : 0u;
            }
        }

        uint32_t total_viol = 0;
        bool hit_dfs_cap = false;
        constexpr uint32_t kMaxViolPerRound = 512;
        constexpr uint32_t kMaxViolPerClause = 48;
        constexpr uint64_t kMaxDfsStepsPerClause = 50000ULL;

        for (const DeferredClause& dc : deferred_clauses) {
            if (total_viol >= kMaxViolPerRound) break;
            if (timeout && timeout->is_termination_requested()) return TupleOutcome::AbortedOrCapped;

            const size_t nreps = dc.rep_lo.size();
            std::vector<uint32_t> rep_val(nreps, 0u);
            uint32_t cl_viol = 0;
            uint64_t dfs_steps = 0;
            bool empty_cl = false;

            auto eval_lit_true = [&](const FmbFlatLit* lp) -> bool {
                if (lp->kind == FmbFlatLit::Kind::EqVar) {
                    bool eq = (rep_val[dc.var_to_rep_idx[lp->lhs]] == rep_val[dc.var_to_rep_idx[lp->rhs]]);
                    return lp->positive ? eq : !eq;
                }
                if (lp->kind == FmbFlatLit::Kind::EqFun) {
                    FunId fi = lp->sym;
                    tmp_coords.resize(lp->args.size());
                    for (size_t ai = 0; ai < lp->args.size(); ++ai) {
                        tmp_coords[ai] = rep_val[dc.var_to_rep_idx[lp->args[ai]]];
                    }
                    uint64_t in_idx = flat_table_index(tmp_coords, fun_arg_sz[fi]);
                    bool eq = (cand_fun_val[fi][in_idx] == rep_val[dc.var_to_rep_idx[lp->lhs]]);
                    return lp->positive ? eq : !eq;
                }
                PredId pi = lp->sym;
                tmp_coords.resize(lp->args.size());
                for (size_t ai = 0; ai < lp->args.size(); ++ai) {
                    tmp_coords[ai] = rep_val[dc.var_to_rep_idx[lp->args[ai]]];
                }
                uint64_t in_idx = flat_table_index(tmp_coords, pred_arg_sz[pi]);
                bool pv = (cand_pred_val[pi][in_idx] != 0);
                return lp->positive ? pv : !pv;
            };

            auto dfs = [&](auto& self, size_t depth) -> void {
                if (cl_viol >= kMaxViolPerClause || total_viol >= kMaxViolPerRound || empty_cl) return;
                if (++dfs_steps > kMaxDfsStepsPerClause) { hit_dfs_cap = true; return; }
                if ((dfs_steps & 4095ULL) == 0 && timeout && timeout->is_termination_requested()) {
                    hit_dfs_cap = true;
                    return;
                }
                if (depth == nreps) {
                    if (emitted < cfg_.max_ground_clauses) {
                        emit_ground_instance(dc.active_lits, dc.var_to_rep_idx, dc.rep_dim,
                                             rep_val, dc.clause_has_inst_act, empty_cl);
                        ++cl_viol;
                        ++total_viol;
                    } else {
                        hit_dfs_cap = true;
                    }
                    return;
                }
                uint32_t r = dc.dfs_order[depth];
                auto try_val = [&](uint32_t v) {
                    rep_val[r] = v;
                    for (const FmbFlatLit* lp : dc.check_at_depth[depth]) {
                        if (eval_lit_true(lp)) return; // Clause already satisfied -> prune subtree!
                    }
                    self(self, depth + 1);
                };
                if (const FmbFlatLit* dl = dc.def_lit[r]) {
                    // Branching factor 1: ONLY `v = cand_fun_val[f][args]` makes `f(args) != r` false!
                    FunId fi = dl->sym;
                    tmp_coords.resize(dl->args.size());
                    for (size_t ai = 0; ai < dl->args.size(); ++ai) {
                        tmp_coords[ai] = rep_val[dc.var_to_rep_idx[dl->args[ai]]];
                    }
                    uint32_t forced_v = cand_fun_val[fi][flat_table_index(tmp_coords, fun_arg_sz[fi])];
                    if (forced_v >= dc.rep_lo[r] && forced_v < dc.rep_hi[r]) {
                        try_val(forced_v);
                    }
                } else {
                    for (uint32_t v = dc.rep_lo[r]; v < dc.rep_hi[r]; ++v) {
                        try_val(v);
                        if (cl_viol >= kMaxViolPerClause || total_viol >= kMaxViolPerRound ||
                            hit_dfs_cap || empty_cl) break;
                    }
                }
            };
            dfs(dfs, 0);
            if (empty_cl) {
                stats_.ground_clauses_emitted += emitted;
                return TupleOutcome::NoLargerModel;
            }
        }

        if (total_viol == 0) {
            stats_.ground_clauses_emitted += emitted;
            if (hit_dfs_cap) return TupleOutcome::AbortedOrCapped;
            if (extract_and_verify_model(th, prob, sig, sub_sizes, sat,
                                         fun_vars, pred_vars, orig_assertions, timeout)) {
                return TupleOutcome::SatVerified;
            }
            return TupleOutcome::AbortedOrCapped;
        }
        if (cegar_round == kMaxCegarRounds) {
            stats_.ground_clauses_emitted += emitted;
            return TupleOutcome::AbortedOrCapped;
        }
    }
    stats_.ground_clauses_emitted += emitted;
    return TupleOutcome::AbortedOrCapped;
}

LBool FmbSolver::solve(Theory& th, std::span<Term* const> assertions, TimeoutHandler* timeout) {
    reset();
    if (assertions.empty()) return LBool::UNKNOWN;
    if (timeout && timeout->is_termination_requested()) return LBool::UNKNOWN;

    FmbProblem prob = build_fmb_problem(th, assertions, timeout);
    if (prob.timed_out || !prob.eligible || prob.trivially_unsat || prob.sorts.empty()) {
        return LBool::UNKNOWN;
    }
    if (timeout && timeout->is_termination_requested()) return LBool::UNKNOWN;

    FmbSignature sig = analyze_fmb_signature(prob, cfg_, stats_, timeout);
    if (sig.timed_out || sig.num_dims == 0 || (timeout && timeout->is_termination_requested())) {
        return LBool::UNKNOWN;
    }

    // Collect bounds per dimension.
    std::vector<uint32_t> dim_lo(sig.num_dims, 1u);
    std::vector<uint32_t> dim_hi(sig.num_dims, cfg_.max_single_sort_size);
    uint32_t global_max_hi = 1u;
    for (uint32_t d = 0; d < sig.num_dims; ++d) {
        dim_lo[d] = std::max(1u, sig.dim_min_size[d]);
        dim_hi[d] = (sig.dim_max_size[d] > 0)
                        ? std::min(sig.dim_max_size[d], cfg_.max_single_sort_size)
                        : cfg_.max_single_sort_size;
        if (dim_lo[d] > dim_hi[d]) return LBool::UNKNOWN;
        global_max_hi = std::max(global_max_hi, dim_hi[d]);
    }

    // Order-encoded SAT meta-solver over multi-sorted domain size tuples!
    // Variable `ge[d][k - dim_lo[d] - 1]` means `size[d] >= k` for `k ∈ [dim_lo[d]+1 .. dim_hi[d]]`.
    CadicalSolver meta_sat;
    if (timeout) {
        meta_sat.set_terminate(timeout, cadical_timeout_cb);
    }
    std::vector<std::vector<int32_t>> ge(sig.num_dims);
    for (uint32_t d = 0; d < sig.num_dims; ++d) {
        if ((d & 255u) == 0u && timeout && timeout->is_termination_requested()) return LBool::UNKNOWN;
        const uint32_t span = dim_hi[d] - dim_lo[d];
        ge[d].resize(span);
        for (uint32_t i = 0; i < span; ++i) {
            ge[d][i] = meta_sat.new_var();
            // Always bias CaDiCaL toward minimal domain sizes!
            meta_sat.set_phase(-ge[d][i]);
            if (i > 0) {
                // `size[d] >= k` => `size[d] >= k - 1`
                meta_sat.add(-ge[d][i]);
                meta_sat.add(ge[d][i - 1]);
                meta_sat.add(0);
            }
        }
    }
    auto ge_var = [&](uint32_t d, uint32_t k) -> int32_t {
        return ge[d][k - dim_lo[d] - 1];
    };

    // Enforce `size[d_m] <= size[d_nm]` for all inferred `dim_le_constraints`.
    for (size_t ei = 0; ei < sig.dim_le_constraints.size(); ++ei) {
        if ((ei & 255u) == 0u && timeout && timeout->is_termination_requested()) return LBool::UNKNOWN;
        const auto& [d_m, d_nm] = sig.dim_le_constraints[ei];
        for (uint32_t k = dim_lo[d_m] + 1; k <= dim_hi[d_m]; ++k) {
            if (k <= dim_lo[d_nm]) continue;
            if (k > dim_hi[d_nm]) {
                meta_sat.add(-ge_var(d_m, k));
                meta_sat.add(0);
            } else {
                meta_sat.add(-ge_var(d_m, k));
                meta_sat.add(ge_var(d_nm, k));
                meta_sat.add(0);
            }
        }
    }

    std::vector<uint32_t> sub_sizes(sig.num_subsorts, 1u);
    auto fill_sub_sizes = [&](const std::vector<uint32_t>& ds) {
        for (SortId sub = 0; sub < sig.num_subsorts; ++sub) {
            sub_sizes[sub] = ds[sig.sub_to_dim[sub]];
        }
    };

    auto extract_cur = [&](std::vector<uint32_t>& out) {
        out.resize(sig.num_dims);
        for (uint32_t d = 0; d < sig.num_dims; ++d) {
            uint32_t v = dim_lo[d];
            while (v < dim_hi[d] && meta_sat.value(ge_var(d, v + 1)) > 0) ++v;
            out[d] = v;
        }
    };

    // Precompute per-clause & per-function dimension profiles for fast grounding cost estimation!
    std::vector<std::vector<uint32_t>> clause_dim_profile;
    clause_dim_profile.reserve(prob.clauses.size());
    std::vector<uint64_t> dim_cost_weight(sig.num_dims, 0u);
    for (size_t ci = 0; ci < prob.clauses.size(); ++ci) {
        if ((ci & 255u) == 0u && timeout && timeout->is_termination_requested()) return LBool::UNKNOWN;
        const FmbFlatClause& cl = prob.clauses[ci];
        const auto& vsubs = sig.clause_var_subs[ci];
        const size_t nvars = cl.var_sorts.size();
        SmallUF vuf(nvars);
        for (const FmbFlatLit& lit : cl.lits) {
            if (lit.kind == FmbFlatLit::Kind::EqVar && !lit.positive) {
                vuf.unite(lit.lhs, lit.rhs);
            }
        }
        std::unordered_set<uint32_t> seen_rep;
        std::vector<uint32_t> prof;
        for (size_t v = 0; v < nvars; ++v) {
            uint32_t r = vuf.find(static_cast<uint32_t>(v));
            if (seen_rep.insert(r).second) {
                uint32_t d = sig.sub_to_dim[vsubs[r]];
                prof.push_back(d);
            }
        }
        const uint64_t w_contrib = (prof.size() <= 1) ? 1ULL : (1ULL << std::min<size_t>(prof.size() * 2, 20));
        for (uint32_t d : prof) dim_cost_weight[d] += w_contrib;
        clause_dim_profile.push_back(std::move(prof));
    }

    auto estimate_ground_cost = [&](const std::vector<uint32_t>& ds) -> uint64_t {
        constexpr uint64_t kCostCap = 1000000000000ULL;
        uint64_t total = 0;
        for (const auto& prof : clause_dim_profile) {
            uint64_t prod = 1;
            for (uint32_t d : prof) {
                uint32_t s = ds[d];
                if (prod > kCostCap / std::max(1u, s)) { prod = kCostCap; break; }
                prod *= s;
            }
            total += prod;
            if (total >= kCostCap) return kCostCap;
        }
        for (FunId fi = 0; fi < prob.funs.size(); ++fi) {
            if (prob.funs[fi].is_eliminated || !prob.funs[fi].pinned_table.empty()) continue;
            uint64_t prod = ds[sig.sub_to_dim[sig.fun_ret_sub[fi]]];
            for (SortId as : sig.fun_arg_subs[fi]) {
                uint32_t s = ds[sig.sub_to_dim[as]];
                if (prod > kCostCap / std::max(1u, s)) { prod = kCostCap; break; }
                prod *= s;
            }
            total += prod;
            if (total >= kCostCap) return kCostCap;
        }
        return total;
    };

    auto propagate_le = [&](std::vector<uint32_t>& ds) -> bool {
        bool ch = true;
        uint32_t rounds = 0;
        while (ch && rounds <= sig.num_dims) {
            ch = false;
            ++rounds;
            for (const auto& [a, b] : sig.dim_le_constraints) {
                if (ds[a] > ds[b]) {
                    if (ds[a] > dim_hi[b]) return false;
                    ds[b] = ds[a];
                    ch = true;
                }
            }
        }
        return !ch;
    };

    // Order dims by descending grounding cost for Pareto minimization (shrink expensive sorts first!).
    std::vector<uint32_t> pareto_order(sig.num_dims);
    std::iota(pareto_order.begin(), pareto_order.end(), 0u);
    std::stable_sort(pareto_order.begin(), pareto_order.end(), [&](uint32_t a, uint32_t b) {
        return dim_cost_weight[a] > dim_cost_weight[b];
    });

    // Progressive per-dimension cap so small models are always found first without blowing up grounding.
    std::vector<uint32_t> caps;
    for (uint32_t c : {1u, 2u, 3u, 4u, 5u, 6u, 8u, 10u, 12u, cfg_.max_single_sort_size}) {
        if (c <= global_max_hi && (caps.empty() || caps.back() < c)) caps.push_back(c);
    }
    if (caps.empty() || caps.back() < global_max_hi) caps.push_back(global_max_hi);

    const uint32_t max_tuples = 1024;
    std::vector<uint32_t> cur;
    std::vector<uint32_t> alo_dims;
    std::vector<uint32_t> inst_dims;
    // Track highest size at which each dim appeared in an ALO UNSAT core (for core-union jumps!).
    std::vector<uint32_t> core_target(sig.num_dims);
    for (uint32_t d = 0; d < sig.num_dims; ++d) core_target[d] = dim_lo[d];

    auto add_nogood = [&](const std::vector<uint32_t>& t,
                          const std::vector<uint32_t>& a_dims,
                          const std::vector<uint32_t>& i_dims) -> bool {
        std::vector<int32_t> nogood;
        nogood.reserve(a_dims.size() + i_dims.size());
        for (uint32_t d : a_dims) {
            if (t[d] + 1 <= dim_hi[d]) {
                nogood.push_back(ge_var(d, t[d] + 1));
                core_target[d] = std::max(core_target[d], t[d] + 1);
            }
        }
        for (uint32_t d : i_dims) {
            if (t[d] > dim_lo[d]) {
                nogood.push_back(-ge_var(d, t[d]));
            }
        }
        if (nogood.empty()) return false;
        for (int32_t l : nogood) meta_sat.add(l);
        meta_sat.add(0);
        ++stats_.core_pruned_tuples;
        return true;
    };

    // Pre-analyze Collapsed-Monotonic structure (transitive upper bounds from `dim_le_constraints`!).
    // A monotonic dim `d_m` with `d_m <= b_1, ..., d_m <= b_r` (non-monotonic `b_j`) is a *bound-monotonic*
    // dim: setting `size(d_m) = min(dim_hi[d_m], min_j size(b_j))` is maximal & equisatisfiable without
    // introducing an extra independent search dimension!
    std::vector<std::vector<uint32_t>> le_adj(sig.num_dims);
    for (const auto& [a, b] : sig.dim_le_constraints) {
        le_adj[a].push_back(b);
    }
    std::vector<std::vector<uint32_t>> nonmon_ub_set(sig.num_dims);
    for (uint32_t d = 0; d < sig.num_dims; ++d) {
        if ((d & 63u) == 0u && timeout && timeout->is_termination_requested()) return LBool::UNKNOWN;
        if (!sig.dim_is_monotonic[d] || dim_lo[d] == dim_hi[d]) continue;
        std::vector<uint8_t> vis(sig.num_dims, 0);
        std::vector<uint32_t> stk{d};
        vis[d] = 1;
        while (!stk.empty()) {
            uint32_t u = stk.back();
            stk.pop_back();
            for (uint32_t v : le_adj[u]) {
                if (vis[v]) continue;
                vis[v] = 1;
                if (!sig.dim_is_monotonic[v] && dim_lo[v] < dim_hi[v]) {
                    nonmon_ub_set[d].push_back(v);
                }
                stk.push_back(v);
            }
        }
    }

    std::vector<uint32_t> free_nonmon;
    std::vector<uint32_t> bound_mon;
    std::vector<uint32_t> collapsed_mon;
    for (uint32_t d = 0; d < sig.num_dims; ++d) {
        if (dim_lo[d] == dim_hi[d]) continue;
        if (!sig.dim_is_monotonic[d]) {
            free_nonmon.push_back(d);
        } else if (!nonmon_ub_set[d].empty()) {
            bound_mon.push_back(d);
        } else {
            collapsed_mon.push_back(d);
        }
    }
    const bool use_phase05 =
        (free_nonmon.size() >= 1 && free_nonmon.size() <= 6 &&
         (!collapsed_mon.empty() || !bound_mon.empty() || free_nonmon.size() >= 2));

    // Phase 0: Two-Strategy Vampire-style CONTOUR search (zero `inst_act` overhead for full CaDiCaL speed!).
    //   Run A (Monotonic-First CONTOUR): prefers growing monotonic dims in `alo_dims` up to `mon_cap`
    //     before touching non-monotonic dims (catches closure/codomain benchmarks immediately).
    //   Run B (Balanced Cost-First CONTOUR): fallback when a non-monotonic dim genuinely needs to grow.
    //   When Phase 0.5 Collapsed-Monotonic search is active, keep Phase 0 nimble so it never wastes
    //   seconds on ballooned multi-sort contour tuples before Phase 0.5 runs!
    for (int contour_mode = 0; contour_mode < 2; ++contour_mode) {
        if (timeout && timeout->is_termination_requested()) return LBool::UNKNOWN;
        std::vector<uint32_t> contour = dim_lo;
        if (!propagate_le(contour)) break;
        const uint32_t max_steps = use_phase05 ? (contour_mode == 0 ? 22u : 14u)
                                               : (contour_mode == 0 ? 72u : 40u);
        const int64_t c_conf_lim = use_phase05 ? (contour_mode == 0 ? 15000 : 10000)
                                               : (contour_mode == 0 ? 25000 : 12000);
        const uint32_t contour_dim_cap = use_phase05 ? 5u : cfg_.max_single_sort_size;
        for (uint32_t step = 0; step < max_steps && stats_.tuples_tried < max_tuples; ++step) {
            if (timeout && timeout->is_termination_requested()) return LBool::UNKNOWN;

            bool all_nonmon_at_lo = true;
            uint32_t max_nonmon_sz = 1u;
            for (uint32_t d = 0; d < sig.num_dims; ++d) {
                if (!sig.dim_is_monotonic[d]) {
                    if (contour[d] > dim_lo[d]) all_nonmon_at_lo = false;
                    if (dim_hi[d] > dim_lo[d]) max_nonmon_sz = std::max(max_nonmon_sz, contour[d]);
                }
            }

            fill_sub_sizes(contour);
            TupleOutcome cout = try_domain_tuple(
                th, prob, sig, dim_lo, contour, sub_sizes, assertions, timeout,
                alo_dims, inst_dims, /*use_inst_act=*/false, /*conflict_limit=*/c_conf_lim);
            if (cout == TupleOutcome::SatVerified) {
                stats_.sat_found = true;
                return LBool::SAT;
            }
            if (cout == TupleOutcome::NoLargerModel) {
                if (all_nonmon_at_lo) return LBool::UNKNOWN;
                break; // Non-monotonic dim grew past valid size -> next contour / Phase 0.5 / meta_sat!
            }
            if (cout != TupleOutcome::UnsatWithCore || alo_dims.empty()) {
                break;
            }
            // Record 100% sound nogood into meta_sat whenever no non-monotonic dim has grown yet!
            if (all_nonmon_at_lo) {
                if (!add_nogood(contour, alo_dims, {})) return LBool::UNKNOWN;
            } else {
                for (uint32_t d : alo_dims) {
                    if (contour[d] + 1 <= dim_hi[d]) {
                        core_target[d] = std::max(core_target[d], contour[d] + 1);
                    }
                }
            }
            const uint32_t mon_cap = std::min<uint32_t>(
                contour_dim_cap, std::max<uint32_t>(4u, max_nonmon_sz * 2u + 1u));
            uint32_t best_d = UINT32_MAX;
            int best_prio = 2; // 0 = pure monotonic move, 1 = pulls non-monotonic
            uint32_t best_sz = UINT32_MAX;
            uint64_t best_cost = UINT64_MAX;
            for (uint32_t d : alo_dims) {
                if (contour[d] >= std::min(dim_hi[d], contour_dim_cap)) continue;
                std::vector<uint32_t> cand = contour;
                cand[d] += 1;
                if (!propagate_le(cand)) continue;
                bool pulls_nonmon = !sig.dim_is_monotonic[d];
                if (!pulls_nonmon) {
                    for (uint32_t k = 0; k < sig.num_dims; ++k) {
                        if (!sig.dim_is_monotonic[k] && cand[k] > contour[k]) {
                            pulls_nonmon = true;
                            break;
                        }
                    }
                }
                const uint32_t csz = contour[d];
                const uint64_t ccost = estimate_ground_cost(cand);
                if (contour_mode == 0) {
                    const int prio = (!pulls_nonmon && csz < mon_cap) ? 0 : 1;
                    if (prio < best_prio ||
                        (prio == best_prio && (csz < best_sz || (csz == best_sz && ccost < best_cost)))) {
                        best_prio = prio;
                        best_sz = csz;
                        best_cost = ccost;
                        best_d = d;
                    }
                } else {
                    if ((step + 1) % 5 == 0) {
                        if (csz < best_sz || (csz == best_sz && ccost < best_cost)) {
                            best_sz = csz;
                            best_cost = ccost;
                            best_d = d;
                        }
                    } else if (ccost < best_cost) {
                        best_cost = ccost;
                        best_d = d;
                    }
                }
            }
            if (best_d == UINT32_MAX) break;
            contour[best_d] += 1;
            if (!propagate_le(contour)) break;
        }
    }

    // Phase 0.5: Collapsed-Monotonic Total-Sum Enumeration with Bound-Monotonic Tying,
    // Cost-Ordered Batches, and Exact UNSAT-Core Nogoods!
    //   - Non-monotonic free dims each get a slot `0 .. free_nonmon.size()-1`.
    //   - Bound-monotonic dims (`d_m <= b_j` for non-monotonic `b_j`) are automatically tied to
    //     `min(dim_hi[d_m], min_j size(b_j))` (maximal legal value, zero extra dimensions!).
    //   - All remaining unconstrained pure-monotonic dims collapse into ONE shared slot `M`.
    if (use_phase05) {
        const bool has_m = !collapsed_mon.empty();
        const uint32_t k_cm = static_cast<uint32_t>(free_nonmon.size()) + (has_m ? 1u : 0u);
        const uint32_t m_slot = has_m ? (k_cm - 1u) : UINT32_MAX;
        std::vector<uint32_t> cm_lo(k_cm, 1u);
        std::vector<uint32_t> cm_hi(k_cm, 6u);
        std::vector<int32_t> dim_to_cm(sig.num_dims, -1);
        for (size_t i = 0; i < free_nonmon.size(); ++i) {
            uint32_t d = free_nonmon[i];
            dim_to_cm[d] = static_cast<int32_t>(i);
            cm_lo[i] = dim_lo[d];
            cm_hi[i] = std::min<uint32_t>(dim_hi[d], 6u);
        }
        if (has_m) {
            uint32_t m_lo = 1u, m_hi = 1u;
            for (uint32_t d : collapsed_mon) {
                dim_to_cm[d] = static_cast<int32_t>(m_slot);
                m_lo = std::max(m_lo, dim_lo[d]);
                m_hi = std::max(m_hi, std::min<uint32_t>(dim_hi[d], 6u));
            }
            cm_lo[m_slot] = std::min(m_lo, m_hi);
            cm_hi[m_slot] = m_hi;
        }

        auto expand_cm_to_full = [&](const std::vector<uint32_t>& cv, std::vector<uint32_t>& full_ds) -> bool {
            full_ds.resize(sig.num_dims);
            for (uint32_t d = 0; d < sig.num_dims; ++d) {
                if (dim_lo[d] == dim_hi[d]) {
                    full_ds[d] = dim_lo[d];
                } else if (!sig.dim_is_monotonic[d]) {
                    full_ds[d] = cv[static_cast<size_t>(dim_to_cm[d])];
                }
            }
            for (uint32_t d : bound_mon) {
                uint32_t ub = dim_hi[d];
                for (uint32_t b : nonmon_ub_set[d]) {
                    ub = std::min(ub, full_ds[b]);
                }
                if (ub < dim_lo[d]) return false;
                full_ds[d] = ub;
            }
            if (has_m) {
                const uint32_t m_v = cv[m_slot];
                for (uint32_t d : collapsed_mon) {
                    full_ds[d] = std::min(dim_hi[d], std::max(dim_lo[d], m_v));
                }
            }
            for (const auto& [a, b] : sig.dim_le_constraints) {
                if (full_ds[a] > full_ds[b]) return false;
            }
            return true;
        };

        struct CmNogood {
            std::vector<std::pair<uint32_t, uint32_t>> ge_lits; // cm[idx] >= val
            std::vector<std::pair<uint32_t, uint32_t>> lt_lits; // cm[idx] < val
        };
        std::vector<CmNogood> cm_nogoods;
        auto cm_allowed = [&](const std::vector<uint32_t>& v) -> bool {
            for (const auto& ng : cm_nogoods) {
                bool sat_ng = false;
                for (const auto& [idx, req] : ng.ge_lits) {
                    if (v[idx] >= req) { sat_ng = true; break; }
                }
                if (!sat_ng) {
                    for (const auto& [idx, lim] : ng.lt_lits) {
                        if (v[idx] < lim) { sat_ng = true; break; }
                    }
                }
                if (!sat_ng) return false;
            }
            return true;
        };

        uint32_t base_sum = 0, max_sum = 0;
        for (uint32_t i = 0; i < k_cm; ++i) {
            base_sum += cm_lo[i];
            max_sum += cm_hi[i];
        }
        const uint32_t sum_lim = std::min(max_sum, base_sum + 12u);
        uint32_t cm_tried = 0;
        constexpr uint32_t kMaxCmTuples = 160;
        constexpr size_t kMaxBatchPerSum = 1024;
        bool cm_done = false;

        std::vector<uint32_t> cm_val = cm_lo;
        std::vector<uint32_t> full_ds(sig.num_dims, 1u);
        for (uint32_t target_sum = base_sum;
             target_sum <= sum_lim && cm_tried < kMaxCmTuples && !cm_done;
             ++target_sum) {
            if (timeout && timeout->is_termination_requested()) return LBool::UNKNOWN;

            struct CandTuple {
                uint64_t cost = 0;
                std::vector<uint32_t> cv;
            };
            std::vector<CandTuple> batch;
            auto collect_sum = [&](auto& self, uint32_t idx, uint32_t rem) -> void {
                if (batch.size() >= kMaxBatchPerSum) return;
                if (timeout && timeout->is_termination_requested()) return;
                if (idx + 1 == k_cm) {
                    if (rem < cm_lo[idx] || rem > cm_hi[idx]) return;
                    cm_val[idx] = rem;
                    if (!cm_allowed(cm_val)) return;
                    if (!expand_cm_to_full(cm_val, full_ds)) return;
                    batch.push_back(CandTuple{estimate_ground_cost(full_ds), cm_val});
                    return;
                }
                uint32_t suffix_min = 0, suffix_max = 0;
                for (uint32_t j = idx + 1; j < k_cm; ++j) {
                    suffix_min += cm_lo[j];
                    suffix_max += cm_hi[j];
                }
                uint32_t lo_v = std::max(cm_lo[idx], (rem > suffix_max) ? (rem - suffix_max) : 0u);
                uint32_t hi_v = std::min(cm_hi[idx], (rem >= suffix_min) ? (rem - suffix_min) : 0u);
                for (uint32_t v = lo_v; v <= hi_v; ++v) {
                    cm_val[idx] = v;
                    self(self, idx + 1, rem - v);
                    if (batch.size() >= kMaxBatchPerSum) return;
                }
            };
            collect_sum(collect_sum, 0, target_sum);

            // Try cheapest-grounding tuples at this total sum FIRST so fast UNSAT cores prune expensive ones!
            std::stable_sort(batch.begin(), batch.end(), [](const CandTuple& a, const CandTuple& b) {
                return a.cost < b.cost;
            });

            for (const CandTuple& cand : batch) {
                if (cm_tried >= kMaxCmTuples || cm_done) break;
                if (timeout && timeout->is_termination_requested()) return LBool::UNKNOWN;
                if (!cm_allowed(cand.cv)) continue;
                if (!expand_cm_to_full(cand.cv, full_ds)) continue;

                ++cm_tried;
                fill_sub_sizes(full_ds);
                TupleOutcome out_cm = try_domain_tuple(
                    th, prob, sig, dim_lo, full_ds, sub_sizes, assertions, timeout,
                    alo_dims, inst_dims, /*use_inst_act=*/true, /*conflict_limit=*/18000);
                if (out_cm == TupleOutcome::SatVerified) {
                    stats_.sat_found = true;
                    return LBool::SAT;
                }
                if (out_cm == TupleOutcome::NoLargerModel) {
                    return LBool::UNKNOWN;
                }
                if (out_cm == TupleOutcome::UnsatWithCore) {
                    CmNogood ng;
                    std::vector<uint8_t> seen_ge(k_cm, 0), seen_lt(k_cm, 0);
                    for (uint32_t d : alo_dims) {
                        if (full_ds[d] >= dim_hi[d]) continue;
                        int32_t ci = dim_to_cm[d];
                        if (ci >= 0) {
                            if (!seen_ge[static_cast<size_t>(ci)]) {
                                seen_ge[static_cast<size_t>(ci)] = 1;
                                ng.ge_lits.emplace_back(static_cast<uint32_t>(ci),
                                                        cand.cv[static_cast<size_t>(ci)] + 1u);
                            }
                        } else if (!nonmon_ub_set[d].empty()) {
                            // Bound-monotonic dim `d`: to exceed `full_ds[d]`, every bottleneck `b`
                            // with `full_ds[b] == full_ds[d]` must grow -> blaming one such `b` is 100% sound!
                            for (uint32_t b : nonmon_ub_set[d]) {
                                if (full_ds[b] == full_ds[d] && dim_to_cm[b] >= 0) {
                                    uint32_t bslot = static_cast<uint32_t>(dim_to_cm[b]);
                                    if (!seen_ge[bslot]) {
                                        seen_ge[bslot] = 1;
                                        ng.ge_lits.emplace_back(bslot, cand.cv[bslot] + 1u);
                                    }
                                    break;
                                }
                            }
                        }
                    }
                    for (uint32_t d : inst_dims) {
                        int32_t ci = dim_to_cm[d];
                        if (ci >= 0 && static_cast<uint32_t>(ci) < free_nonmon.size() &&
                            !seen_lt[static_cast<size_t>(ci)]) {
                            seen_lt[static_cast<size_t>(ci)] = 1;
                            ng.lt_lits.emplace_back(static_cast<uint32_t>(ci), cand.cv[static_cast<size_t>(ci)]);
                        }
                    }
                    if (!ng.ge_lits.empty() || !ng.lt_lits.empty()) {
                        cm_nogoods.push_back(std::move(ng));
                    }
                    // Also feed valid full-space nogood directly into `meta_sat`!
                    add_nogood(full_ds, alo_dims, inst_dims);
                }
            }
        }
    }

    for (size_t ci = 0; ci < caps.size(); ++ci) {
        if (timeout && timeout->is_termination_requested()) return LBool::UNKNOWN;
        const uint32_t cap = caps[ci];
        const bool is_last_cap = (ci + 1 == caps.size());
        uint32_t cap_fails = 0;
        const uint32_t max_fails_per_cap =
            is_last_cap ? max_tuples : ((cap <= 1) ? 4u : (cap <= 3 ? 28u : 36u));
        std::vector<uint32_t> last_jump;
        while (stats_.tuples_tried < max_tuples && cap_fails < max_fails_per_cap) {
            if (timeout && timeout->is_termination_requested()) return LBool::UNKNOWN;

            // Every few failures in a cap (starting right after the 1st multi-dim failure),
            // probe the Core-Union Jump tuple: set every dim that ever failed ALO to its
            // capped `core_target[d]` while keeping ALL irrelevant sorts at `dim_lo[d]`!
            if (cap > 1 && (cap_fails == 1 || (cap_fails > 1 && (cap_fails % 4 == 0)))) {
                std::vector<uint32_t> jump(sig.num_dims);
                bool any_bumped = false;
                for (uint32_t d = 0; d < sig.num_dims; ++d) {
                    uint32_t eff_cap = std::max(dim_lo[d], cap);
                    jump[d] = std::min(dim_hi[d], std::min(eff_cap, std::max(dim_lo[d], core_target[d])));
                    if (jump[d] > dim_lo[d]) any_bumped = true;
                }
                if (propagate_le(jump) && any_bumped && jump != last_jump && jump != cur) {
                    last_jump = jump;
                    fill_sub_sizes(jump);
                    TupleOutcome jout = try_domain_tuple(
                        th, prob, sig, dim_lo, jump, sub_sizes, assertions, timeout, alo_dims, inst_dims);
                    if (jout == TupleOutcome::SatVerified) {
                        stats_.sat_found = true;
                        return LBool::SAT;
                    }
                    if (jout == TupleOutcome::NoLargerModel) {
                        return LBool::UNKNOWN;
                    }
                    if (jout == TupleOutcome::UnsatWithCore) {
                        ++cap_fails;
                        if (!add_nogood(jump, alo_dims, inst_dims)) return LBool::UNKNOWN;
                    } else {
                        if (timeout && timeout->is_termination_requested()) return LBool::UNKNOWN;
                        ++cap_fails;
                    }
                    if (stats_.tuples_tried >= max_tuples || cap_fails >= max_fails_per_cap) break;
                }
            }

            for (uint32_t d = 0; d < sig.num_dims; ++d) {
                uint32_t eff_cap = std::max(dim_lo[d], cap);
                if (eff_cap + 1 <= dim_hi[d]) {
                    meta_sat.assume(-ge_var(d, eff_cap + 1));
                }
            }
            if (meta_sat.solve() != 10) {
                if (timeout && timeout->is_termination_requested()) return LBool::UNKNOWN;
                break;
            }
            extract_cur(cur);

            // Fast 1-pass cost-ordered Pareto minimization: shrink expensive high-arity dims FIRST!
            for (uint32_t d : pareto_order) {
                while (cur[d] > dim_lo[d]) {
                    if (timeout && timeout->is_termination_requested()) return LBool::UNKNOWN;
                    for (uint32_t j = 0; j < sig.num_dims; ++j) {
                        uint32_t lim = (j == d) ? (cur[j] - 1) : cur[j];
                        if (lim + 1 <= dim_hi[j]) {
                            meta_sat.assume(-ge_var(j, lim + 1));
                        }
                    }
                    if (meta_sat.solve() == 10) {
                        extract_cur(cur);
                    } else {
                        break;
                    }
                }
            }

            fill_sub_sizes(cur);
            TupleOutcome outcome = try_domain_tuple(
                th, prob, sig, dim_lo, cur, sub_sizes, assertions, timeout, alo_dims, inst_dims);

            if (outcome == TupleOutcome::SatVerified) {
                stats_.sat_found = true;
                return LBool::SAT;
            }
            if (outcome == TupleOutcome::NoLargerModel) {
                return LBool::UNKNOWN;
            }
            if (outcome == TupleOutcome::UnsatWithCore) {
                ++cap_fails;
                if (!add_nogood(cur, alo_dims, inst_dims)) return LBool::UNKNOWN;
            } else {
                // Aborted (timeout) or grounding cap exceeded:
                if (timeout && timeout->is_termination_requested()) return LBool::UNKNOWN;
                ++cap_fails;
                std::vector<int32_t> block;
                for (uint32_t d = 0; d < sig.num_dims; ++d) {
                    if (cur[d] > dim_lo[d]) block.push_back(-ge_var(d, cur[d]));
                    if (cur[d] + 1 <= dim_hi[d]) block.push_back(ge_var(d, cur[d] + 1));
                }
                if (block.empty()) return LBool::UNKNOWN;
                for (int32_t l : block) meta_sat.add(l);
                meta_sat.add(0);
            }
        }
        // Before raising cap past 2 or 3, try one fast monotonic-uniform probe `k = cap`:
        // bump monotonic dims to `cap` while keeping non-monotonic dims at their core-driven size!
        if ((cap == 2 || cap == 3) && stats_.tuples_tried < max_tuples &&
            !(timeout && timeout->is_termination_requested())) {
            std::vector<uint32_t> ut(sig.num_dims);
            for (uint32_t d = 0; d < sig.num_dims; ++d) {
                uint32_t eff_cap = std::max(dim_lo[d], cap);
                if (sig.dim_is_monotonic[d]) {
                    ut[d] = std::min(dim_hi[d], eff_cap);
                } else {
                    ut[d] = std::min(dim_hi[d], std::min(eff_cap, std::max(dim_lo[d], core_target[d])));
                }
            }
            for (const auto& [d_m, d_nm] : sig.dim_le_constraints) {
                if (ut[d_m] > ut[d_nm]) ut[d_m] = ut[d_nm];
            }
            if (ut != cur && ut != last_jump) {
                fill_sub_sizes(ut);
                TupleOutcome uout = try_domain_tuple(
                    th, prob, sig, dim_lo, ut, sub_sizes, assertions, timeout, alo_dims, inst_dims);
                if (uout == TupleOutcome::SatVerified) {
                    stats_.sat_found = true;
                    return LBool::SAT;
                }
                if (uout == TupleOutcome::NoLargerModel) {
                    return LBool::UNKNOWN;
                }
                if (uout == TupleOutcome::UnsatWithCore) {
                    if (!add_nogood(ut, alo_dims, inst_dims)) return LBool::UNKNOWN;
                }
            }
        }
        if (stats_.tuples_tried >= max_tuples) break;
    }

    return LBool::UNKNOWN;
}

Term* FmbSolver::evaluate(Theory& th, Term* term) const {
    if (!model_.valid || !term) return nullptr;
    std::unordered_map<TermVariable*, uint32_t> ee;
    std::unordered_map<TermVariable*, bool> eb;
    uint64_t budget = cfg_.max_verify_tuples;
    Sort* rs = term->sort()->real_sort();
    if (rs->is_bool_sort()) {
        bool v = false;
        if (!eval_bool(th, term, ee, eb, budget, v)) return nullptr;
        return v ? static_cast<Term*>(th.true_term()) : static_cast<Term*>(th.false_term());
    }
    uint32_t elem = 0;
    if (!eval_elem(th, term, ee, eb, budget, elem)) return nullptr;
    auto uit = model_.universes.find(rs);
    if (uit == model_.universes.end() || elem >= uit->second.size()) return nullptr;
    return uit->second[elem];
}

bool FmbSolver::check_assertions(Theory& th,
                                 std::span<Term* const> assertions,
                                 std::string& out_error) const {
    if (!model_.valid) {
        out_error = "FMB model is not valid";
        return false;
    }
    uint64_t budget = cfg_.max_verify_tuples;
    for (Term* a : assertions) {
        if (!a) continue;
        std::unordered_map<TermVariable*, uint32_t> ee;
        std::unordered_map<TermVariable*, bool> eb;
        bool val = false;
        if (!eval_bool(th, a, ee, eb, budget, val)) {
            out_error = "FMB model failed to evaluate assertion: " + print_term::format_term(a, false);
            return false;
        }
        if (!val) {
            out_error = "FMB model violated assertion: " + print_term::format_term(a, false);
            return false;
        }
    }
    return true;
}

std::string FmbSolver::format_model(Theory& th) const {
    std::ostringstream os;
    os << "(\n";
    for (const auto& [sort, elems] : model_.universe_order) {
        os << "  ; cardinality of " << sort->to_string() << " is " << elems.size() << "\n";
        for (Term* e : elems) {
            os << "  ; rep: " << print_term::format_term(e, false) << "\n";
        }
    }
    auto fmt_arg_val = [&](Sort* ps, uint32_t val) -> std::string {
        if (ps->real_sort()->is_bool_sort()) {
            return val ? "true" : "false";
        }
        const auto& au = model_.universes.at(ps->real_sort());
        return print_term::format_term(au[val], false);
    };
    for (FunctionSymbol* fn : model_.fun_order) {
        const auto& tbl = model_.fun_tables.at(fn);
        Sort* ret_s = fn->return_sort()->real_sort();
        const auto& ret_univ = model_.universes.at(ret_s);
        const size_t arity = fn->num_params();
        os << "  (define-fun " << print_term::quote_identifier(fn->name()) << " (";
        for (size_t i = 0; i < arity; ++i) {
            if (i > 0) os << " ";
            os << "(x!" << i << " " << fn->param_sorts()[i]->to_string() << ")";
        }
        os << ") " << fn->return_sort()->to_string() << " ";
        if (arity == 0) {
            os << print_term::format_term(ret_univ[tbl.values[0]], false) << ")\n";
            continue;
        }
        uint32_t def_val = tbl.default_val;
        std::vector<std::pair<std::vector<uint32_t>, uint32_t>> overrides;
        std::vector<uint32_t> coords(arity, 0u);
        for (size_t idx = 0; idx < tbl.values.size(); ++idx) {
            if (tbl.values[idx] != def_val) {
                overrides.emplace_back(coords, tbl.values[idx]);
            }
            size_t pos = arity;
            while (pos > 0) {
                --pos;
                if (++coords[pos] < tbl.arg_sizes[pos]) break;
                coords[pos] = 0;
            }
        }
        for (const auto& [c, rv] : overrides) {
            os << "(ite ";
            if (arity == 1) {
                os << "(= x!0 " << fmt_arg_val(fn->param_sorts()[0], c[0]) << ")";
            } else {
                os << "(and";
                for (size_t i = 0; i < arity; ++i) {
                    os << " (= x!" << i << " " << fmt_arg_val(fn->param_sorts()[i], c[i]) << ")";
                }
                os << ")";
            }
            os << " " << print_term::format_term(ret_univ[rv], false) << " ";
        }
        os << print_term::format_term(ret_univ[def_val], false);
        for (size_t k = 0; k < overrides.size(); ++k) os << ")";
        os << ")\n";
    }
    for (FunctionSymbol* fn : model_.pred_order) {
        const auto& tbl = model_.pred_tables.at(fn);
        const size_t arity = fn->num_params();
        os << "  (define-fun " << print_term::quote_identifier(fn->name()) << " (";
        for (size_t i = 0; i < arity; ++i) {
            if (i > 0) os << " ";
            os << "(x!" << i << " " << fn->param_sorts()[i]->to_string() << ")";
        }
        os << ") Bool ";
        if (arity == 0) {
            os << (tbl.values[0] ? "true" : "false") << ")\n";
            continue;
        }
        bool def_val = tbl.default_val;
        std::vector<std::pair<std::vector<uint32_t>, bool>> overrides;
        std::vector<uint32_t> coords(arity, 0u);
        for (size_t idx = 0; idx < tbl.values.size(); ++idx) {
            bool v = (tbl.values[idx] != 0);
            if (v != def_val) overrides.emplace_back(coords, v);
            size_t pos = arity;
            while (pos > 0) {
                --pos;
                if (++coords[pos] < tbl.arg_sizes[pos]) break;
                coords[pos] = 0;
            }
        }
        for (const auto& [c, pv] : overrides) {
            os << "(ite ";
            if (arity == 1) {
                os << "(= x!0 " << fmt_arg_val(fn->param_sorts()[0], c[0]) << ")";
            } else {
                os << "(and";
                for (size_t i = 0; i < arity; ++i) {
                    os << " (= x!" << i << " " << fmt_arg_val(fn->param_sorts()[i], c[i]) << ")";
                }
                os << ")";
            }
            os << " " << (pv ? "true" : "false") << " ";
        }
        os << (def_val ? "true" : "false");
        for (size_t k = 0; k < overrides.size(); ++k) os << ")";
        os << ")\n";
    }
    os << ")";
    (void)th;
    return os.str();
}

std::vector<ModelBuilder::FuncInterpData> FmbSolver::get_model_func_interps(Theory& th) const {
    std::vector<ModelBuilder::FuncInterpData> out;
    if (!model_.valid) return out;
    auto arg_term = [&](Sort* ps, uint32_t val) -> Term* {
        if (ps->real_sort()->is_bool_sort()) {
            return val ? static_cast<Term*>(th.true_term()) : static_cast<Term*>(th.false_term());
        }
        return model_.universes.at(ps->real_sort())[val];
    };
    for (FunctionSymbol* fn : model_.fun_order) {
        if (fn->num_params() == 0) continue;
        const auto& tbl = model_.fun_tables.at(fn);
        const auto& ret_univ = model_.universes.at(fn->return_sort()->real_sort());
        ModelBuilder::FuncInterpData fid;
        fid.fun = fn;
        fid.else_val = ret_univ[tbl.default_val];
        std::vector<uint32_t> coords(fn->num_params(), 0u);
        for (size_t idx = 0; idx < tbl.values.size(); ++idx) {
            if (tbl.values[idx] != tbl.default_val) {
                ModelBuilder::FunEntry fe;
                fe.args.reserve(fn->num_params());
                for (size_t i = 0; i < fn->num_params(); ++i) {
                    fe.args.push_back(arg_term(fn->param_sorts()[i], coords[i]));
                }
                fe.ret = ret_univ[tbl.values[idx]];
                fid.entries.push_back(std::move(fe));
            }
            size_t pos = fn->num_params();
            while (pos > 0) {
                --pos;
                if (++coords[pos] < tbl.arg_sizes[pos]) break;
                coords[pos] = 0;
            }
        }
        out.push_back(std::move(fid));
    }
    for (FunctionSymbol* fn : model_.pred_order) {
        if (fn->num_params() == 0) continue;
        const auto& tbl = model_.pred_tables.at(fn);
        ModelBuilder::FuncInterpData fid;
        fid.fun = fn;
        fid.else_val = tbl.default_val ? static_cast<Term*>(th.true_term())
                                       : static_cast<Term*>(th.false_term());
        std::vector<uint32_t> coords(fn->num_params(), 0u);
        for (size_t idx = 0; idx < tbl.values.size(); ++idx) {
            bool v = (tbl.values[idx] != 0);
            if (v != tbl.default_val) {
                ModelBuilder::FunEntry fe;
                fe.args.reserve(fn->num_params());
                for (size_t i = 0; i < fn->num_params(); ++i) {
                    fe.args.push_back(arg_term(fn->param_sorts()[i], coords[i]));
                }
                fe.ret = v ? static_cast<Term*>(th.true_term()) : static_cast<Term*>(th.false_term());
                fid.entries.push_back(std::move(fe));
            }
            size_t pos = fn->num_params();
            while (pos > 0) {
                --pos;
                if (++coords[pos] < tbl.arg_sizes[pos]) break;
                coords[pos] = 0;
            }
        }
        out.push_back(std::move(fid));
    }
    return out;
}

std::vector<std::pair<Sort*, std::vector<Term*>>> FmbSolver::get_model_sort_universes() const {
    if (!model_.valid) return {};
    return model_.universe_order;
}

} // namespace helix::fmb

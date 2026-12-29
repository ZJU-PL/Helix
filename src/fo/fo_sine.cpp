#include "fo/fo_clausifier.hpp"
#include "fo/fo_clausifier_internal.hpp"

#include "logic/function_symbol.hpp"
#include "logic/smtlib_constants.hpp"
#include "logic/term_utils.hpp"

#include <algorithm>
#include <cmath>
#include <queue>
#include <unordered_map>
#include <unordered_set>

namespace helix::fo {

using detail::is_large_top_distinct;
using detail::is_strong_conjecture_assertion;
using detail::unwrap_annot;

FoFormulaSineResult select_formula_sine_indices(Theory& th,
                                                std::span<Term* const> assertions,
                                                double tolerance,
                                                uint32_t depth_limit,
                                                bool strong_seeds_only) {
    FoFormulaSineResult res;
    const size_t n = assertions.size();
    if (n <= 80) {
        res.selected_indices.resize(n);
        for (size_t i = 0; i < n; ++i) res.selected_indices[i] = static_cast<uint32_t>(i);
        res.filtered = false;
        return res;
    }

    std::unordered_map<const FunctionSymbol*, uint32_t> sym_to_id;
    std::unordered_map<const FunctionSymbol*, std::vector<uint32_t>> def_body_syms;

    auto is_sine_sym = [](const FunctionSymbol* fn) noexcept -> bool {
        if (!fn) return false;
        if (fn->is_constructor() || fn->is_selector() || fn->is_tester()) return true;
        if (fn->is_intern()) return false;
        return true;
    };

    auto intern_sym = [&](const FunctionSymbol* fn) -> uint32_t {
        auto [it, ins] = sym_to_id.emplace(fn, static_cast<uint32_t>(sym_to_id.size()));
        return it->second;
    };

    auto collect_term_syms = [&](const Term* root, std::vector<uint32_t>& out,
                                 std::unordered_set<const FunctionSymbol*>& def_guard) {
        if (!root) return;
        std::unordered_set<const Term*> vis;
        std::vector<const Term*> stk{root};
        while (!stk.empty()) {
            const Term* t = stk.back();
            stk.pop_back();
            if (!t || !vis.insert(t).second) continue;
            switch (t->kind()) {
                case TermKind::Annotated:
                    stk.push_back(t->as_annot()->subterm());
                    break;
                case TermKind::Let:
                    for (Term* v : t->as_let()->values()) stk.push_back(v);
                    stk.push_back(t->as_let()->subterm());
                    break;
                case TermKind::Quantified:
                    stk.push_back(t->as_quant()->subformula());
                    break;
                case TermKind::Match:
                    stk.push_back(t->as_match()->data_term());
                    for (const auto& c : t->as_match()->cases()) stk.push_back(c.body);
                    break;
                case TermKind::Application: {
                    const auto* app = t->as_app();
                    const FunctionSymbol* fn = app->function();
                    if (is_sine_sym(fn)) {
                        if (fn->is_defined() && fn->definition()) {
                            auto dit = def_body_syms.find(fn);
                            if (dit != def_body_syms.end()) {
                                for (uint32_t sid : dit->second) out.push_back(sid);
                            } else if (def_guard.insert(fn).second) {
                                std::vector<uint32_t> body_s;
                                // Walk definition body iteratively
                                std::unordered_set<const Term*> dvis;
                                std::vector<const Term*> dstk{fn->definition()};
                                while (!dstk.empty()) {
                                    const Term* dt = dstk.back();
                                    dstk.pop_back();
                                    if (!dt || !dvis.insert(dt).second) continue;
                                    if (dt->is_annotated()) dstk.push_back(dt->as_annot()->subterm());
                                    else if (dt->is_quantified()) dstk.push_back(dt->as_quant()->subformula());
                                    else if (dt->is_let()) {
                                        for (Term* lv : dt->as_let()->values()) dstk.push_back(lv);
                                        dstk.push_back(dt->as_let()->subterm());
                                    } else if (dt->is_match()) {
                                        dstk.push_back(dt->as_match()->data_term());
                                        for (const auto& mc : dt->as_match()->cases()) dstk.push_back(mc.body);
                                    } else if (dt->is_application()) {
                                        const auto* dapp = dt->as_app();
                                        if (is_sine_sym(dapp->function())) {
                                            body_s.push_back(intern_sym(dapp->function()));
                                        }
                                        for (Term* dp : dapp->parameters()) dstk.push_back(dp);
                                    }
                                }
                                std::sort(body_s.begin(), body_s.end());
                                body_s.erase(std::unique(body_s.begin(), body_s.end()), body_s.end());
                                for (uint32_t sid : body_s) out.push_back(sid);
                                def_body_syms.emplace(fn, std::move(body_s));
                                def_guard.erase(fn);
                            }
                        } else {
                            out.push_back(intern_sym(fn));
                        }
                    }
                    for (Term* p : app->parameters()) stk.push_back(p);
                    break;
                }
                default:
                    break;
            }
        }
        std::sort(out.begin(), out.end());
        out.erase(std::unique(out.begin(), out.end()), out.end());
    };

    std::vector<std::vector<uint32_t>> assert_syms(n);
    std::vector<uint8_t> is_large_dist(n, 0);
    std::vector<uint32_t> strong_seeds;
    std::vector<uint32_t> qf_seeds;
    std::vector<uint32_t> bool_flag_units;
    std::unordered_set<const FunctionSymbol*> def_guard;

    auto is_unit_bool_flag = [](const Term* a) noexcept -> bool {
        if (!a || !a->is_application()) return false;
        const auto* app = a->as_app();
        if (app->function()->is_intern() && app->function()->name() == smtlib::NOT &&
            app->num_params() == 1) {
            a = unwrap_annot(app->parameters()[0]);
            if (!a || !a->is_application()) return false;
            app = a->as_app();
        }
        return !app->function()->is_intern() && app->num_params() == 0 &&
               app->sort()->real_sort()->is_bool_sort();
    };

    for (size_t i = 0; i < n; ++i) {
        Term* a = assertions[i];
        if (!a) continue;
        a = unwrap_annot(a);
        if (is_large_top_distinct(a)) {
            is_large_dist[i] = 1;
            continue;
        }
        collect_term_syms(a, assert_syms[i], def_guard);
        if (is_strong_conjecture_assertion(th, a)) {
            strong_seeds.push_back(static_cast<uint32_t>(i));
        } else if (!term_contains_quantifier(a)) {
            qf_seeds.push_back(static_cast<uint32_t>(i));
            if (is_unit_bool_flag(a)) {
                bool_flag_units.push_back(static_cast<uint32_t>(i));
            }
        }
    }

    std::vector<uint32_t> seeds;
    // Recognize unit negative universal clauses `(forall (...) (not <atom>))` as CNF negated-conjecture
    // seeds when no compound strong conjecture exists (e.g. TPTP CNF problems like ALG373-1.p!).
    if (strong_seeds.empty()) {
        std::vector<uint32_t> neg_unit_seeds;
        for (size_t i = 0; i < n; ++i) {
            if (is_large_dist[i] || !assertions[i]) continue;
            Term* a = unwrap_annot(assertions[i]);
            bool had_forall = false;
            while (a && a->is_quantified() && a->as_quant()->is_forall()) {
                had_forall = true;
                a = unwrap_annot(a->as_quant()->subformula());
            }
            if (had_forall && a && a->is_application() && a->as_app()->function()->name() == smtlib::NOT) {
                neg_unit_seeds.push_back(static_cast<uint32_t>(i));
            }
        }
        if (!neg_unit_seeds.empty() && neg_unit_seeds.size() <= 16) {
            strong_seeds = std::move(neg_unit_seeds);
        }
    }
    if (strong_seeds_only && !strong_seeds.empty()) {
        seeds = strong_seeds;
        // Include tiny global Bool activation flags (e.g. Boogie/Verus `(assert fuel_active)`):
        // without them, flag-guarded background axioms `(=> flag (forall ...))` cannot fire!
        if (!bool_flag_units.empty() && bool_flag_units.size() <= 16) {
            seeds.insert(seeds.end(), bool_flag_units.begin(), bool_flag_units.end());
        }
    } else {
        seeds = strong_seeds;
        seeds.insert(seeds.end(), qf_seeds.begin(), qf_seeds.end());
    }
    // If no ground/conjecture seeds exist (e.g. non-ground CNF), fall back to all-negative assertions.
    if (seeds.empty()) {
        for (size_t i = 0; i < n; ++i) {
            if (is_large_dist[i] || !assertions[i]) continue;
            Term* a = unwrap_annot(assertions[i]);
            while (a && a->is_quantified() && a->as_quant()->is_forall()) {
                a = unwrap_annot(a->as_quant()->subformula());
            }
            if (a && a->is_application() && a->as_app()->function()->name() == smtlib::NOT) {
                seeds.push_back(static_cast<uint32_t>(i));
            }
        }
    }
    const uint32_t nsyms = static_cast<uint32_t>(sym_to_id.size());
    if (seeds.empty() || nsyms == 0) {
        res.selected_indices.resize(n);
        for (size_t i = 0; i < n; ++i) res.selected_indices[i] = static_cast<uint32_t>(i);
        res.filtered = false;
        return res;
    }

    std::vector<uint32_t> gen(nsyms, 0u);
    for (size_t i = 0; i < n; ++i) {
        if (is_large_dist[i]) continue;
        for (uint32_t s : assert_syms[i]) ++gen[s];
    }

    std::vector<std::vector<uint32_t>> triggers(nsyms);
    std::vector<uint8_t> selected(n, 0);
    for (size_t i = 0; i < n; ++i) {
        if (is_large_dist[i] || !assertions[i]) continue;
        if (assert_syms[i].empty()) {
            selected[i] = 1;
            continue;
        }
        uint32_t min_g = UINT32_MAX;
        for (uint32_t s : assert_syms[i]) min_g = std::min(min_g, gen[s]);
        const double thresh = tolerance * static_cast<double>(min_g);
        for (uint32_t s : assert_syms[i]) {
            if (static_cast<double>(gen[s]) <= thresh) {
                triggers[s].push_back(static_cast<uint32_t>(i));
            }
        }
    }

    std::vector<uint8_t> sym_visited(nsyms, 0);
    std::queue<std::pair<uint32_t, uint32_t>> q;
    for (uint32_t si : seeds) {
        if (si >= n || selected[si]) continue;
        selected[si] = 1;
        for (uint32_t s : assert_syms[si]) {
            if (!sym_visited[s]) {
                sym_visited[s] = 1;
                q.emplace(s, 0u);
            }
        }
    }

    while (!q.empty()) {
        auto [sym, d] = q.front();
        q.pop();
        if (d >= depth_limit) continue;
        for (uint32_t ai : triggers[sym]) {
            if (selected[ai]) continue;
            selected[ai] = 1;
            for (uint32_t ns : assert_syms[ai]) {
                if (!sym_visited[ns]) {
                    sym_visited[ns] = 1;
                    q.emplace(ns, d + 1);
                }
            }
        }
    }

    // Collect active symbols from selected assertions, then attach any giant `(distinct ...)`
    // assertion that shares >= 2 active arguments (without polluting the BFS!).
    std::vector<uint8_t> active_sym(nsyms, 0);
    for (size_t i = 0; i < n; ++i) {
        if (!selected[i]) continue;
        for (uint32_t s : assert_syms[i]) active_sym[s] = 1;
    }
    std::vector<uint32_t> arg_syms;
    for (size_t i = 0; i < n; ++i) {
        if (!is_large_dist[i]) continue;
        const auto* app = unwrap_annot(assertions[i])->as_app();
        uint32_t hit_args = 0;
        for (Term* p : app->parameters()) {
            arg_syms.clear();
            collect_term_syms(p, arg_syms, def_guard);
            bool any_hit = false;
            for (uint32_t s : arg_syms) {
                if (s < nsyms && active_sym[s]) { any_hit = true; break; }
            }
            if (any_hit && ++hit_args >= 2) {
                selected[i] = 1;
                break;
            }
        }
    }

    res.selected_indices.reserve(n);
    for (size_t i = 0; i < n; ++i) {
        if (selected[i]) res.selected_indices.push_back(static_cast<uint32_t>(i));
    }
    if (res.selected_indices.empty() || res.selected_indices.size() >= n) {
        res.selected_indices.resize(n);
        for (size_t i = 0; i < n; ++i) res.selected_indices[i] = static_cast<uint32_t>(i);
        res.filtered = false;
        return res;
    }
    res.filtered = true;
    return res;
}

bool apply_sine_filter(const FoTermArena& arena,
                       const std::vector<std::vector<FoLit>>& all_clauses,
                       const std::vector<std::vector<uint32_t>>& all_origins,
                       const std::vector<uint32_t>& seed_indices,
                       std::vector<std::vector<FoLit>>& out_filtered,
                       std::vector<std::vector<uint32_t>>& out_origins,
                       std::vector<uint32_t>& out_seed_indices,
                       double tolerance,
                       uint32_t depth_limit,
                       const std::vector<uint32_t>* all_proof_ids,
                       std::vector<uint32_t>* out_proof_ids) {
    out_seed_indices.clear();
    out_origins.clear();
    if (out_proof_ids) out_proof_ids->clear();
    const size_t nc = all_clauses.size();
    if (nc <= 150) return false;

    const uint32_t nsyms = arena.num_syms();
    if (nsyms == 0) return false;

    std::vector<uint32_t> eff_seeds = seed_indices;
    if (eff_seeds.size() < 8) {
        for (size_t ci = 0; ci < nc; ++ci) {
            bool all_neg = !all_clauses[ci].empty();
            for (const FoLit& l : all_clauses[ci]) {
                if (l.positive) { all_neg = false; break; }
            }
            if (all_neg) eff_seeds.push_back(static_cast<uint32_t>(ci));
        }
    }
    if (eff_seeds.empty()) return false;

    std::vector<uint8_t> is_seed_flag(nc, 0);
    for (uint32_t sci : eff_seeds) {
        if (sci < nc) is_seed_flag[sci] = 1;
    }

    std::vector<std::vector<FoSymId>> clause_syms(nc);
    std::vector<uint32_t> gen(nsyms, 0u);
    for (size_t ci = 0; ci < nc; ++ci) {
        auto& syms = clause_syms[ci];
        for (const FoLit& l : all_clauses[ci]) {
            arena.collect_syms(l.lhs, syms);
            if (l.is_eq) arena.collect_syms(l.rhs, syms);
        }
        for (FoSymId s : syms) ++gen[s];
    }

    std::vector<std::vector<uint32_t>> triggers(nsyms);
    std::vector<uint8_t> selected(nc, 0);
    for (size_t ci = 0; ci < nc; ++ci) {
        if (clause_syms[ci].empty()) {
            selected[ci] = 1;
            continue;
        }
        uint32_t min_g = UINT32_MAX;
        for (FoSymId s : clause_syms[ci]) min_g = std::min(min_g, gen[s]);
        const double thresh = tolerance * static_cast<double>(min_g);
        for (FoSymId s : clause_syms[ci]) {
            if (static_cast<double>(gen[s]) <= thresh) {
                triggers[s].push_back(static_cast<uint32_t>(ci));
            }
        }
    }

    std::vector<uint8_t> sym_visited(nsyms, 0);
    std::queue<std::pair<FoSymId, uint32_t>> q;
    for (uint32_t sci : eff_seeds) {
        if (sci >= nc) continue;
        selected[sci] = 1;
        for (FoSymId s : clause_syms[sci]) {
            if (!sym_visited[s]) {
                sym_visited[s] = 1;
                q.emplace(s, 0u);
            }
        }
    }

    while (!q.empty()) {
        auto [sym, d] = q.front();
        q.pop();
        if (d >= depth_limit) continue;
        for (uint32_t ci : triggers[sym]) {
            if (selected[ci]) continue;
            selected[ci] = 1;
            for (FoSymId ns : clause_syms[ci]) {
                if (!sym_visited[ns]) {
                    sym_visited[ns] = 1;
                    q.emplace(ns, d + 1);
                }
            }
        }
    }

    out_filtered.clear();
    out_filtered.reserve(nc);
    out_origins.reserve(nc);
    if (out_proof_ids) out_proof_ids->reserve(nc);
    for (size_t ci = 0; ci < nc; ++ci) {
        if (selected[ci]) {
            if (is_seed_flag[ci]) {
                out_seed_indices.push_back(static_cast<uint32_t>(out_filtered.size()));
            }
            out_filtered.push_back(all_clauses[ci]);
            if (ci < all_origins.size()) out_origins.push_back(all_origins[ci]);
            else out_origins.emplace_back();
            if (out_proof_ids) {
                if (all_proof_ids && ci < all_proof_ids->size()) {
                    out_proof_ids->push_back((*all_proof_ids)[ci]);
                } else {
                    out_proof_ids->push_back(kNoProofStep);
                }
            }
        }
    }
    if (out_filtered.empty() || out_filtered.size() >= nc) {
        out_filtered.clear();
        out_origins.clear();
        out_seed_indices.clear();
        if (out_proof_ids) out_proof_ids->clear();
        return false;
    }
    return true;
}

} // namespace helix::fo

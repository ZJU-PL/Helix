#include "dpll/dpll_engine.hpp"

#include "logic/smtlib_constants.hpp"
#include "logic/term_utils.hpp"

#include <algorithm>
#include <cmath>
#include <cstdint>
#include <unordered_set>
#include <vector>

namespace helix {

namespace {

bool is_bool_connective(Term* t) {
    if (!t || !t->is_application()) return false;
    auto* app = t->as_app();
    std::string_view fn = app->function()->name();
    if (fn == smtlib::AND || fn == smtlib::OR || fn == smtlib::NOT ||
        fn == smtlib::IMPLIES || fn == smtlib::XOR || fn == smtlib::ITE) {
        return true;
    }
    if ((fn == smtlib::EQUALS || fn == smtlib::DISTINCT) &&
        app->num_params() >= 1 && app->param(0)->sort()->real_sort()->is_bool_sort()) {
        return true;
    }
    return false;
}

} // namespace

Literal DPLLEngine::lookahead_choose(std::span<const Literal> candidate_lits,
                                     uint32_t budget,
                                     bool& out_unsat) {
    out_unsat = false;
    if (unsat_ || is_termination_requested()) {
        out_unsat = unsat_;
        return Literal();
    }

    auto propagate_and_check = [&]() -> Clause* {
        if (conflict_clause_) {
            Clause* c = conflict_clause_;
            conflict_clause_ = nullptr;
            return c;
        }
        if (Clause* c = propagate_all()) return c;
        if (check_type_ != CHECK_QUICK) {
            if (Clause* c = check_theories_checkpoint()) return c;
            if (conflict_clause_) {
                Clause* c = conflict_clause_;
                conflict_clause_ = nullptr;
                return c;
            }
        }
        return nullptr;
    };

    if (propagate_and_check() != nullptr) {
        out_unsat = true;
        return Literal();
    }

    // Collect undecided candidates, ordered by descending VSIDS activity (matching Z3 smt_lookahead).
    std::vector<Literal> cands;
    if (!candidate_lits.empty()) {
        std::unordered_set<DPLLAtom*> seen;
        cands.reserve(candidate_lits.size());
        for (Literal l : candidate_lits) {
            if (l.is_null()) continue;
            DPLLAtom* a = l.get_atom();
            if (a->index_in_engine < 0) add_atom(a);
            if (a->is_undecided() && seen.insert(a).second) {
                cands.push_back(a->get_pos_lit());
            }
        }
    } else {
        cands.reserve(atoms_.size());
        for (DPLLAtom* a : atoms_) {
            if (!a || a->index_in_engine < 0 || !a->is_undecided()) continue;
            Term* raw = a->get_smt_formula(smt_theory_);
            Term* f = raw ? strip_annotations(raw) : nullptr;
            if (!f || is_bool_connective(f)) continue;
            cands.push_back(a->get_pos_lit());
        }
    }

    if (cands.empty()) {
        return Literal();
    }

    std::sort(cands.begin(), cands.end(), [](Literal a, Literal b) {
        DPLLAtom* aa = a.get_atom();
        DPLLAtom* ba = b.get_atom();
        if (aa->activity != ba->activity) return aa->activity > ba->activity;
        return aa->index_in_engine < ba->index_in_engine;
    });

    // Build a temporary clause conditioned on current decision levels [1..decide_level_]
    // to soundly assert a failed literal `forced` at the current decision level.
    auto assert_failed_lit = [&](Literal forced) -> bool {
        std::vector<Literal> cl;
        cl.reserve(static_cast<size_t>(decide_level_) + 1u);
        cl.push_back(forced);
        for (int lv = 1; lv <= decide_level_; ++lv) {
            const size_t pos = level_limits_[static_cast<size_t>(lv - 1)];
            if (pos < trail_.size()) {
                cl.push_back(trail_[pos].negate());
            }
        }
        Clause* cls = alloc_clause(cl, stack_level_, true, nullptr);
        learnts_.push_back(cls);
        if (cls->size() >= 2) {
            attach_clause(cls);
        }
        if (!set_literal_internal(forced, cls)) {
            return false;
        }
        return propagate_and_check() == nullptr;
    };

    // Fast watch-list lookahead score: propagation count + weighted reduction of clauses
    // touched by newly falsified literals (O(touched clauses) instead of O(all clauses)).
    auto compute_probe_score = [&](size_t trail_before) -> double {
        double score = static_cast<double>(trail_.size() - trail_before);
        visited_clauses_buf_.clear();
        for (size_t ti = trail_before; ti < trail_.size(); ++ti) {
            const Literal false_lit = trail_[ti].negate();
            const uint32_t widx = lit_watch_idx(false_lit);
            if (widx >= watches_.size()) continue;
            for (const Watch& w : watches_[widx]) {
                Clause* cls = w.cls;
                if (!cls || cls->is_deleted() || !visited_clauses_buf_.insert(cls).second) continue;
                bool is_sat = false;
                uint32_t nu = 0;
                for (Literal cl : cls->literals()) {
                    if (is_true(cl)) {
                        is_sat = true;
                        break;
                    }
                    if (is_undecided(cl)) ++nu;
                }
                if (!is_sat) {
                    score += std::pow(0.5, static_cast<double>(nu));
                }
            }
        }
        return score;
    };

    auto next_rand = [&]() noexcept -> uint64_t {
        uint64_t x = rng_state_ ? rng_state_ : 0x9e3779b97f4a7c15ULL;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        rng_state_ = x;
        return x;
    };

    const int saved_lvl = decide_level_;
    Literal best_lit;
    double best_score = -1.0;
    uint32_t ns = 0;
    uint32_t tie_cnt = 0;

    for (Literal lit : cands) {
        if (is_termination_requested()) break;
        if (!is_undecided(lit)) continue;

        // Positive probe
        const size_t t1 = trail_.size();
        decide(lit);
        Clause* c1 = propagate_and_check();
        const double s1 = c1 ? 0.0 : compute_probe_score(t1);
        backtrack_to(saved_lvl);
        for (ITheory* th : theories_) th->backtrack_complete();
        if (c1 != nullptr) {
            if (!assert_failed_lit(lit.negate())) {
                out_unsat = true;
                return Literal();
            }
            continue;
        }

        // Negative probe
        const size_t t2 = trail_.size();
        decide(lit.negate());
        Clause* c2 = propagate_and_check();
        const double s2 = c2 ? 0.0 : compute_probe_score(t2);
        backtrack_to(saved_lvl);
        for (ITheory* th : theories_) th->backtrack_complete();
        if (c2 != nullptr) {
            if (!assert_failed_lit(lit)) {
                out_unsat = true;
                return Literal();
            }
            continue;
        }

        // Z3 / March product heuristic: rewards balanced propagation on BOTH branches!
        const double score = s1 + s2 + 1024.0 * s1 * s2;
        if (best_lit.is_null() || score > 1.1 * best_score) {
            best_score = score;
            best_lit = lit;
            tie_cnt = 0;
            ns = 0;
        } else if (score >= 0.9 * best_score) {
            if (next_rand() % (++tie_cnt + 1u) == 0) {
                best_score = score;
                best_lit = lit;
            }
            ns = 0;
        } else {
            ++ns;
            if (ns > budget) break;
        }
    }

    return best_lit;
}

bool DPLLEngine::run_lookahead_cubes(std::span<const Literal> candidate_lits,
                                     uint32_t max_depth,
                                     uint32_t budget,
                                     std::vector<std::vector<Literal>>& out_cubes) {
    out_cubes.clear();
    if (unsat_) return false;

    // Suspend user preferences while generating structural cubes.
    std::vector<Literal> saved_prefs;
    saved_prefs.swap(preferred_lits_);
    const size_t saved_pref_head = pref_head_;
    std::vector<size_t> saved_pref_marks;
    saved_pref_marks.swap(pref_head_marks_);
    pref_head_ = 0;
    struct RestorePrefs {
        std::vector<Literal>& dst_lits;
        size_t& dst_head;
        std::vector<size_t>& dst_marks;
        std::vector<Literal>& src_lits;
        size_t src_head;
        std::vector<size_t>& src_marks;
        ~RestorePrefs() {
            dst_lits.swap(src_lits);
            dst_head = src_head;
            dst_marks.swap(src_marks);
        }
    } pref_guard{preferred_lits_, pref_head_, pref_head_marks_, saved_prefs, saved_pref_head, saved_pref_marks};

    if (decide_level_ > 0) {
        backtrack_to(0);
        for (ITheory* th : theories_) th->backtrack_complete();
    }

    for (ITheory* th : theories_) {
        if (th->start_check() != nullptr) {
            for (ITheory* t2 : theories_) t2->end_check();
            return false;
        }
    }
    struct EndGuard {
        DPLLEngine& eng;
        ~EndGuard() {
            if (eng.decide_level_ > 0) {
                eng.backtrack_to(0);
                for (ITheory* th : eng.theories_) th->backtrack_complete();
            }
            for (ITheory* th : eng.theories_) th->end_check();
        }
    } end_guard{*this};

    auto propagate_and_check = [&]() -> bool {
        if (conflict_clause_) {
            conflict_clause_ = nullptr;
            return false;
        }
        if (propagate_all() != nullptr) return false;
        if (check_type_ != CHECK_QUICK) {
            if (check_theories_checkpoint() != nullptr) return false;
            if (conflict_clause_) {
                conflict_clause_ = nullptr;
                return false;
            }
        }
        return true;
    };

    if (!propagate_and_check()) return false;

    std::vector<Literal> branch_trail;
    branch_trail.reserve(max_depth);

    auto emit_leaf_cube = [&](bool all_decided) {
        if (!propagate_and_check()) return;
        if (all_decided && candidate_lits.empty()) {
            if (check_theories_final() != nullptr) return;
        }
        std::vector<Literal> cube = branch_trail;
        if (!candidate_lits.empty()) {
            std::unordered_set<DPLLAtom*> in_cube;
            in_cube.reserve(cube.size() * 2 + 1);
            for (Literal l : cube) in_cube.insert(l.get_atom());
            for (Literal cl : candidate_lits) {
                if (cl.is_null()) continue;
                DPLLAtom* a = cl.get_atom();
                if (!in_cube.insert(a).second) continue;
                if (is_true(cl)) cube.push_back(cl);
                else if (is_false(cl)) cube.push_back(cl.negate());
            }
        }
        out_cubes.push_back(std::move(cube));
    };

    auto recurse = [&](auto&& self, uint32_t rem_depth, uint32_t cur_budget) -> void {
        if (is_termination_requested()) {
            emit_leaf_cube(false);
            return;
        }
        if (rem_depth == 0) {
            emit_leaf_cube(false);
            return;
        }
        bool is_unsat = false;
        Literal split = lookahead_choose(candidate_lits, cur_budget, is_unsat);
        if (is_unsat) return;
        if (split.is_null()) {
            emit_leaf_cube(true);
            return;
        }
        const int lvl = decide_level_;
        const uint32_t child_budget = std::max<uint32_t>(16u, (cur_budget * 2u) / 3u);

        auto try_branch = [&](Literal branch_lit) {
            branch_trail.push_back(branch_lit);
            decide(branch_lit);
            if (propagate_and_check()) {
                self(self, rem_depth - 1u, child_budget);
            }
            backtrack_to(lvl);
            for (ITheory* th : theories_) th->backtrack_complete();
            branch_trail.pop_back();
        };

        try_branch(split);
        try_branch(split.negate());
    };

    recurse(recurse, max_depth, budget);
    return !out_cubes.empty();
}

} // namespace helix

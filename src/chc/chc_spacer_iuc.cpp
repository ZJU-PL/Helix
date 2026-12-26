#include "chc/chc_spacer_iuc.hpp"

#include "convert/smt_affine_term.hpp"
#include "logic/bigint.hpp"
#include "logic/rational.hpp"
#include "logic/smtlib_constants.hpp"
#include "logic/term_utils.hpp"

#include <algorithm>
#include <cmath>
#include <map>
#include <numeric>
#include <unordered_set>

namespace helix::chc {

namespace {

struct LinHalfSpace {
    // Normalized: sum_i coeffs[var] * var <= rhs  (or < rhs if strict)
    std::map<Term*, BigInt> coeffs;
    BigInt rhs = BigInt(0);
    bool strict = false;
    bool is_int = true;
    size_t lit_idx = 0;
};

bool is_arith_sort(const Sort* s) {
    if (!s) return false;
    const Sort* rs = s->real_sort();
    return rs->is_int_sort() || rs->is_real_sort();
}

BigInt bigint_abs(const BigInt& x) { return x.is_negative() ? -x : x; }

// Parse a linear Int or Real literal into normalized integral half-space `sum c_i * t_i <= rhs`.
// (For Int, strict `< rhs` is tightened to `<= rhs - 1`!)
bool parse_linear_halfspace(Theory& th, Term* lit, size_t lit_idx, LinHalfSpace& out) {
    if (!lit) return false;
    bool neg = false;
    Term* atom = lit;
    while (atom->is_application() && atom->as_app()->function()->name() == smtlib::NOT &&
           atom->as_app()->num_params() == 1) {
        neg = !neg;
        atom = atom->as_app()->param(0);
    }
    if (!atom->is_application() || atom->as_app()->num_params() != 2) return false;
    std::string_view fn = atom->as_app()->function()->name();
    Term* lhs = atom->as_app()->param(0);
    Term* rhs = atom->as_app()->param(1);
    if (!is_arith_sort(lhs->sort()) || !is_arith_sort(rhs->sort())) return false;

    bool is_int = lhs->sort()->real_sort()->is_int_sort() && rhs->sort()->real_sort()->is_int_sort();
    bool flip = false;
    bool strict = false;
    if (fn == smtlib::LEQ) {
        if (neg) { flip = true; strict = true; } // !(a <= b) <=> b < a
    } else if (fn == smtlib::LT) {
        if (neg) { flip = true; strict = false; } // !(a < b) <=> b <= a
        else { strict = true; }
    } else if (fn == smtlib::GEQ) {
        if (neg) { flip = false; strict = true; } // !(a >= b) <=> a < b
        else { flip = true; strict = false; }     // a >= b <=> b <= a
    } else if (fn == smtlib::GT) {
        if (neg) { flip = false; strict = false; } // !(a > b) <=> a <= b
        else { flip = true; strict = true; }       // a > b <=> b < a
    } else {
        return false;
    }

    Sort* s = is_int ? th.int_sort() : th.real_sort();
    Sort* s2[2] = {s, s};
    Term* diff = flip ? th.term(th.get_function(smtlib::MINUS, s2), rhs, lhs)
                      : th.term(th.get_function(smtlib::MINUS, s2), lhs, rhs);
    SMTAffineTerm aff = SMTAffineTerm::from_term(diff);
    if (aff.summands().empty() || aff.summands().size() > 12) return false;

    // Clear rational denominators to get exact integer coefficients.
    BigInt lcm_den(1);
    auto update_lcm = [&](const BigInt& d) {
        if (d <= BigInt(1)) return;
        BigInt g = BigInt::gcd(lcm_den, d);
        lcm_den = BigInt::smt_div(lcm_den, g) * d;
    };
    update_lcm(aff.constant().denominator());
    for (const auto& entry : aff.summands()) {
        if (!entry.key || !entry.key->is_variable()) return false;
        update_lcm(entry.value.denominator());
    }
    if (lcm_den > BigInt(64)) return false;

    out.coeffs.clear();
    for (const auto& entry : aff.summands()) {
        BigInt scale = BigInt::smt_div(lcm_den, entry.value.denominator());
        BigInt c = entry.value.numerator() * scale;
        if (!c.is_zero()) out.coeffs[entry.key] = c;
    }
    if (out.coeffs.empty()) return false;

    BigInt c_scale = BigInt::smt_div(lcm_den, aff.constant().denominator());
    // aff = sum c_i x_i + c_const <= 0  <=>  sum c_i x_i <= -c_const
    out.rhs = -(aff.constant().numerator() * c_scale);
    out.is_int = is_int;
    out.strict = strict;
    out.lit_idx = lit_idx;

    if (is_int && out.strict) {
        out.rhs = out.rhs - BigInt(1);
        out.strict = false;
    }

    // Divide by GCD of variable coefficients (tightening Int RHS via floor division!)
    BigInt g(0);
    for (const auto& [v, c] : out.coeffs) {
        BigInt ac = bigint_abs(c);
        g = g.is_zero() ? ac : BigInt::gcd(g, ac);
    }
    if (g > BigInt(1)) {
        for (auto& [v, c] : out.coeffs) c = BigInt::smt_div(c, g);
        if (is_int) {
            out.rhs = BigInt::smt_div(out.rhs, g); // floor(rhs / g) for g > 0
        } else {
            // Only divide Real RHS if exact
            if (BigInt::smt_mod(out.rhs, g).is_zero()) {
                out.rhs = BigInt::smt_div(out.rhs, g);
            } else {
                // Undo coefficient division to keep integral RHS
                for (auto& [v, c] : out.coeffs) c = c * g;
            }
        }
    }
    return true;
}

Term* build_halfspace_term(Theory& th, const LinHalfSpace& hs) {
    if (hs.coeffs.empty()) return nullptr;
    Sort* s = hs.is_int ? th.int_sort() : th.real_sort();
    Sort* s2[2] = {s, s};
    FunctionSymbol* plus_f = th.get_function(smtlib::PLUS, s2);
    FunctionSymbol* minus_f = th.get_function(smtlib::MINUS, s2);
    FunctionSymbol* mul_f = th.get_function(smtlib::MUL, s2);

    Term* lhs = nullptr;
    auto add_part = [&](Term* p) { lhs = lhs ? th.term(plus_f, lhs, p) : p; };
    for (const auto& [v, c] : hs.coeffs) {
        if (c == BigInt(1)) {
            add_part(v);
        } else if (c == BigInt(-1)) {
            if (lhs) lhs = th.term(minus_f, lhs, v);
            else lhs = th.term(mul_f, th.numeral(-1, s), v);
        } else {
            add_part(th.term(mul_f, th.numeral(c, s), v));
        }
    }
    Term* rhs_t = th.numeral(hs.rhs, s);
    FunctionSymbol* cmp_f = th.get_function(hs.strict ? smtlib::LT : smtlib::LEQ, s2);
    return simplify_chc_term(th, th.term(cmp_f, lhs, rhs_t));
}

bool combine_halfspaces(const std::vector<std::pair<const LinHalfSpace*, BigInt>>& terms,
                        LinHalfSpace& out) {
    if (terms.empty()) return false;
    out.coeffs.clear();
    out.rhs = BigInt(0);
    out.strict = false;
    out.is_int = true;
    for (const auto& [hs, mult] : terms) {
        if (!hs || mult <= BigInt(0)) return false;
        out.is_int = out.is_int && hs->is_int;
        out.strict = out.strict || hs->strict;
        for (const auto& [v, c] : hs->coeffs) {
            out.coeffs[v] = out.coeffs[v] + mult * c;
        }
        out.rhs = out.rhs + mult * hs->rhs;
    }
    for (auto it = out.coeffs.begin(); it != out.coeffs.end();) {
        if (it->second.is_zero()) it = out.coeffs.erase(it);
        else ++it;
    }
    if (out.coeffs.empty() || out.coeffs.size() > 6) return false;

    // Normalize by GCD & keep coefficients compact so we never generate wild huge-coeff lemmas
    BigInt g(0);
    for (const auto& [v, c] : out.coeffs) {
        BigInt ac = bigint_abs(c);
        g = g.is_zero() ? ac : BigInt::gcd(g, ac);
    }
    if (g > BigInt(1)) {
        if (out.is_int) {
            for (auto& [v, c] : out.coeffs) c = BigInt::smt_div(c, g);
            out.rhs = BigInt::smt_div(out.rhs, g);
        } else if (BigInt::smt_mod(out.rhs, g).is_zero()) {
            for (auto& [v, c] : out.coeffs) c = BigInt::smt_div(c, g);
            out.rhs = BigInt::smt_div(out.rhs, g);
        }
    }
    for (const auto& [v, c] : out.coeffs) {
        if (bigint_abs(c) > BigInt(16)) return false;
    }
    return true;
}

bool lvl_at_least(uint32_t a, uint32_t b) noexcept {
    if (a == ChcPropSolver::INF_LEVEL) return true;
    if (b == ChcPropSolver::INF_LEVEL) return false;
    return a >= b;
}

} // namespace

std::vector<BigInt> collect_problem_int_constants(const ChcProblem& prob, size_t max_consts) {
    std::vector<BigInt> out;
    if (!prob.has_ints() || prob.has_bv()) return out;
    std::unordered_set<const Term*> visited;
    std::vector<const Term*> work;
    auto push_term = [&](const Term* t) {
        if (t && visited.insert(t).second) work.push_back(t);
    };
    for (const HornClause& c : prob.clauses) {
        if (c.constraint) push_term(c.constraint);
        if (c.head.has_value()) {
            for (const Term* a : c.head->args) push_term(a);
        }
        for (const RelApp& b : c.body) {
            for (const Term* a : b.args) push_term(a);
        }
    }
    std::vector<BigInt> raw;
    raw.reserve(128);
    while (!work.empty() && visited.size() < 200000u) {
        const Term* cur = work.back();
        work.pop_back();
        if (!cur) continue;
        if (cur->is_constant()) {
            const auto* ct = cur->as_const();
            if (cur->sort() && cur->sort()->real_sort()->is_int_sort() &&
                !ct->is_bitvec() && !ct->is_fp() && !ct->is_string() && !ct->is_finite_field()) {
                const Rational& rv = ct->rational();
                if (rv.is_integral()) {
                    const BigInt& v = rv.numerator();
                    if (bigint_abs(v) <= BigInt(1000000000)) {
                        raw.push_back(v);
                    }
                }
            }
            continue;
        }
        if (cur->is_application()) {
            const auto* app = cur->as_app();
            // Detect unary minus on integer constant `(- c)`
            if (app->function()->name() == smtlib::MINUS && app->num_params() == 1 &&
                app->param(0)->is_constant()) {
                const auto* ct = app->param(0)->as_const();
                if (app->param(0)->sort() && app->param(0)->sort()->real_sort()->is_int_sort() &&
                    !ct->is_bitvec() && !ct->is_fp() && !ct->is_string() && !ct->is_finite_field()) {
                    const Rational& rv = ct->rational();
                    if (rv.is_integral()) {
                        BigInt v = -rv.numerator();
                        if (bigint_abs(v) <= BigInt(1000000000)) raw.push_back(v);
                    }
                }
            }
            for (const Term* p : app->parameters()) push_term(p);
        } else if (cur->is_let()) {
            const auto* lt = cur->as_let();
            for (const Term* v : lt->values()) push_term(v);
            push_term(lt->subterm());
        } else if (cur->is_annotated()) {
            push_term(cur->as_annot()->subterm());
        }
    }
    if (raw.empty()) return out;
    std::sort(raw.begin(), raw.end());
    raw.erase(std::unique(raw.begin(), raw.end()), raw.end());
    if (raw.size() > max_consts) {
        // Keep small constants plus evenly sampled landmarks across the range
        std::vector<BigInt> slim;
        slim.reserve(max_consts);
        for (const BigInt& v : raw) {
            if (v >= BigInt(-8) && v <= BigInt(16)) slim.push_back(v);
        }
        size_t rem_slots = (max_consts > slim.size()) ? (max_consts - slim.size()) : 0;
        if (rem_slots > 0) {
            size_t step = std::max<size_t>(1u, raw.size() / rem_slots);
            for (size_t i = 0; i < raw.size() && slim.size() < max_consts; i += step) {
                slim.push_back(raw[i]);
            }
        }
        std::sort(slim.begin(), slim.end());
        slim.erase(std::unique(slim.begin(), slim.end()), slim.end());
        return slim;
    }
    return raw;
}

std::vector<Term*> split_arith_equalities_for_mic(Theory& th, const std::vector<Term*>& core_lits) {
    if (core_lits.empty() || core_lits.size() > 48) return core_lits;
    std::vector<Term*> out;
    out.reserve(core_lits.size() + 12);
    std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen;
    uint32_t splits = 0;

    for (Term* l : core_lits) {
        if (!l) continue;
        if (splits < 24 && l->is_application() && l->as_app()->function()->name() == smtlib::EQUALS &&
            l->as_app()->num_params() == 2) {
            Term* a = l->as_app()->param(0);
            Term* b = l->as_app()->param(1);
            if (is_arith_sort(a->sort()) && a->sort()->equals_sort(b->sort())) {
                Sort* s = a->sort()->real_sort();
                Sort* s2[2] = {s, s};
                Term* le = simplify_chc_term(th, th.term(th.get_function(smtlib::LEQ, s2), a, b));
                Term* ge = simplify_chc_term(th, th.term(th.get_function(smtlib::GEQ, s2), a, b));
                if (le && le != th.true_term() && seen.insert(le).second) out.push_back(le);
                if (ge && ge != th.true_term() && seen.insert(ge).second) out.push_back(ge);
                ++splits;
                continue;
            }
        }
        if (seen.insert(l).second) out.push_back(l);
    }
    return out;
}

void remerge_arith_equalities_after_mic(Theory& th, std::vector<Term*>& lits) {
    if (lits.size() < 2) return;
    std::vector<LinHalfSpace> parsed;
    parsed.reserve(lits.size());
    for (size_t i = 0; i < lits.size(); ++i) {
        LinHalfSpace hs;
        if (parse_linear_halfspace(th, lits[i], i, hs) && !hs.strict) {
            parsed.push_back(std::move(hs));
        }
    }
    if (parsed.size() < 2) return;

    std::vector<bool> merged(lits.size(), false);
    std::vector<Term*> extra_eqs;
    for (size_t a = 0; a < parsed.size(); ++a) {
        if (merged[parsed[a].lit_idx]) continue;
        for (size_t b = a + 1; b < parsed.size(); ++b) {
            if (merged[parsed[b].lit_idx]) continue;
            if (parsed[a].is_int != parsed[b].is_int) continue;
            if (parsed[a].coeffs.size() != parsed[b].coeffs.size()) continue;
            if (parsed[a].rhs != -parsed[b].rhs) continue;
            bool exact_neg = true;
            for (const auto& [v, c] : parsed[a].coeffs) {
                auto it = parsed[b].coeffs.find(v);
                if (it == parsed[b].coeffs.end() || it->second != -c) {
                    exact_neg = false;
                    break;
                }
            }
            if (exact_neg) {
                Sort* s = parsed[a].is_int ? th.int_sort() : th.real_sort();
                Sort* s2[2] = {s, s};
                FunctionSymbol* plus_f = th.get_function(smtlib::PLUS, s2);
                FunctionSymbol* minus_f = th.get_function(smtlib::MINUS, s2);
                FunctionSymbol* mul_f = th.get_function(smtlib::MUL, s2);
                Term* lhs = nullptr;
                for (const auto& [v, c] : parsed[a].coeffs) {
                    if (c == BigInt(1)) lhs = lhs ? th.term(plus_f, lhs, v) : v;
                    else if (c == BigInt(-1)) {
                        lhs = lhs ? th.term(minus_f, lhs, v)
                                  : th.term(mul_f, th.numeral(-1, s), v);
                    } else {
                        Term* p = th.term(mul_f, th.numeral(c, s), v);
                        lhs = lhs ? th.term(plus_f, lhs, p) : p;
                    }
                }
                Term* eq = simplify_chc_term(th, th.mk_eq(lhs, th.numeral(parsed[a].rhs, s)));
                if (eq) {
                    merged[parsed[a].lit_idx] = true;
                    merged[parsed[b].lit_idx] = true;
                    extra_eqs.push_back(eq);
                    break;
                }
            }
        }
    }
    if (extra_eqs.empty()) return;
    std::vector<Term*> rebuilt;
    rebuilt.reserve(lits.size());
    for (size_t i = 0; i < lits.size(); ++i) {
        if (!merged[i]) rebuilt.push_back(lits[i]);
    }
    for (Term* eq : extra_eqs) rebuilt.push_back(eq);
    lits = std::move(rebuilt);
}

FarkasIucOutcome generalize_farkas_and_weaken(Theory& th,
                                              ChcPropSolver& prop,
                                              const ChcProblem& prob,
                                              uint32_t rel_id,
                                              uint32_t body_lvl,
                                              const std::vector<Term*>& mic_lits,
                                              uint32_t cur_lvl,
                                              const TimeoutHandler* timeout,
                                              const std::vector<BigInt>* problem_consts,
                                              bool enable_farkas) {
    FarkasIucOutcome out;
    out.lits = mic_lits;
    out.block_level = cur_lvl;

    if (mic_lits.empty() || mic_lits.size() > 16) return out;
    if (prob.has_bv() || prob.has_datatypes() || prob.has_arrays()) return out;
    if (!prob.has_ints() && !prob.has_reals()) return out;

    auto extract_lin = [&](const std::vector<Term*>& ls) {
        std::vector<LinHalfSpace> hss;
        hss.reserve(ls.size());
        for (size_t i = 0; i < ls.size(); ++i) {
            LinHalfSpace hs;
            if (parse_linear_halfspace(th, ls[i], i, hs)) {
                hss.push_back(std::move(hs));
            }
        }
        return hss;
    };

    const bool large_cfg = (prob.rels.size() > 16u);

    // -----------------------------------------------------------------
    // Phase A: Farkas Cone / Fourier-Motzkin Linear-Combination Synthesis
    // (Single clean pass on small cores; 2nd pass only if first pass reduced size >= 4 -> smaller!)
    // -----------------------------------------------------------------
    for (uint32_t fround = 0; enable_farkas && fround < (large_cfg ? 1u : 2u); ++fround) {
        if (fround > 0 && out.lits.size() < 3) break;
        if (timeout && timeout->is_termination_requested()) break;
        std::vector<LinHalfSpace> hss = extract_lin(out.lits);
        if (hss.size() < 2) break;

        struct FarkasCand {
            Term* comb_term = nullptr;
            std::vector<size_t> replaced_idxs;
            uint32_t score = 0; // Lower is better (fewer vars, replaces more lits)
        };
        std::vector<FarkasCand> cands;
        std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen_comb(out.lits.begin(), out.lits.end());

        auto push_cand = [&](const std::vector<std::pair<const LinHalfSpace*, BigInt>>& parts) {
            LinHalfSpace comb;
            if (!combine_halfspaces(parts, comb)) return;
            Term* ct = build_halfspace_term(th, comb);
            if (!ct || ct == th.true_term() || ct == th.false_term()) return;
            if (!seen_comb.insert(ct).second) return;
            std::vector<size_t> idxs;
            idxs.reserve(parts.size());
            for (const auto& [hp, _] : parts) idxs.push_back(hp->lit_idx);
            uint32_t sc = static_cast<uint32_t>(comb.coeffs.size() * 10) +
                          (parts.size() >= 3 ? 0u : 4u);
            cands.push_back(FarkasCand{ct, std::move(idxs), sc});
        };

        // 1. Full Farkas sum of all linear literals in the core
        if (!large_cfg && hss.size() >= 2 && hss.size() <= 6) {
            std::vector<std::pair<const LinHalfSpace*, BigInt>> all_p;
            for (const auto& h : hss) all_p.emplace_back(&h, BigInt(1));
            push_cand(all_p);
        }

        // 2. Variable-eliminating Fourier-Motzkin pairs & direct 1:1 / 1:2 / 2:1 Farkas pairs
        for (size_t i = 0; i < hss.size(); ++i) {
            for (size_t j = i + 1; j < hss.size(); ++j) {
                if (hss[i].is_int != hss[j].is_int) continue;
                bool any_fm = false;
                for (const auto& [v, ci] : hss[i].coeffs) {
                    auto it = hss[j].coeffs.find(v);
                    if (it == hss[j].coeffs.end()) continue;
                    const BigInt& cj = it->second;
                    if (ci.is_negative() != cj.is_negative()) {
                        BigInt ai = bigint_abs(ci), aj = bigint_abs(cj);
                        BigInt g = BigInt::gcd(ai, aj);
                        BigInt mi = BigInt::smt_div(aj, g);
                        BigInt mj = BigInt::smt_div(ai, g);
                        if (mi <= BigInt(8) && mj <= BigInt(8)) {
                            push_cand({{&hss[i], mi}, {&hss[j], mj}});
                            any_fm = true;
                        }
                    }
                }
                if (!any_fm) {
                    push_cand({{&hss[i], BigInt(1)}, {&hss[j], BigInt(1)}});
                }
                if (!large_cfg && hss.size() <= 4) {
                    push_cand({{&hss[i], BigInt(2)}, {&hss[j], BigInt(1)}});
                    push_cand({{&hss[i], BigInt(1)}, {&hss[j], BigInt(2)}});
                }
            }
        }

        // 3. 3-literal Farkas triples (compact non-CFG relations)
        if (!large_cfg && hss.size() >= 3 && hss.size() <= 5) {
            for (size_t i = 0; i < hss.size(); ++i) {
                for (size_t j = i + 1; j < hss.size(); ++j) {
                    for (size_t k = j + 1; k < hss.size(); ++k) {
                        if (hss[i].is_int == hss[j].is_int && hss[j].is_int == hss[k].is_int) {
                            push_cand({{&hss[i], BigInt(1)}, {&hss[j], BigInt(1)}, {&hss[k], BigInt(1)}});
                        }
                    }
                }
            }
        }

        if (cands.empty()) break;
        std::stable_sort(cands.begin(), cands.end(),
                         [](const FarkasCand& a, const FarkasCand& b) { return a.score < b.score; });

        const size_t max_probes = std::min<size_t>(cands.size(), large_cfg ? 6u : 14u);
        bool round_hit = false;
        for (size_t pi = 0; pi < max_probes; ++pi) {
            if (timeout && timeout->is_termination_requested()) break;
            const FarkasCand& fc = cands[pi];
            std::vector<Term*> trial;
            trial.reserve(out.lits.size());
            trial.push_back(fc.comb_term);
            for (size_t idx = 0; idx < out.lits.size(); ++idx) {
                if (std::find(fc.replaced_idxs.begin(), fc.replaced_idxs.end(), idx) ==
                    fc.replaced_idxs.end()) {
                    trial.push_back(out.lits[idx]);
                }
            }
            PropCheckResult pr = prop.check_rel_transition(
                rel_id, body_lvl, trial, /*use_self_inductive=*/true);
            if (pr.status == LBool::UNSAT) {
                uint32_t n_lvl = (pr.block_level == 0) ? (body_lvl + 1) : pr.block_level;
                if (lvl_at_least(n_lvl, out.block_level) || pr.core_indices.size() < out.lits.size()) {
                    std::vector<Term*> shrunk;
                    shrunk.reserve(pr.core_indices.size());
                    for (size_t ci : pr.core_indices) {
                        if (ci < trial.size()) shrunk.push_back(trial[ci]);
                    }
                    if (!shrunk.empty()) {
                        out.lits = std::move(shrunk);
                        out.block_level = std::max(out.block_level, n_lvl);
                        if (n_lvl == ChcPropSolver::INF_LEVEL) out.block_level = ChcPropSolver::INF_LEVEL;
                        out.improved = true;
                        ++out.farkas_hits;
                        round_hit = true;
                        break;
                    }
                }
            }
        }
        if (!round_hit) break;
    }

    // -----------------------------------------------------------------
    // Phase B: Inductive Bound Weakening (`e <= rhs` -> `e <= rhs'`, rhs' > rhs)
    // Combines landmark thresholds (0, -1, +1) with O(log k) binary search over
    // problem constants for exact state-machine / protocol thresholds!
    // -----------------------------------------------------------------
    std::vector<LinHalfSpace> hss = extract_lin(out.lits);
    const size_t max_weaken_lits = std::min<size_t>(hss.size(), 6u);
    for (size_t wi = 0; wi < max_weaken_lits; ++wi) {
        if (timeout && timeout->is_termination_requested()) break;
        const LinHalfSpace& hs = hss[wi];
        if (!hs.is_int || hs.strict) continue;

        auto try_rhs = [&](const BigInt& nr) -> bool {
            if (timeout && timeout->is_termination_requested()) return false;
            if (nr <= hs.rhs) return false;
            LinHalfSpace mod_hs = hs;
            mod_hs.rhs = nr;
            Term* nt = build_halfspace_term(th, mod_hs);
            if (!nt || nt == out.lits[hs.lit_idx]) return false;

            std::vector<Term*> trial = out.lits;
            trial[hs.lit_idx] = nt;
            PropCheckResult pr = prop.check_rel_transition(
                rel_id, body_lvl, trial, /*use_self_inductive=*/true);
            if (pr.status == LBool::UNSAT) {
                uint32_t n_lvl = (pr.block_level == 0) ? (body_lvl + 1) : pr.block_level;
                if (lvl_at_least(n_lvl, out.block_level)) {
                    out.lits[hs.lit_idx] = nt;
                    if (n_lvl == ChcPropSolver::INF_LEVEL ||
                        (out.block_level != ChcPropSolver::INF_LEVEL && n_lvl > out.block_level)) {
                        out.block_level = n_lvl;
                    }
                    out.improved = true;
                    ++out.weaken_hits;
                    return true;
                }
            }
            return false;
        };

        const BigInt& r0 = hs.rhs;
        bool weakened = false;

        // 1. Fast problem-constant binary-search weakening for single-variable bounds on multi-location CFGs
        //    (Skip on single-relation counter loops like GSpacer 3D benchmarks so constant-drift clusters stay intact!)
        if (large_cfg && problem_consts && !problem_consts->empty() && hs.coeffs.size() == 1) {
            const BigInt& c0 = hs.coeffs.begin()->second;
            if (c0 == BigInt(1)) {
                // `x <= r0` -> weaken upward to `x <= c` for problem constant `c > r0`
                auto it = std::upper_bound(problem_consts->begin(), problem_consts->end(), r0);
                if (it != problem_consts->end()) {
                    size_t lo = static_cast<size_t>(it - problem_consts->begin());
                    size_t hi = std::min<size_t>(problem_consts->size() - 1, lo + 15u);
                    if (try_rhs((*problem_consts)[lo])) {
                        weakened = true;
                        size_t best = lo;
                        size_t l = lo + 1, h = hi;
                        uint32_t bsteps = 0;
                        while (l <= h && bsteps < 4u) {
                            ++bsteps;
                            size_t mid = l + (h - l) / 2;
                            if (try_rhs((*problem_consts)[mid])) {
                                best = mid;
                                l = mid + 1;
                            } else {
                                if (mid == 0) break;
                                h = mid - 1;
                            }
                        }
                        (void)best;
                    }
                }
            } else if (c0 == BigInt(-1)) {
                // `-x <= r0` (i.e. `x >= -r0`) -> weaken `x >= L` downward to `x >= c` (`-x <= -c`)
                BigInt L = -r0;
                auto it = std::lower_bound(problem_consts->begin(), problem_consts->end(), L);
                if (it != problem_consts->begin()) {
                    size_t hi = static_cast<size_t>((it - problem_consts->begin()) - 1);
                    size_t lo = (hi > 15u) ? (hi - 15u) : 0u;
                    // Test nearest constant below L first (e.g. 8656 -> 8641)
                    if (try_rhs(-(*problem_consts)[hi])) {
                        weakened = true;
                        if (hi > lo) {
                            size_t l = lo, h = hi - 1;
                            uint32_t bsteps = 0;
                            while (l <= h && bsteps < 4u) {
                                ++bsteps;
                                size_t mid = l + (h - l) / 2;
                                if (try_rhs(-(*problem_consts)[mid])) {
                                    if (mid == 0) break;
                                    h = mid - 1;
                                } else {
                                    l = mid + 1;
                                }
                            }
                        }
                    }
                }
            }
        }
        if (weakened) continue;

        // 2. General landmark weakening for difference/multi-var expressions & fallback
        std::vector<BigInt> cand_rhss;
        if (r0 < BigInt(-1)) {
            cand_rhss.push_back(BigInt(0));
            cand_rhss.push_back(BigInt(-1));
            BigInt mid = BigInt::smt_div(r0, BigInt(2));
            if (mid > r0 && mid < BigInt(-1)) cand_rhss.push_back(mid);
        } else if (r0 == BigInt(-1)) {
            cand_rhss.push_back(BigInt(0));
        } else if (r0 == BigInt(0)) {
            cand_rhss.push_back(BigInt(1));
        } else if (r0 > BigInt(0) && r0 <= BigInt(8)) {
            cand_rhss.push_back(r0 * BigInt(2));
            cand_rhss.push_back(r0 + BigInt(1));
        }

        for (const BigInt& nr : cand_rhss) {
            if (try_rhs(nr)) break;
        }
    }

    return out;
}

} // namespace helix::chc

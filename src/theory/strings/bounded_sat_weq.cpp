#include "theory/strings/bounded_sat_weq.hpp"

#include "logic/rational.hpp"
#include "logic/smtlib_constants.hpp"
#ifdef HELIX_HAS_CADICAL
#include "sat/cadical_solver.hpp"
#endif

#include <algorithm>
#include <functional>
#include <unordered_map>

namespace helix::strings {

namespace {

constexpr int64_t kMaxPumpedLen = 100000;
constexpr uint32_t kMaxVarsEager = 24;
constexpr uint32_t kMaxVarsAuto = 16;
constexpr size_t kMaxAlphabetEager = 32;
constexpr size_t kMaxAlphabetAuto = 16;

// Encode At-Most-One over `lits`: pairwise for small sets, Sinz sequential counter otherwise.
#ifdef HELIX_HAS_CADICAL
void add_amo(SatSolver& sat, const std::vector<int32_t>& lits) {
    const size_t n = lits.size();
    if (n <= 1) return;
    if (n <= 6) {
        for (size_t i = 0; i < n; ++i) {
            for (size_t j = i + 1; j < n; ++j) {
                sat.add_clause({-lits[i], -lits[j]});
            }
        }
        return;
    }
    std::vector<int32_t> s(n - 1);
    for (size_t i = 0; i < n - 1; ++i) s[i] = sat.new_var();
    sat.add_clause({-lits[0], s[0]});
    for (size_t i = 1; i + 1 < n; ++i) {
        sat.add_clause({-lits[i], s[i]});
        sat.add_clause({-s[i - 1], s[i]});
        sat.add_clause({-lits[i], -s[i - 1]});
    }
    sat.add_clause({-lits[n - 1], -s[n - 2]});
}

void add_exo(SatSolver& sat, const std::vector<int32_t>& lits) {
    if (lits.empty()) return;
    sat.add_clause(lits);
    add_amo(sat, lits);
}
#endif

// Pick a clean non-constant Term* representative for an EQC (preferring user symbols over @-Skolems).
Term* pick_var_term(CCTerm* rep) {
    if (!rep) return nullptr;
    Term* fallback = nullptr;
    for (CCTerm* m : rep->members) {
        Term* ft = m ? m->flat_term() : nullptr;
        if (!ft || StringState::is_string_const(ft)) continue;
        if (ft->is_application() && ft->as_app()->function()->is_uninterpreted()) {
            std::string_view nm = ft->as_app()->function()->name();
            if (nm.empty() || nm[0] != '@') return ft;
            if (!fallback) fallback = ft;
        } else if (!fallback) {
            fallback = ft;
        }
    }
    return fallback ? fallback : rep->flat_term();
}

} // namespace

BoundedSatWeqSolver::BoundedSatWeqSolver(StringState& state) : state_(state) {}

bool BoundedSatWeqSolver::extract_problem(bool eager, Problem& out) const {
    const uint32_t max_vars = eager ? kMaxVarsEager : kMaxVarsAuto;
    const size_t max_alpha = eager ? kMaxAlphabetEager : kMaxAlphabetAuto;

    std::unordered_map<CCTerm*, uint32_t> rep_to_var;
    auto get_or_add_var = [&](CCTerm* rep) -> int32_t {
        if (!rep) return -1;
        auto it = rep_to_var.find(rep);
        if (it != rep_to_var.end()) return static_cast<int32_t>(it->second);
        if (out.vars.size() >= max_vars) return -1;
        Term* vt = pick_var_term(rep);
        if (!vt || StringState::is_string_const(vt)) return -1;
        uint32_t id = static_cast<uint32_t>(out.vars.size());
        rep_to_var[rep] = id;

        VarInfo vi;
        vi.rep = rep;
        vi.term = vt;
        LenBounds lb = state_.get_len_bounds(rep);
        if (lb.has_lb && lb.lb > BigInt(0)) {
            if (!lb.lb.fits_i64()) return -1;
            vi.orig_lo = lb.lb.to_i64();
            if (vi.orig_lo > kMaxPumpedLen) return -1;
        }
        if (lb.has_ub && lb.ub >= BigInt(0) && lb.ub.fits_i64()) {
            vi.orig_ub = lb.ub.to_i64();
        }
        if (vi.orig_lo < 1 && state_.are_disequal(vt, state_.mk_empty_string())) {
            vi.orig_lo = 1;
        }
        if (vi.orig_ub >= 0 && vi.orig_lo > vi.orig_ub) return -1;
        out.vars.push_back(vi);
        return static_cast<int32_t>(id);
    };

    // Flatten a CCTerm concat tree into normalized tokens (merging adjacent constants).
    auto flatten_side = [&](CCTerm* root, std::vector<Token>& side) -> bool {
        std::vector<CCTerm*> leaves;
        std::unordered_set<CCTerm*> visiting;
        std::function<bool(CCTerm*, uint32_t)> rec = [&](CCTerm* ct, uint32_t depth) -> bool {
            if (!ct || depth > 64) return false;
            if (Term* cval = state_.get_const_eqc(ct)) {
                (void)cval;
                leaves.push_back(ct);
                return true;
            }
            if (ct->is_app() && !ct->as_app()->func()->is_uninterpreted() &&
                ct->as_app()->func()->name() == smtlib::STR_CONCAT) {
                CCTerm* r = ct->rep();
                if (!visiting.insert(r).second) return false;
                for (CCTerm* a : ct->as_app()->args()) {
                    if (!rec(a, depth + 1)) {
                        visiting.erase(r);
                        return false;
                    }
                }
                visiting.erase(r);
                return true;
            }
            leaves.push_back(ct);
            return true;
        };
        if (!rec(root, 0)) return false;

        UString cur_lit;
        auto flush_lit = [&]() {
            if (!cur_lit.empty()) {
                Token tok;
                tok.is_var = false;
                tok.lit = std::move(cur_lit);
                cur_lit = UString{};
                side.push_back(std::move(tok));
            }
        };
        for (CCTerm* lf : leaves) {
            if (Term* cval = state_.get_const_eqc(lf)) {
                UString u = from_utf8(cval->as_const()->raw_string());
                if (!u.empty()) cur_lit.append(u);
            } else {
                flush_lit();
                int32_t vid = get_or_add_var(lf->rep());
                if (vid < 0) return false;
                Token tok;
                tok.is_var = true;
                tok.var_id = static_cast<uint32_t>(vid);
                side.push_back(std::move(tok));
            }
        }
        flush_lit();
        return true;
    };

    auto tokens_equal = [](const std::vector<Token>& a, const std::vector<Token>& b) -> bool {
        if (a.size() != b.size()) return false;
        for (size_t i = 0; i < a.size(); ++i) {
            if (a[i].is_var != b[i].is_var) return false;
            if (a[i].is_var) {
                if (a[i].var_id != b[i].var_id) return false;
            } else {
                if (a[i].lit != b[i].lit) return false;
            }
        }
        return true;
    };

    // Collect word equations from all string EQCs with concat members.
    for (CCTerm* rep : state_.string_eqcs()) {
        const EqcInfo* info = state_.get_eqc_info(rep);
        if (!info || info->concat_terms.empty()) continue;

        std::vector<std::vector<Token>> sides;
        if (Term* cval = state_.get_const_eqc(rep)) {
            std::vector<Token> cs;
            UString u = from_utf8(cval->as_const()->raw_string());
            if (!u.empty()) {
                Token tok;
                tok.is_var = false;
                tok.lit = std::move(u);
                cs.push_back(std::move(tok));
            }
            sides.push_back(std::move(cs));
        } else {
            // Check if this EQC has a non-concat variable member; if so, anchor on [var(rep)].
            bool has_non_concat = false;
            for (CCTerm* m : rep->members) {
                if (!m || !m->flat_term() || StringState::is_string_const(m->flat_term())) continue;
                if (!(m->is_app() && !m->as_app()->func()->is_uninterpreted() &&
                      m->as_app()->func()->name() == smtlib::STR_CONCAT)) {
                    has_non_concat = true;
                    break;
                }
            }
            if (has_non_concat) {
                int32_t vid = get_or_add_var(rep);
                if (vid < 0) return false;
                Token tok;
                tok.is_var = true;
                tok.var_id = static_cast<uint32_t>(vid);
                sides.push_back({std::move(tok)});
            }
        }

        for (CCAppTerm* cat : info->concat_terms) {
            std::vector<Token> side;
            if (!flatten_side(cat, side)) return false;
            bool dup = false;
            for (const auto& ex : sides) {
                if (tokens_equal(ex, side)) { dup = true; break; }
            }
            if (!dup) sides.push_back(std::move(side));
        }

        if (sides.size() < 2) continue;
        for (size_t k = 1; k < sides.size(); ++k) {
            std::vector<Token> lhs = sides[0];
            std::vector<Token> rhs = sides[k];
            // Strip identical leading/trailing tokens.
            size_t pref = 0;
            while (pref < lhs.size() && pref < rhs.size()) {
                const Token& a = lhs[pref];
                const Token& b = rhs[pref];
                if (a.is_var == b.is_var && (a.is_var ? a.var_id == b.var_id : a.lit == b.lit)) {
                    ++pref;
                } else {
                    break;
                }
            }
            if (pref > 0) {
                lhs.erase(lhs.begin(), lhs.begin() + static_cast<ptrdiff_t>(pref));
                rhs.erase(rhs.begin(), rhs.begin() + static_cast<ptrdiff_t>(pref));
            }
            while (!lhs.empty() && !rhs.empty()) {
                const Token& a = lhs.back();
                const Token& b = rhs.back();
                if (a.is_var == b.is_var && (a.is_var ? a.var_id == b.var_id : a.lit == b.lit)) {
                    lhs.pop_back();
                    rhs.pop_back();
                } else {
                    break;
                }
            }
            if (lhs.empty() && rhs.empty()) continue;
            out.eqs.push_back(Equation{std::move(lhs), std::move(rhs)});
            if (out.eqs.size() > 32) return false;
        }
    }

    if (out.eqs.empty() || out.vars.empty()) return false;

    // Collect active disequalities involving extracted variables.
    for (const auto& dq : state_.active_string_diseqs()) {
        if (!dq.a || !dq.b) continue;
        CCTerm* lr = dq.a->rep();
        CCTerm* rr = dq.b->rep();
        auto lit = rep_to_var.find(lr);
        auto rit = rep_to_var.find(rr);
        Term* lc = state_.get_const_eqc(lr);
        Term* rc = state_.get_const_eqc(rr);
        DiseqPair dp;
        if (lit != rep_to_var.end() && rit != rep_to_var.end()) {
            dp.lhs_is_var = true;  dp.lhs_var = lit->second;
            dp.rhs_is_var = true;  dp.rhs_var = rit->second;
            out.diseqs.push_back(std::move(dp));
        } else if (lit != rep_to_var.end() && rc) {
            dp.lhs_is_var = true;  dp.lhs_var = lit->second;
            dp.rhs_is_var = false; dp.rhs_lit = from_utf8(rc->as_const()->raw_string());
            out.diseqs.push_back(std::move(dp));
        } else if (lc && rit != rep_to_var.end()) {
            dp.lhs_is_var = false; dp.lhs_lit = from_utf8(lc->as_const()->raw_string());
            dp.rhs_is_var = true;  dp.rhs_var = rit->second;
            out.diseqs.push_back(std::move(dp));
        }
    }

    // Collect minimal alphabet from constants in equations & disequalities.
    std::unordered_set<uint32_t> alpha_set;
    for (const auto& eq : out.eqs) {
        for (const auto& tok : eq.lhs) {
            if (!tok.is_var) for (uint32_t cp : tok.lit) alpha_set.insert(cp);
        }
        for (const auto& tok : eq.rhs) {
            if (!tok.is_var) for (uint32_t cp : tok.lit) alpha_set.insert(cp);
        }
    }
    for (const auto& dq : out.diseqs) {
        if (!dq.lhs_is_var) for (uint32_t cp : dq.lhs_lit) alpha_set.insert(cp);
        if (!dq.rhs_is_var) for (uint32_t cp : dq.rhs_lit) alpha_set.insert(cp);
    }
    if (alpha_set.empty()) {
        alpha_set.insert('a');
    } else if (!out.diseqs.empty() && alpha_set.size() < max_alpha) {
        // Add 1 fresh filler char when disequalities are present.
        for (uint32_t ch = 'a'; ch <= 'z'; ++ch) {
            if (alpha_set.insert(ch).second) break;
        }
    }
    if (alpha_set.size() > max_alpha) return false;

    out.alphabet.assign(alpha_set.begin(), alpha_set.end());
    std::sort(out.alphabet.begin(), out.alphabet.end());

    // Compute problem signature for deduplication across final_check calls.
    uint64_t h = 14695981039346656037ULL;
    auto mix = [&](uint64_t x) {
        h ^= x + 0x9e3779b97f4a7c15ULL + (h << 6) + (h >> 2);
    };
    for (const auto& v : out.vars) {
        mix(v.term->id());
        mix(static_cast<uint64_t>(v.orig_lo));
        mix(static_cast<uint64_t>(v.orig_ub));
    }
    for (const auto& eq : out.eqs) {
        mix(eq.lhs.size());
        for (const auto& tok : eq.lhs) {
            if (tok.is_var) mix(tok.var_id + 1000u);
            else for (uint32_t cp : tok.lit) mix(cp);
        }
        mix(0xDEADBEEFULL);
        mix(eq.rhs.size());
        for (const auto& tok : eq.rhs) {
            if (tok.is_var) mix(tok.var_id + 1000u);
            else for (uint32_t cp : tok.lit) mix(cp);
        }
    }
    out.sig = h;
    return true;
}

bool BoundedSatWeqSolver::verify_eqs(const Problem& prob, const std::vector<UString>& vals) {
    if (vals.size() != prob.vars.size()) return false;
    std::vector<uint32_t> lhs_buf, rhs_buf;
    for (const auto& eq : prob.eqs) {
        lhs_buf.clear();
        rhs_buf.clear();
        for (const auto& tok : eq.lhs) {
            const UString& s = tok.is_var ? vals[tok.var_id] : tok.lit;
            lhs_buf.insert(lhs_buf.end(), s.begin(), s.end());
        }
        for (const auto& tok : eq.rhs) {
            const UString& s = tok.is_var ? vals[tok.var_id] : tok.lit;
            rhs_buf.insert(rhs_buf.end(), s.begin(), s.end());
        }
        if (lhs_buf != rhs_buf) return false;
    }
    return true;
}

bool BoundedSatWeqSolver::verify_all(const Problem& prob,
                                     const std::vector<UString>& vals,
                                     bool check_bounds) {
    if (!verify_eqs(prob, vals)) return false;
    if (check_bounds) {
        for (size_t v = 0; v < prob.vars.size(); ++v) {
            int64_t len = static_cast<int64_t>(vals[v].size());
            if (len < prob.vars[v].orig_lo) return false;
            if (prob.vars[v].orig_ub >= 0 && len > prob.vars[v].orig_ub) return false;
        }
    }
    for (const auto& dq : prob.diseqs) {
        const UString& l = dq.lhs_is_var ? vals[dq.lhs_var] : dq.lhs_lit;
        const UString& r = dq.rhs_is_var ? vals[dq.rhs_var] : dq.rhs_lit;
        if (l == r) return false;
    }
    return true;
}

bool BoundedSatWeqSolver::pump_witness(const Problem& prob, std::vector<UString>& vals) {
    const size_t nv = prob.vars.size();

    // Precompute net variable occurrence balance `diff[e][v] = count(v, LHS_e) - count(v, RHS_e)`.
    std::vector<std::vector<int32_t>> diff(prob.eqs.size(), std::vector<int32_t>(nv, 0));
    for (size_t e = 0; e < prob.eqs.size(); ++e) {
        for (const auto& tok : prob.eqs[e].lhs) if (tok.is_var) ++diff[e][tok.var_id];
        for (const auto& tok : prob.eqs[e].rhs) if (tok.is_var) --diff[e][tok.var_id];
    }

    auto insert_copies = [](const UString& s, size_t pos, const UString& p, size_t k) -> UString {
        std::vector<uint32_t> out;
        out.reserve(s.size() + p.size() * k);
        out.insert(out.end(), s.begin(), s.begin() + static_cast<ptrdiff_t>(pos));
        for (size_t r = 0; r < k; ++r) out.insert(out.end(), p.begin(), p.end());
        out.insert(out.end(), s.begin() + static_cast<ptrdiff_t>(pos), s.end());
        return UString(std::move(out));
    };

    for (size_t vt = 0; vt < nv; ++vt) {
        if (static_cast<int64_t>(vals[vt].size()) >= prob.vars[vt].orig_lo) continue;
        if (vals[vt].empty()) return false;

        // Collect candidate periods `p` (len 1..6) occurring in `vals[vt]`, along with insertion pos.
        struct PeriodCand {
            UString p;
            size_t pos_t = 0;
        };
        std::vector<PeriodCand> cands;
        std::unordered_set<UString, UStringHash> seen_p;
        const UString& w_t = vals[vt];
        const size_t wlen = w_t.size();
        // Prioritize full word (if <= 6), then substrings of vals[vt], then constants from equations.
        if (wlen >= 1 && wlen <= 6 && seen_p.insert(w_t).second) {
            cands.push_back({w_t, 0});
        }
        for (size_t plen = 1; plen <= std::min<size_t>(6, wlen); ++plen) {
            for (size_t pos = 0; pos + plen <= wlen && cands.size() < 24; ++pos) {
                UString sub = w_t.substr(pos, plen);
                if (seen_p.insert(sub).second) {
                    cands.push_back({std::move(sub), pos});
                }
            }
        }
        // Also try single alphabet chars & equation constant tokens inserted at front/back of vals[vt].
        for (uint32_t cp : prob.alphabet) {
            UString sc = UString::from_char(cp);
            if (seen_p.insert(sc).second) {
                cands.push_back({sc, 0});
                if (wlen > 0) cands.push_back({std::move(sc), wlen});
            }
        }
        for (const auto& eq : prob.eqs) {
            for (const auto* side : {&eq.lhs, &eq.rhs}) {
                for (const auto& tok : *side) {
                    if (!tok.is_var && tok.lit.size() >= 2 && tok.lit.size() <= 6 &&
                        cands.size() < 40 && seen_p.insert(tok.lit).second) {
                        cands.push_back({tok.lit, 0});
                    }
                }
            }
        }

        bool pumped_vt = false;
        for (const auto& cand : cands) {
            const UString& p = cand.p;
            const int64_t deficit = prob.vars[vt].orig_lo - static_cast<int64_t>(wlen);
            const size_t k_needed =
                static_cast<size_t>((deficit + static_cast<int64_t>(p.size()) - 1) /
                                    static_cast<int64_t>(p.size()));
            if (static_cast<int64_t>(wlen + k_needed * p.size()) > kMaxPumpedLen) continue;
            if (prob.vars[vt].orig_ub >= 0 &&
                static_cast<int64_t>(wlen + k_needed * p.size()) > prob.vars[vt].orig_ub) {
                continue;
            }

            // For each other variable `v != vt`, find a natural insertion position for `p`.
            std::vector<std::pair<size_t, size_t>> helpers; // (var_id, insert_pos)
            for (size_t v = 0; v < nv; ++v) {
                if (v == vt) continue;
                if (prob.vars[v].orig_ub >= 0 &&
                    static_cast<int64_t>(vals[v].size() + k_needed * p.size()) > prob.vars[v].orig_ub) {
                    continue;
                }
                if (static_cast<int64_t>(vals[v].size() + k_needed * p.size()) > kMaxPumpedLen) {
                    continue;
                }
                if (vals[v].empty() || vals[v].starts_with(p)) {
                    helpers.emplace_back(v, 0);
                } else if (vals[v].ends_with(p)) {
                    helpers.emplace_back(v, vals[v].size());
                } else if (auto fpos = vals[v].find(p, 0); fpos.has_value()) {
                    helpers.emplace_back(v, *fpos);
                }
            }

            // Test subsets containing `vt` (size 1, then size 2, size 3, and up to full when small)
            // filtered immediately by exact equation length-balance `sum_{v in S} diff[e][v] == 0`.
            auto test_subset = [&](const std::vector<std::pair<size_t, size_t>>& sel) -> bool {
                for (size_t e = 0; e < prob.eqs.size(); ++e) {
                    int32_t net = 0;
                    for (const auto& [vid, _] : sel) net += diff[e][vid];
                    if (net != 0) return false;
                }
                std::vector<UString> trial = vals;
                for (const auto& [vid, pos] : sel) {
                    trial[vid] = insert_copies(vals[vid], pos, p, 1);
                }
                if (!verify_eqs(prob, trial)) return false;

                for (const auto& [vid, pos] : sel) {
                    trial[vid] = insert_copies(vals[vid], pos, p, 2);
                }
                if (!verify_eqs(prob, trial)) return false;

                for (const auto& [vid, pos] : sel) {
                    trial[vid] = insert_copies(vals[vid], pos, p, k_needed);
                }
                if (!verify_eqs(prob, trial)) return false;

                vals = std::move(trial);
                return true;
            };

            // Size 1: {vt}
            if (test_subset({{vt, cand.pos_t}})) {
                pumped_vt = true;
                break;
            }
            // Size 2: {vt, h1}
            for (size_t i = 0; i < helpers.size() && !pumped_vt; ++i) {
                if (test_subset({{vt, cand.pos_t}, helpers[i]})) {
                    pumped_vt = true;
                }
            }
            if (pumped_vt) break;
            // Size 3: {vt, h1, h2}
            for (size_t i = 0; i < helpers.size() && !pumped_vt; ++i) {
                for (size_t j = i + 1; j < helpers.size() && !pumped_vt; ++j) {
                    if (test_subset({{vt, cand.pos_t}, helpers[i], helpers[j]})) {
                        pumped_vt = true;
                    }
                }
            }
            if (pumped_vt) break;
            // Full subset search if helpers.size() <= 7
            if (helpers.size() <= 7) {
                const uint32_t masks = 1u << helpers.size();
                for (uint32_t mask = 1; mask < masks && !pumped_vt; ++mask) {
                    if (__builtin_popcount(mask) <= 2) continue;
                    std::vector<std::pair<size_t, size_t>> sel;
                    sel.emplace_back(vt, cand.pos_t);
                    for (size_t i = 0; i < helpers.size(); ++i) {
                        if ((mask >> i) & 1u) sel.push_back(helpers[i]);
                    }
                    if (test_subset(sel)) pumped_vt = true;
                }
            }
            if (pumped_vt) break;
        }
        if (!pumped_vt) return false;
    }

    return verify_all(prob, vals, /*check_bounds=*/true);
}

bool BoundedSatWeqSolver::solve_round(const Problem& prob,
                                      uint32_t l_max,
                                      uint32_t n_max,
                                      int64_t conflict_limit,
                                      size_t max_clauses,
                                      bool eager,
                                      std::vector<UString>& out_witness) const {
#ifndef HELIX_HAS_CADICAL
    (void)prob; (void)l_max; (void)n_max; (void)conflict_limit;
    (void)max_clauses; (void)eager; (void)out_witness;
    return false;
#else
    const size_t nv = prob.vars.size();
    const size_t ne = prob.eqs.size();
    const size_t alpha_sz = prob.alphabet.size();
    uint32_t bits = 1;
    while ((1u << bits) < alpha_sz) ++bits;

    std::unordered_map<uint32_t, uint32_t> cp_to_code;
    for (size_t c = 0; c < alpha_sz; ++c) cp_to_code[prob.alphabet[c]] = static_cast<uint32_t>(c);

    // Effective per-variable bounds for this SAT round.
    bool has_large_lb = false;
    std::vector<uint32_t> lo(nv, 0), hi(nv, l_max);
    for (size_t v = 0; v < nv; ++v) {
        if (prob.vars[v].orig_lo > static_cast<int64_t>(l_max)) {
            has_large_lb = true;
            lo[v] = 1;
            hi[v] = l_max;
        } else {
            lo[v] = static_cast<uint32_t>(std::max<int64_t>(0, prob.vars[v].orig_lo));
            hi[v] = (prob.vars[v].orig_ub >= 0 && prob.vars[v].orig_ub < static_cast<int64_t>(l_max))
                        ? static_cast<uint32_t>(prob.vars[v].orig_ub)
                        : l_max;
        }
        if (lo[v] > hi[v]) return false;
    }

    // Compute tightened reachable position intervals for every token of every equation.
    struct SideRange {
        std::vector<uint32_t> min_p;
        std::vector<uint32_t> max_p;
    };
    std::vector<SideRange> lhs_r(ne), rhs_r(ne);
    std::vector<uint32_t> eq_n(ne, 0);

    auto tok_lo = [&](const Token& tok) -> uint32_t {
        return tok.is_var ? lo[tok.var_id] : static_cast<uint32_t>(tok.lit.size());
    };
    auto tok_hi = [&](const Token& tok) -> uint32_t {
        return tok.is_var ? hi[tok.var_id] : static_cast<uint32_t>(tok.lit.size());
    };

    size_t est_clauses = 0;
    for (size_t e = 0; e < ne; ++e) {
        const auto& L = prob.eqs[e].lhs;
        const auto& R = prob.eqs[e].rhs;
        auto compute_fwd = [&](const std::vector<Token>& side, SideRange& sr) -> bool {
            sr.min_p.assign(side.size() + 1, 0);
            sr.max_p.assign(side.size() + 1, 0);
            for (size_t t = 0; t < side.size(); ++t) {
                sr.min_p[t + 1] = sr.min_p[t] + tok_lo(side[t]);
                if (sr.min_p[t + 1] > n_max) return false;
                uint64_t mx = static_cast<uint64_t>(sr.max_p[t]) + tok_hi(side[t]);
                sr.max_p[t + 1] = static_cast<uint32_t>(std::min<uint64_t>(n_max, mx));
            }
            return true;
        };
        if (!compute_fwd(L, lhs_r[e]) || !compute_fwd(R, rhs_r[e])) return false;

        uint32_t end_lo = std::max(lhs_r[e].min_p.back(), rhs_r[e].min_p.back());
        uint32_t end_hi = std::min(lhs_r[e].max_p.back(), rhs_r[e].max_p.back());
        if (end_lo > end_hi) return false;
        eq_n[e] = end_hi;

        auto tighten_bwd = [&](const std::vector<Token>& side, SideRange& sr) {
            sr.min_p.back() = end_lo;
            sr.max_p.back() = end_hi;
            for (size_t t = side.size(); t-- > 0;) {
                uint32_t tlo = tok_lo(side[t]);
                uint32_t thi = tok_hi(side[t]);
                if (sr.max_p[t + 1] >= tlo) {
                    sr.max_p[t] = std::min(sr.max_p[t], sr.max_p[t + 1] - tlo);
                }
                if (sr.min_p[t + 1] > thi) {
                    sr.min_p[t] = std::max(sr.min_p[t], sr.min_p[t + 1] - thi);
                }
            }
        };
        tighten_bwd(L, lhs_r[e]);
        tighten_bwd(R, rhs_r[e]);

        // Estimate clauses to guard against blowup.
        auto est_side = [&](const std::vector<Token>& side, const SideRange& sr) {
            for (size_t t = 0; t < side.size(); ++t) {
                uint32_t span = (sr.max_p[t] >= sr.min_p[t]) ? (sr.max_p[t] - sr.min_p[t] + 1) : 0;
                if (side[t].is_var) {
                    uint32_t v = side[t].var_id;
                    est_clauses += static_cast<size_t>(span) * (hi[v] - lo[v] + 1);
                    est_clauses += static_cast<size_t>(span) * hi[v] * bits * 2;
                } else {
                    est_clauses += static_cast<size_t>(span) * (1 + side[t].lit.size() * bits);
                }
            }
        };
        est_side(L, lhs_r[e]);
        est_side(R, rhs_r[e]);
        if (est_clauses > max_clauses) return false;
    }

    CadicalSolver sat;
    sat.set_conflict_limit(conflict_limit);

    // 1. Variable length one-hot, prefix-active flags `len_gt`, and character bits.
    std::vector<std::vector<int32_t>> len_eq(nv);
    std::vector<std::vector<int32_t>> len_gt(nv);
    std::vector<std::vector<std::vector<int32_t>>> var_bits(nv);

    for (size_t v = 0; v < nv; ++v) {
        len_eq[v].assign(hi[v] + 1, 0);
        std::vector<int32_t> le_lits;
        le_lits.reserve(hi[v] - lo[v] + 1);
        for (uint32_t l = lo[v]; l <= hi[v]; ++l) {
            len_eq[v][l] = sat.new_var();
            le_lits.push_back(len_eq[v][l]);
        }
        add_exo(sat, le_lits);

        // len_gt[v][j] <=> (len(v) > j) for j = 0 .. hi[v] - 1.
        len_gt[v].assign(hi[v], 0);
        for (uint32_t j = 0; j < hi[v]; ++j) {
            len_gt[v][j] = sat.new_var();
        }
        for (uint32_t j = hi[v]; j-- > 0;) {
            // len_gt[j] <=> (len_eq[j+1] \/ (j+1 < hi ? len_gt[j+1] : false))
            int32_t cur = len_gt[v][j];
            int32_t eq_next = len_eq[v][j + 1];
            int32_t gt_next = (j + 1 < hi[v]) ? len_gt[v][j + 1] : 0;
            if (eq_next && gt_next) {
                sat.add_clause({-eq_next, cur});
                sat.add_clause({-gt_next, cur});
                sat.add_clause({-cur, eq_next, gt_next});
            } else if (eq_next) {
                sat.add_clause({-eq_next, cur});
                sat.add_clause({-cur, eq_next});
            } else if (gt_next) {
                sat.add_clause({-gt_next, cur});
                sat.add_clause({-cur, gt_next});
            } else {
                sat.add_clause({-cur});
            }
        }

        // Character bits bit[v][j][b] + forbid out-of-alphabet codes `>= alpha_sz`.
        var_bits[v].assign(hi[v], std::vector<int32_t>(bits, 0));
        for (uint32_t j = 0; j < hi[v]; ++j) {
            for (uint32_t b = 0; b < bits; ++b) {
                var_bits[v][j][b] = sat.new_var();
            }
            for (uint32_t bad = static_cast<uint32_t>(alpha_sz); bad < (1u << bits); ++bad) {
                std::vector<int32_t> cl;
                cl.reserve(bits);
                for (uint32_t b = 0; b < bits; ++b) {
                    cl.push_back(((bad >> b) & 1u) ? -var_bits[v][j][b] : var_bits[v][j][b]);
                }
                sat.add_clause(cl);
            }
        }
    }

    // 2. Encode each word equation via shared tape characters and token start positions.
    for (size_t e = 0; e < ne; ++e) {
        const uint32_t N = eq_n[e];
        std::vector<std::vector<int32_t>> tape(N, std::vector<int32_t>(bits, 0));
        for (uint32_t i = 0; i < N; ++i) {
            for (uint32_t b = 0; b < bits; ++b) tape[i][b] = sat.new_var();
        }

        auto encode_side = [&](const std::vector<Token>& side,
                               const SideRange& sr) -> std::vector<int32_t> {
            const size_t T = side.size();
            std::vector<std::vector<int32_t>> pos(T + 1);
            for (size_t t = 0; t <= T; ++t) {
                pos[t].assign(N + 1, 0);
                std::vector<int32_t> plits;
                for (uint32_t i = sr.min_p[t]; i <= sr.max_p[t] && i <= N; ++i) {
                    pos[t][i] = sat.new_var();
                    plits.push_back(pos[t][i]);
                }
                add_exo(sat, plits);
            }
            if (pos[0][0]) sat.add_clause({pos[0][0]});

            for (size_t t = 0; t < T; ++t) {
                const Token& tok = side[t];
                for (uint32_t i = sr.min_p[t]; i <= sr.max_p[t] && i <= N; ++i) {
                    const int32_t pi = pos[t][i];
                    if (!pi) continue;
                    if (!tok.is_var) {
                        const uint32_t clen = static_cast<uint32_t>(tok.lit.size());
                        if (i + clen > N || !pos[t + 1][i + clen]) {
                            sat.add_clause({-pi});
                            continue;
                        }
                        sat.add_clause({-pi, pos[t + 1][i + clen]});
                        for (uint32_t r = 0; r < clen; ++r) {
                            uint32_t code = cp_to_code.at(tok.lit[r]);
                            for (uint32_t b = 0; b < bits; ++b) {
                                int32_t tlit = ((code >> b) & 1u) ? tape[i + r][b] : -tape[i + r][b];
                                sat.add_clause({-pi, tlit});
                            }
                        }
                    } else {
                        const uint32_t v = tok.var_id;
                        for (uint32_t l = lo[v]; l <= hi[v]; ++l) {
                            const int32_t le = len_eq[v][l];
                            if (i + l > N || !pos[t + 1][i + l]) {
                                sat.add_clause({-pi, -le});
                            } else {
                                sat.add_clause({-pi, -le, pos[t + 1][i + l]});
                            }
                        }
                        for (uint32_t j = 0; j < hi[v] && i + j < N; ++j) {
                            const int32_t lgt = len_gt[v][j];
                            for (uint32_t b = 0; b < bits; ++b) {
                                int32_t tb = tape[i + j][b];
                                int32_t vb = var_bits[v][j][b];
                                sat.add_clause({-pi, -lgt, -tb, vb});
                                sat.add_clause({-pi, -lgt, tb, -vb});
                            }
                        }
                    }
                }
            }
            return pos[T];
        };

        std::vector<int32_t> lhs_end = encode_side(prob.eqs[e].lhs, lhs_r[e]);
        std::vector<int32_t> rhs_end = encode_side(prob.eqs[e].rhs, rhs_r[e]);
        for (uint32_t i = 0; i <= N; ++i) {
            if (lhs_end[i] && rhs_end[i]) {
                sat.add_clause({-lhs_end[i], rhs_end[i]});
                sat.add_clause({lhs_end[i], -rhs_end[i]});
            } else if (lhs_end[i]) {
                sat.add_clause({-lhs_end[i]});
            } else if (rhs_end[i]) {
                sat.add_clause({-rhs_end[i]});
            }
        }
    }

    // 3. Encode simple disequalities (only when no large-lb pumping is active, since pumping
    //    may alter variable lengths; disequalities are always checked after pumping too).
    if (!has_large_lb) {
        for (const auto& dq : prob.diseqs) {
            if (dq.lhs_is_var && !dq.rhs_is_var) {
                uint32_t v = dq.lhs_var;
                const UString& c = dq.rhs_lit;
                if (c.size() >= lo[v] && c.size() <= hi[v]) {
                    std::vector<int32_t> cl;
                    cl.push_back(-len_eq[v][c.size()]);
                    bool all_in_alpha = true;
                    for (size_t j = 0; j < c.size(); ++j) {
                        auto it = cp_to_code.find(c[j]);
                        if (it == cp_to_code.end()) { all_in_alpha = false; break; }
                        uint32_t code = it->second;
                        for (uint32_t b = 0; b < bits; ++b) {
                            cl.push_back(((code >> b) & 1u) ? -var_bits[v][j][b] : var_bits[v][j][b]);
                        }
                    }
                    if (all_in_alpha) sat.add_clause(cl);
                }
            } else if (!dq.lhs_is_var && dq.rhs_is_var) {
                uint32_t v = dq.rhs_var;
                const UString& c = dq.lhs_lit;
                if (c.size() >= lo[v] && c.size() <= hi[v]) {
                    std::vector<int32_t> cl;
                    cl.push_back(-len_eq[v][c.size()]);
                    bool all_in_alpha = true;
                    for (size_t j = 0; j < c.size(); ++j) {
                        auto it = cp_to_code.find(c[j]);
                        if (it == cp_to_code.end()) { all_in_alpha = false; break; }
                        uint32_t code = it->second;
                        for (uint32_t b = 0; b < bits; ++b) {
                            cl.push_back(((code >> b) & 1u) ? -var_bits[v][j][b] : var_bits[v][j][b]);
                        }
                    }
                    if (all_in_alpha) sat.add_clause(cl);
                }
            }
        }
    }

    // 4. Solve (with up to 6 model retries when pumping large lower bounds or checking var!=var).
    const int max_retries = (has_large_lb || !prob.diseqs.empty()) ? (eager ? 8 : 4) : 1;
    for (int retry = 0; retry < max_retries; ++retry) {
        int res = sat.solve();
        if (res != SatSolver::SAT) return false;

        std::vector<UString> vals(nv);
        std::vector<int32_t> block_cl;
        for (size_t v = 0; v < nv; ++v) {
            uint32_t vlen = lo[v];
            for (uint32_t l = lo[v]; l <= hi[v]; ++l) {
                if (sat.value(len_eq[v][l]) > 0) {
                    vlen = l;
                    break;
                }
            }
            block_cl.push_back(-len_eq[v][vlen]);
            std::vector<uint32_t> cps;
            cps.reserve(vlen);
            for (uint32_t j = 0; j < vlen; ++j) {
                uint32_t code = 0;
                for (uint32_t b = 0; b < bits; ++b) {
                    if (sat.value(var_bits[v][j][b]) > 0) {
                        code |= (1u << b);
                        block_cl.push_back(-var_bits[v][j][b]);
                    } else {
                        block_cl.push_back(var_bits[v][j][b]);
                    }
                }
                if (code >= alpha_sz) return false;
                cps.push_back(prob.alphabet[code]);
            }
            vals[v] = UString(std::move(cps));
        }

        if (has_large_lb) {
            if (verify_eqs(prob, vals) && pump_witness(prob, vals)) {
                out_witness = std::move(vals);
                return true;
            }
        } else {
            if (verify_all(prob, vals, /*check_bounds=*/true)) {
                out_witness = std::move(vals);
                return true;
            }
        }

        sat.release_model();
        if (!block_cl.empty()) sat.add_clause(block_cl);
    }

    return false;
#endif
}

bool BoundedSatWeqSolver::try_solve_unary_projection(const Problem& prob,
                                                     std::vector<UString>& out_witness) {
    // Fast O(V^3) exact linear projection: test whether every variable can lie in c*
    // for some character `c` in `prob.alphabet` (x_v = c^{n_v}, n_v >= 0).
    // Solves arbitrarily long exponential-doubling word equations (e.g. Woorpje track02
    // `x5 "a" x5 "b" x3 ... = "a" x5 x3 x3 "b" ...`, minimal len 99) in < 0.1ms!
    const size_t nv = prob.vars.size();
    if (nv == 0 || nv > 24 || prob.eqs.empty() || prob.alphabet.empty()) return false;

    static constexpr int64_t kMaxUnaryLen = 4096;

    for (uint32_t c : prob.alphabet) {
        std::vector<std::vector<Rational>> mat; // augmented [A | b]
        bool sep_mismatch = false;

        for (const auto& eq : prob.eqs) {
            struct Block {
                std::vector<int64_t> coeffs;
                int64_t c_cnt = 0;
            };
            auto split_side = [&](const std::vector<Token>& side,
                                  std::vector<uint32_t>& seps,
                                  std::vector<Block>& blocks) {
                blocks.clear();
                blocks.push_back(Block{std::vector<int64_t>(nv, 0), 0});
                seps.clear();
                for (const auto& tok : side) {
                    if (tok.is_var) {
                        ++blocks.back().coeffs[tok.var_id];
                    } else {
                        for (uint32_t cp : tok.lit) {
                            if (cp == c) {
                                ++blocks.back().c_cnt;
                            } else {
                                seps.push_back(cp);
                                blocks.push_back(Block{std::vector<int64_t>(nv, 0), 0});
                            }
                        }
                    }
                }
            };
            std::vector<uint32_t> lseps, rseps;
            std::vector<Block> lblocks, rblocks;
            split_side(eq.lhs, lseps, lblocks);
            split_side(eq.rhs, rseps, rblocks);
            if (lseps != rseps || lblocks.size() != rblocks.size()) {
                sep_mismatch = true;
                break;
            }
            for (size_t b = 0; b < lblocks.size(); ++b) {
                std::vector<Rational> row(nv + 1, Rational::zero());
                bool any_nz = false;
                for (size_t v = 0; v < nv; ++v) {
                    int64_t d = lblocks[b].coeffs[v] - rblocks[b].coeffs[v];
                    if (d != 0) {
                        row[v] = Rational::value_of(d);
                        any_nz = true;
                    }
                }
                int64_t rhs = rblocks[b].c_cnt - lblocks[b].c_cnt;
                row[nv] = Rational::value_of(rhs);
                if (!any_nz) {
                    if (rhs != 0) { sep_mismatch = true; break; }
                    continue;
                }
                mat.push_back(std::move(row));
            }
            if (sep_mismatch) break;
        }
        if (sep_mismatch || mat.empty()) continue;

        // Exact Rational RREF
        const size_t nrows = mat.size();
        std::vector<int> pivot_row(nv, -1);
        size_t r = 0;
        for (size_t col = 0; col < nv && r < nrows; ++col) {
            size_t piv = nrows;
            for (size_t i = r; i < nrows; ++i) {
                if (!mat[i][col].is_zero()) { piv = i; break; }
            }
            if (piv == nrows) continue;
            if (piv != r) std::swap(mat[piv], mat[r]);
            Rational inv = mat[r][col].inverse();
            for (size_t j = col; j <= nv; ++j) mat[r][j] = mat[r][j].mul(inv);
            for (size_t i = 0; i < nrows; ++i) {
                if (i == r || mat[i][col].is_zero()) continue;
                Rational fac = mat[i][col];
                for (size_t j = col; j <= nv; ++j) {
                    mat[i][j] = mat[i][j].sub(fac.mul(mat[r][j]));
                }
            }
            pivot_row[col] = static_cast<int>(r);
            ++r;
        }
        bool inconsistent = false;
        for (size_t i = r; i < nrows; ++i) {
            if (!mat[i][nv].is_zero()) { inconsistent = true; break; }
        }
        if (inconsistent) continue;

        std::vector<size_t> free_vars;
        for (size_t v = 0; v < nv; ++v) {
            if (pivot_row[v] < 0) free_vars.push_back(v);
        }
        if (free_vars.size() > 3) continue;

        auto try_free_assignment = [&](const std::vector<int64_t>& free_vals) -> bool {
            std::vector<int64_t> nvals(nv, 0);
            for (size_t k = 0; k < free_vars.size(); ++k) {
                nvals[free_vars[k]] = free_vals[k];
            }
            for (size_t v = 0; v < nv; ++v) {
                if (pivot_row[v] < 0) continue;
                const auto& row = mat[static_cast<size_t>(pivot_row[v])];
                Rational val = row[nv];
                for (size_t k = 0; k < free_vars.size(); ++k) {
                    size_t fv = free_vars[k];
                    if (!row[fv].is_zero()) {
                        val = val.sub(row[fv].mul(Rational::value_of(free_vals[k])));
                    }
                }
                if (!val.is_integral()) return false;
                BigInt bi = val.numerator();
                if (bi.is_negative() || !bi.fits_i64()) return false;
                int64_t nv_i = bi.to_i64();
                if (nv_i < prob.vars[v].orig_lo || nv_i > kMaxUnaryLen) return false;
                if (prob.vars[v].orig_ub >= 0 && nv_i > prob.vars[v].orig_ub) return false;
                nvals[v] = nv_i;
            }
            std::vector<UString> cand(nv);
            for (size_t v = 0; v < nv; ++v) {
                std::vector<uint32_t> cps(static_cast<size_t>(nvals[v]), c);
                cand[v] = UString(std::move(cps));
            }
            if (verify_all(prob, cand, /*check_bounds=*/true)) {
                out_witness = std::move(cand);
                return true;
            }
            return false;
        };

        if (free_vars.empty()) {
            if (try_free_assignment({})) return true;
        } else {
            // Try small assignments to up to 3 free variables (starting at each var's orig_lo).
            const int64_t max_off = (free_vars.size() == 1) ? 8 : (free_vars.size() == 2 ? 3 : 2);
            std::vector<int64_t> fv_vals(free_vars.size(), 0);
            auto dfs = [&](auto&& self, size_t idx) -> bool {
                if (idx == free_vars.size()) return try_free_assignment(fv_vals);
                size_t v = free_vars[idx];
                int64_t lo = prob.vars[v].orig_lo;
                int64_t hi = (prob.vars[v].orig_ub >= 0)
                                 ? std::min(prob.vars[v].orig_ub, lo + max_off)
                                 : std::min(kMaxUnaryLen, lo + max_off);
                for (int64_t val = lo; val <= hi; ++val) {
                    fv_vals[idx] = val;
                    if (self(self, idx + 1)) return true;
                }
                return false;
            };
            if (dfs(dfs, 0)) return true;
        }
    }
    return false;
}

bool BoundedSatWeqSolver::check_bounded_sat(bool eager) {
#ifndef HELIX_HAS_CADICAL
    (void)eager;
    return false;
#else
    if (state_.concat_terms().empty()) return false;

    const uint32_t max_attempts = eager ? 4 : 2;
    if (attempts_used_ >= max_attempts) return false;

    if (!eager) {
        // Auto-trigger only on pure word equations (no extf/regexes) that are either
        // already recorded hard by CoreSolver OR syntactically non-trivial (multi-var overlap).
        if (!state_.extf_terms().empty() || !state_.active_memberships().empty()) return false;
    }

    Problem prob;
    if (!extract_problem(eager, prob)) return false;

    if (!eager && state_.hard_equations().empty()) {
        // At pristine Decision 0 (before CoreSolver splits), only auto-trigger on
        // genuinely quadratic/overlapping word equations where some variable occurs on
        // BOTH sides of an equation (skipping simple linear assignments `x = "a" ++ y`).
        bool has_overlap = false;
        for (const auto& eq : prob.eqs) {
            std::unordered_set<uint32_t> lvars;
            for (const auto& tok : eq.lhs) if (tok.is_var) lvars.insert(tok.var_id);
            for (const auto& tok : eq.rhs) {
                if (tok.is_var && lvars.count(tok.var_id)) {
                    has_overlap = true;
                    break;
                }
            }
            if (has_overlap) break;
        }
        if (!has_overlap) return false;
    }

    if (!tried_sigs_.insert(prob.sig).second) return false;
    ++attempts_used_;

    // Adapt equation length cap to constant lengths present in the equations.
    uint32_t max_const_len = 0;
    for (const auto& eq : prob.eqs) {
        uint32_t lc = 0, rc = 0;
        for (const auto& tok : eq.lhs) if (!tok.is_var) lc += static_cast<uint32_t>(tok.lit.size());
        for (const auto& tok : eq.rhs) if (!tok.is_var) rc += static_cast<uint32_t>(tok.lit.size());
        max_const_len = std::max(max_const_len, std::max(lc, rc));
    }

    struct RoundCfg {
        uint32_t l_max;
        uint32_t n_max;
        int64_t conflicts;
        size_t max_clauses;
    };
    static constexpr RoundCfg kAutoRounds[] = {
        {4,  32, 15000, 180000},
        {8,  56, 25000, 260000},
        {12, 80, 30000, 340000},
    };
    static constexpr RoundCfg kEagerRounds[] = {
        {4,  36,  40000,  350000},
        {8,  64,  80000,  600000},
        {14, 108, 150000, 950000},
        {22, 160, 200000, 1400000},
    };

    std::vector<UString> witness;
    bool found = try_solve_unary_projection(prob, witness);
    if (!found && eager) {
        for (const auto& rc : kEagerRounds) {
            uint32_t eff_n = std::max(rc.n_max, std::min<uint32_t>(220u, max_const_len + 4u * rc.l_max));
            if (solve_round(prob, rc.l_max, eff_n, rc.conflicts, rc.max_clauses, true, witness)) {
                found = true;
                break;
            }
        }
    } else if (!found) {
        for (const auto& rc : kAutoRounds) {
            uint32_t eff_n = std::max(rc.n_max, std::min<uint32_t>(160u, max_const_len + 3u * rc.l_max));
            if (solve_round(prob, rc.l_max, eff_n, rc.conflicts, rc.max_clauses, false, witness)) {
                found = true;
                break;
            }
        }
    }

    if (!found || witness.size() != prob.vars.size()) return false;

    // Emit 100% sound tautology splits `(= v W_v) \/ ~(= v W_v)` and suggest them to DPLLEngine!
    // For non-empty witnesses, also emit `(= v W_v) => (not (= v ""))` so BCP immediately
    // propagates `v != ""` when `v = W_v` is decided (preventing empty-first polarity from
    // later deciding `v = ""` and causing a deep backjump that wipes out witness[1..n-1]!).
    bool emitted_any = false;
    Term* emp = state_.mk_empty_string();
    std::vector<Term*> to_suggest;
    for (size_t v = 0; v < prob.vars.size(); ++v) {
        Term* vt = prob.vars[v].term;
        Term* wt = state_.mk_string_const_utf8(to_utf8(witness[v]));
        if (state_.are_equal(vt, wt) || state_.are_disequal(vt, wt)) continue;
        Term* eq = state_.th().mk_eq(vt, wt);
        Term* taut = state_.th().mk_or(eq, state_.th().mk_not(eq));
        if (state_.emit_global_lemma(taut, /*is_split=*/true)) {
            emitted_any = true;
        }
        if (!witness[v].empty()) {
            Term* ne_emp = state_.th().mk_not(state_.th().mk_eq(vt, emp));
            state_.emit_global_lemma(state_.th().mk_implies(eq, ne_emp), /*is_split=*/false);
        }
        Literal eq_lit = state_.clausifier().find_literal(eq);
        if (!eq_lit.is_null() && state_.engine().is_undecided(eq_lit)) {
            state_.engine().set_preferred_sign(eq_lit.get_atom(), eq_lit.is_negated());
            state_.engine().bump_atom_activity(eq_lit.get_atom());
            to_suggest.push_back(eq);
        }
    }
    // Suggest in reverse so pop_suggestion() decides in original variable order.
    for (size_t i = to_suggest.size(); i-- > 0;) {
        state_.suggest_decision_term(to_suggest[i]);
    }
    return emitted_any || !to_suggest.empty();
#endif
}

} // namespace helix::strings

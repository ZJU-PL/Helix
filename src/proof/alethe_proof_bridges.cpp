#include "proof/alethe_proof_internal.hpp"
#include "logic/smtlib_constants.hpp"
#include "logic/term_utils.hpp"

#include <algorithm>
#include <functional>
#include <unordered_map>
#include <unordered_set>

namespace helix::alethe_detail {

std::string AletheExporter::try_emit_general_core_bridge(const std::string& rule_name,
                                                         const std::string& rule_args,
                                                         const std::vector<Term*>& base_lits,
                                                         const std::vector<Term*>& target_lits) {
    // match_to[i]:
    //   >= 0 : index in target_lits
    //   -2   : drop `false` via `:rule false`
    //   -3   : drop `(not true)` via `:rule true`
    //   -4   : duplicate of an earlier matched base_lit (collapsed by resolution)
    //   -5   : drop `(not (= a b))` with `a == b` via `:rule eq_reflexive`
    //   -6   : drop const-false arith lit via `:rule la_generic :args (1)`
    //   -7   : drop const-false arith lit after folding constant-cond `(ite true/false a b)`
    // bridge_kind[i]:
    //   0 = exact verbatim match
    //   1 = Bool proxy bridge (`(= true p)` / `(= false p)`)
    //   2 = LA equiv bridge (`la_generic :args (1 1)` or solved coeffs)
    //   3 = double-negation strip (`not_not`)
    //   4 = equality flip (`eq_symm`: `eq_reflexive` + 3-lit `eq_transitive`)
    //   5 = LA equiv bridge with Int tightening (`lia_generic`)
    //   6 = double-negation strip followed by equality flip
    //   7 = double-negation strip followed by LA equiv bridge (`la_generic`)
    //   8 = double-negation strip followed by LA equiv bridge (`lia_generic`)
    //   9 = double-negation strip followed by Bool proxy bridge
    auto strip_double_nots = [](Term* x) -> Term* {
        Term* cur = unwrap_annot(x);
        while (cur && is_app_named(cur, smtlib::NOT) && cur->as_app()->num_params() == 1) {
            Term* mid = unwrap_annot(cur->as_app()->param(0));
            if (!mid || !is_app_named(mid, smtlib::NOT) || mid->as_app()->num_params() != 1) break;
            cur = mid->as_app()->param(0);
        }
        return cur;
    };
    auto is_double_not_of = [](Term* outer, Term* inner, int& out_pairs) -> bool {
        out_pairs = 0;
        Term* cur = unwrap_annot(outer);
        inner = unwrap_annot(inner);
        while (cur && cur != inner && is_app_named(cur, smtlib::NOT) && cur->as_app()->num_params() == 1) {
            Term* mid = unwrap_annot(cur->as_app()->param(0));
            if (!mid || !is_app_named(mid, smtlib::NOT) || mid->as_app()->num_params() != 1) break;
            cur = unwrap_annot(mid->as_app()->param(0));
            ++out_pairs;
        }
        return out_pairs > 0 && cur == inner;
    };
    auto is_flipped_eq = [&](Term* a, Term* b) -> bool {
        a = unwrap_annot(a); b = unwrap_annot(b);
        bool na = is_app_named(a, smtlib::NOT) && a->as_app()->num_params() == 1;
        bool nb = is_app_named(b, smtlib::NOT) && b->as_app()->num_params() == 1;
        if (na != nb) return false;
        if (na) {
            a = unwrap_annot(a->as_app()->param(0));
            b = unwrap_annot(b->as_app()->param(0));
        }
        Term *a0 = nullptr, *a1 = nullptr, *b0 = nullptr, *b1 = nullptr;
        return is_eq_pair(a, a0, a1) && is_eq_pair(b, b0, b1) && a0 != a1 &&
               fmt_term(a0) != fmt_term(a1) && a0 == b1 && a1 == b0;
    };

    std::vector<int> match_to(base_lits.size(), -1);
    std::vector<int> bridge_kind(base_lits.size(), 0);
    std::vector<bool> used(target_lits.size(), false);
    std::unordered_map<Term*, int, TermPtrHash, TermPtrEq> seen_base;
    for (size_t i = 0; i < base_lits.size(); ++i) {
        Term* bl = unwrap_annot(base_lits[i]);
        Term* bl_nn = strip_double_nots(bl);
        Term* bl_l = lift_proxies(bl, nullptr);
        Term* bl_nn_l = (bl_nn != bl) ? lift_proxies(bl_nn, nullptr) : bl_l;
        bool b_neg = false;
        Term* b_atom = strip_neg(bl, b_neg);
        bool bl_neg = false;
        Term* bl_atom = strip_neg(bl_l, bl_neg);
        bool bn_neg = false;
        Term* bn_atom = strip_neg(bl_nn, bn_neg);
        bool bnl_neg = false;
        Term* bnl_atom = strip_neg(bl_nn_l, bnl_neg);
        int hit = -1;
        int bk = 0;
        // Priority 0: exact verbatim (or proxy-lifted) Term* match.
        for (size_t j = 0; j < target_lits.size(); ++j) {
            Term* tl = unwrap_annot(target_lits[j]);
            if (!used[j] && (tl == bl || tl == bl_l)) {
                hit = static_cast<int>(j); bk = 0; break;
            }
        }
        // Priority 3: double negation strip (`(not (not X))` -> `X`).
        if (hit < 0) {
            for (size_t j = 0; j < target_lits.size(); ++j) {
                int pairs = 0;
                if (!used[j] && (is_double_not_of(bl, target_lits[j], pairs) ||
                                 (bl_l != bl && is_double_not_of(bl_l, target_lits[j], pairs)))) {
                    hit = static_cast<int>(j); bk = 3; break;
                }
            }
        }
        // Priority 4: flipped equality (`(= a b)` <-> `(= b a)`).
        if (hit < 0) {
            for (size_t j = 0; j < target_lits.size(); ++j) {
                if (!used[j] && (is_flipped_eq(bl, target_lits[j]) ||
                                 (bl_l != bl && is_flipped_eq(bl_l, target_lits[j])))) {
                    hit = static_cast<int>(j); bk = 4; break;
                }
            }
        }
        // Priority 6: double-negation strip + flipped equality (`(not (not (= a b)))` -> `(= b a)`).
        if (hit < 0 && bl_nn != bl) {
            for (size_t j = 0; j < target_lits.size(); ++j) {
                if (!used[j] && (is_flipped_eq(bl_nn, target_lits[j]) ||
                                 (bl_nn_l != bl_nn && is_flipped_eq(bl_nn_l, target_lits[j])))) {
                    hit = static_cast<int>(j); bk = 6; break;
                }
            }
        }
        // Priority 1: Bool proxy (`(= true p)` / `(= false p)`).
        if (hit < 0) {
            for (size_t j = 0; j < target_lits.size(); ++j) {
                if (used[j]) continue;
                bool tmp_br = false;
                if (match_bool_proxy(target_lits[j], b_atom, b_neg, tmp_br) ||
                    (bl_l != bl && match_bool_proxy(target_lits[j], bl_atom, bl_neg, tmp_br))) {
                    if (tmp_br) { hit = static_cast<int>(j); bk = 1; break; }
                }
            }
        }
        // Priority 9: double-negation strip + Bool proxy.
        if (hit < 0 && bl_nn != bl) {
            for (size_t j = 0; j < target_lits.size(); ++j) {
                if (used[j]) continue;
                bool tmp_br = false;
                if (match_bool_proxy(target_lits[j], bn_atom, bn_neg, tmp_br) ||
                    (bl_nn_l != bl_nn && match_bool_proxy(target_lits[j], bnl_atom, bnl_neg, tmp_br))) {
                    if (tmp_br) { hit = static_cast<int>(j); bk = 9; break; }
                }
            }
        }
        // Priority 2/5/7/8: numerically equivalent inequality (including scaled coeffs and Int tightening).
        // Pass A prefers exact tight equivalences (`sum == 0` in Q, or `sum == 1` unit-gap in Int)
        // so a stronger literal cannot steal another target literal's exact slot (e.g. LIA 26811/133756).
        if (hit < 0) {
            auto is_tier_la_pair = [&](Term* tlit, Term* nlit, int tier) -> bool {
                // tier 0: exact Q negation (`sum==0, st != sn`)
                // tier 1: exact Int unit-gap negation (`sum==wt, allow_int_tighten=true`)
                // tier 2: Q boundary overlap (`sum==0, st && sn`)
                bool int_mode = (tier == 1);
                SMTAffineTerm at, an;
                bool st = false, eq_t = false, sn = false, eq_n = false;
                if (!negated_arith_lit_to_affine_ex(tlit, at, st, eq_t, int_mode) || eq_t) return false;
                if (!negated_arith_lit_to_affine_ex(nlit, an, sn, eq_n, int_mode) || eq_n) return false;
                if (at.summands().empty() || an.summands().empty()) return false;
                auto e0 = *at.summands().begin();
                auto* vn = an.summands().find_ptr(e0.key);
                if (!vn || vn->is_zero() || e0.value.signum() * vn->signum() >= 0) return false;
                Rational wt = vn->abs();
                Rational wn = e0.value.abs();
                SMTAffineTerm sum;
                sum.add(wt, at);
                sum.add(wn, an);
                if (!sum.is_constant()) return false;
                if (tier == 0) return sum.constant().is_zero() && (st != sn);
                if (tier == 1) {
                    return !st && !sn && sum.constant() == wt && wt == wn &&
                           tlit->sort()->real_sort()->is_bool_sort();
                }
                return sum.constant().is_zero() && (st && sn);
            };
            auto try_la_match = [&](Term* cand, int bk_q, int bk_i) -> bool {
                Term* neg_c = neg_norm_lit(th, cand);
                std::vector<Rational> cs;
                for (int tier = 0; tier < 3; ++tier) {
                    for (size_t j = 0; j < target_lits.size(); ++j) {
                        if (!used[j] && is_tier_la_pair(target_lits[j], neg_c, tier)) {
                            hit = static_cast<int>(j);
                            bk = (tier == 1) ? bk_i : bk_q;
                            return true;
                        }
                    }
                }
                for (size_t j = 0; j < target_lits.size(); ++j) {
                    if (used[j]) continue;
                    if (is_exact_farkas_ex({target_lits[j], neg_c}, {Rational::one(), Rational::one()}, false) ||
                        (solve_farkas_coeffs_mode({target_lits[j], neg_c}, false, cs) &&
                         cs.size() == 2 && !cs[0].is_zero() && !cs[1].is_zero())) {
                        hit = static_cast<int>(j);
                        bk = bk_q;
                        return true;
                    }
                }
                for (size_t j = 0; j < target_lits.size(); ++j) {
                    if (used[j]) continue;
                    if (is_exact_farkas_ex({target_lits[j], neg_c}, {Rational::one(), Rational::one()}, true) ||
                        (solve_farkas_coeffs_mode({target_lits[j], neg_c}, true, cs) &&
                         cs.size() == 2 && !cs[0].is_zero() && !cs[1].is_zero())) {
                        hit = static_cast<int>(j);
                        bk = bk_i;
                        return true;
                    }
                }
                return false;
            };
            if (!try_la_match(bl_l, 2, 5) && bl_nn != bl) {
                try_la_match(bl_nn_l, 7, 8);
            }
        }
        // Priority 10: affine equality equivalence (e.g. `(= (+ x (* -1 2)) -1)` <-> `(= -1 (+ x (* 2 -1)))`).
        if (hit < 0) {
            bool bn_neg_eq = is_app_named(bl_nn_l, smtlib::NOT) && bl_nn_l->as_app()->num_params() == 1;
            Term* b_eq_at = bn_neg_eq ? unwrap_annot(bl_nn_l->as_app()->param(0)) : bl_nn_l;
            Term *ba = nullptr, *bb = nullptr;
            if (!bn_neg_eq && is_eq_pair(b_eq_at, ba, bb) &&
                ba->sort()->real_sort()->is_numeric_sort() && bb->sort()->real_sort()->is_numeric_sort()) {
                SMTAffineTerm db = SMTAffineTerm::from_term(ba);
                db.add(Rational::mone(), SMTAffineTerm::from_term(bb));
                for (size_t j = 0; j < target_lits.size(); ++j) {
                    if (used[j]) continue;
                    Term* tl = unwrap_annot(target_lits[j]);
                    Term *ta = nullptr, *tb = nullptr;
                    if (!is_eq_pair(tl, ta, tb) ||
                        !ta->sort()->real_sort()->is_numeric_sort() ||
                        !tb->sort()->real_sort()->is_numeric_sort()) continue;
                    SMTAffineTerm dt = SMTAffineTerm::from_term(ta);
                    dt.add(Rational::mone(), SMTAffineTerm::from_term(tb));
                    SMTAffineTerm dp = dt; dp.add(Rational::mone(), db);
                    SMTAffineTerm dm = dt; dm.add(Rational::one(), db);
                    if (dp.is_zero() || dm.is_zero()) {
                        hit = static_cast<int>(j);
                        bk = 10;
                        break;
                    }
                }
            }
        }
        if (hit >= 0) {
            used[static_cast<size_t>(hit)] = true;
            match_to[i] = hit;
            bridge_kind[i] = bk;
            seen_base[bl] = hit;
        } else if (seen_base.count(bl)) {
            match_to[i] = -4;
        } else if (!bn_neg && bn_atom == th.false_term() && bl_nn == th.false_term()) {
            match_to[i] = -2;
            seen_base[bl] = -2;
        } else if (bn_neg && bn_atom == th.true_term() && bl_nn == th.term(th.not_fun(), th.true_term())) {
            match_to[i] = -3;
            seen_base[bl] = -3;
        } else {
            // Check constant-false literal drop (`(not (= t t))` or valid `(not bl)` in Q-arith).
            bool dropped = false;
            if (bn_neg) {
                Term *ea = nullptr, *eb = nullptr;
                if (is_eq_pair(bn_atom, ea, eb) && (ea == eb || fmt_term(ea) == fmt_term(eb))) {
                    match_to[i] = -5;
                    seen_base[bl] = -5;
                    dropped = true;
                }
            }
            if (!dropped) {
                Term* neg_bnl = (is_app_named(bl_nn_l, smtlib::NOT) && bl_nn_l->as_app()->num_params() == 1)
                    ? unwrap_annot(bl_nn_l->as_app()->param(0))
                    : th.term(th.not_fun(), bl_nn_l);
                if (is_exact_farkas_ex({neg_bnl}, {Rational::one()}, false) ||
                    is_const_false_num_eq(bl_nn_l)) {
                    match_to[i] = -6;
                    seen_base[bl] = -6;
                    dropped = true;
                }
            }
            if (!dropped) {
                std::function<Term*(Term*, int)> fold_const_ite_pure = [&](Term* t, int depth) -> Term* {
                    t = unwrap_annot(t);
                    if (!t || depth > 16 || !t->is_application()) return t;
                    const auto* app = t->as_app();
                    std::string_view nm = app->function()->name();
                    if (nm == smtlib::ITE && app->num_params() == 3) {
                        Term* c = unwrap_annot(app->param(0));
                        if (c == th.true_term()) return fold_const_ite_pure(app->param(1), depth + 1);
                        if (c == th.false_term()) return fold_const_ite_pure(app->param(2), depth + 1);
                        return t;
                    }
                    if (nm != smtlib::PLUS && nm != smtlib::MINUS && nm != smtlib::MUL &&
                        nm != smtlib::EQUALS && nm != smtlib::LEQ && nm != smtlib::LT &&
                        nm != smtlib::GEQ && nm != smtlib::GT) {
                        return t;
                    }
                    bool changed = false;
                    std::vector<Term*> nps;
                    nps.reserve(app->num_params());
                    for (Term* ch : app->parameters()) {
                        Term* fc = fold_const_ite_pure(ch, depth + 1);
                        if (fc != ch) changed = true;
                        nps.push_back(fc);
                    }
                    return changed ? th.term(app->function(), nps) : t;
                };
                bool bn_is_not = is_app_named(bl_nn, smtlib::NOT) && bl_nn->as_app()->num_params() == 1;
                Term* bn_body = bn_is_not ? unwrap_annot(bl_nn->as_app()->param(0)) : bl_nn;
                if (bn_body && bn_body->is_application() && bn_body->as_app()->num_params() == 2) {
                    std::string_view nm = bn_body->as_app()->function()->name();
                    if (nm == smtlib::EQUALS || nm == smtlib::LEQ || nm == smtlib::LT ||
                        nm == smtlib::GEQ || nm == smtlib::GT) {
                        Term* p0 = unwrap_annot(bn_body->as_app()->param(0));
                        Term* p1 = unwrap_annot(bn_body->as_app()->param(1));
                        Term* f0 = fold_const_ite_pure(p0, 0);
                        Term* f1 = fold_const_ite_pure(p1, 0);
                        if (f0 != p0 || f1 != p1) {
                            Term* f_atom = th.term(bn_body->as_app()->function(), f0, f1);
                            Term* f_lit = bn_is_not ? th.term(th.not_fun(), f_atom) : f_atom;
                            Term* f_neg = bn_is_not ? f_atom : th.term(th.not_fun(), f_atom);
                            if (is_exact_farkas_ex({f_neg}, {Rational::one()}, false) ||
                                is_const_false_num_eq(f_lit) ||
                                (bn_is_not && (f0 == f1 || fmt_term(f0) == fmt_term(f1)))) {
                                match_to[i] = -7;
                                seen_base[bl] = -7;
                                dropped = true;
                            }
                        }
                    }
                }
            }
            if (!dropped) return {};
        }
    }
    for (bool u : used) if (!u) return {};
    std::string cur_id = "t" + std::to_string(next_t++);
    step_buf << "(step " << cur_id << " " << fmt_clause(base_lits) << " :rule " << rule_name;
    if (!rule_args.empty()) step_buf << " :args (" << rule_args << ")";
    step_buf << ")\n";
    ++stats.total_steps;
    ++stats.verified_rules;
    std::vector<Term*> cur = base_lits;
    auto emit_strip_double_nots = [&](Term* start_bl, Term* stop_tgt) -> Term* {
        Term* step_bl = start_bl;
        while (step_bl != stop_tgt && is_app_named(step_bl, smtlib::NOT) && step_bl->as_app()->num_params() == 1) {
            Term* mid = unwrap_annot(step_bl->as_app()->param(0));
            if (!mid || !is_app_named(mid, smtlib::NOT) || mid->as_app()->num_params() != 1) break;
            Term* next_bl = mid->as_app()->param(0);
            Term* not_step_bl = th.term(th.not_fun(), step_bl);
            std::string s_nn = "t" + std::to_string(next_t++);
            step_buf << "(step " << s_nn << " " << fmt_clause({not_step_bl, next_bl}) << " :rule not_not)\n";
            ++stats.total_steps; ++stats.verified_rules;
            std::vector<Term*> nxt;
            std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen;
            for (Term* x : cur) if (x != step_bl && seen.insert(x).second) nxt.push_back(x);
            if (seen.insert(next_bl).second) nxt.push_back(next_bl);
            std::string rid = "t" + std::to_string(next_t++);
            step_buf << "(step " << rid << " " << fmt_clause(nxt)
                     << " :rule resolution :premises (" << cur_id << " " << s_nn << "))\n";
            ++stats.total_steps; ++stats.resolution_steps;
            cur_id = std::move(rid);
            cur = std::move(nxt);
            step_bl = next_bl;
        }
        return step_bl;
    };
    for (size_t i = 0; i < base_lits.size(); ++i) {
        if (match_to[i] == -4 || (match_to[i] >= 0 && bridge_kind[i] == 0)) continue;
        Term* bl = unwrap_annot(base_lits[i]);
        if (std::find(cur.begin(), cur.end(), bl) == cur.end()) continue;
        if (match_to[i] >= 0 && bridge_kind[i] == 3) {
            Term* tgt = unwrap_annot(target_lits[static_cast<size_t>(match_to[i])]);
            emit_strip_double_nots(bl, tgt);
            continue;
        }
        int eff_bk = bridge_kind[i];
        Term* eff_bl = bl;
        if (match_to[i] >= 0 && (eff_bk == 6 || eff_bk == 7 || eff_bk == 8 || eff_bk == 9)) {
            Term* nn_tgt = strip_double_nots(bl);
            eff_bl = emit_strip_double_nots(bl, nn_tgt);
            if (eff_bl != nn_tgt) return {};
            if (eff_bk == 6) eff_bk = 4;
            else if (eff_bk == 7) eff_bk = 2;
            else if (eff_bk == 8) eff_bk = 5;
            else eff_bk = 1;
        }
        std::string prem_id;
        Term* add_lit = nullptr;
        if (match_to[i] >= 0 && eff_bk == 4) {
            add_lit = unwrap_annot(target_lits[static_cast<size_t>(match_to[i])]);
            Term* bl_l = lift_proxies(eff_bl, nullptr);
            if (bl_l != eff_bl) {
                bool bn = false;
                Term* bat = strip_neg(eff_bl, bn);
                Term *ba = nullptr, *bb = nullptr;
                if (is_eq_pair(bat, ba, bb)) {
                    Term* sw = th.mk_eq(bb, ba);
                    add_lit = bn ? th.term(th.not_fun(), sw) : sw;
                }
            }
            prem_id = emit_eq_symm_bridge(eff_bl, add_lit);
            if (prem_id.empty()) return {};
        } else if (match_to[i] >= 0 && eff_bk == 1) {
            bool b_neg = false;
            Term* b_atom = strip_neg(eff_bl, b_neg);
            add_lit = target_lits[static_cast<size_t>(match_to[i])];
            prem_id = emit_bool_proxy_bridge(add_lit, b_atom, b_neg);
        } else if (match_to[i] >= 0 && (eff_bk == 2 || eff_bk == 5)) {
            add_lit = target_lits[static_cast<size_t>(match_to[i])];
            Term* bl_l = lift_proxies(eff_bl, nullptr);
            if (bl_l != eff_bl) {
                Term* neg_bl = (is_app_named(eff_bl, smtlib::NOT) && eff_bl->as_app()->num_params() == 1)
                    ? unwrap_annot(eff_bl->as_app()->param(0))
                    : th.term(th.not_fun(), eff_bl);
                Term* neg_l = (is_app_named(bl_l, smtlib::NOT) && bl_l->as_app()->num_params() == 1)
                    ? unwrap_annot(bl_l->as_app()->param(0))
                    : th.term(th.not_fun(), bl_l);
                std::vector<Rational> cs;
                if (is_exact_farkas_ex({add_lit, neg_l}, {Rational::one(), Rational::one()}, false)) {
                    prem_id = "t" + std::to_string(next_t++);
                    step_buf << "(step " << prem_id << " " << fmt_clause({add_lit, neg_bl})
                             << " :rule la_generic :args (1 1))\n";
                    ++stats.total_steps; ++stats.verified_rules;
                } else if (solve_farkas_coeffs_mode({add_lit, neg_l}, false, cs)) {
                    prem_id = "t" + std::to_string(next_t++);
                    step_buf << "(step " << prem_id << " " << fmt_clause({add_lit, neg_bl})
                             << " :rule la_generic :args (" << fmt_la_generic_args({add_lit, neg_l}, cs) << "))\n";
                    ++stats.total_steps; ++stats.verified_rules;
                } else if (eff_bk == 5 &&
                           (is_exact_farkas_ex({add_lit, neg_l}, {Rational::one(), Rational::one()}, true) ||
                            solve_farkas_coeffs_mode({add_lit, neg_l}, true, cs))) {
                    prem_id = "t" + std::to_string(next_t++);
                    step_buf << "(step " << prem_id << " " << fmt_clause({add_lit, neg_bl})
                             << " :rule lia_generic)\n";
                    ++stats.total_steps; ++stats.verified_rules;
                }
            } else {
                prem_id = try_emit_la_equiv_bridge(add_lit, eff_bl, eff_bk == 5);
            }
            if (prem_id.empty()) return {};
        } else if (match_to[i] >= 0 && eff_bk == 10) {
            add_lit = unwrap_annot(target_lits[static_cast<size_t>(match_to[i])]);
            Term* bl_l = lift_proxies(eff_bl, nullptr);
            Term* neg_bl = th.term(th.not_fun(), eff_bl);
            Term* neg_bl_l = th.term(th.not_fun(), bl_l);
            Term *ta = nullptr, *tb = nullptr;
            if (!is_eq_pair(add_lit, ta, tb)) return {};
            Sort* ls1[2] = {ta->sort(), tb->sort()};
            Sort* ls2[2] = {tb->sort(), ta->sort()};
            FunctionSymbol* le_f1 = th.get_function(smtlib::LEQ, ls1);
            FunctionSymbol* le_f2 = th.get_function(smtlib::LEQ, ls2);
            if (!le_f1 || !le_f2) return {};
            Term* le_ab = th.term(le_f1, ta, tb);
            Term* le_ba = th.term(le_f2, tb, ta);
            Term* nle_ab = th.term(th.not_fun(), le_ab);
            Term* nle_ba = th.term(th.not_fun(), le_ba);
            std::vector<Rational> c1, c2;
            bool ok1 = is_exact_farkas_ex({le_ab, neg_bl_l}, {Rational::one(), Rational::one()}, false)
                ? (c1 = {Rational::one(), Rational::one()}, true)
                : (is_exact_farkas_ex({le_ab, neg_bl_l}, {Rational::one(), Rational::mone()}, false)
                   ? (c1 = {Rational::one(), Rational::mone()}, true)
                   : solve_farkas_coeffs_mode({le_ab, neg_bl_l}, false, c1));
            bool ok2 = is_exact_farkas_ex({le_ba, neg_bl_l}, {Rational::one(), Rational::one()}, false)
                ? (c2 = {Rational::one(), Rational::one()}, true)
                : (is_exact_farkas_ex({le_ba, neg_bl_l}, {Rational::one(), Rational::mone()}, false)
                   ? (c2 = {Rational::one(), Rational::mone()}, true)
                   : solve_farkas_coeffs_mode({le_ba, neg_bl_l}, false, c2));
            if (!ok1 || !ok2) return {};
            std::string raw_d = "t" + std::to_string(next_t++);
            std::string s0 = "t" + std::to_string(next_t++);
            std::string s1 = "t" + std::to_string(next_t++);
            std::string s2 = "t" + std::to_string(next_t++);
            std::string s3 = "t" + std::to_string(next_t++);
            std::string s4 = "t" + std::to_string(next_t++);
            step_buf << "(step " << raw_d << " (cl (or " << fmt_term(add_lit)
                     << " " << fmt_term(nle_ab) << " " << fmt_term(nle_ba)
                     << ")) :rule la_disequality)\n";
            step_buf << "(step " << s0 << " " << fmt_clause({add_lit, nle_ab, nle_ba})
                     << " :rule or :premises (" << raw_d << "))\n";
            step_buf << "(step " << s1 << " " << fmt_clause({le_ab, neg_bl})
                     << " :rule la_generic :args (" << fmt_la_generic_args({le_ab, neg_bl_l}, c1) << "))\n";
            step_buf << "(step " << s2 << " " << fmt_clause({le_ba, neg_bl})
                     << " :rule la_generic :args (" << fmt_la_generic_args({le_ba, neg_bl_l}, c2) << "))\n";
            step_buf << "(step " << s3 << " " << fmt_clause({add_lit, nle_ba, neg_bl})
                     << " :rule resolution :premises (" << s0 << " " << s1 << "))\n";
            step_buf << "(step " << s4 << " " << fmt_clause({add_lit, neg_bl})
                     << " :rule resolution :premises (" << s3 << " " << s2 << "))\n";
            stats.total_steps += 6; stats.verified_rules += 4; stats.resolution_steps += 2;
            prem_id = std::move(s4);
        } else if (match_to[i] == -2) {
            Term* nn_bl = strip_double_nots(bl);
            eff_bl = emit_strip_double_nots(bl, nn_bl);
            if (eff_bl != nn_bl) return {};
            prem_id = get_false_id();
        } else if (match_to[i] == -3) {
            Term* nn_bl = strip_double_nots(bl);
            eff_bl = emit_strip_double_nots(bl, nn_bl);
            if (eff_bl != nn_bl) return {};
            prem_id = get_true_id();
        } else if (match_to[i] == -5) {
            Term* nn_bl = strip_double_nots(bl);
            eff_bl = emit_strip_double_nots(bl, nn_bl);
            if (eff_bl != nn_bl || !is_app_named(eff_bl, smtlib::NOT) || eff_bl->as_app()->num_params() != 1) {
                return {};
            }
            Term* eq_at = unwrap_annot(eff_bl->as_app()->param(0));
            prem_id = "t" + std::to_string(next_t++);
            step_buf << "(step " << prem_id << " (cl " << fmt_term(eq_at) << ") :rule eq_reflexive)\n";
            ++stats.total_steps; ++stats.verified_rules;
        } else if (match_to[i] == -6) {
            Term* nn_bl = strip_double_nots(bl);
            eff_bl = emit_strip_double_nots(bl, nn_bl);
            if (eff_bl != nn_bl) return {};
            Term* neg_eff = (is_app_named(eff_bl, smtlib::NOT) && eff_bl->as_app()->num_params() == 1)
                ? unwrap_annot(eff_bl->as_app()->param(0))
                : th.term(th.not_fun(), eff_bl);
            prem_id = "t" + std::to_string(next_t++);
            step_buf << "(step " << prem_id << " (cl " << fmt_term(neg_eff) << ") :rule la_generic :args (1))\n";
            ++stats.total_steps; ++stats.verified_rules;
        } else if (match_to[i] == -7) {
            Term* nn_bl = strip_double_nots(bl);
            eff_bl = emit_strip_double_nots(bl, nn_bl);
            if (eff_bl != nn_bl) return {};
            std::function<std::pair<std::string, Term*>(Term*, int)> emit_fold_ite =
                [&](Term* t, int depth) -> std::pair<std::string, Term*> {
                t = unwrap_annot(t);
                if (!t || depth > 16 || !t->is_application()) return {"", t};
                const auto* app = t->as_app();
                std::string_view nm = app->function()->name();
                if (nm == smtlib::ITE && app->num_params() == 3) {
                    Term* c = unwrap_annot(app->param(0));
                    if (c == th.true_term() || c == th.false_term()) {
                        Term* br = unwrap_annot(c == th.true_term() ? app->param(1) : app->param(2));
                        std::string s_is = "t" + std::to_string(next_t++);
                        Term* eq_tb = raw_eq(th, t, br);
                        step_buf << "(step " << s_is << " (cl " << fmt_term(eq_tb) << ") :rule ite_simplify)\n";
                        ++stats.total_steps; ++stats.verified_rules;
                        auto [bid, bf] = emit_fold_ite(br, depth + 1);
                        if (bid.empty() || bf == br) return {s_is, br};
                        Term* eq_bf = raw_eq(th, br, bf);
                        Term* eq_tf = raw_eq(th, t, bf);
                        std::string s_tr = "t" + std::to_string(next_t++);
                        std::string s_r1 = "t" + std::to_string(next_t++);
                        std::string s_r2 = "t" + std::to_string(next_t++);
                        Term* n_tb = th.term(th.not_fun(), eq_tb);
                        Term* n_bf = th.term(th.not_fun(), eq_bf);
                        step_buf << "(step " << s_tr << " " << fmt_clause({n_tb, n_bf, eq_tf}) << " :rule eq_transitive)\n";
                        step_buf << "(step " << s_r1 << " " << fmt_clause({n_bf, eq_tf})
                                 << " :rule resolution :premises (" << s_tr << " " << s_is << "))\n";
                        step_buf << "(step " << s_r2 << " (cl " << fmt_term(eq_tf)
                                 << ") :rule resolution :premises (" << s_r1 << " " << bid << "))\n";
                        stats.total_steps += 3; ++stats.verified_rules; stats.resolution_steps += 2;
                        return {s_r2, bf};
                    }
                    return {"", t};
                }
                if (nm != smtlib::PLUS && nm != smtlib::MINUS && nm != smtlib::MUL) return {"", t};
                std::vector<std::string> cids;
                std::vector<Term*> nps;
                bool changed = false;
                for (Term* ch : app->parameters()) {
                    auto [cid, fc] = emit_fold_ite(ch, depth + 1);
                    if (fc != ch) changed = true;
                    cids.push_back(std::move(cid));
                    nps.push_back(fc);
                }
                if (!changed) return {"", t};
                Term* tf = th.term(app->function(), nps);
                Term* eq_t_tf = raw_eq(th, t, tf);
                std::vector<Term*> cg_cl;
                std::vector<std::string> prems;
                for (size_t k = 0; k < nps.size(); ++k) {
                    Term* pk = unwrap_annot(app->param(k));
                    Term* eqk = raw_eq(th, pk, nps[k]);
                    cg_cl.push_back(th.term(th.not_fun(), eqk));
                    if (cids[k].empty()) {
                        std::string s_rf = "t" + std::to_string(next_t++);
                        step_buf << "(step " << s_rf << " (cl " << fmt_term(eqk) << ") :rule eq_reflexive)\n";
                        ++stats.total_steps; ++stats.verified_rules;
                        prems.push_back(s_rf);
                    } else {
                        prems.push_back(cids[k]);
                    }
                }
                cg_cl.push_back(eq_t_tf);
                std::string cid = "t" + std::to_string(next_t++);
                step_buf << "(step " << cid << " " << fmt_clause(cg_cl) << " :rule eq_congruent)\n";
                ++stats.total_steps; ++stats.verified_rules;
                std::vector<Term*> orig_cg = cg_cl;
                std::unordered_set<Term*, TermPtrHash, TermPtrEq> resolved_eqs;
                for (size_t k = 0; k < nps.size(); ++k) {
                    Term* drop = orig_cg[k];
                    if (!resolved_eqs.insert(drop).second) continue;
                    std::vector<Term*> nxt;
                    std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen;
                    for (Term* x : cg_cl) if (x != drop && seen.insert(x).second) nxt.push_back(x);
                    std::string rid = "t" + std::to_string(next_t++);
                    step_buf << "(step " << rid << " " << fmt_clause(nxt)
                             << " :rule resolution :premises (" << cid << " " << prems[k] << "))\n";
                    ++stats.total_steps; ++stats.resolution_steps;
                    cid = std::move(rid);
                    cg_cl = std::move(nxt);
                }
                return {cid, tf};
            };
            bool bn_is_not = is_app_named(eff_bl, smtlib::NOT) && eff_bl->as_app()->num_params() == 1;
            Term* bn_body = bn_is_not ? unwrap_annot(eff_bl->as_app()->param(0)) : eff_bl;
            Term* p0 = unwrap_annot(bn_body->as_app()->param(0));
            Term* p1 = unwrap_annot(bn_body->as_app()->param(1));
            auto [id0, f0] = emit_fold_ite(p0, 0);
            auto [id1, f1] = emit_fold_ite(p1, 0);
            Term* eq0 = raw_eq(th, p0, f0);
            Term* eq1 = raw_eq(th, p1, f1);
            if (id0.empty()) {
                id0 = "t" + std::to_string(next_t++);
                step_buf << "(step " << id0 << " (cl " << fmt_term(eq0) << ") :rule eq_reflexive)\n";
                ++stats.total_steps; ++stats.verified_rules;
            }
            if (id1.empty()) {
                id1 = "t" + std::to_string(next_t++);
                step_buf << "(step " << id1 << " (cl " << fmt_term(eq1) << ") :rule eq_reflexive)\n";
                ++stats.total_steps; ++stats.verified_rules;
            }
            Term* f_atom = th.term(bn_body->as_app()->function(), f0, f1);
            Term* f_neg = bn_is_not ? f_atom : th.term(th.not_fun(), f_atom);
            std::string s_base = "t" + std::to_string(next_t++);
            if (bn_is_not && is_app_named(f_atom, smtlib::EQUALS) &&
                (f0 == f1 || fmt_term(f0) == fmt_term(f1))) {
                step_buf << "(step " << s_base << " (cl " << fmt_term(f_atom) << ") :rule eq_reflexive)\n";
            } else {
                step_buf << "(step " << s_base << " (cl " << fmt_term(f_neg) << ") :rule la_generic :args (1))\n";
            }
            ++stats.total_steps; ++stats.verified_rules;
            Term* eq_atoms = raw_eq(th, bn_body, f_atom);
            Term* n_eq0 = th.term(th.not_fun(), eq0);
            Term* n_eq1 = th.term(th.not_fun(), eq1);
            std::string s_cg = "t" + std::to_string(next_t++);
            std::vector<Term*> cg_cl{n_eq0, n_eq1, eq_atoms};
            step_buf << "(step " << s_cg << " " << fmt_clause(cg_cl) << " :rule eq_congruent)\n";
            ++stats.total_steps; ++stats.verified_rules;
            std::string s_cg1 = "t" + std::to_string(next_t++);
            step_buf << "(step " << s_cg1 << " " << fmt_clause({n_eq1, eq_atoms})
                     << " :rule resolution :premises (" << s_cg << " " << id0 << "))\n";
            std::string s_cg2 = "t" + std::to_string(next_t++);
            step_buf << "(step " << s_cg2 << " (cl " << fmt_term(eq_atoms)
                     << ") :rule resolution :premises (" << s_cg1 << " " << id1 << "))\n";
            stats.total_steps += 2; stats.resolution_steps += 2;
            Term* n_eq_atoms = th.term(th.not_fun(), eq_atoms);
            std::string s_ev = "t" + std::to_string(next_t++);
            std::string s_ev1 = "t" + std::to_string(next_t++);
            std::string s_ev2 = "t" + std::to_string(next_t++);
            if (bn_is_not) {
                // Derive `bn_body` from `f_atom` and `(= bn_body f_atom)`.
                Term* n_f_atom = th.term(th.not_fun(), f_atom);
                step_buf << "(step " << s_ev << " " << fmt_clause({n_eq_atoms, bn_body, n_f_atom})
                         << " :rule equiv_pos1)\n";
                step_buf << "(step " << s_ev1 << " " << fmt_clause({bn_body, n_f_atom})
                         << " :rule resolution :premises (" << s_ev << " " << s_cg2 << "))\n";
                step_buf << "(step " << s_ev2 << " (cl " << fmt_term(bn_body)
                         << ") :rule resolution :premises (" << s_ev1 << " " << s_base << "))\n";
            } else {
                // Derive `(not bn_body)` from `(not f_atom)` and `(= bn_body f_atom)`.
                Term* n_bn = th.term(th.not_fun(), bn_body);
                step_buf << "(step " << s_ev << " " << fmt_clause({n_eq_atoms, n_bn, f_atom})
                         << " :rule equiv_pos2)\n";
                step_buf << "(step " << s_ev1 << " " << fmt_clause({n_bn, f_atom})
                         << " :rule resolution :premises (" << s_ev << " " << s_cg2 << "))\n";
                step_buf << "(step " << s_ev2 << " (cl " << fmt_term(n_bn)
                         << ") :rule resolution :premises (" << s_ev1 << " " << s_base << "))\n";
            }
            stats.total_steps += 3; ++stats.verified_rules; stats.resolution_steps += 2;
            prem_id = std::move(s_ev2);
        } else {
            prem_id = get_true_id();
        }
        std::vector<Term*> nxt;
        std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen;
        for (Term* x : cur) if (x != eff_bl && seen.insert(x).second) nxt.push_back(x);
        if (add_lit && seen.insert(add_lit).second) nxt.push_back(add_lit);
        std::string rid = "t" + std::to_string(next_t++);
        step_buf << "(step " << rid << " " << fmt_clause(nxt)
                 << " :rule resolution :premises (" << cur_id << " " << prem_id << "))\n";
        ++stats.total_steps;
        ++stats.resolution_steps;
        cur_id = std::move(rid);
        cur = std::move(nxt);
    }
    return cur_id;
}

bool AletheExporter::unwrap_proxy_target(Term* lit, Term*& out_atom, bool& out_neg) {
    bool neg = false;
    Term* atom = strip_neg(lit, neg);
    Term *a = nullptr, *b = nullptr;
    if (is_eq_pair(atom, a, b)) {
        if (a == th.true_term() && b->sort()->real_sort()->is_bool_sort()) {
            out_atom = b; out_neg = neg; return true;
        }
        if (b == th.true_term() && a->sort()->real_sort()->is_bool_sort()) {
            out_atom = a; out_neg = neg; return true;
        }
        if (a == th.false_term() && b->sort()->real_sort()->is_bool_sort()) {
            out_atom = b; out_neg = !neg; return true;
        }
        if (b == th.false_term() && a->sort()->real_sort()->is_bool_sort()) {
            out_atom = a; out_neg = !neg; return true;
        }
    }
    out_atom = atom;
    out_neg = neg;
    return false;
}

std::string AletheExporter::try_emit_bridged_core(ResoluteRule rule, const std::vector<Term*>& lits) {
    auto try_all = [&](const char* rname, const std::string& args,
                       const std::vector<Term*>& base) -> std::string {
        return try_emit_general_core_bridge(rname, args, base, lits);
    };
    auto raw_pos = [&](Term* x) -> Term* { return unwrap_annot(x); };
    auto raw_neg = [&](Term* x) -> Term* { return th.term(th.not_fun(), unwrap_annot(x)); };
    if (rule == ResoluteRule::AND_MINUS && lits.size() <= 2) {
        for (Term* l : lits) {
            Term* atom = nullptr; bool neg = false;
            bool is_proxy = unwrap_proxy_target(l, atom, neg);
            if (!neg || !is_app_named(atom, smtlib::AND)) continue;
            auto ps = atom->as_app()->parameters();
            for (size_t i = 0; i < ps.size(); ++i) {
                if (auto id = try_all("and_pos", std::to_string(i), {raw_neg(atom), raw_pos(ps[i])}); !id.empty()) return id;
            }
            if (lits.size() == 1) {
                // Single-literal `(not (and ...))`: derive directly when a nested conjunct is
                // constant-false (e.g. `false`, `(not true)`, `(not (= x x))`, or false arith).
                auto prove_false_lit = [&](Term* c) -> std::string {
                    c = unwrap_annot(c);
                    if (!c) return {};
                    if (c == th.false_term()) return get_false_id();
                    bool cn = false;
                    Term* catom = strip_neg(c, cn);
                    if (cn && catom == th.true_term() && c == th.term(th.not_fun(), th.true_term())) {
                        return get_true_id();
                    }
                    if (cn) {
                        Term *ea = nullptr, *eb = nullptr;
                        if (is_eq_pair(catom, ea, eb) && (ea == eb || fmt_term(ea) == fmt_term(eb)) &&
                            c == th.term(th.not_fun(), catom)) {
                            std::string rid = "t" + std::to_string(next_t++);
                            step_buf << "(step " << rid << " (cl " << fmt_term(catom) << ") :rule eq_reflexive)\n";
                            ++stats.total_steps; ++stats.verified_rules;
                            return rid;
                        }
                    }
                    Term* neg_c = (is_app_named(c, smtlib::NOT) && c->as_app()->num_params() == 1)
                        ? unwrap_annot(c->as_app()->param(0))
                        : th.term(th.not_fun(), c);
                    if (is_exact_farkas_ex({neg_c}, {Rational::one()}, false) ||
                        is_const_false_num_eq(c)) {
                        std::string rid = "t" + std::to_string(next_t++);
                        step_buf << "(step " << rid << " (cl " << fmt_term(neg_c) << ") :rule la_generic :args (1))\n";
                        ++stats.total_steps; ++stats.verified_rules;
                        return rid;
                    }
                    return {};
                };
                std::vector<std::pair<Term*, size_t>> chain;
                size_t visited = 0;
                std::function<std::string(Term*, int)> dfs_false = [&](Term* cur, int depth) -> std::string {
                    if (depth > 16 || ++visited > 256) return {};
                    cur = unwrap_annot(cur);
                    if (!cur) return {};
                    if (is_app_named(cur, smtlib::AND)) {
                        auto cps = cur->as_app()->parameters();
                        for (size_t i = 0; i < cps.size(); ++i) {
                            chain.emplace_back(cur, i);
                            std::string r = dfs_false(cps[i], depth + 1);
                            if (!r.empty()) return r;
                            chain.pop_back();
                        }
                        return {};
                    }
                    return prove_false_lit(cur);
                };
                std::string base_id = dfs_false(atom, 0);
                if (!base_id.empty() && !chain.empty()) {
                    std::string cur_id = std::move(base_id);
                    for (size_t ci = chain.size(); ci > 0; --ci) {
                        auto [par, idx] = chain[ci - 1];
                        Term* child = unwrap_annot(par->as_app()->param(idx));
                        std::string s_ap = "t" + std::to_string(next_t++);
                        step_buf << "(step " << s_ap << " " << fmt_clause({raw_neg(par), child})
                                 << " :rule and_pos :args (" << idx << "))\n";
                        std::string s_r = "t" + std::to_string(next_t++);
                        step_buf << "(step " << s_r << " " << fmt_clause({raw_neg(par)})
                                 << " :rule resolution :premises (" << s_ap << " " << cur_id << "))\n";
                        stats.total_steps += 2; ++stats.verified_rules; ++stats.resolution_steps;
                        cur_id = std::move(s_r);
                    }
                    if (!is_proxy || raw_neg(atom) == unwrap_annot(l)) return cur_id;
                    std::string bbr = emit_bool_proxy_bridge(l, atom, true);
                    std::string s_fin = "t" + std::to_string(next_t++);
                    step_buf << "(step " << s_fin << " " << fmt_clause({l})
                             << " :rule resolution :premises (" << cur_id << " " << bbr << "))\n";
                    ++stats.total_steps; ++stats.resolution_steps;
                    return s_fin;
                }
            }
        }
    } else if (rule == ResoluteRule::AND_PLUS) {
        for (Term* l : lits) {
            Term* atom = nullptr; bool neg = false;
            unwrap_proxy_target(l, atom, neg);
            if (neg || !is_app_named(atom, smtlib::AND)) continue;
            std::vector<Term*> base{raw_pos(atom)};
            for (Term* p : atom->as_app()->parameters()) base.push_back(raw_neg(p));
            if (auto id = try_all("and_neg", "", base); !id.empty()) return id;
        }
    } else if (rule == ResoluteRule::OR_MINUS) {
        for (Term* l : lits) {
            Term* atom = nullptr; bool neg = false;
            bool is_proxy = unwrap_proxy_target(l, atom, neg);
            if (!neg || !is_app_named(atom, smtlib::OR)) continue;
            std::vector<Term*> base{raw_neg(atom)};
            for (Term* p : atom->as_app()->parameters()) base.push_back(raw_pos(p));
            if (auto id = try_all("or_pos", "", base); !id.empty()) return id;
            if (lits.size() == 1) {
                // Single-literal `(not (or ...))`: derive directly when every disjunct
                // (recursively across nested `or`s) is constant-false.
                auto check_false_disj = [&](Term* d) -> int {
                    d = unwrap_annot(d);
                    if (!d) return 0;
                    if (d == th.false_term()) return 1;
                    bool dn = false;
                    Term* da = strip_neg(d, dn);
                    if (dn && da == th.true_term() && d == th.term(th.not_fun(), th.true_term())) return 2;
                    if (dn) {
                        Term *ea = nullptr, *eb = nullptr;
                        if (is_eq_pair(da, ea, eb) && (ea == eb || fmt_term(ea) == fmt_term(eb)) &&
                            d == th.term(th.not_fun(), da)) return 3;
                    }
                    Term* nd = (is_app_named(d, smtlib::NOT) && d->as_app()->num_params() == 1)
                        ? unwrap_annot(d->as_app()->param(0))
                        : th.term(th.not_fun(), d);
                    if (is_exact_farkas_ex({nd}, {Rational::one()}, false) || is_const_false_num_eq(d)) return 4;
                    return 0;
                };
                size_t budget = 128;
                std::function<bool(Term*, int)> all_false = [&](Term* cur, int depth) -> bool {
                    if (depth > 16 || budget == 0) return false;
                    --budget;
                    cur = unwrap_annot(cur);
                    if (!cur) return false;
                    if (is_app_named(cur, smtlib::OR)) {
                        auto cps = cur->as_app()->parameters();
                        if (cps.empty()) return false;
                        for (Term* cp : cps) if (!all_false(cp, depth + 1)) return false;
                        return true;
                    }
                    return check_false_disj(cur) != 0;
                };
                std::function<std::string(Term*)> emit_not_all_false = [&](Term* cur) -> std::string {
                    cur = unwrap_annot(cur);
                    if (!is_app_named(cur, smtlib::OR)) {
                        int k = check_false_disj(cur);
                        if (k == 1) return get_false_id();
                        if (k == 2) return get_true_id();
                        if (k == 3) {
                            Term* da = unwrap_annot(cur->as_app()->param(0));
                            std::string rid = "t" + std::to_string(next_t++);
                            step_buf << "(step " << rid << " (cl " << fmt_term(da) << ") :rule eq_reflexive)\n";
                            ++stats.total_steps; ++stats.verified_rules;
                            return rid;
                        }
                        Term* nd = (is_app_named(cur, smtlib::NOT) && cur->as_app()->num_params() == 1)
                            ? unwrap_annot(cur->as_app()->param(0))
                            : th.term(th.not_fun(), cur);
                        std::string rid = "t" + std::to_string(next_t++);
                        step_buf << "(step " << rid << " (cl " << fmt_term(nd) << ") :rule la_generic :args (1))\n";
                        ++stats.total_steps; ++stats.verified_rules;
                        return rid;
                    }
                    auto cps = cur->as_app()->parameters();
                    std::vector<std::string> sub_ids;
                    sub_ids.reserve(cps.size());
                    for (Term* cp : cps) sub_ids.push_back(emit_not_all_false(cp));
                    std::vector<Term*> cur_cl{raw_neg(cur)};
                    for (Term* cp : cps) cur_cl.push_back(unwrap_annot(cp));
                    std::string cur_id = "t" + std::to_string(next_t++);
                    step_buf << "(step " << cur_id << " " << fmt_clause(cur_cl) << " :rule or_pos)\n";
                    ++stats.total_steps; ++stats.verified_rules;
                    for (size_t i = 0; i < cps.size(); ++i) {
                        Term* drop = unwrap_annot(cps[i]);
                        if (std::find(cur_cl.begin(), cur_cl.end(), drop) == cur_cl.end()) continue;
                        std::vector<Term*> nxt;
                        std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen;
                        for (Term* x : cur_cl) if (x != drop && seen.insert(x).second) nxt.push_back(x);
                        std::string rid = "t" + std::to_string(next_t++);
                        step_buf << "(step " << rid << " " << fmt_clause(nxt)
                                 << " :rule resolution :premises (" << cur_id << " " << sub_ids[i] << "))\n";
                        ++stats.total_steps; ++stats.resolution_steps;
                        cur_id = std::move(rid);
                        cur_cl = std::move(nxt);
                    }
                    return cur_id;
                };
                if (all_false(atom, 0)) {
                    std::string cur_id = emit_not_all_false(atom);
                    if (!is_proxy || raw_neg(atom) == unwrap_annot(l)) return cur_id;
                    std::string bbr = emit_bool_proxy_bridge(l, atom, true);
                    std::string s_fin = "t" + std::to_string(next_t++);
                    step_buf << "(step " << s_fin << " " << fmt_clause({l})
                             << " :rule resolution :premises (" << cur_id << " " << bbr << "))\n";
                    ++stats.total_steps; ++stats.resolution_steps;
                    return s_fin;
                }
            }
        }
    } else if (rule == ResoluteRule::OR_PLUS && lits.size() <= 2) {
        for (Term* l : lits) {
            Term* atom = nullptr; bool neg = false;
            bool is_proxy = unwrap_proxy_target(l, atom, neg);
            if (neg || !is_app_named(atom, smtlib::OR)) continue;
            auto ps = atom->as_app()->parameters();
            for (size_t i = 0; i < ps.size(); ++i) {
                if (auto id = try_all("or_neg", std::to_string(i), {raw_pos(atom), raw_neg(ps[i])}); !id.empty()) return id;
            }
            if (lits.size() == 1) {
                // Single-literal `(or ...)`: derive directly when a nested disjunct is
                // constant-true (e.g. `true`, `(not false)`, `(= x x)`, or valid arith).
                auto prove_true_lit = [&](Term* c) -> std::string {
                    c = unwrap_annot(c);
                    if (!c) return {};
                    if (c == th.true_term()) return get_true_id();
                    bool cn = false;
                    Term* catom = strip_neg(c, cn);
                    if (cn && catom == th.false_term() && c == th.term(th.not_fun(), th.false_term())) {
                        return get_false_id();
                    }
                    if (!cn) {
                        Term *ea = nullptr, *eb = nullptr;
                        if (is_eq_pair(catom, ea, eb) && (ea == eb || fmt_term(ea) == fmt_term(eb))) {
                            std::string rid = "t" + std::to_string(next_t++);
                            step_buf << "(step " << rid << " (cl " << fmt_term(catom) << ") :rule eq_reflexive)\n";
                            ++stats.total_steps; ++stats.verified_rules;
                            return rid;
                        }
                    }
                    if (is_exact_farkas_ex({c}, {Rational::one()}, false)) {
                        std::string rid = "t" + std::to_string(next_t++);
                        step_buf << "(step " << rid << " (cl " << fmt_term(c) << ") :rule la_generic :args (1))\n";
                        ++stats.total_steps; ++stats.verified_rules;
                        return rid;
                    }
                    return {};
                };
                std::vector<std::pair<Term*, size_t>> chain;
                size_t visited = 0;
                std::function<std::string(Term*, int)> dfs_true = [&](Term* cur, int depth) -> std::string {
                    if (depth > 16 || ++visited > 256) return {};
                    cur = unwrap_annot(cur);
                    if (!cur) return {};
                    if (is_app_named(cur, smtlib::OR)) {
                        auto cps = cur->as_app()->parameters();
                        for (size_t i = 0; i < cps.size(); ++i) {
                            chain.emplace_back(cur, i);
                            std::string r = dfs_true(cps[i], depth + 1);
                            if (!r.empty()) return r;
                            chain.pop_back();
                        }
                        return {};
                    }
                    return prove_true_lit(cur);
                };
                std::string base_id = dfs_true(atom, 0);
                if (!base_id.empty() && !chain.empty()) {
                    std::string cur_id = std::move(base_id);
                    for (size_t ci = chain.size(); ci > 0; --ci) {
                        auto [par, idx] = chain[ci - 1];
                        Term* child = unwrap_annot(par->as_app()->param(idx));
                        std::string s_on = "t" + std::to_string(next_t++);
                        step_buf << "(step " << s_on << " " << fmt_clause({raw_pos(par), raw_neg(child)})
                                 << " :rule or_neg :args (" << idx << "))\n";
                        std::string s_r = "t" + std::to_string(next_t++);
                        step_buf << "(step " << s_r << " " << fmt_clause({raw_pos(par)})
                                 << " :rule resolution :premises (" << s_on << " " << cur_id << "))\n";
                        stats.total_steps += 2; ++stats.verified_rules; ++stats.resolution_steps;
                        cur_id = std::move(s_r);
                    }
                    if (!is_proxy || raw_pos(atom) == unwrap_annot(l)) return cur_id;
                    std::string bbr = emit_bool_proxy_bridge(l, atom, false);
                    std::string s_fin = "t" + std::to_string(next_t++);
                    step_buf << "(step " << s_fin << " " << fmt_clause({l})
                             << " :rule resolution :premises (" << cur_id << " " << bbr << "))\n";
                    ++stats.total_steps; ++stats.resolution_steps;
                    return s_fin;
                }
            }
        }
    } else if (rule == ResoluteRule::IMP_MINUS && lits.size() <= 3) {
        for (Term* l : lits) {
            Term* atom = nullptr; bool neg = false;
            unwrap_proxy_target(l, atom, neg);
            if (!neg || !is_app_named(atom, smtlib::IMPLIES) || atom->as_app()->num_params() != 2) continue;
            Term* a = atom->as_app()->param(0);
            Term* b = atom->as_app()->param(1);
            if (auto id = try_all("implies_pos", "", {raw_neg(atom), raw_neg(a), raw_pos(b)}); !id.empty()) return id;
        }
    } else if (rule == ResoluteRule::IMP_PLUS && lits.size() <= 2) {
        for (Term* l : lits) {
            Term* atom = nullptr; bool neg = false;
            unwrap_proxy_target(l, atom, neg);
            if (neg || !is_app_named(atom, smtlib::IMPLIES) || atom->as_app()->num_params() != 2) continue;
            Term* a = atom->as_app()->param(0);
            Term* b = atom->as_app()->param(1);
            if (auto id = try_all("implies_neg1", "", {raw_pos(atom), raw_pos(a)}); !id.empty()) return id;
            if (auto id = try_all("implies_neg2", "", {raw_pos(atom), raw_neg(b)}); !id.empty()) return id;
        }
    } else if (rule == ResoluteRule::XOR_MINUS && lits.size() <= 3) {
        for (Term* l : lits) {
            Term* atom = nullptr; bool neg = false;
            unwrap_proxy_target(l, atom, neg);
            if (!neg || !is_app_named(atom, smtlib::XOR) || atom->as_app()->num_params() != 2) continue;
            Term* a = atom->as_app()->param(0);
            Term* b = atom->as_app()->param(1);
            if (auto id = try_all("xor_pos1", "", {raw_neg(atom), raw_pos(a), raw_pos(b)}); !id.empty()) return id;
            if (auto id = try_all("xor_pos2", "", {raw_neg(atom), raw_neg(a), raw_neg(b)}); !id.empty()) return id;
        }
    } else if (rule == ResoluteRule::XOR_PLUS && lits.size() <= 3) {
        for (Term* l : lits) {
            Term* atom = nullptr; bool neg = false;
            unwrap_proxy_target(l, atom, neg);
            if (neg || !is_app_named(atom, smtlib::XOR) || atom->as_app()->num_params() != 2) continue;
            Term* a = atom->as_app()->param(0);
            Term* b = atom->as_app()->param(1);
            if (auto id = try_all("xor_neg1", "", {raw_pos(atom), raw_pos(a), raw_neg(b)}); !id.empty()) return id;
            if (auto id = try_all("xor_neg2", "", {raw_pos(atom), raw_neg(a), raw_pos(b)}); !id.empty()) return id;
        }
    } else if ((rule == ResoluteRule::IFF_MINUS1 || rule == ResoluteRule::IFF_MINUS2 || rule == ResoluteRule::EQ_MINUS) && lits.size() <= 3) {
        for (Term* l : lits) {
            bool neg = false;
            Term* atom = strip_neg(l, neg);
            Term *a = nullptr, *b = nullptr;
            if (!neg || !is_eq_pair(atom, a, b) || !a->sort()->real_sort()->is_bool_sort()) continue;
            if (auto id = try_all("equiv_pos1", "", {raw_neg(atom), raw_pos(a), raw_neg(b)}); !id.empty()) return id;
            if (auto id = try_all("equiv_pos2", "", {raw_neg(atom), raw_neg(a), raw_pos(b)}); !id.empty()) return id;
        }
    } else if ((rule == ResoluteRule::IFF_PLUS1 || rule == ResoluteRule::IFF_PLUS2 || rule == ResoluteRule::EQ_PLUS) && lits.size() <= 3) {
        for (Term* l : lits) {
            bool neg = false;
            Term* atom = strip_neg(l, neg);
            Term *a = nullptr, *b = nullptr;
            if (neg || !is_eq_pair(atom, a, b) || !a->sort()->real_sort()->is_bool_sort()) continue;
            if (auto id = try_all("equiv_neg1", "", {raw_pos(atom), raw_neg(a), raw_neg(b)}); !id.empty()) return id;
            if (auto id = try_all("equiv_neg2", "", {raw_pos(atom), raw_pos(a), raw_pos(b)}); !id.empty()) return id;
        }
    } else if ((rule == ResoluteRule::ITE1 || rule == ResoluteRule::ITE2) && lits.size() <= 3) {
        for (Term* l : lits) {
            Term* atom = nullptr; bool neg = false;
            unwrap_proxy_target(l, atom, neg);
            if (!is_app_named(atom, smtlib::ITE) || atom->as_app()->num_params() != 3) continue;
            Term* c = atom->as_app()->param(0);
            Term* t = atom->as_app()->param(1);
            Term* e = atom->as_app()->param(2);
            if (!t->sort()->real_sort()->is_bool_sort()) continue;
            if (neg) {
                if (auto id = try_all("ite_pos1", "", {raw_neg(atom), raw_pos(c), raw_pos(e)}); !id.empty()) return id;
                if (auto id = try_all("ite_pos2", "", {raw_neg(atom), raw_neg(c), raw_pos(t)}); !id.empty()) return id;
            } else {
                if (auto id = try_all("ite_neg1", "", {raw_pos(atom), raw_pos(c), raw_neg(e)}); !id.empty()) return id;
                if (auto id = try_all("ite_neg2", "", {raw_pos(atom), raw_neg(c), raw_neg(t)}); !id.empty()) return id;
            }
        }
    } else if (rule == ResoluteRule::DISTINCT_MINUS && lits.size() == 2) {
        // (cl (not (distinct x_0 ... x_{n-1})) (not (= x_i x_j)))
        for (size_t k = 0; k < 2; ++k) {
            bool neg = false;
            Term* d_atom = strip_neg(lits[k], neg);
            if (!neg || !is_app_named(d_atom, smtlib::DISTINCT)) continue;
            auto ps = d_atom->as_app()->parameters();
            bool o_neg = false;
            Term* eq_atom = strip_neg(lits[1 - k], o_neg);
            Term *ea = nullptr, *eb = nullptr;
            if (!o_neg || !is_eq_pair(eq_atom, ea, eb)) continue;
            std::vector<Term*> neqs;
            int target_idx = -1;
            for (size_t i = 0; i < ps.size(); ++i) {
                for (size_t j = i + 1; j < ps.size(); ++j) {
                    Term* neq_ij = th.term(th.not_fun(), th.mk_eq(ps[i], ps[j]));
                    if ((ps[i] == ea && ps[j] == eb) || (ps[i] == eb && ps[j] == ea)) {
                        target_idx = static_cast<int>(neqs.size());
                    }
                    neqs.push_back(neq_ij);
                }
            }
            if (target_idx < 0 || neqs.empty()) continue;
            Term* rhs = (neqs.size() == 1) ? neqs[0] : th.term(th.and_fun(), neqs);
            Term* def_eq = th.mk_eq(d_atom, rhs);
            std::string s_def = "t" + std::to_string(next_t++);
            step_buf << "(step " << s_def << " " << fmt_clause({def_eq}) << " :rule distinct_elim)\n";
            std::string s_ep = "t" + std::to_string(next_t++);
            step_buf << "(step " << s_ep << " (cl " << fmt_term(neg_norm_lit(th, def_eq))
                     << " " << fmt_term(lits[k]) << " " << fmt_term(rhs) << ") :rule equiv_pos2)\n";
            std::string s_imp = "t" + std::to_string(next_t++);
            step_buf << "(step " << s_imp << " (cl " << fmt_term(lits[k]) << " " << fmt_term(rhs)
                     << ") :rule resolution :premises (" << s_ep << " " << s_def << "))\n";
            stats.total_steps += 3;
            stats.verified_rules += 2;
            ++stats.resolution_steps;
            if (neqs.size() == 1) {
                if (unwrap_annot(rhs) == unwrap_annot(lits[1 - k])) return s_imp;
                std::string ebr = emit_eq_symm_bridge(rhs, unwrap_annot(lits[1 - k]));
                if (ebr.empty()) return {};
                std::string s_sym = "t" + std::to_string(next_t++);
                step_buf << "(step " << s_sym << " " << fmt_clause(lits)
                         << " :rule resolution :premises (" << s_imp << " " << ebr << "))\n";
                ++stats.total_steps;
                ++stats.resolution_steps;
                return s_sym;
            }
            std::string s_ap = "t" + std::to_string(next_t++);
            step_buf << "(step " << s_ap << " (cl " << fmt_term(neg_norm_lit(th, rhs))
                     << " " << fmt_term(lits[1 - k]) << ") :rule and_pos :args (" << target_idx << "))\n";
            std::string s_out = "t" + std::to_string(next_t++);
            step_buf << "(step " << s_out << " " << fmt_clause(lits)
                     << " :rule resolution :premises (" << s_imp << " " << s_ap << "))\n";
            stats.total_steps += 2;
            ++stats.verified_rules;
            ++stats.resolution_steps;
            return s_out;
        }
    } else if (rule == ResoluteRule::DISTINCT_PLUS && lits.size() >= 2) {
        // (cl (distinct x_0 ... x_{n-1}) (= x_0 x_1) ... (= x_{n-2} x_{n-1}))
        for (size_t k = 0; k < lits.size(); ++k) {
            bool neg = false;
            Term* d_atom = strip_neg(lits[k], neg);
            if (neg || !is_app_named(d_atom, smtlib::DISTINCT)) continue;
            auto ps = d_atom->as_app()->parameters();
            if (ps.size() < 2) continue;
            if (ps.size() == 2 && lits.size() == 2) {
                Term* eq_canon = raw_eq(th, ps[0], ps[1]);
                Term* other = unwrap_annot(lits[1 - k]);
                bool oneg = false;
                Term* oatom = strip_neg(other, oneg);
                Term *oa = nullptr, *ob = nullptr;
                if (oneg || !is_eq_pair(oatom, oa, ob)) continue;
                bool same_dir = (oa == ps[0] && ob == ps[1]);
                bool flip_dir = (oa == ps[1] && ob == ps[0]);
                if (!same_dir && !flip_dir) continue;
                Term* neq_canon = th.term(th.not_fun(), eq_canon);
                Term* def_eq = th.mk_eq(d_atom, neq_canon);
                std::string s_def = "t" + std::to_string(next_t++);
                std::string s_ep = "t" + std::to_string(next_t++);
                std::string s_imp = "t" + std::to_string(next_t++);
                std::string s_nn = "t" + std::to_string(next_t++);
                std::string s_fin = "t" + std::to_string(next_t++);
                Term* nn_eq = th.term(th.not_fun(), neq_canon);
                Term* nnn_eq = th.term(th.not_fun(), nn_eq);
                step_buf << "(step " << s_def << " " << fmt_clause({def_eq}) << " :rule distinct_elim)\n";
                step_buf << "(step " << s_ep << " (cl " << fmt_term(neg_norm_lit(th, def_eq))
                         << " " << fmt_term(d_atom) << " " << fmt_term(nn_eq)
                         << ") :rule equiv_pos1)\n";
                step_buf << "(step " << s_imp << " (cl " << fmt_term(d_atom) << " "
                         << fmt_term(nn_eq)
                         << ") :rule resolution :premises (" << s_ep << " " << s_def << "))\n";
                step_buf << "(step " << s_nn << " (cl " << fmt_term(nnn_eq) << " " << fmt_term(eq_canon)
                         << ") :rule not_not)\n";
                step_buf << "(step " << s_fin << " (cl " << fmt_term(d_atom) << " " << fmt_term(eq_canon)
                         << ") :rule resolution :premises (" << s_imp << " " << s_nn << "))\n";
                stats.total_steps += 5;
                stats.verified_rules += 3;
                stats.resolution_steps += 2;
                if (same_dir) return s_fin;
                std::string ebr = emit_eq_symm_bridge(eq_canon, other);
                if (ebr.empty()) return {};
                std::string s_sym = "t" + std::to_string(next_t++);
                step_buf << "(step " << s_sym << " " << fmt_clause(lits)
                         << " :rule resolution :premises (" << s_fin << " " << ebr << "))\n";
                ++stats.total_steps;
                ++stats.resolution_steps;
                return s_sym;
            }
            if (ps.size() >= 3 && !ps[0]->sort()->real_sort()->is_bool_sort()) {
                // (cl (distinct x_0 ... x_{n-1}) (= x_0 x_1) ... (= x_{n-2} x_{n-1}))
                std::vector<Term*> neqs;
                std::vector<Term*> eqs;
                neqs.reserve(ps.size() * (ps.size() - 1) / 2);
                eqs.reserve(ps.size() * (ps.size() - 1) / 2);
                for (size_t i = 0; i < ps.size(); ++i) {
                    for (size_t j = i + 1; j < ps.size(); ++j) {
                        Term* eq_ij = raw_eq(th, ps[i], ps[j]);
                        eqs.push_back(eq_ij);
                        neqs.push_back(th.term(th.not_fun(), eq_ij));
                    }
                }
                // Verify every required pairwise equality is present in `lits` (same or flipped direction).
                std::vector<Term*> matched_target(eqs.size(), nullptr);
                std::vector<bool> flipped(eqs.size(), false);
                bool all_matched = true;
                for (size_t m = 0; m < eqs.size(); ++m) {
                    Term *ea = nullptr, *eb = nullptr;
                    is_eq_pair(eqs[m], ea, eb);
                    bool found = false;
                    for (size_t li = 0; li < lits.size(); ++li) {
                        if (li == k) continue;
                        Term* cand = unwrap_annot(lits[li]);
                        bool cneg = false;
                        Term* cat = strip_neg(cand, cneg);
                        Term *oa = nullptr, *ob = nullptr;
                        if (cneg || !is_eq_pair(cat, oa, ob)) continue;
                        if (oa == ea && ob == eb) {
                            matched_target[m] = cand; flipped[m] = false; found = true; break;
                        }
                        if (oa == eb && ob == ea) {
                            matched_target[m] = cand; flipped[m] = true; found = true; break;
                        }
                    }
                    if (!found) { all_matched = false; break; }
                }
                if (!all_matched || neqs.size() < 3) continue;
                Term* and_rhs = th.term(th.and_fun(), neqs);
                Term* def_eq = th.mk_eq(d_atom, and_rhs);
                std::string s_def = "t" + std::to_string(next_t++);
                std::string s_ep = "t" + std::to_string(next_t++);
                std::string s_imp = "t" + std::to_string(next_t++);
                step_buf << "(step " << s_def << " " << fmt_clause({def_eq}) << " :rule distinct_elim)\n";
                step_buf << "(step " << s_ep << " (cl " << fmt_term(neg_norm_lit(th, def_eq))
                         << " " << fmt_term(d_atom) << " " << fmt_term(th.term(th.not_fun(), and_rhs))
                         << ") :rule equiv_pos1)\n";
                step_buf << "(step " << s_imp << " (cl " << fmt_term(d_atom) << " "
                         << fmt_term(th.term(th.not_fun(), and_rhs))
                         << ") :rule resolution :premises (" << s_ep << " " << s_def << "))\n";
                stats.total_steps += 3;
                stats.verified_rules += 2;
                ++stats.resolution_steps;
                std::vector<Term*> na_lits;
                na_lits.reserve(neqs.size() + 1);
                na_lits.push_back(and_rhs);
                std::vector<Term*> cur_lits;
                cur_lits.reserve(neqs.size() + 1);
                cur_lits.push_back(d_atom);
                for (Term* nq : neqs) {
                    Term* nn = th.term(th.not_fun(), nq);
                    na_lits.push_back(nn);
                    cur_lits.push_back(nn);
                }
                std::string s_na = "t" + std::to_string(next_t++);
                std::string cur_id = "t" + std::to_string(next_t++);
                step_buf << "(step " << s_na << " " << fmt_clause(na_lits) << " :rule and_neg)\n";
                step_buf << "(step " << cur_id << " " << fmt_clause(cur_lits)
                         << " :rule resolution :premises (" << s_imp << " " << s_na << "))\n";
                stats.total_steps += 2;
                ++stats.verified_rules;
                ++stats.resolution_steps;
                for (size_t m = 0; m < eqs.size(); ++m) {
                    Term* nn = th.term(th.not_fun(), neqs[m]);
                    Term* nnn = th.term(th.not_fun(), nn);
                    std::string s_nn = "t" + std::to_string(next_t++);
                    step_buf << "(step " << s_nn << " (cl " << fmt_term(nnn) << " " << fmt_term(eqs[m])
                             << ") :rule not_not)\n";
                    cur_lits[1 + m] = eqs[m];
                    std::string s_r = "t" + std::to_string(next_t++);
                    step_buf << "(step " << s_r << " " << fmt_clause(cur_lits)
                             << " :rule resolution :premises (" << cur_id << " " << s_nn << "))\n";
                    stats.total_steps += 2;
                    ++stats.verified_rules;
                    ++stats.resolution_steps;
                    cur_id = std::move(s_r);
                    if (flipped[m]) {
                        std::string ebr = emit_eq_symm_bridge(eqs[m], matched_target[m]);
                        if (ebr.empty()) { cur_id.clear(); break; }
                        cur_lits[1 + m] = matched_target[m];
                        std::string s_sym = "t" + std::to_string(next_t++);
                        step_buf << "(step " << s_sym << " " << fmt_clause(cur_lits)
                                 << " :rule resolution :premises (" << cur_id << " " << ebr << "))\n";
                        ++stats.total_steps;
                        ++stats.resolution_steps;
                        cur_id = std::move(s_sym);
                    }
                }
                if (!cur_id.empty()) return cur_id;
            }
        }
    }
    return {};
}

std::string AletheExporter::try_emit_bool_em(const std::vector<Term*>& lits) {
    if (lits.size() != 2) return {};
    Term *a0 = nullptr, *b0 = nullptr, *a1 = nullptr, *b1 = nullptr;
    bool n0 = false, n1 = false;
    Term* at0 = strip_neg(lits[0], n0);
    Term* at1 = strip_neg(lits[1], n1);
    if (n0 || n1 || !is_eq_pair(at0, a0, b0) || !is_eq_pair(at1, a1, b1)) return {};
    auto unpack = [&](Term* a, Term* b, Term*& p, bool& is_true, bool& const_first) -> bool {
        if (a == th.true_term() && b->sort()->real_sort()->is_bool_sort()) { p = b; is_true = true; const_first = true; return true; }
        if (b == th.true_term() && a->sort()->real_sort()->is_bool_sort()) { p = a; is_true = true; const_first = false; return true; }
        if (a == th.false_term() && b->sort()->real_sort()->is_bool_sort()) { p = b; is_true = false; const_first = true; return true; }
        if (b == th.false_term() && a->sort()->real_sort()->is_bool_sort()) { p = a; is_true = false; const_first = false; return true; }
        return false;
    };
    Term *p0 = nullptr, *p1 = nullptr;
    bool t0 = false, cf0 = false, t1 = false, cf1 = false;
    if (!unpack(a0, b0, p0, t0, cf0) || !unpack(a1, b1, p1, t1, cf1)) return {};
    if (p0 != p1 || t0 == t1) return {};
    Term* eq_true_lit = t0 ? lits[0] : lits[1];
    Term* eq_false_lit = t0 ? lits[1] : lits[0];
    std::string b1_id = emit_bool_proxy_bridge(eq_true_lit, p0, false);
    std::string b2_id = emit_bool_proxy_bridge(eq_false_lit, p0, true);
    std::string rid = "t" + std::to_string(next_t++);
    step_buf << "(step " << rid << " " << fmt_clause(lits)
             << " :rule resolution :premises (" << b1_id << " " << b2_id << "))\n";
    ++stats.total_steps;
    ++stats.resolution_steps;
    return rid;
}

std::string AletheExporter::try_emit_la_diseq_bridge(const std::vector<Term*>& lits) {
    if (lits.size() != 3) return {};
    for (size_t ei = 0; ei < 3; ++ei) {
        bool neg = false;
        Term* atom = strip_neg(lits[ei], neg);
        Term *a = nullptr, *b = nullptr;
        if (neg || !is_eq_pair(atom, a, b) ||
            !a->sort()->is_numeric_sort() || !b->sort()->is_numeric_sort()) continue;
        Sort* leq_sorts[2] = {a->sort(), b->sort()};
        FunctionSymbol* leq_fn = th.get_function(smtlib::LEQ, leq_sorts);
        if (!leq_fn) continue;
        Term* le_ab = th.term(leq_fn, a, b);
        Sort* leq_sorts_rev[2] = {b->sort(), a->sort()};
        FunctionSymbol* leq_fn_rev = th.get_function(smtlib::LEQ, leq_sorts_rev);
        if (!leq_fn_rev) continue;
        Term* le_ba = th.term(leq_fn_rev, b, a);
        Term* nle_ab = th.term(th.not_fun(), le_ab);
        Term* nle_ba = th.term(th.not_fun(), le_ba);
        Term* oth[2] = {lits[(ei + 1) % 3], lits[(ei + 2) % 3]};
        // Try matching `(oth[0], oth[1])` to `(nle_ab, nle_ba)` in either order.
        for (int perm = 0; perm < 2; ++perm) {
            Term* o0 = oth[perm];
            Term* o1 = oth[1 - perm];
            auto prove_imp = [&](Term* concl_lit, Term* hyp_pos_le) -> std::pair<std::string, std::vector<Rational>> {
                if (concl_lit == neg_norm_lit(th, hyp_pos_le)) return {"EXACT", {}};
                std::vector<Term*> pair{concl_lit, hyp_pos_le};
                if (is_exact_farkas_ex(pair, {Rational::one(), Rational::one()}, false)) {
                    return {"la_generic", {Rational::one(), Rational::one()}};
                }
                std::vector<Rational> cs;
                if (solve_farkas_coeffs_mode(pair, false, cs)) {
                    return {"la_generic", std::move(cs)};
                }
                if (is_exact_farkas_ex(pair, {Rational::one(), Rational::one()}, true) ||
                    solve_farkas_coeffs_mode(pair, true, cs)) {
                    return {"lia_generic", {}};
                }
                return {"", {}};
            };
            auto [r0, c0] = prove_imp(o0, le_ab);
            auto [r1, c1] = prove_imp(o1, le_ba);
            if (r0.empty() || r1.empty()) continue;
            std::string raw_d = "t" + std::to_string(next_t++);
            step_buf << "(step " << raw_d << " (cl (or " << fmt_term(lits[ei])
                     << " " << fmt_term(nle_ab) << " " << fmt_term(nle_ba)
                     << ")) :rule la_disequality)\n";
            std::string cur_id = "t" + std::to_string(next_t++);
            step_buf << "(step " << cur_id << " (cl " << fmt_term(lits[ei])
                     << " " << fmt_term(nle_ab) << " " << fmt_term(nle_ba)
                     << ") :rule or :premises (" << raw_d << "))\n";
            stats.total_steps += 2; stats.verified_rules += 2;
            std::vector<Term*> cur{lits[ei], norm_lit(th, nle_ab), norm_lit(th, nle_ba)};
            auto apply_step = [&](const std::string& rkind, const std::vector<Rational>& rcs, Term* hyp_pos_le, Term* target_o) {
                if (rkind == "EXACT") return;
                Term* npiv = neg_norm_lit(th, hyp_pos_le);
                std::string sid = "t" + std::to_string(next_t++);
                step_buf << "(step " << sid << " (cl " << fmt_term(target_o)
                         << " " << fmt_term(hyp_pos_le) << ") :rule " << rkind;
                if (rkind == "la_generic") step_buf << " :args (" << fmt_la_generic_args({target_o, hyp_pos_le}, rcs) << ")";
                step_buf << ")\n";
                ++stats.total_steps; ++stats.verified_rules;
                std::vector<Term*> nxt;
                std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen;
                for (Term* x : cur) if (x != npiv && seen.insert(x).second) nxt.push_back(x);
                if (seen.insert(target_o).second) nxt.push_back(target_o);
                std::string rid = "t" + std::to_string(next_t++);
                step_buf << "(step " << rid << " " << fmt_clause(nxt)
                         << " :rule resolution :premises (" << cur_id << " " << sid << "))\n";
                ++stats.total_steps; ++stats.resolution_steps;
                cur_id = std::move(rid);
                cur = std::move(nxt);
            };
            apply_step(r0, c0, le_ab, o0);
            apply_step(r1, c1, le_ba, o1);
            return cur_id;
        }
    }
    return {};
}

} // namespace helix::alethe_detail

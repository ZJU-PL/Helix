#include "proof/alethe_proof_internal.hpp"
#include "logic/smtlib_constants.hpp"
#include "logic/term_utils.hpp"

#include <algorithm>
#include <functional>
#include <unordered_map>
#include <unordered_set>

namespace helix::alethe_detail {

uint64_t AletheExporter::strip_bool_proxy_key(Term* lit) {
    Term* atom = nullptr; bool neg = false;
    unwrap_proxy_target(lit, atom, neg);
    Term* n = neg ? neg_norm_lit(th, atom) : norm_lit(th, atom);
    return n ? static_cast<uint64_t>(n->id()) : 0ULL;
}

std::vector<uint64_t> AletheExporter::make_norm_key(const std::vector<Term*>& ls) {
    std::vector<uint64_t> k;
    k.reserve(ls.size());
    for (Term* l : ls) {
        Term* nl = norm_lit(th, l);
        k.push_back(nl ? static_cast<uint64_t>(nl->id()) : 0ULL);
    }
    std::sort(k.begin(), k.end());
    k.erase(std::unique(k.begin(), k.end()), k.end());
    return k;
}

std::vector<uint64_t> AletheExporter::make_lifted_key(const std::vector<Term*>& ls) {
    std::vector<uint64_t> k;
    k.reserve(ls.size());
    for (Term* l : ls) {
        Term* ll = lift_proxies(l, nullptr);
        Term* nl = norm_lit(th, ll);
        k.push_back(nl ? static_cast<uint64_t>(nl->id()) : 0ULL);
    }
    std::sort(k.begin(), k.end());
    k.erase(std::unique(k.begin(), k.end()), k.end());
    return k;
}

std::vector<uint64_t> AletheExporter::make_stripped_key(const std::vector<Term*>& ls) {
    std::vector<uint64_t> k;
    k.reserve(ls.size());
    for (Term* l : ls) k.push_back(strip_bool_proxy_key(l));
    std::sort(k.begin(), k.end());
    k.erase(std::unique(k.begin(), k.end()), k.end());
    return k;
}

std::vector<uint64_t> AletheExporter::make_canon_key(const std::vector<Term*>& ls, bool lift) {
    std::vector<uint64_t> k;
    k.reserve(ls.size());
    for (Term* l : ls) {
        Term* ll = (lift && !orig_to_proxy_term.empty()) ? lift_proxies(l, nullptr) : unwrap_annot(l);
        bool ok = false;
        uint64_t ch = canon_ineq_hash(th, ll, true, ok);
        if (!ok) {
            Term* nl = norm_lit(th, ll);
            ch = nl ? (static_cast<uint64_t>(nl->id()) ^ 0xA5A5A5A55A5A5A5AULL) : 0ULL;
        }
        k.push_back(ch);
    }
    std::sort(k.begin(), k.end());
    k.erase(std::unique(k.begin(), k.end()), k.end());
    return k;
}

void AletheExporter::build_deriv_table() {
    if (ctx && !ctx->assertions.empty()) {
        constexpr size_t kMaxDerivNodes = 16384;
        std::vector<std::pair<int, int>> bfs; // (node_idx, depth)
        auto push_node = [&](DerivNode dn, int depth) -> int {
            if (deriv_nodes.size() >= kMaxDerivNodes) return -1;
            int idx = static_cast<int>(deriv_nodes.size());
            if (!dn.is_cl && dn.raw_lits.size() == 1) {
                if (deriv_by_unit.count(dn.raw_lits[0])) return -1;
                deriv_by_unit.emplace(dn.raw_lits[0], idx);
            }
            auto nk = make_norm_key(dn.raw_lits);
            deriv_by_norm.emplace(nk, idx);
            std::vector<uint64_t> lk;
            if (!orig_to_proxy_term.empty()) {
                lk = make_lifted_key(dn.raw_lits);
                deriv_by_lifted.emplace(lk, idx);
            }
            auto sk = make_stripped_key(dn.raw_lits);
            deriv_by_stripped.emplace(sk, idx);
            if (dn.raw_lits.size() >= 2 && dn.raw_lits.size() <= 512) {
                auto ck = make_canon_key(dn.raw_lits, false);
                deriv_by_canon.emplace(std::move(ck), idx);
                if (!orig_to_proxy_term.empty()) {
                    auto ckl = make_canon_key(dn.raw_lits, true);
                    deriv_by_canon.emplace(std::move(ckl), idx);
                }
            }
            if (dn.raw_lits.size() <= 8) {
                auto& bucket = deriv_by_len[dn.raw_lits.size()];
                if (bucket.size() < 512) bucket.push_back(idx);
            }
            if (dn.raw_lits.size() >= 2 && dn.raw_lits.size() <= 8) {
                for (uint64_t id : nk) {
                    if (!id) continue;
                    auto& mb = deriv_by_member[id];
                    if (mb.size() < 512 && (mb.empty() || mb.back() != idx)) mb.push_back(idx);
                }
                for (uint64_t id : lk) {
                    if (!id) continue;
                    auto& mb = deriv_by_member[id];
                    if (mb.size() < 512 && (mb.empty() || mb.back() != idx)) mb.push_back(idx);
                }
            }
            deriv_nodes.push_back(std::move(dn));
            if (depth < 4096) bfs.emplace_back(idx, depth);
            return idx;
        };
        for (Term* a : ctx->assertions) {
            Term* raw = unwrap_annot(a);
            if (!raw) continue;
            raw = unwrap_annot(formula_unlet(raw));
            if (!raw) continue;
            push_node(DerivNode{{raw}, false, -1, nullptr, -1, false, 0, false, {}}, 0);
        }
        for (size_t qi = 0; qi < bfs.size() && deriv_nodes.size() < kMaxDerivNodes; ++qi) {
            auto [pidx, depth] = bfs[qi];
            if (deriv_nodes[pidx].is_cl) {
                if (deriv_nodes[pidx].raw_lits.size() == 2) {
                    Term* l0 = unwrap_annot(deriv_nodes[pidx].raw_lits[0]);
                    Term* l1 = unwrap_annot(deriv_nodes[pidx].raw_lits[1]);
                    Term* not_true = th.term(th.not_fun(), th.true_term());
                    if (l0 == th.false_term()) {
                        push_node(DerivNode{{l1}, false, pidx, nullptr, -1, false, 1, false, {}}, depth + 1);
                    } else if (l1 == th.false_term()) {
                        push_node(DerivNode{{l0}, false, pidx, nullptr, -1, false, 1, false, {}}, depth + 1);
                    } else if (l0 == not_true) {
                        push_node(DerivNode{{l1}, false, pidx, nullptr, -1, false, 2, false, {}}, depth + 1);
                    } else if (l1 == not_true) {
                        push_node(DerivNode{{l0}, false, pidx, nullptr, -1, false, 2, false, {}}, depth + 1);
                    }
                }
                continue;
            }
            if (deriv_nodes[pidx].raw_lits.size() != 1) continue;
            Term* f = unwrap_annot(deriv_nodes[pidx].raw_lits[0]);
            if (!f || !f->is_application()) continue;
            auto* app = f->as_app();
            std::string_view fn = app->function()->name();
            auto ps = app->parameters();
            auto add_u = [&](Term* u, const char* r, int ai = -1, bool nn = false) {
                push_node(DerivNode{{unwrap_annot(u)}, false, pidx, r, ai, nn, 0, false, {}}, depth + 1);
            };
            auto add_c = [&](std::vector<Term*> cs, const char* r) {
                push_node(DerivNode{std::move(cs), true, pidx, r, -1, false, 0, false, {}}, depth + 1);
            };
            if (fn == smtlib::AND && !ps.empty()) {
                for (size_t i = 0; i < ps.size(); ++i) add_u(ps[i], "and", static_cast<int>(i));
            } else if (fn == smtlib::OR && !ps.empty()) {
                std::vector<Term*> cs; cs.reserve(ps.size());
                for (Term* p : ps) cs.push_back(unwrap_annot(p));
                add_c(std::move(cs), "or");
            } else if (fn == smtlib::DISTINCT && ps.size() == 2) {
                Term* d0 = unwrap_annot(ps[0]);
                Term* d1 = unwrap_annot(ps[1]);
                push_node(DerivNode{{th.term(th.not_fun(), raw_eq(th, d0, d1))},
                                    false, pidx, nullptr, -1, false, 0, true, {}}, depth + 1);
            } else if (fn == smtlib::IMPLIES && ps.size() == 2) {
                add_c({th.term(th.not_fun(), unwrap_annot(ps[0])), unwrap_annot(ps[1])}, "implies");
            } else if (fn == smtlib::ITE && ps.size() == 3 && ps[1]->sort()->real_sort()->is_bool_sort()) {
                add_c({unwrap_annot(ps[0]), unwrap_annot(ps[2])}, "ite1");
                add_c({th.term(th.not_fun(), unwrap_annot(ps[0])), unwrap_annot(ps[1])}, "ite2");
            } else if (fn == smtlib::XOR && ps.size() == 2) {
                add_c({unwrap_annot(ps[0]), unwrap_annot(ps[1])}, "xor1");
                add_c({th.term(th.not_fun(), unwrap_annot(ps[0])), th.term(th.not_fun(), unwrap_annot(ps[1]))}, "xor2");
            } else if (fn == smtlib::EQUALS && ps.size() == 2 && ps[0]->sort()->real_sort()->is_bool_sort()) {
                add_c({th.term(th.not_fun(), unwrap_annot(ps[0])), unwrap_annot(ps[1])}, "equiv1");
                add_c({unwrap_annot(ps[0]), th.term(th.not_fun(), unwrap_annot(ps[1]))}, "equiv2");
            } else if (fn == smtlib::NOT && ps.size() == 1) {
                Term* inner = unwrap_annot(ps[0]);
                if (!inner || !inner->is_application()) continue;
                auto* iapp = inner->as_app();
                std::string_view ifn = iapp->function()->name();
                auto ips = iapp->parameters();
                if (ifn == smtlib::NOT && ips.size() == 1) {
                    add_u(ips[0], "not_not", -1, true);
                } else if (ifn == smtlib::OR && !ips.empty()) {
                    for (size_t i = 0; i < ips.size(); ++i) {
                        add_u(th.term(th.not_fun(), unwrap_annot(ips[i])), "not_or", static_cast<int>(i));
                    }
                } else if (ifn == smtlib::AND && !ips.empty()) {
                    std::vector<Term*> cs; cs.reserve(ips.size());
                    for (Term* p : ips) cs.push_back(th.term(th.not_fun(), unwrap_annot(p)));
                    add_c(std::move(cs), "not_and");
                } else if (ifn == smtlib::IMPLIES && ips.size() == 2) {
                    add_u(ips[0], "not_implies1");
                    add_u(th.term(th.not_fun(), unwrap_annot(ips[1])), "not_implies2");
                } else if (ifn == smtlib::ITE && ips.size() == 3 && ips[1]->sort()->real_sort()->is_bool_sort()) {
                    add_c({unwrap_annot(ips[0]), th.term(th.not_fun(), unwrap_annot(ips[2]))}, "not_ite1");
                    add_c({th.term(th.not_fun(), unwrap_annot(ips[0])), th.term(th.not_fun(), unwrap_annot(ips[1]))}, "not_ite2");
                } else if (ifn == smtlib::XOR && ips.size() == 2) {
                    add_c({unwrap_annot(ips[0]), th.term(th.not_fun(), unwrap_annot(ips[1]))}, "not_xor1");
                    add_c({th.term(th.not_fun(), unwrap_annot(ips[0])), unwrap_annot(ips[1])}, "not_xor2");
                } else if (ifn == smtlib::EQUALS && ips.size() == 2 && ips[0]->sort()->real_sort()->is_bool_sort()) {
                    add_c({unwrap_annot(ips[0]), unwrap_annot(ips[1])}, "not_equiv1");
                    add_c({th.term(th.not_fun(), unwrap_annot(ips[0])), th.term(th.not_fun(), unwrap_annot(ips[1]))}, "not_equiv2");
                }
            }
        }
    }
}

std::string AletheExporter::materialize_deriv(int idx) {
    std::vector<int> chain;
    for (int cur = idx; cur >= 0; cur = deriv_nodes[cur].parent) {
        if (!deriv_nodes[cur].emitted_id.empty()) break;
        chain.push_back(cur);
    }
    std::reverse(chain.begin(), chain.end());
    for (int k : chain) {
        DerivNode& dn = deriv_nodes[k];
        if (dn.parent < 0) {
            dn.emitted_id = emit_assume(dn.raw_lits[0]);
        } else if (dn.strip_const_kind != 0) {
            const std::string& pid = deriv_nodes[dn.parent].emitted_id;
            std::string cid = (dn.strip_const_kind == 1) ? get_false_id() : get_true_id();
            std::string s_r = "t" + std::to_string(next_t++);
            step_buf << "(step " << s_r << " " << fmt_clause(dn.raw_lits)
                     << " :rule resolution :premises (" << pid << " " << cid << "))\n";
            ++stats.total_steps; ++stats.resolution_steps;
            dn.emitted_id = std::move(s_r);
        } else if (dn.is_distinct2_eq) {
            const std::string& pid = deriv_nodes[dn.parent].emitted_id;
            Term* d_atom = unwrap_annot(deriv_nodes[dn.parent].raw_lits[0]);
            Term* neq_t = dn.raw_lits[0];
            Term* def_eq = th.mk_eq(d_atom, neq_t);
            std::string s_de = "t" + std::to_string(next_t++);
            step_buf << "(step " << s_de << " (cl " << fmt_term(def_eq) << ") :rule distinct_elim)\n";
            std::string s_ep = "t" + std::to_string(next_t++);
            step_buf << "(step " << s_ep << " "
                     << fmt_clause({th.term(th.not_fun(), def_eq), th.term(th.not_fun(), d_atom), neq_t})
                     << " :rule equiv_pos2)\n";
            std::string s_r1 = "t" + std::to_string(next_t++);
            step_buf << "(step " << s_r1 << " "
                     << fmt_clause({th.term(th.not_fun(), d_atom), neq_t})
                     << " :rule resolution :premises (" << s_ep << " " << s_de << "))\n";
            std::string s_r2 = "t" + std::to_string(next_t++);
            step_buf << "(step " << s_r2 << " (cl " << fmt_term(neq_t)
                     << ") :rule resolution :premises (" << pid << " " << s_r1 << "))\n";
            stats.total_steps += 4;
            stats.verified_rules += 2;
            stats.resolution_steps += 2;
            dn.emitted_id = std::move(s_r2);
        } else if (dn.is_not_not) {
            const std::string& pid = deriv_nodes[dn.parent].emitted_id;
            Term* outer = deriv_nodes[dn.parent].raw_lits[0];
            Term* tgt = dn.raw_lits[0];
            Term* n_outer = th.term(th.not_fun(), outer);
            std::string s_nn = "t" + std::to_string(next_t++);
            step_buf << "(step " << s_nn << " " << fmt_clause({n_outer, tgt}) << " :rule not_not)\n";
            std::string s_r = "t" + std::to_string(next_t++);
            step_buf << "(step " << s_r << " " << fmt_clause({tgt})
                     << " :rule resolution :premises (" << pid << " " << s_nn << "))\n";
            stats.total_steps += 2; ++stats.verified_rules; ++stats.resolution_steps;
            dn.emitted_id = std::move(s_r);
        } else {
            const std::string& pid = deriv_nodes[dn.parent].emitted_id;
            std::string tid = "t" + std::to_string(next_t++);
            step_buf << "(step " << tid << " " << fmt_clause(dn.raw_lits)
                     << " :rule " << dn.rule << " :premises (" << pid << ")";
            if (dn.arg_idx >= 0) step_buf << " :args (" << dn.arg_idx << ")";
            step_buf << ")\n";
            ++stats.total_steps; ++stats.verified_rules;
            dn.emitted_id = std::move(tid);
        }
    }
    return deriv_nodes[idx].emitted_id;
}

bool AletheExporter::try_bridge_derived_clause(int didx, const std::vector<Term*>& target_lits,
                                               std::string& out_id, std::vector<Term*>& out_raw_lits) {
    const DerivNode& dn = deriv_nodes[didx];
    const auto& src = dn.raw_lits;
    if (src.size() != target_lits.size()) return false;
    // Match each `src[i]` to a distinct `target_lits[j]`.
    auto is_feq_local = [&](Term* a, Term* b) -> bool {
        a = unwrap_annot(a); b = unwrap_annot(b);
        bool na = is_app_named(a, smtlib::NOT) && a->as_app()->num_params() == 1;
        bool nb = is_app_named(b, smtlib::NOT) && b->as_app()->num_params() == 1;
        if (na != nb) return false;
        if (na) { a = unwrap_annot(a->as_app()->param(0)); b = unwrap_annot(b->as_app()->param(0)); }
        Term *a0 = nullptr, *a1 = nullptr, *b0 = nullptr, *b1 = nullptr;
        return is_eq_pair(a, a0, a1) && is_eq_pair(b, b0, b1) &&
               a0 != a1 && fmt_term(a0) != fmt_term(a1) && a0 == b1 && a1 == b0;
    };
    std::vector<int> match(src.size(), -1);
    std::vector<int> bkind(src.size(), 0); // 0=exact, 1=bool_proxy, 2=la_equiv, 3=eq_symm, 4=not_not, 5=eq_refl, 6=lia_equiv
    std::vector<bool> used(target_lits.size(), false);
    if (src.size() > 8) {
        if (src.size() > 512) return false;
        std::unordered_map<Term*, std::vector<size_t>, TermPtrHash, TermPtrEq> exact_idx;
        std::unordered_map<uint64_t, std::vector<size_t>> la_idx;
        std::unordered_map<uint64_t, std::vector<size_t>> lia_idx;
        for (size_t j = 0; j < target_lits.size(); ++j) {
            Term* tl = unwrap_annot(target_lits[j]);
            exact_idx[tl].push_back(j);
            bool ok = false;
            uint64_t h0 = canon_ineq_hash(th, tl, false, ok);
            if (ok) la_idx[h0].push_back(j);
            uint64_t h1 = canon_ineq_hash(th, tl, true, ok);
            if (ok) lia_idx[h1].push_back(j);
        }
        for (size_t i = 0; i < src.size(); ++i) {
            Term* sl = unwrap_annot(src[i]);
            Term* sl_l = orig_to_proxy_term.empty() ? sl : lift_proxies(sl, nullptr);
            int hit = -1; int bk = 0;
            for (Term* cand : {sl, sl_l}) {
                if (auto eit = exact_idx.find(cand); eit != exact_idx.end()) {
                    for (size_t j : eit->second) {
                        if (!used[j]) { hit = static_cast<int>(j); bk = 0; break; }
                    }
                }
                if (hit >= 0) break;
            }
            if (hit < 0) {
                bool ok = false;
                uint64_t h0 = canon_ineq_hash(th, sl_l, false, ok);
                Term* neg_sl = neg_norm_lit(th, sl_l);
                if (ok) {
                    if (auto lit = la_idx.find(h0); lit != la_idx.end()) {
                        for (size_t j : lit->second) {
                            if (used[j]) continue;
                            if (is_exact_farkas_ex({target_lits[j], neg_sl}, {Rational::one(), Rational::one()}, false)) {
                                hit = static_cast<int>(j); bk = 2; break;
                            }
                        }
                    }
                }
                if (hit < 0) {
                    uint64_t h1 = canon_ineq_hash(th, sl_l, true, ok);
                    if (ok) {
                        if (auto lit = lia_idx.find(h1); lit != lia_idx.end()) {
                            for (size_t j : lit->second) {
                                if (used[j]) continue;
                                if (is_exact_farkas_ex({target_lits[j], neg_sl}, {Rational::one(), Rational::one()}, true)) {
                                    hit = static_cast<int>(j); bk = 6; break;
                                }
                            }
                        }
                    }
                }
            }
            if (hit < 0) return false;
            used[static_cast<size_t>(hit)] = true;
            match[i] = hit;
            bkind[i] = bk;
        }
    } else for (size_t i = 0; i < src.size(); ++i) {
        Term* sl = unwrap_annot(src[i]);
        Term* sl_l = orig_to_proxy_term.empty() ? sl : lift_proxies(sl, nullptr);
        int hit = -1; int bk = 0;
        for (size_t j = 0; j < target_lits.size(); ++j) {
            Term* tl = unwrap_annot(target_lits[j]);
            if (!used[j] && (tl == sl || tl == sl_l)) { hit = static_cast<int>(j); bk = 0; break; }
        }
        if (hit < 0) {
            for (size_t j = 0; j < target_lits.size(); ++j) {
                if (used[j]) continue;
                Term* tl = unwrap_annot(target_lits[j]);
                if (is_feq_local(sl, tl) || (sl_l != sl && is_feq_local(sl_l, tl))) {
                    hit = static_cast<int>(j); bk = 3; break;
                }
            }
        }
        if (hit < 0) {
            for (size_t j = 0; j < target_lits.size(); ++j) {
                if (used[j]) continue;
                bool neg = false; Term* atom = strip_neg(sl_l, neg);
                bool need_br = false;
                if (match_bool_proxy(target_lits[j], atom, neg, need_br)) {
                    if (need_br) {
                        // Avoid `equiv_neg1`/`equiv_neg2` duplicate `(not true)`/`false` on `(= true true)`/`(= false false)`.
                        Term* tatom = nullptr; bool tneg = false;
                        tatom = strip_neg(target_lits[j], tneg);
                        Term *ta = nullptr, *tb = nullptr;
                        if (atom == th.true_term() || atom == th.false_term()) {
                            if (src.size() == 1 && !tneg && is_eq_pair(tatom, ta, tb) && ta == tb) {
                                hit = static_cast<int>(j); bk = 5; break;
                            }
                            continue;
                        }
                        hit = static_cast<int>(j); bk = 1; break;
                    }
                    if (sl_l != target_lits[j] && norm_lit(th, sl_l) == norm_lit(th, target_lits[j])) {
                        // double-negation stripping
                        hit = static_cast<int>(j); bk = 4; break;
                    }
                }
            }
        }
        if (hit < 0 && src.size() <= 8) {
            Term* neg_sl = neg_norm_lit(th, sl_l);
            std::vector<Rational> cs;
            for (size_t j = 0; j < target_lits.size(); ++j) {
                if (used[j]) continue;
                if (is_exact_farkas_ex({target_lits[j], neg_sl}, {Rational::one(), Rational::one()}, false) ||
                    solve_farkas_coeffs_mode({target_lits[j], neg_sl}, false, cs)) {
                    hit = static_cast<int>(j); bk = 2; break;
                }
            }
            if (hit < 0) {
                for (size_t j = 0; j < target_lits.size(); ++j) {
                    if (used[j]) continue;
                    if (is_exact_farkas_ex({target_lits[j], neg_sl}, {Rational::one(), Rational::one()}, true) ||
                        solve_farkas_coeffs_mode({target_lits[j], neg_sl}, true, cs)) {
                        hit = static_cast<int>(j); bk = 6; break;
                    }
                }
            }
        }
        if (hit < 0) return false;
        used[static_cast<size_t>(hit)] = true;
        match[i] = hit;
        bkind[i] = bk;
    }
    if (src.size() == 1 && bkind[0] == 5) {
        Term* tl = unwrap_annot(target_lits[static_cast<size_t>(match[0])]);
        std::string rf = "t" + std::to_string(next_t++);
        step_buf << "(step " << rf << " (cl " << fmt_term(tl) << ") :rule eq_reflexive)\n";
        ++stats.total_steps; ++stats.verified_rules;
        out_id = std::move(rf);
        out_raw_lits = {tl};
        return true;
    }
    std::string cur_id = materialize_deriv(didx);
    std::vector<Term*> cur = src;
    for (size_t i = 0; i < src.size(); ++i) {
        if (bkind[i] == 0) continue;
        Term* sl = unwrap_annot(src[i]);
        Term* sl_l = orig_to_proxy_term.empty() ? sl : lift_proxies(sl, nullptr);
        Term* tl = unwrap_annot(target_lits[static_cast<size_t>(match[i])]);
        if (std::find(cur.begin(), cur.end(), sl) == cur.end()) continue;
        if (bkind[i] == 4 || bkind[i] == 2 || bkind[i] == 6) {
            Term* step_bl = sl;
            while (step_bl != tl && is_app_named(step_bl, smtlib::NOT) && step_bl->as_app()->num_params() == 1) {
                Term* mid = unwrap_annot(step_bl->as_app()->param(0));
                if (!mid || !is_app_named(mid, smtlib::NOT) || mid->as_app()->num_params() != 1) break;
                Term* next_bl = unwrap_annot(mid->as_app()->param(0));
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
                cur_id = std::move(rid); cur = std::move(nxt); step_bl = next_bl;
            }
            if (bkind[i] == 4 || step_bl == tl) continue;
            Term* bridge_bl = (orig_to_proxy_term.empty() ? step_bl : lift_proxies(step_bl, nullptr));
            std::string prem_id;
            if (bridge_bl != step_bl) {
                // Check proxy-lifted equivalence and emit against `step_bl` (expanded via `define-fun`).
                Term* neg_step = (is_app_named(step_bl, smtlib::NOT) && step_bl->as_app()->num_params() == 1)
                    ? unwrap_annot(step_bl->as_app()->param(0))
                    : th.term(th.not_fun(), step_bl);
                Term* neg_bridge = (is_app_named(bridge_bl, smtlib::NOT) && bridge_bl->as_app()->num_params() == 1)
                    ? unwrap_annot(bridge_bl->as_app()->param(0))
                    : th.term(th.not_fun(), bridge_bl);
                std::vector<Rational> cs;
                if (is_exact_farkas_ex({tl, neg_bridge}, {Rational::one(), Rational::one()}, false)) {
                    prem_id = "t" + std::to_string(next_t++);
                    step_buf << "(step " << prem_id << " " << fmt_clause({tl, neg_step})
                             << " :rule la_generic :args (1 1))\n";
                    ++stats.total_steps; ++stats.verified_rules;
                } else if (solve_farkas_coeffs_mode({tl, neg_bridge}, false, cs)) {
                    prem_id = "t" + std::to_string(next_t++);
                    step_buf << "(step " << prem_id << " " << fmt_clause({tl, neg_step})
                             << " :rule la_generic :args (" << fmt_la_generic_args({tl, neg_bridge}, cs) << "))\n";
                    ++stats.total_steps; ++stats.verified_rules;
                } else if (bkind[i] == 6 &&
                           (is_exact_farkas_ex({tl, neg_bridge}, {Rational::one(), Rational::one()}, true) ||
                            solve_farkas_coeffs_mode({tl, neg_bridge}, true, cs))) {
                    prem_id = "t" + std::to_string(next_t++);
                    step_buf << "(step " << prem_id << " " << fmt_clause({tl, neg_step})
                             << " :rule lia_generic)\n";
                    ++stats.total_steps; ++stats.verified_rules;
                }
            } else {
                prem_id = try_emit_la_equiv_bridge(tl, step_bl, bkind[i] == 6);
            }
            if (prem_id.empty()) return false;
            std::vector<Term*> nxt;
            std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen;
            for (Term* x : cur) if (x != step_bl && seen.insert(x).second) nxt.push_back(x);
            if (seen.insert(tl).second) nxt.push_back(tl);
            std::string rid = "t" + std::to_string(next_t++);
            step_buf << "(step " << rid << " " << fmt_clause(nxt)
                     << " :rule resolution :premises (" << cur_id << " " << prem_id << "))\n";
            ++stats.total_steps; ++stats.resolution_steps;
            cur_id = std::move(rid); cur = std::move(nxt);
            continue;
        }
        std::string prem_id;
        Term* tl_emit = tl;
        if (bkind[i] == 1) {
            bool neg = false; Term* atom = strip_neg(sl, neg);
            prem_id = emit_bool_proxy_bridge(tl, atom, neg);
        } else if (bkind[i] == 3) {
            if (sl_l != sl) {
                bool bneg = false;
                Term* batom = strip_neg(sl, bneg);
                Term *ba = nullptr, *bb = nullptr;
                if (is_eq_pair(batom, ba, bb)) {
                    Term* eq_ba = th.mk_eq(bb, ba);
                    tl_emit = bneg ? th.term(th.not_fun(), eq_ba) : eq_ba;
                }
            }
            prem_id = emit_eq_symm_bridge(sl, tl_emit);
            if (prem_id.empty()) return false;
        }
        std::vector<Term*> nxt;
        std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen;
        for (Term* x : cur) if (x != sl && seen.insert(x).second) nxt.push_back(x);
        if (seen.insert(tl_emit).second) nxt.push_back(tl_emit);
        std::string rid = "t" + std::to_string(next_t++);
        step_buf << "(step " << rid << " " << fmt_clause(nxt)
                 << " :rule resolution :premises (" << cur_id << " " << prem_id << "))\n";
        ++stats.total_steps; ++stats.resolution_steps;
        cur_id = std::move(rid); cur = std::move(nxt);
    }
    out_id = std::move(cur_id);
    out_raw_lits = std::move(cur);
    return true;
}

std::string AletheExporter::try_emit_internal_axiom(const std::vector<Term*>& raw_lits) {
    if (raw_lits.empty()) return {};
    // 1. Unit tautologies: `true`, `(not false)`, `(= x x)`, constant-cond `(= @ite.k x/y)`.
    if (raw_lits.size() == 1) {
        Term* u = unwrap_annot(raw_lits[0]);
        if (u == th.true_term()) return get_true_id();
        if (is_app_named(u, smtlib::NOT) && u->as_app()->num_params() == 1 &&
            unwrap_annot(u->as_app()->param(0)) == th.false_term()) {
            return get_false_id();
        }
        Term *a = nullptr, *b = nullptr;
        if (is_eq_pair(u, a, b)) {
            if (a == b || fmt_term(a) == fmt_term(b)) {
                std::string rf = "t" + std::to_string(next_t++);
                step_buf << "(step " << rf << " (cl " << fmt_term(u) << ") :rule eq_reflexive)\n";
                ++stats.total_steps; ++stats.verified_rules;
                return rf;
            }
            auto emit_ite_branch_core = [&](Term* p, Term* orig, Term* c, Term* t, Term* e,
                                            Term* val, bool pos_branch) -> std::string {
                Term* bv = pos_branch ? th.true_term() : th.false_term();
                Term* eq_cb = raw_eq(th, c, bv);
                Term* n_eq_cb = th.term(th.not_fun(), eq_cb);
                Term* c_lit = pos_branch ? th.term(th.not_fun(), c) : c;
                std::string s_eqv = "t" + std::to_string(next_t++);
                std::string s_eqv1 = "t" + std::to_string(next_t++);
                if (pos_branch) {
                    std::string tid_c = get_true_id();
                    step_buf << "(step " << s_eqv << " " << fmt_clause({eq_cb, c_lit, th.term(th.not_fun(), th.true_term())})
                             << " :rule equiv_neg1)\n";
                    step_buf << "(step " << s_eqv1 << " " << fmt_clause({eq_cb, c_lit})
                             << " :rule resolution :premises (" << s_eqv << " " << tid_c << "))\n";
                } else {
                    std::string fid_c = get_false_id();
                    step_buf << "(step " << s_eqv << " " << fmt_clause({eq_cb, c_lit, th.false_term()})
                             << " :rule equiv_neg2)\n";
                    step_buf << "(step " << s_eqv1 << " " << fmt_clause({eq_cb, c_lit})
                             << " :rule resolution :premises (" << s_eqv << " " << fid_c << "))\n";
                }
                Term* eq_tt = raw_eq(th, t, t);
                Term* eq_ee = raw_eq(th, e, e);
                Term* ite_b = th.term(orig->as_app()->function(), bv, t, e);
                Term* eq_ite = raw_eq(th, p, ite_b);
                Term* eq_val = raw_eq(th, p, val);
                Term* eq_simp = raw_eq(th, ite_b, val);
                Term* eq_tr_lhs = eq_val;
                std::string s_rt = "t" + std::to_string(next_t++);
                std::string s_cg = "t" + std::to_string(next_t++);
                std::string s_cg0 = "t" + std::to_string(next_t++);
                std::string s_cg1 = s_cg0;
                std::string s_si = "t" + std::to_string(next_t++);
                std::string s_tr = "t" + std::to_string(next_t++);
                std::string s_tr1 = "t" + std::to_string(next_t++);
                std::string s_br = "t" + std::to_string(next_t++);
                std::string s_fin = "t" + std::to_string(next_t++);
                step_buf << "(step " << s_rt << " (cl " << fmt_term(eq_tt) << ") :rule eq_reflexive)\n";
                if (t == e) {
                    step_buf << "(step " << s_cg << " " << fmt_clause({n_eq_cb, th.term(th.not_fun(), eq_tt), th.term(th.not_fun(), eq_ee), eq_ite})
                             << " :rule eq_congruent)\n";
                    step_buf << "(step " << s_cg0 << " " << fmt_clause({n_eq_cb, eq_ite})
                             << " :rule resolution :premises (" << s_cg << " " << s_rt << "))\n";
                    stats.total_steps += 10;
                    stats.verified_rules += 5;
                    stats.resolution_steps += 5;
                } else {
                    std::string s_re = "t" + std::to_string(next_t++);
                    s_cg1 = "t" + std::to_string(next_t++);
                    step_buf << "(step " << s_re << " (cl " << fmt_term(eq_ee) << ") :rule eq_reflexive)\n";
                    step_buf << "(step " << s_cg << " " << fmt_clause({n_eq_cb, th.term(th.not_fun(), eq_tt), th.term(th.not_fun(), eq_ee), eq_ite})
                             << " :rule eq_congruent)\n";
                    step_buf << "(step " << s_cg0 << " " << fmt_clause({n_eq_cb, th.term(th.not_fun(), eq_ee), eq_ite})
                             << " :rule resolution :premises (" << s_cg << " " << s_rt << "))\n";
                    step_buf << "(step " << s_cg1 << " " << fmt_clause({n_eq_cb, eq_ite})
                             << " :rule resolution :premises (" << s_cg0 << " " << s_re << "))\n";
                    stats.total_steps += 12;
                    stats.verified_rules += 6;
                    stats.resolution_steps += 6;
                }
                step_buf << "(step " << s_si << " (cl " << fmt_term(eq_simp) << ") :rule ite_simplify)\n";
                step_buf << "(step " << s_tr << " " << fmt_clause({th.term(th.not_fun(), eq_ite), th.term(th.not_fun(), eq_simp), eq_tr_lhs})
                         << " :rule eq_transitive)\n";
                step_buf << "(step " << s_tr1 << " " << fmt_clause({th.term(th.not_fun(), eq_ite), eq_tr_lhs})
                         << " :rule resolution :premises (" << s_tr << " " << s_si << "))\n";
                step_buf << "(step " << s_br << " " << fmt_clause({n_eq_cb, eq_tr_lhs})
                         << " :rule resolution :premises (" << s_cg1 << " " << s_tr1 << "))\n";
                step_buf << "(step " << s_fin << " " << fmt_clause({c_lit, eq_val})
                         << " :rule resolution :premises (" << s_eqv1 << " " << s_br << "))\n";
                return s_fin;
            };
            auto check_ite_const = [&](Term* p, Term* rhs, bool flipped) -> std::string {
                auto it = proxy_to_orig.find(p);
                if (it == proxy_to_orig.end()) return {};
                Term* orig = it->second;
                if (!is_app_named(orig, smtlib::ITE) || orig->as_app()->num_params() != 3) return {};
                Term* c_raw = unwrap_annot(orig->as_app()->param(0));
                Term* t = lift_proxies(unwrap_annot(orig->as_app()->param(1)), orig);
                Term* e = lift_proxies(unwrap_annot(orig->as_app()->param(2)), orig);
                std::string base_id;
                Term *ca = nullptr, *cb = nullptr;
                if ((c_raw == th.true_term() && rhs == t) || (c_raw == th.false_term() && rhs == e)) {
                    Term* eq_pr = raw_eq(th, p, rhs);
                    base_id = "t" + std::to_string(next_t++);
                    step_buf << "(step " << base_id << " (cl " << fmt_term(eq_pr) << ") :rule ite_simplify)\n";
                    ++stats.total_steps; ++stats.verified_rules;
                } else if (rhs == t && is_eq_pair(c_raw, ca, cb) && unwrap_annot(ca) == unwrap_annot(cb)) {
                    Term* c = lift_proxies(c_raw, orig);
                    Term* eq_pr = raw_eq(th, p, rhs);
                    std::string s_c = "t" + std::to_string(next_t++);
                    step_buf << "(step " << s_c << " (cl " << fmt_term(c) << ") :rule eq_reflexive)\n";
                    ++stats.total_steps; ++stats.verified_rules;
                    std::string s_br = emit_ite_branch_core(p, orig, c, t, e, rhs, true);
                    base_id = "t" + std::to_string(next_t++);
                    step_buf << "(step " << base_id << " (cl " << fmt_term(eq_pr)
                             << ") :rule resolution :premises (" << s_br << " " << s_c << "))\n";
                    ++stats.total_steps; ++stats.resolution_steps;
                } else if (rhs == e && is_app_named(c_raw, smtlib::DISTINCT) &&
                           c_raw->as_app()->num_params() == 2 &&
                           unwrap_annot(c_raw->as_app()->param(0)) == unwrap_annot(c_raw->as_app()->param(1))) {
                    Term* c = lift_proxies(c_raw, orig);
                    Term* x = unwrap_annot(c->as_app()->param(0));
                    Term* eq_xx = raw_eq(th, x, x);
                    Term* neq_xx = th.term(th.not_fun(), eq_xx);
                    Term* def_eq = th.mk_eq(c, neq_xx);
                    Term* eq_pr = raw_eq(th, p, rhs);
                    std::string s_def = "t" + std::to_string(next_t++);
                    std::string s_ep = "t" + std::to_string(next_t++);
                    std::string s_imp = "t" + std::to_string(next_t++);
                    std::string s_r = "t" + std::to_string(next_t++);
                    std::string s_c = "t" + std::to_string(next_t++);
                    step_buf << "(step " << s_def << " (cl " << fmt_term(def_eq) << ") :rule distinct_elim)\n";
                    step_buf << "(step " << s_ep << " (cl " << fmt_term(neg_norm_lit(th, def_eq))
                             << " " << fmt_term(th.term(th.not_fun(), c)) << " " << fmt_term(neq_xx)
                             << ") :rule equiv_pos2)\n";
                    step_buf << "(step " << s_imp << " (cl " << fmt_term(th.term(th.not_fun(), c)) << " "
                             << fmt_term(neq_xx) << ") :rule resolution :premises (" << s_ep << " " << s_def << "))\n";
                    step_buf << "(step " << s_r << " (cl " << fmt_term(eq_xx) << ") :rule eq_reflexive)\n";
                    step_buf << "(step " << s_c << " (cl " << fmt_term(th.term(th.not_fun(), c))
                             << ") :rule resolution :premises (" << s_imp << " " << s_r << "))\n";
                    stats.total_steps += 5; stats.verified_rules += 3; stats.resolution_steps += 2;
                    std::string s_br = emit_ite_branch_core(p, orig, c, t, e, rhs, false);
                    base_id = "t" + std::to_string(next_t++);
                    step_buf << "(step " << base_id << " (cl " << fmt_term(eq_pr)
                             << ") :rule resolution :premises (" << s_br << " " << s_c << "))\n";
                    ++stats.total_steps; ++stats.resolution_steps;
                } else {
                    Term* c = lift_proxies(c_raw, orig);
                    Term* not_c = th.term(th.not_fun(), c);
                    bool const_true = (rhs == t) && is_exact_farkas_ex({c}, {Rational::one()}, false);
                    bool const_false = !const_true && (rhs == e) &&
                                       (is_exact_farkas_ex({not_c}, {Rational::one()}, false) ||
                                        is_const_false_num_eq(c));
                    if (!const_true && !const_false) return {};
                    Term* eq_pr = raw_eq(th, p, rhs);
                    std::string s_c = "t" + std::to_string(next_t++);
                    step_buf << "(step " << s_c << " (cl " << fmt_term(const_true ? c : not_c)
                             << ") :rule la_generic :args (1))\n";
                    ++stats.total_steps; ++stats.verified_rules;
                    std::string s_br = emit_ite_branch_core(p, orig, c, t, e, rhs, const_true);
                    base_id = "t" + std::to_string(next_t++);
                    step_buf << "(step " << base_id << " (cl " << fmt_term(eq_pr)
                             << ") :rule resolution :premises (" << s_br << " " << s_c << "))\n";
                    ++stats.total_steps; ++stats.resolution_steps;
                }
                if (!flipped) return base_id;
                Term* eq_pr = raw_eq(th, p, rhs);
                std::string br = emit_eq_symm_bridge(eq_pr, u);
                if (br.empty()) return {};
                std::string rid = "t" + std::to_string(next_t++);
                step_buf << "(step " << rid << " (cl " << fmt_term(u)
                         << ") :rule resolution :premises (" << base_id << " " << br << "))\n";
                ++stats.total_steps; ++stats.resolution_steps;
                return rid;
            };
            if (auto r = check_ite_const(a, b, false); !r.empty()) return r;
            if (auto r = check_ite_const(b, a, true); !r.empty()) return r;
        }
        return {};
    }

    // 2. Term-level `ite` proxy branch axioms: `(or (not c) (= @ite.k t))` / `(or c (= @ite.k e))`.
    if (raw_lits.size() == 2) {
        auto try_ite_branch = [&](Term* cond_lit, Term* eq_lit) -> std::string {
            Term* eq_raw = unwrap_annot(eq_lit);
            Term *ea = nullptr, *eb = nullptr;
            if (!is_eq_pair(eq_raw, ea, eb)) return {};
            auto try_dir = [&](Term* p, Term* val, bool eq_flipped) -> std::string {
                auto it = proxy_to_orig.find(p);
                if (it == proxy_to_orig.end()) return {};
                Term* orig = it->second;
                if (!is_app_named(orig, smtlib::ITE) || orig->as_app()->num_params() != 3) return {};
                Term* c_raw = unwrap_annot(orig->as_app()->param(0));
                Term* t_raw = unwrap_annot(orig->as_app()->param(1));
                Term* e_raw = unwrap_annot(orig->as_app()->param(2));
                Term* c = lift_proxies(c_raw, orig);
                Term* t = lift_proxies(t_raw, orig);
                Term* e = lift_proxies(e_raw, orig);
                auto match_with_cond = [&](Term* c_use) -> std::string {
                    if (c_use == th.true_term() || c_use == th.false_term()) return {};
                    bool pos_branch = false;
                    bool need_bool_br = false;
                    bool need_la_br = false;
                    bool need_lia_br = false;
                    bool c_was_not = false;
                    Term* c_match = c_use;
                    bool matched = false;
                    if (val == t && match_bool_proxy(cond_lit, c_use, true, need_bool_br)) {
                        pos_branch = true; matched = true;
                    } else if (val == e && match_bool_proxy(cond_lit, c_use, false, need_bool_br)) {
                        pos_branch = false; matched = true;
                    } else if (is_app_named(c_use, smtlib::NOT) && c_use->as_app()->num_params() == 1) {
                        Term* ci = unwrap_annot(c_use->as_app()->param(0));
                        if (val == t && match_bool_proxy(cond_lit, ci, false, need_bool_br)) {
                            pos_branch = true; c_was_not = true; c_match = ci; matched = true;
                        } else if (val == e && match_bool_proxy(cond_lit, ci, true, need_bool_br)) {
                            pos_branch = false; c_was_not = true; c_match = ci; matched = true;
                        }
                    }
                    if (!matched && (val == t || val == e)) {
                        auto check_branch_arith = [&](bool try_pos) -> bool {
                            if (!c_was_not && is_app_named(c_match, smtlib::NOT) &&
                                c_match->as_app()->num_params() == 1) {
                                return false;
                            }
                            bool eff_neg = c_was_not ? !try_pos : try_pos;
                            Term* base_lit = eff_neg ? th.term(th.not_fun(), c_match) : c_match;
                            Term* neg_base = eff_neg ? c_match : th.term(th.not_fun(), c_match);
                            if (cond_lit == base_lit) return false;
                            if (is_exact_farkas_ex({cond_lit, neg_base}, {Rational::one(), Rational::one()}, false)) {
                                pos_branch = try_pos; need_la_br = true; return true;
                            }
                            std::vector<Rational> cs;
                            if (solve_farkas_coeffs_mode({cond_lit, neg_base}, false, cs)) {
                                pos_branch = try_pos; need_la_br = true; return true;
                            }
                            if (is_exact_farkas_ex({cond_lit, neg_base}, {Rational::one(), Rational::one()}, true) ||
                                solve_farkas_coeffs_mode({cond_lit, neg_base}, true, cs)) {
                                pos_branch = try_pos; need_lia_br = true; return true;
                            }
                            return false;
                        };
                        if (val == t && check_branch_arith(true)) matched = true;
                        else if (val == e && check_branch_arith(false)) matched = true;
                        else if (is_app_named(c_use, smtlib::NOT) && c_use->as_app()->num_params() == 1) {
                            Term* ci = unwrap_annot(c_use->as_app()->param(0));
                            c_was_not = true; c_match = ci;
                            if (val == t && check_branch_arith(true)) matched = true;
                            else if (val == e && check_branch_arith(false)) matched = true;
                            else { c_was_not = false; c_match = c_use; }
                        }
                    }
                    if (!matched) return {};
                    if (need_bool_br && (c_match == th.true_term() || c_match == th.false_term())) return {};
                    Term* bv = pos_branch ? th.true_term() : th.false_term();
                    Term* eq_cb = raw_eq(th, c_use, bv);
                    Term* n_eq_cb = th.term(th.not_fun(), eq_cb);
                    Term* c_lit = pos_branch ? th.term(th.not_fun(), c_use) : c_use;
                    std::string s_eqv = "t" + std::to_string(next_t++);
                    std::string s_eqv1 = "t" + std::to_string(next_t++);
                    if (pos_branch) {
                        std::string tid_c = get_true_id();
                        step_buf << "(step " << s_eqv << " " << fmt_clause({eq_cb, c_lit, th.term(th.not_fun(), th.true_term())})
                                 << " :rule equiv_neg1)\n";
                        step_buf << "(step " << s_eqv1 << " " << fmt_clause({eq_cb, c_lit})
                                 << " :rule resolution :premises (" << s_eqv << " " << tid_c << "))\n";
                    } else {
                        std::string fid_c = get_false_id();
                        step_buf << "(step " << s_eqv << " " << fmt_clause({eq_cb, c_lit, th.false_term()})
                                 << " :rule equiv_neg2)\n";
                        step_buf << "(step " << s_eqv1 << " " << fmt_clause({eq_cb, c_lit})
                                 << " :rule resolution :premises (" << s_eqv << " " << fid_c << "))\n";
                    }
                    Term* eq_tt = raw_eq(th, t, t);
                    Term* eq_ee = raw_eq(th, e, e);
                    Term* ite_b = th.term(orig->as_app()->function(), bv, t, e);
                    Term* eq_ite = raw_eq(th, p, ite_b);
                    Term* eq_val = raw_eq(th, p, val);
                    Term* eq_simp = raw_eq(th, ite_b, val);
                    Term* eq_tr_lhs = eq_val;
                    std::string s_rt = "t" + std::to_string(next_t++);
                    std::string s_cg = "t" + std::to_string(next_t++);
                    std::string s_cg0 = "t" + std::to_string(next_t++);
                    std::string s_cg1 = s_cg0;
                    std::string s_si = "t" + std::to_string(next_t++);
                    std::string s_tr = "t" + std::to_string(next_t++);
                    std::string s_tr1 = "t" + std::to_string(next_t++);
                    std::string s_br = "t" + std::to_string(next_t++);
                    std::string s_fin = "t" + std::to_string(next_t++);
                    step_buf << "(step " << s_rt << " (cl " << fmt_term(eq_tt) << ") :rule eq_reflexive)\n";
                    if (t == e) {
                        step_buf << "(step " << s_cg << " " << fmt_clause({n_eq_cb, th.term(th.not_fun(), eq_tt), th.term(th.not_fun(), eq_ee), eq_ite})
                                 << " :rule eq_congruent)\n";
                        step_buf << "(step " << s_cg0 << " " << fmt_clause({n_eq_cb, eq_ite})
                                 << " :rule resolution :premises (" << s_cg << " " << s_rt << "))\n";
                        stats.total_steps += 10;
                        stats.verified_rules += 5;
                        stats.resolution_steps += 5;
                    } else {
                        std::string s_re = "t" + std::to_string(next_t++);
                        s_cg1 = "t" + std::to_string(next_t++);
                        step_buf << "(step " << s_re << " (cl " << fmt_term(eq_ee) << ") :rule eq_reflexive)\n";
                        step_buf << "(step " << s_cg << " " << fmt_clause({n_eq_cb, th.term(th.not_fun(), eq_tt), th.term(th.not_fun(), eq_ee), eq_ite})
                                 << " :rule eq_congruent)\n";
                        step_buf << "(step " << s_cg0 << " " << fmt_clause({n_eq_cb, th.term(th.not_fun(), eq_ee), eq_ite})
                                 << " :rule resolution :premises (" << s_cg << " " << s_rt << "))\n";
                        step_buf << "(step " << s_cg1 << " " << fmt_clause({n_eq_cb, eq_ite})
                                 << " :rule resolution :premises (" << s_cg0 << " " << s_re << "))\n";
                        stats.total_steps += 12;
                        stats.verified_rules += 6;
                        stats.resolution_steps += 6;
                    }
                    step_buf << "(step " << s_si << " (cl " << fmt_term(eq_simp) << ") :rule ite_simplify)\n";
                    step_buf << "(step " << s_tr << " " << fmt_clause({th.term(th.not_fun(), eq_ite), th.term(th.not_fun(), eq_simp), eq_tr_lhs})
                             << " :rule eq_transitive)\n";
                    step_buf << "(step " << s_tr1 << " " << fmt_clause({th.term(th.not_fun(), eq_ite), eq_tr_lhs})
                             << " :rule resolution :premises (" << s_tr << " " << s_si << "))\n";
                    step_buf << "(step " << s_br << " " << fmt_clause({n_eq_cb, eq_tr_lhs})
                             << " :rule resolution :premises (" << s_cg1 << " " << s_tr1 << "))\n";
                    step_buf << "(step " << s_fin << " " << fmt_clause({c_lit, eq_val})
                             << " :rule resolution :premises (" << s_eqv1 << " " << s_br << "))\n";
                    std::string cur_id = s_fin;
                    std::vector<Term*> cur{c_lit, eq_val};
                    if (c_was_not) {
                        if (pos_branch) {
                            std::string s_nn = "t" + std::to_string(next_t++);
                            std::string s_nr = "t" + std::to_string(next_t++);
                            step_buf << "(step " << s_nn << " " << fmt_clause({th.term(th.not_fun(), c_lit), c_match})
                                     << " :rule not_not)\n";
                            step_buf << "(step " << s_nr << " " << fmt_clause({c_match, eq_val})
                                     << " :rule resolution :premises (" << cur_id << " " << s_nn << "))\n";
                            stats.total_steps += 2; ++stats.verified_rules; ++stats.resolution_steps;
                            cur_id = std::move(s_nr);
                            cur = {c_match, eq_val};
                        } else {
                            cur = {c_lit, eq_val};
                        }
                    }
                    if (need_bool_br) {
                        std::string bbr = emit_bool_proxy_bridge(cond_lit, c_match, c_was_not ? !pos_branch : pos_branch);
                        std::string rid = "t" + std::to_string(next_t++);
                        cur = {cond_lit, eq_val};
                        step_buf << "(step " << rid << " " << fmt_clause(cur)
                                 << " :rule resolution :premises (" << cur_id << " " << bbr << "))\n";
                        ++stats.total_steps; ++stats.resolution_steps;
                        cur_id = std::move(rid);
                    } else if (need_la_br || need_lia_br) {
                        Term* base_lit = cur[0];
                        std::string lbr = try_emit_la_equiv_bridge(cond_lit, base_lit, need_lia_br);
                        if (lbr.empty()) return {};
                        std::string rid = "t" + std::to_string(next_t++);
                        cur = {cond_lit, eq_val};
                        step_buf << "(step " << rid << " " << fmt_clause(cur)
                                 << " :rule resolution :premises (" << cur_id << " " << lbr << "))\n";
                        ++stats.total_steps; ++stats.resolution_steps;
                        cur_id = std::move(rid);
                    }
                    if (eq_flipped) {
                        std::string ebr = emit_eq_symm_bridge(eq_val, eq_raw);
                        if (ebr.empty()) return {};
                        std::string rid = "t" + std::to_string(next_t++);
                        cur = {cond_lit, eq_raw};
                        step_buf << "(step " << rid << " " << fmt_clause(cur)
                                 << " :rule resolution :premises (" << cur_id << " " << ebr << "))\n";
                        ++stats.total_steps; ++stats.resolution_steps;
                        cur_id = std::move(rid);
                    }
                    return cur_id;
                };
                if (auto r = match_with_cond(c); !r.empty()) return r;
                if (c_raw != c) {
                    if (auto r = match_with_cond(c_raw); !r.empty()) return r;
                }
                return {};
            };
            if (auto r = try_dir(ea, eb, false); !r.empty()) return r;
            if (auto r = try_dir(eb, ea, true); !r.empty()) return r;
            return {};
        };
        if (auto r = try_ite_branch(raw_lits[0], raw_lits[1]); !r.empty()) return r;
        if (auto r = try_ite_branch(raw_lits[1], raw_lits[0]); !r.empty()) return r;
    }

    // 3. `distinct` definition axioms.
    for (Term* l : raw_lits) {
        Term* atom = nullptr; bool neg = false;
        unwrap_proxy_target(l, atom, neg);
        if (!is_app_named(atom, "distinct") || atom->as_app()->num_params() < 2) continue;
        auto ps = atom->as_app()->parameters();
        std::vector<Term*> neqs;
        for (size_t i = 0; i < ps.size(); ++i) {
            for (size_t j = i + 1; j < ps.size(); ++j) {
                neqs.push_back(th.term(th.not_fun(), raw_eq(th, ps[i], ps[j])));
            }
        }
        if (neqs.size() > 64) break;
        if (!neg && raw_lits.size() == neqs.size() + 1) {
            Term* conj = (neqs.size() == 1) ? neqs[0] : th.term(th.and_fun(), neqs);
            if (neqs.size() >= 2) {
                // Check exact match BEFORE emitting any steps into `step_buf`.
                std::unordered_set<Term*, TermPtrHash, TermPtrEq> expected_set{unwrap_annot(atom)};
                for (Term* nq : neqs) expected_set.insert(unwrap_annot(nq->as_app()->param(0)));
                bool exact_ok = (expected_set.size() == raw_lits.size());
                if (exact_ok) {
                    for (Term* rl : raw_lits) if (!expected_set.count(unwrap_annot(rl))) { exact_ok = false; break; }
                }
                if (!exact_ok) break;
                std::string d0 = "t" + std::to_string(next_t++);
                std::string d1 = "t" + std::to_string(next_t++);
                std::string d2 = "t" + std::to_string(next_t++);
                std::string d3 = "t" + std::to_string(next_t++);
                std::string d4 = "t" + std::to_string(next_t++);
                Term* eq_d = raw_eq(th, atom, conj);
                Term* n_eq_d = th.term(th.not_fun(), eq_d);
                Term* n_conj = th.term(th.not_fun(), conj);
                step_buf << "(step " << d0 << " (cl " << fmt_term(eq_d) << ") :rule distinct_elim)\n";
                step_buf << "(step " << d1 << " " << fmt_clause({n_eq_d, atom, n_conj}) << " :rule equiv_pos1)\n";
                step_buf << "(step " << d2 << " " << fmt_clause({atom, n_conj})
                         << " :rule resolution :premises (" << d1 << " " << d0 << "))\n";
                std::vector<Term*> an_lits{conj};
                for (Term* nq : neqs) an_lits.push_back(th.term(th.not_fun(), nq));
                step_buf << "(step " << d3 << " " << fmt_clause(an_lits) << " :rule and_neg)\n";
                std::vector<Term*> cur{atom};
                for (Term* nq : neqs) cur.push_back(th.term(th.not_fun(), nq));
                step_buf << "(step " << d4 << " " << fmt_clause(cur)
                         << " :rule resolution :premises (" << d2 << " " << d3 << "))\n";
                stats.total_steps += 5; stats.verified_rules += 3; stats.resolution_steps += 2;
                std::string cur_id = d4;
                for (size_t k = 0; k < neqs.size(); ++k) {
                    Term* nn_eq = th.term(th.not_fun(), neqs[k]);
                    Term* eq_ij = unwrap_annot(neqs[k]->as_app()->param(0));
                    std::string n_id = "t" + std::to_string(next_t++);
                    step_buf << "(step " << n_id << " " << fmt_clause({th.term(th.not_fun(), nn_eq), eq_ij})
                             << " :rule not_not)\n";
                    std::vector<Term*> nxt;
                    for (Term* x : cur) if (x != nn_eq) nxt.push_back(x);
                    nxt.push_back(eq_ij);
                    std::string r_id = "t" + std::to_string(next_t++);
                    step_buf << "(step " << r_id << " " << fmt_clause(nxt)
                             << " :rule resolution :premises (" << cur_id << " " << n_id << "))\n";
                    stats.total_steps += 2; ++stats.verified_rules; ++stats.resolution_steps;
                    cur_id = std::move(r_id);
                    cur = std::move(nxt);
                }
                return cur_id;
            }
        } else if (neg && raw_lits.size() == 2 && neqs.size() == 1) {
            Term* n_atom = th.term(th.not_fun(), atom);
            std::unordered_set<Term*, TermPtrHash, TermPtrEq> rs;
            for (Term* rl : raw_lits) rs.insert(unwrap_annot(rl));
            if (rs.count(n_atom) && rs.count(neqs[0])) {
                Term* eq_d = raw_eq(th, atom, neqs[0]);
                Term* n_eq_d = th.term(th.not_fun(), eq_d);
                std::string d0 = "t" + std::to_string(next_t++);
                std::string d1 = "t" + std::to_string(next_t++);
                std::string d2 = "t" + std::to_string(next_t++);
                step_buf << "(step " << d0 << " (cl " << fmt_term(eq_d) << ") :rule distinct_elim)\n";
                step_buf << "(step " << d1 << " " << fmt_clause({n_eq_d, n_atom, neqs[0]}) << " :rule equiv_pos2)\n";
                step_buf << "(step " << d2 << " " << fmt_clause({n_atom, neqs[0]})
                         << " :rule resolution :premises (" << d1 << " " << d0 << "))\n";
                stats.total_steps += 3; stats.verified_rules += 2; ++stats.resolution_steps;
                return d2;
            }
        } else if (neg && raw_lits.size() == 2 && neqs.size() >= 2 &&
                   !(ps.size() >= 3 && ps[0]->sort()->real_sort()->is_bool_sort())) {
            Term* conj = th.term(th.and_fun(), neqs);
            for (size_t i = 0; i < neqs.size(); ++i) {
                std::vector<Term*> base{th.term(th.not_fun(), atom), neqs[i]};
                Term* eq_d = raw_eq(th, atom, conj);
                Term* n_eq_d = th.term(th.not_fun(), eq_d);
                Term* n_atom = th.term(th.not_fun(), atom);
                // Only emit when `raw_lits` matches `{n_atom, neqs[i]}` directly.
                std::unordered_set<Term*, TermPtrHash, TermPtrEq> rs;
                for (Term* rl : raw_lits) rs.insert(unwrap_annot(rl));
                if (rs.count(n_atom) && rs.count(neqs[i])) {
                    std::string d0 = "t" + std::to_string(next_t++);
                    std::string d1 = "t" + std::to_string(next_t++);
                    std::string d2 = "t" + std::to_string(next_t++);
                    std::string d3 = "t" + std::to_string(next_t++);
                    std::string d4 = "t" + std::to_string(next_t++);
                    step_buf << "(step " << d0 << " (cl " << fmt_term(eq_d) << ") :rule distinct_elim)\n";
                    step_buf << "(step " << d1 << " " << fmt_clause({n_eq_d, n_atom, conj}) << " :rule equiv_pos2)\n";
                    step_buf << "(step " << d2 << " " << fmt_clause({n_atom, conj})
                             << " :rule resolution :premises (" << d1 << " " << d0 << "))\n";
                    step_buf << "(step " << d3 << " " << fmt_clause({th.term(th.not_fun(), conj), neqs[i]})
                             << " :rule and_pos :args (" << i << "))\n";
                    step_buf << "(step " << d4 << " " << fmt_clause({n_atom, neqs[i]})
                             << " :rule resolution :premises (" << d2 << " " << d3 << "))\n";
                    stats.total_steps += 5; stats.verified_rules += 3; stats.resolution_steps += 2;
                    return d4;
                }
            }
        }
    }

    // 4. Tseitin Bool gate definition axioms (reusing `try_emit_bridged_core`).
    for (Term* l : raw_lits) {
        Term* atom = nullptr; bool neg = false;
        unwrap_proxy_target(l, atom, neg);
        if (!atom || !atom->is_application()) continue;
        std::string_view afn = atom->as_app()->function()->name();
        std::string id;
        if (afn == smtlib::AND) {
            id = try_emit_bridged_core(neg ? ResoluteRule::AND_MINUS : ResoluteRule::AND_PLUS, raw_lits);
        } else if (afn == smtlib::OR) {
            id = try_emit_bridged_core(neg ? ResoluteRule::OR_MINUS : ResoluteRule::OR_PLUS, raw_lits);
        } else if (afn == smtlib::IMPLIES) {
            id = try_emit_bridged_core(neg ? ResoluteRule::IMP_MINUS : ResoluteRule::IMP_PLUS, raw_lits);
        } else if (afn == smtlib::XOR) {
            id = try_emit_bridged_core(neg ? ResoluteRule::XOR_MINUS : ResoluteRule::XOR_PLUS, raw_lits);
        } else if (afn == smtlib::ITE && atom->as_app()->num_params() == 3 &&
                   atom->as_app()->param(1)->sort()->real_sort()->is_bool_sort()) {
            id = try_emit_bridged_core(ResoluteRule::ITE1, raw_lits);
        } else if (afn == smtlib::EQUALS && atom->as_app()->num_params() == 2 &&
                   atom->as_app()->param(0)->sort()->real_sort()->is_bool_sort()) {
            id = try_emit_bridged_core(neg ? ResoluteRule::IFF_MINUS1 : ResoluteRule::IFF_PLUS1, raw_lits);
        }
        if (!id.empty()) return id;
    }
    return {};
}

} // namespace helix::alethe_detail

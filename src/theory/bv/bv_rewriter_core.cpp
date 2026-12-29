#include "theory/bv/bv_rewriter.hpp"
#include "theory/bv/bv_rewriter_internal.hpp"
#include "theory/fp/fp_rewriter.hpp"
#include "logic/bigint.hpp"
#include "logic/smtlib_constants.hpp"
#include "logic/term_utils.hpp"

#include <algorithm>
#include <array>
#include <cstdint>
#include <optional>
#include <unordered_map>
#include <unordered_set>
#include <vector>

namespace helix::bv {

using namespace rewriter_detail;

namespace {

bool is_contiguous_bits_mask(const BigInt& v, uint32_t w, uint32_t& out_hi, uint32_t& out_lo) {
    if (v.signum() <= 0 || v >= cached_all1(w)) return false;
    uint32_t lo = static_cast<uint32_t>(mpz_scan1(v.raw(), 0));
    BigInt shifted;
    mpz_fdiv_q_2exp(shifted.raw(), v.raw(), static_cast<mp_bitcnt_t>(lo));
    BigInt sp1 = shifted + BigInt(1);
    if ((sp1 & shifted).is_zero()) {
        uint32_t len = static_cast<uint32_t>(mpz_sizeinbase(shifted.raw(), 2));
        if (len >= 1 && lo + len <= w && len < w) {
            out_lo = lo;
            out_hi = lo + len - 1;
            return true;
        }
    }
    return false;
}

bool is_const_leaf_ite_dag(Term* root, size_t max_nodes = 32) {
    if (!root || !root->is_application() ||
        root->as_app()->function()->name() != smtlib::ITE ||
        root->as_app()->num_params() != 3) {
        return false;
    }
    std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen;
    std::vector<Term*> st{root};
    while (!st.empty()) {
        Term* cur = st.back();
        st.pop_back();
        if (cur->is_constant()) continue;
        if (!cur->is_application() ||
            cur->as_app()->function()->name() != smtlib::ITE ||
            cur->as_app()->num_params() != 3) {
            return false;
        }
        if (seen.insert(cur).second) {
            if (seen.size() > max_nodes) return false;
            st.push_back(cur->as_app()->param(1));
            st.push_back(cur->as_app()->param(2));
        }
    }
    return true;
}

} // namespace

Term* BvRewriter::rewrite_app_core_array(
    ApplicationTerm* app,
    std::vector<Term*>& ps,
    const std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq>& subst) {
    FunctionSymbol* fn = app->function();
    std::string_view name = fn->name();

    // ----- Core / Bool rewrites -----
    if (name == smtlib::NOT && ps.size() == 1) {
        if (ps[0] == th_.true_term()) return th_.false_term();
        if (ps[0] == th_.false_term()) return th_.true_term();
        if (ps[0]->is_application() && ps[0]->as_app()->function()->name() == smtlib::NOT &&
            ps[0]->as_app()->num_params() == 1) {
            return ps[0]->as_app()->param(0);
        }
        // 1-bit BV disequality normalization: (not (= x #b0)) -> (= x #b1), (not (= x #b1)) -> (= x #b0).
        if (ps[0]->is_application() && ps[0]->as_app()->function()->name() == smtlib::EQUALS &&
            ps[0]->as_app()->num_params() == 2) {
            auto* eq_app = ps[0]->as_app();
            Term* ea = eq_app->param(0);
            Term* eb = eq_app->param(1);
            if (ea->sort()->is_bitvec_sort() && ea->sort()->bitvec_width() == 1) {
                if (eb->is_constant() && !ea->is_constant()) {
                    Term* flipped = th_.bitvec_const(BigInt(1) - eb->as_const()->rational().numerator(), 1);
                    std::vector<Term*> eq_ps{ea, flipped};
                    return rewrite_app(eq_app, eq_ps, {});
                }
                if (ea->is_constant() && !eb->is_constant()) {
                    Term* flipped = th_.bitvec_const(BigInt(1) - ea->as_const()->rational().numerator(), 1);
                    std::vector<Term*> eq_ps{eb, flipped};
                    return rewrite_app(eq_app, eq_ps, {});
                }
            }
        }
        return th_.mk_not(ps[0]);
    }
    if (name == smtlib::AND || name == smtlib::OR) {
        const bool is_and = (name == smtlib::AND);
        Term* absorb = is_and ? th_.false_term() : th_.true_term();
        Term* ident = is_and ? th_.true_term() : th_.false_term();
        auto is_not_of = [](Term* a, Term* b) noexcept {
            return a->is_application() && a->as_app()->function()->name() == smtlib::NOT &&
                   a->as_app()->num_params() == 1 && a->as_app()->param(0) == b;
        };
        if (ps.size() == 2) {
            Term* a0 = ps[0];
            Term* a1 = ps[1];
            if (a0 == absorb || a1 == absorb) return absorb;
            if (a0 == ident) return a1;
            if (a1 == ident) return a0;
            if (a0 == a1) return a0;
            if (is_not_of(a0, a1) || is_not_of(a1, a0)) return absorb;
        }
        constexpr size_t MAX_FLAT = 16;
        std::vector<Term*> flat;
        flat.reserve(std::min<size_t>(ps.size(), MAX_FLAT));
        std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen;
        const bool use_hash = (ps.size() > MAX_FLAT);
        if (use_hash) seen.reserve(ps.size() * 2 + 1);
        size_t expanded = 0;
        bool simplified = false;
        std::vector<Term*> st;
        st.reserve(MAX_FLAT);
        for (size_t pi = 0; pi < ps.size(); ++pi) {
            st.push_back(ps[pi]);
            const size_t rem_inputs = ps.size() - 1 - pi;
            while (!st.empty()) {
                Term* x = st.back();
                st.pop_back();
                if (x == absorb) return absorb;
                if (x == ident) { simplified = true; continue; }
                // Bound total flattened leaf count (not just node count) to prevent O(N^2) blowup
                // on chains containing wide n-ary AND/OR children.
                if (!use_hash && expanded < MAX_FLAT && x->is_application() &&
                    x->as_app()->function()->name() == name) {
                    auto xps = x->as_app()->parameters();
                    if (flat.size() + st.size() + rem_inputs + xps.size() <= MAX_FLAT) {
                        ++expanded;
                        for (size_t xi = xps.size(); xi > 0; --xi) st.push_back(xps[xi - 1]);
                        continue;
                    }
                }
                if (use_hash) {
                    if (seen.insert(x).second) flat.push_back(x);
                    else simplified = true;
                } else {
                    bool dup = false;
                    for (Term* f : flat) {
                        if (f == x) { dup = true; break; }
                    }
                    if (!dup) flat.push_back(x);
                    else simplified = true;
                }
            }
        }
        if (use_hash) {
            for (Term* x : flat) {
                if (x->is_application() && x->as_app()->function()->name() == smtlib::NOT &&
                    x->as_app()->num_params() == 1 && seen.count(x->as_app()->param(0))) {
                    return absorb;
                }
            }
        } else {
            for (Term* x : flat) {
                if (x->is_application() && x->as_app()->function()->name() == smtlib::NOT &&
                    x->as_app()->num_params() == 1) {
                    Term* inner = x->as_app()->param(0);
                    for (Term* f : flat) {
                        if (f == inner) return absorb;
                    }
                }
            }
        }
        if (flat.empty()) return ident;
        if (flat.size() == 1) return flat[0];
        if (!simplified && ps.size() == 2 && (expanded == 0 || flat.size() > 2)) {
            Term* a0 = ps[0];
            Term* a1 = ps[1];
            if (a0->id() > a1->id()) std::swap(a0, a1);
            if (app->num_params() == 2 && app->param(0) == a0 && app->param(1) == a1) return app;
            return th_.term(app->function(), a0, a1);
        }
        return th_.term(app->function(), flat);
    }
    if (name == smtlib::IMPLIES && ps.size() == 2) {
        Term* a = ps[0]; Term* b = ps[1];
        if (a == th_.false_term() || b == th_.true_term() || a == b) return th_.true_term();
        if (a == th_.true_term()) return b;
        if (b == th_.false_term()) return th_.mk_not(a);
        if (is_bool_not_of(a, b)) return b;
        return th_.term(fn, a, b);
    }
    if (name == smtlib::XOR && ps.size() >= 2) {
        bool flip = false;
        std::unordered_set<Term*, TermPtrHash, TermPtrEq> odd;
        std::vector<Term*> order;
        for (Term* p : ps) {
            if (p == th_.true_term()) { flip = !flip; continue; }
            if (p == th_.false_term()) continue;
            if (!odd.erase(p)) { odd.insert(p); order.push_back(p); }
        }
        std::vector<Term*> rem;
        for (Term* p : order) if (odd.count(p)) { rem.push_back(p); odd.erase(p); }
        if (rem.empty()) return flip ? th_.true_term() : th_.false_term();
        if (rem.size() == 1) return flip ? th_.mk_not(rem[0]) : rem[0];
        Term* acc = flip ? th_.mk_not(rem[0]) : rem[0];
        for (size_t i = 1; i < rem.size(); ++i) acc = th_.mk_xor(acc, rem[i]);
        return acc;
    }
    if (name == smtlib::ITE && ps.size() == 3) {
        Term* c = ps[0]; Term* t = ps[1]; Term* e = ps[2];
        for (int iter = 0; iter < 8; ++iter) {
            if (c == th_.true_term()) return t;
            if (c == th_.false_term()) return e;
            if (t == e) return t;
            if (c->is_application() && c->as_app()->function()->name() == smtlib::NOT &&
                c->as_app()->num_params() == 1) {
                c = c->as_app()->param(0);
                std::swap(t, e);
            }
            if (t->sort()->is_bool_sort()) {
                if (t == th_.true_term() && e == th_.false_term()) return c;
                if (t == th_.false_term() && e == th_.true_term()) return th_.mk_not(c);
                if (t == th_.true_term()) return th_.mk_or(c, e);
                if (t == th_.false_term()) return th_.mk_and(th_.mk_not(c), e);
                if (e == th_.true_term()) return th_.mk_or(th_.mk_not(c), t);
                if (e == th_.false_term()) return th_.mk_and(c, t);
            }
            bool changed = false;
            // ITE_THEN_ITE1/2/3: collapse nested ITE in `then` branch (including not/bvnot wrappers)
            auto is_inv_of_any = [](Term* a, Term* b) noexcept {
                if (a->sort()->is_bool_sort()) return is_bool_not_of(a, b);
                return is_bv_not_of(a, b);
            };
            auto invert_t = [&](Term* x) -> Term* {
                if (x->sort()->is_bool_sort()) {
                    if (x == th_.true_term()) return th_.false_term();
                    if (x == th_.false_term()) return th_.true_term();
                    if (x->is_application() && x->as_app()->function()->name() == smtlib::NOT &&
                        x->as_app()->num_params() == 1) {
                        return x->as_app()->param(0);
                    }
                    return th_.mk_not(x);
                }
                if (x->is_constant()) {
                    uint32_t iw = x->sort()->bitvec_width();
                    return th_.bitvec_const(cached_all1(iw) - x->as_const()->rational().numerator(), iw);
                }
                if (x->is_application() && x->as_app()->function()->name() == smtlib::BVNOT &&
                    x->as_app()->num_params() == 1) {
                    return x->as_app()->param(0);
                }
                Sort* s1[1] = {x->sort()};
                return th_.term(th_.get_function(smtlib::BVNOT, s1), x);
            };
            auto peel_inv_ite = [](Term* br, bool& inv_out, ApplicationTerm*& ite_out) -> bool {
                inv_out = false;
                Term* cur = br;
                if (cur->is_application() && cur->as_app()->num_params() == 1) {
                    std::string_view fn_n = cur->as_app()->function()->name();
                    if ((cur->sort()->is_bool_sort() && fn_n == smtlib::NOT) ||
                        (cur->sort()->is_bitvec_sort() && fn_n == smtlib::BVNOT)) {
                        inv_out = true;
                        cur = cur->as_app()->param(0);
                    }
                }
                if (cur->is_application() && cur->as_app()->function()->name() == smtlib::ITE &&
                    cur->as_app()->num_params() == 3) {
                    ite_out = cur->as_app();
                    return true;
                }
                return false;
            };
            bool t_inv = false;
            ApplicationTerm* t_ite = nullptr;
            if (peel_inv_ite(t, t_inv, t_ite)) {
                Term* c1 = t_ite->param(0);
                Term* t1 = t_ite->param(1);
                Term* e1 = t_ite->param(2);
                if (c1 == c) { t = t_inv ? invert_t(t1) : t1; changed = true; }
                else if (is_bool_not_of(c1, c)) { t = t_inv ? invert_t(e1) : e1; changed = true; }
                else if (t_inv ? is_inv_of_any(e1, e) : (e1 == e)) {
                    c = th_.mk_and(c, c1);
                    t = t_inv ? invert_t(t1) : t1;
                    changed = true;
                } else if (t_inv ? is_inv_of_any(t1, e) : (t1 == e)) {
                    c = th_.mk_and(c, th_.mk_not(c1));
                    t = t_inv ? invert_t(e1) : e1;
                    changed = true;
                }
            }
            // ITE_ELSE_ITE1/2/3: collapse nested ITE in `else` branch (including not/bvnot wrappers)
            bool e_inv = false;
            ApplicationTerm* e_ite = nullptr;
            if (!changed && peel_inv_ite(e, e_inv, e_ite)) {
                Term* c2 = e_ite->param(0);
                Term* t2 = e_ite->param(1);
                Term* e2 = e_ite->param(2);
                if (c2 == c) { e = e_inv ? invert_t(e2) : e2; changed = true; }
                else if (is_bool_not_of(c2, c)) { e = e_inv ? invert_t(t2) : t2; changed = true; }
                else if (e_inv ? is_inv_of_any(t2, t) : (t2 == t)) {
                    c = th_.mk_or(c, c2);
                    e = e_inv ? invert_t(e2) : e2;
                    changed = true;
                } else if (e_inv ? is_inv_of_any(e2, t) : (e2 == t)) {
                    c = th_.mk_or(c, th_.mk_not(c2));
                    e = e_inv ? invert_t(t2) : t2;
                    changed = true;
                }
            }
            // ITE_COND_EQUAL / ITE_BOOL_TO_BV1:
            //   (ite (= x k) k ~k) -> x,  (ite (= x k) ~k k) -> ~x (Bool or 1-bit BV)
            if (!changed && c->is_application() && c->as_app()->function()->name() == smtlib::EQUALS &&
                c->as_app()->num_params() == 2 &&
                (t->sort()->is_bool_sort() || (t->sort()->is_bitvec_sort() && t->sort()->bitvec_width() == 1))) {
                auto* ca = c->as_app();
                Term* p0 = ca->param(0);
                Term* p1 = ca->param(1);
                if (p0->sort() == t->sort()) {
                    auto match_ce = [&](Term* k, Term* x) -> Term* {
                        bool k_const = k->is_constant() || k == th_.true_term() || k == th_.false_term();
                        if (!k_const) return nullptr;
                        if (k == t && e == invert_t(k)) return x;
                        if (k == e && t == invert_t(k)) return invert_t(x);
                        return nullptr;
                    };
                    if (Term* r = match_ce(p0, p1)) return r;
                    if (Term* r = match_ce(p1, p0)) return r;
                }
            }
            // ITE_BV_CONCAT: factor matching high/low concat slices (including bvnot wrappers).
            if (!changed && t->sort()->is_bitvec_sort()) {
                auto peel_inv_cat = [](Term* br, bool& inv_out, ApplicationTerm*& cat_out) -> bool {
                    inv_out = false;
                    Term* cur = br;
                    if (cur->is_application() && cur->as_app()->function()->name() == smtlib::BVNOT &&
                        cur->as_app()->num_params() == 1) {
                        inv_out = true;
                        cur = cur->as_app()->param(0);
                    }
                    if (cur->is_application() && cur->as_app()->function()->name() == smtlib::CONCAT &&
                        cur->as_app()->num_params() == 2) {
                        cat_out = cur->as_app();
                        return true;
                    }
                    return false;
                };
                bool ci1 = false, ci2 = false;
                ApplicationTerm *ca1 = nullptr, *ca2 = nullptr;
                if (peel_inv_cat(t, ci1, ca1) && peel_inv_cat(e, ci2, ca2) &&
                    ca1->param(0)->sort() == ca2->param(0)->sort()) {
                    bool hi_match = (ci1 == ci2) ? (ca1->param(0) == ca2->param(0))
                                                 : is_bv_not_of(ca1->param(0), ca2->param(0));
                    bool lo_match = (ci1 == ci2) ? (ca1->param(1) == ca2->param(1))
                                                 : is_bv_not_of(ca1->param(1), ca2->param(1));
                    if (hi_match || lo_match) {
                        Term* h1 = ci1 ? invert_t(ca1->param(0)) : ca1->param(0);
                        Term* h2 = ci2 ? invert_t(ca2->param(0)) : ca2->param(0);
                        Term* l1 = ci1 ? invert_t(ca1->param(1)) : ca1->param(1);
                        Term* l2 = ci2 ? invert_t(ca2->param(1)) : ca2->param(1);
                        Term* nh = (h1 == h2) ? h1 : th_.mk_ite(c, h1, h2);
                        Term* nl = (l1 == l2) ? l1 : th_.mk_ite(c, l1, l2);
                        Sort* sc[2] = {nh->sort(), nl->sort()};
                        return th_.term(th_.get_function(smtlib::CONCAT, sc), nh, nl);
                    }
                }
                // ITE_BV_OP: factor common operand out of (ite c (op a b) (op a d)).
                if (t->is_application() && e->is_application()) {
                    auto* ta = t->as_app();
                    auto* ea = e->as_app();
                    std::string_view tn = ta->function()->name();
                    if (tn == ea->function()->name() && ta->num_params() == 2 && ea->num_params() == 2 &&
                        (tn == smtlib::BVADD || tn == smtlib::BVAND || tn == smtlib::BVMUL ||
                         tn == smtlib::BVUDIV || tn == smtlib::BVUREM)) {
                        bool comm = (tn == smtlib::BVADD || tn == smtlib::BVAND || tn == smtlib::BVMUL);
                        if (ta->param(0) == ea->param(0)) {
                            return th_.term(ta->function(), ta->param(0),
                                            th_.mk_ite(c, ta->param(1), ea->param(1)));
                        }
                        if (ta->param(1) == ea->param(1)) {
                            return th_.term(ta->function(),
                                            th_.mk_ite(c, ta->param(0), ea->param(0)), ta->param(1));
                        }
                        if (comm && ta->param(0) == ea->param(1)) {
                            return th_.term(ta->function(), ta->param(0),
                                            th_.mk_ite(c, ta->param(1), ea->param(0)));
                        }
                        if (comm && ta->param(1) == ea->param(0)) {
                            return th_.term(ta->function(),
                                            th_.mk_ite(c, ta->param(0), ea->param(1)), ta->param(1));
                        }
                    }
                }
            }
            // Simplify matching ITEs inside a branch's store base/value under the branch condition.
            auto simplify_store_under_cond = [&](Term*& branch, bool cond_val) {
                if (!branch->is_application() || branch->as_app()->function()->name() != smtlib::STORE ||
                    branch->as_app()->num_params() != 3) {
                    return false;
                }
                auto* sa = branch->as_app();
                auto peel = [&](Term* x) -> Term* {
                    if (x->is_application() && x->as_app()->function()->name() == smtlib::ITE &&
                        x->as_app()->num_params() == 3) {
                        auto* xa = x->as_app();
                        if (xa->param(0) == c) return cond_val ? xa->param(1) : xa->param(2);
                        if (is_bool_not_of(xa->param(0), c)) return cond_val ? xa->param(2) : xa->param(1);
                    }
                    return x;
                };
                Term* nb = peel(sa->param(0));
                Term* nv = peel(sa->param(2));
                if (nb == sa->param(0) && nv == sa->param(2)) return false;
                branch = th_.term(sa->function(), std::array<Term*, 3>{nb, sa->param(1), nv});
                return true;
            };
            if (!changed && simplify_store_under_cond(t, true)) changed = true;
            if (!changed && simplify_store_under_cond(e, false)) changed = true;
            if (!changed) break;
        }
        return th_.mk_ite(c, t, e);
    }
    if (name == smtlib::EQUALS && ps.size() == 2) {
        Term* a = ps[0]; Term* b = ps[1];
        if (a == b) return th_.true_term();
        if (a->sort()->is_bool_sort()) {
            if (a == th_.true_term()) return b;
            if (b == th_.true_term()) return a;
            if (a == th_.false_term()) return th_.mk_not(b);
            if (b == th_.false_term()) return th_.mk_not(a);
            if (is_bool_not_of(a, b)) return th_.false_term();
            // EQUAL_ITE_INVERTED (Bool): (= x (not (ite c x y))) -> (and (not c) (= x (not y)))
            auto try_bool_eq_ite_inv = [&](Term* x, Term* y) -> Term* {
                if (!y->is_application() || y->as_app()->function()->name() != smtlib::NOT ||
                    y->as_app()->num_params() != 1) return nullptr;
                Term* inner = y->as_app()->param(0);
                if (!inner->is_application() || inner->as_app()->function()->name() != smtlib::ITE ||
                    inner->as_app()->num_params() != 3) return nullptr;
                auto* ia = inner->as_app();
                if (ia->param(1) == x) return th_.mk_and(th_.mk_not(ia->param(0)), th_.mk_eq(x, th_.mk_not(ia->param(2))));
                if (ia->param(2) == x) return th_.mk_and(ia->param(0), th_.mk_eq(x, th_.mk_not(ia->param(1))));
                return nullptr;
            };
            if (Term* r = try_bool_eq_ite_inv(a, b)) return r;
            if (Term* r = try_bool_eq_ite_inv(b, a)) return r;
        }
        if (a->is_constant() && b->is_constant()) {
            return constants_equal(a, b) ? th_.true_term() : th_.false_term();
        }
        if ((a == th_.true_term() || a == th_.false_term()) &&
            (b == th_.true_term() || b == th_.false_term())) {
            return (a == b) ? th_.true_term() : th_.false_term();
        }
        if (a->sort()->real_sort()->is_fp_sort() || a->sort()->real_sort()->is_rm_sort()) {
            if (Term* fp_r = fp::rewrite_fp_eq(th_, a, b)) return fp_r;
        }
        if (are_bv_provably_distinct(a, b)) return th_.false_term();
        if (a->sort()->is_bitvec_sort()) {
            auto bvv = [](Term* x) { return x->as_const()->rational().numerator(); };
            auto mk_ext = [&](Term* x, uint32_t ehi, uint32_t elo) -> Term* {
                return rewrite_extract(nullptr, x, ehi, elo);
            };
            auto mk_not_s = [&](Term* x) -> Term* {
                if (x == th_.true_term()) return th_.false_term();
                if (x == th_.false_term()) return th_.true_term();
                if (x->is_application() && x->as_app()->function()->name() == smtlib::NOT &&
                    x->as_app()->num_params() == 1) {
                    return x->as_app()->param(0);
                }
                return th_.mk_not(x);
            };
            auto mk_or_s = [&](Term* x, Term* y) -> Term* {
                if (x == th_.true_term() || y == th_.true_term()) return th_.true_term();
                if (x == th_.false_term()) return y;
                if (y == th_.false_term()) return x;
                if (x == y) return x;
                if (is_bool_not_of(x, y)) return th_.true_term();
                return th_.mk_or(x, y);
            };
            auto mk_and_s = [&](Term* x, Term* y) -> Term* {
                if (x == th_.false_term() || y == th_.false_term()) return th_.false_term();
                if (x == th_.true_term()) return y;
                if (y == th_.true_term()) return x;
                if (x == y) return x;
                if (is_bool_not_of(x, y)) return th_.false_term();
                return th_.mk_and(x, y);
            };

            auto simplify_bv_eq = [&](auto&& eq_self, Term* ea, Term* eb, int eq_depth) -> Term* {
                if (ea == eb) return th_.true_term();
                if (ea->is_constant() && eb->is_constant()) {
                    return constants_equal(ea, eb) ? th_.true_term() : th_.false_term();
                }
                if (are_bv_provably_distinct(ea, eb)) return th_.false_term();
                uint32_t w = ea->sort()->bitvec_width();
                int rc = check_bv_ring_eq(ea, eb, w);
                if (rc > 0) return th_.true_term();
                if (rc < 0) return th_.false_term();
                if (eq_depth >= 12) {
                    if (ea->id() > eb->id()) std::swap(ea, eb);
                    return th_.mk_eq(ea, eb);
                }
                // Normalize constant on rhs
                if (ea->is_constant() && !eb->is_constant()) std::swap(ea, eb);
                if (eb->is_constant()) {
                    auto simplify_eq_const = [&](auto&& self, Term* lhs, Term* rhs_c, int depth) -> Term* {
                        if (lhs == rhs_c) return th_.true_term();
                        if (lhs->is_constant()) return th_.false_term();
                        if (depth > 24 || !lhs->is_application()) return th_.mk_eq(lhs, rhs_c);
                        uint32_t lw = lhs->sort()->bitvec_width();
                        const BigInt& mod = cached_pow2(lw);
                        const BigInt& all1 = cached_all1(lw);
                        BigInt vc = bvv(rhs_c);
                        auto* aa = lhs->as_app();
                        std::string_view an = aa->function()->name();
                        if (an == smtlib::BVNOT && aa->num_params() == 1) {
                            return self(self, aa->param(0), th_.bitvec_const(all1 - vc, lw), depth + 1);
                        }
                        if (an == smtlib::BVNEG && aa->num_params() == 1) {
                            return self(self, aa->param(0), th_.bitvec_const(bv_mask(mod - vc, lw), lw), depth + 1);
                        }
                        if (an == smtlib::BVCOMP && aa->num_params() == 2 && lw == 1) {
                            Term* eq_ab = eq_self(eq_self, aa->param(0), aa->param(1), eq_depth + 1);
                            return vc.is_zero() ? mk_not_s(eq_ab) : eq_ab;
                        }
                        if (an == smtlib::BVADD && aa->num_params() == 2) {
                            if (aa->param(1)->is_constant()) {
                                return self(self, aa->param(0), th_.bitvec_const(bv_mask(vc - bvv(aa->param(1)), lw), lw), depth + 1);
                            }
                            if (aa->param(0)->is_constant()) {
                                return self(self, aa->param(1), th_.bitvec_const(bv_mask(vc - bvv(aa->param(0)), lw), lw), depth + 1);
                            }
                            // EQUAL_BV_ADD: (= (+ a (- b)) 0) -> (= a b)
                            if (vc.is_zero()) {
                                Term* p0 = aa->param(0);
                                Term* p1 = aa->param(1);
                                if (p0->is_application() && p0->as_app()->function()->name() == smtlib::BVNEG &&
                                    p0->as_app()->num_params() == 1) {
                                    return eq_self(eq_self, p0->as_app()->param(0), p1, eq_depth + 1);
                                }
                                if (p1->is_application() && p1->as_app()->function()->name() == smtlib::BVNEG &&
                                    p1->as_app()->num_params() == 1) {
                                    return eq_self(eq_self, p0, p1->as_app()->param(0), eq_depth + 1);
                                }
                            }
                        }
                        // EQUAL_CONST_BV_MUL: (= (* a C) Y) -> (= a Y * C^{-1} mod 2^w) for odd C!
                        if (an == smtlib::BVMUL && aa->num_params() == 2) {
                            auto try_mul_inv = [&](Term* var_t, Term* c_t) -> Term* {
                                if (!c_t->is_constant()) return nullptr;
                                BigInt c = bv_mask(bvv(c_t), lw);
                                if (!mpz_odd_p(c.raw())) return nullptr;
                                BigInt inv;
                                if (!mpz_invert(inv.raw(), c.raw(), mod.raw())) return nullptr;
                                return self(self, var_t, th_.bitvec_const(bv_mask(vc * inv, lw), lw), depth + 1);
                            };
                            if (Term* r = try_mul_inv(aa->param(0), aa->param(1))) return r;
                            if (Term* r = try_mul_inv(aa->param(1), aa->param(0))) return r;
                        }
                        if (an == smtlib::BVSUB && aa->num_params() == 2) {
                            if (vc.is_zero()) {
                                return eq_self(eq_self, aa->param(0), aa->param(1), eq_depth + 1);
                            }
                            if (aa->param(1)->is_constant()) {
                                return self(self, aa->param(0), th_.bitvec_const(bv_mask(vc + bvv(aa->param(1)), lw), lw), depth + 1);
                            }
                            if (aa->param(0)->is_constant()) {
                                return self(self, aa->param(1), th_.bitvec_const(bv_mask(bvv(aa->param(0)) - vc, lw), lw), depth + 1);
                            }
                        }
                        if (an == smtlib::BVXOR && aa->num_params() == 2) {
                            if (aa->param(1)->is_constant()) {
                                return self(self, aa->param(0), th_.bitvec_const(vc ^ bvv(aa->param(1)), lw), depth + 1);
                            }
                            if (aa->param(0)->is_constant()) {
                                return self(self, aa->param(1), th_.bitvec_const(vc ^ bvv(aa->param(0)), lw), depth + 1);
                            }
                        }
                        // EQUAL_BV_UDIV1: (= 0 (bvudiv ~0 t)) -> false
                        if (an == smtlib::BVUDIV && aa->num_params() == 2 && vc.is_zero() &&
                            is_bv_all1(aa->param(0))) {
                            return th_.false_term();
                        }
                        // EQUAL_BV_MUL_UDIV_ZERO: (= (bvmul (bvudiv a b) b) 0) -> (or (= b 0) (bvugt b a))
                        if (an == smtlib::BVMUL && aa->num_params() == 2 && vc.is_zero()) {
                            auto try_mul_udiv_z = [&](Term* u, Term* b) -> Term* {
                                if (!u->is_application() || u->as_app()->function()->name() != smtlib::BVUDIV ||
                                    u->as_app()->num_params() != 2 || u->as_app()->param(1) != b) {
                                    return nullptr;
                                }
                                Term* eq0 = self(self, b, rhs_c, depth + 1);
                                Sort* s2[2] = {b->sort(), b->sort()};
                                Term* gt = th_.term(th_.get_function(smtlib::BVULT, s2), u->as_app()->param(0), b);
                                return mk_or_s(eq0, gt);
                            };
                            if (Term* r = try_mul_udiv_z(aa->param(0), aa->param(1))) return r;
                            if (Term* r = try_mul_udiv_z(aa->param(1), aa->param(0))) return r;
                        }
                        if (an == smtlib::BVAND && aa->num_params() >= 2) {
                            if (vc == all1) {
                                std::vector<Term*> conjs;
                                std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen_c;
                                std::vector<Term*> st{lhs};
                                while (!st.empty()) {
                                    Term* cur = st.back(); st.pop_back();
                                    if (cur->is_application() && cur->as_app()->function()->name() == smtlib::BVAND &&
                                        cur->as_app()->num_params() >= 2) {
                                        auto cps = cur->as_app()->parameters();
                                        for (size_t ci = cps.size(); ci > 0; --ci) st.push_back(cps[ci - 1]);
                                    } else if (seen_c.insert(cur).second) {
                                        Term* eq_c = self(self, cur, rhs_c, depth + 1);
                                        if (eq_c == th_.false_term()) return th_.false_term();
                                        if (eq_c != th_.true_term()) conjs.push_back(eq_c);
                                    }
                                }
                                if (conjs.empty()) return th_.true_term();
                                return conjs.size() == 1 ? conjs[0] : th_.mk_and(conjs);
                            }
                            if (aa->num_params() == 2) {
                                if (aa->param(1)->is_constant() && !(vc & (all1 - bvv(aa->param(1)))).is_zero()) {
                                    return th_.false_term();
                                }
                                if (aa->param(0)->is_constant() && !(vc & (all1 - bvv(aa->param(0)))).is_zero()) {
                                    return th_.false_term();
                                }
                                uint32_t mhi = 0, mlo = 0;
                                if (vc.is_zero() && aa->param(1)->is_constant() &&
                                    is_contiguous_bits_mask(bvv(aa->param(1)), lw, mhi, mlo)) {
                                    return self(self, mk_ext(aa->param(0), mhi, mlo), th_.bitvec_const(BigInt(0), mhi - mlo + 1), depth + 1);
                                }
                                if (vc.is_zero() && aa->param(0)->is_constant() &&
                                    is_contiguous_bits_mask(bvv(aa->param(0)), lw, mhi, mlo)) {
                                    return self(self, mk_ext(aa->param(1), mhi, mlo), th_.bitvec_const(BigInt(0), mhi - mlo + 1), depth + 1);
                                }
                                // Lift (= (bvand x (ite c t e)) 0) over bounded constant-leaf ITE DAGs
                                // so mask muxes collapse to 1-bit/prefix extract comparisons.
                                if (vc.is_zero()) {
                                    auto try_lift_and_ite_zero = [&](Term* x, Term* mask_t) -> Term* {
                                        if (!is_const_leaf_ite_dag(mask_t, 32)) return nullptr;
                                        std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> memo;
                                        auto lift = [&](auto&& lself, Term* cur) -> Term* {
                                            if (auto it = memo.find(cur); it != memo.end()) return it->second;
                                            Term* res = nullptr;
                                            if (cur->is_constant()) {
                                                BigInt cv = bv_mask(bvv(cur), lw);
                                                uint32_t chi = 0, clo = 0;
                                                if (cv.is_zero()) {
                                                    res = th_.true_term();
                                                } else if (cv == all1) {
                                                    res = self(self, x, th_.bitvec_const(BigInt(0), lw), depth + 1);
                                                } else if (is_contiguous_bits_mask(cv, lw, chi, clo)) {
                                                    res = self(self, mk_ext(x, chi, clo),
                                                               th_.bitvec_const(BigInt(0), chi - clo + 1), depth + 1);
                                                } else if (x->is_constant()) {
                                                    res = (bv_mask(bvv(x), lw) & cv).is_zero()
                                                              ? th_.true_term()
                                                              : th_.false_term();
                                                } else {
                                                    res = th_.mk_eq(th_.term(aa->function(), x, cur), rhs_c);
                                                }
                                            } else {
                                                auto* ia = cur->as_app();
                                                Term* ic = ia->param(0);
                                                Term* rt = lself(lself, ia->param(1));
                                                Term* re = lself(lself, ia->param(2));
                                                if (rt == re) res = rt;
                                                else if (rt == th_.true_term() && re == th_.false_term()) res = ic;
                                                else if (rt == th_.false_term() && re == th_.true_term()) res = mk_not_s(ic);
                                                else if (rt == th_.true_term()) res = mk_or_s(ic, re);
                                                else if (re == th_.true_term()) res = mk_or_s(mk_not_s(ic), rt);
                                                else if (rt == th_.false_term()) res = mk_and_s(mk_not_s(ic), re);
                                                else if (re == th_.false_term()) res = mk_and_s(ic, rt);
                                                else res = th_.mk_ite(ic, rt, re);
                                            }
                                            memo.emplace(cur, res);
                                            return res;
                                        };
                                        return lift(lift, mask_t);
                                    };
                                    if (Term* r = try_lift_and_ite_zero(aa->param(0), aa->param(1))) return r;
                                    if (Term* r = try_lift_and_ite_zero(aa->param(1), aa->param(0))) return r;
                                }
                                // EQUAL_CONST: split (= (bvand a b) C) into contiguous 1/0-run slices (0 < C < all1).
                                if (!vc.is_zero() && vc != all1 && lw >= 2 &&
                                    !aa->param(0)->is_constant() && !aa->param(1)->is_constant()) {
                                    std::vector<std::pair<uint32_t, uint32_t>> runs;
                                    uint32_t pos = 0;
                                    bool ok_runs = true;
                                    while (pos < lw) {
                                        bool bit = mpz_tstbit(vc.raw(), pos) != 0;
                                        uint32_t start = pos;
                                        while (pos < lw && (mpz_tstbit(vc.raw(), pos) != 0) == bit) ++pos;
                                        runs.emplace_back(pos - 1, start);
                                        if (runs.size() > 16) { ok_runs = false; break; }
                                    }
                                    if (ok_runs && runs.size() >= 2) {
                                        std::vector<Term*> conjs;
                                        for (auto [rhi, rlo] : runs) {
                                            uint32_t rw = rhi - rlo + 1;
                                            bool bit = mpz_tstbit(vc.raw(), rlo) != 0;
                                            Term* e0 = mk_ext(aa->param(0), rhi, rlo);
                                            Term* e1 = mk_ext(aa->param(1), rhi, rlo);
                                            if (bit) {
                                                Term* ones = th_.bitvec_const(cached_all1(rw), rw);
                                                Term* c0 = self(self, e0, ones, depth + 1);
                                                if (c0 == th_.false_term()) return th_.false_term();
                                                if (c0 != th_.true_term()) conjs.push_back(c0);
                                                Term* c1 = self(self, e1, ones, depth + 1);
                                                if (c1 == th_.false_term()) return th_.false_term();
                                                if (c1 != th_.true_term()) conjs.push_back(c1);
                                            } else {
                                                Sort* rs2[2] = {e0->sort(), e1->sort()};
                                                Term* band = th_.term(th_.get_function(smtlib::BVAND, rs2), e0, e1);
                                                Term* cz = self(self, band, th_.bitvec_const(BigInt(0), rw), depth + 1);
                                                if (cz == th_.false_term()) return th_.false_term();
                                                if (cz != th_.true_term()) conjs.push_back(cz);
                                            }
                                        }
                                        if (conjs.empty()) return th_.true_term();
                                        return conjs.size() == 1 ? conjs[0] : th_.mk_and(conjs);
                                    }
                                }
                            }
                        }
                        if (an == smtlib::BVOR && aa->num_params() >= 2) {
                            if (vc.is_zero()) {
                                std::vector<Term*> conjs;
                                std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen_c;
                                std::vector<Term*> st{lhs};
                                while (!st.empty()) {
                                    Term* cur = st.back(); st.pop_back();
                                    if (cur->is_application() && cur->as_app()->function()->name() == smtlib::BVOR &&
                                        cur->as_app()->num_params() >= 2) {
                                        auto cps = cur->as_app()->parameters();
                                        for (size_t ci = cps.size(); ci > 0; --ci) st.push_back(cps[ci - 1]);
                                    } else if (seen_c.insert(cur).second) {
                                        Term* eq_c = self(self, cur, rhs_c, depth + 1);
                                        if (eq_c == th_.false_term()) return th_.false_term();
                                        if (eq_c != th_.true_term()) conjs.push_back(eq_c);
                                    }
                                }
                                if (conjs.empty()) return th_.true_term();
                                return conjs.size() == 1 ? conjs[0] : th_.mk_and(conjs);
                            }
                            if (aa->num_params() == 2) {
                                if (aa->param(1)->is_constant() && (vc & bvv(aa->param(1))) != bvv(aa->param(1))) {
                                    return th_.false_term();
                                }
                                if (aa->param(0)->is_constant() && (vc & bvv(aa->param(0))) != bvv(aa->param(0))) {
                                    return th_.false_term();
                                }
                                // EQUAL_CONST: split (= (bvor a b) C) into contiguous 0/1-run slices (0 < C < all1).
                                if (!vc.is_zero() && vc != all1 && lw >= 2 &&
                                    !aa->param(0)->is_constant() && !aa->param(1)->is_constant()) {
                                    std::vector<std::pair<uint32_t, uint32_t>> runs;
                                    uint32_t pos = 0;
                                    bool ok_runs = true;
                                    while (pos < lw) {
                                        bool bit = mpz_tstbit(vc.raw(), pos) != 0;
                                        uint32_t start = pos;
                                        while (pos < lw && (mpz_tstbit(vc.raw(), pos) != 0) == bit) ++pos;
                                        runs.emplace_back(pos - 1, start);
                                        if (runs.size() > 16) { ok_runs = false; break; }
                                    }
                                    if (ok_runs && runs.size() >= 2) {
                                        std::vector<Term*> conjs;
                                        for (auto [rhi, rlo] : runs) {
                                            uint32_t rw = rhi - rlo + 1;
                                            bool bit = mpz_tstbit(vc.raw(), rlo) != 0;
                                            Term* e0 = mk_ext(aa->param(0), rhi, rlo);
                                            Term* e1 = mk_ext(aa->param(1), rhi, rlo);
                                            if (!bit) {
                                                Term* zs = th_.bitvec_const(BigInt(0), rw);
                                                Term* c0 = self(self, e0, zs, depth + 1);
                                                if (c0 == th_.false_term()) return th_.false_term();
                                                if (c0 != th_.true_term()) conjs.push_back(c0);
                                                Term* c1 = self(self, e1, zs, depth + 1);
                                                if (c1 == th_.false_term()) return th_.false_term();
                                                if (c1 != th_.true_term()) conjs.push_back(c1);
                                            } else {
                                                Sort* rs2[2] = {e0->sort(), e1->sort()};
                                                Term* bor = th_.term(th_.get_function(smtlib::BVOR, rs2), e0, e1);
                                                Term* co = self(self, bor, th_.bitvec_const(cached_all1(rw), rw), depth + 1);
                                                if (co == th_.false_term()) return th_.false_term();
                                                if (co != th_.true_term()) conjs.push_back(co);
                                            }
                                        }
                                        if (conjs.empty()) return th_.true_term();
                                        return conjs.size() == 1 ? conjs[0] : th_.mk_and(conjs);
                                    }
                                }
                            }
                        }
                        if (an == smtlib::ZERO_EXTEND && aa->num_params() == 1) {
                            uint32_t iw = aa->param(0)->sort()->bitvec_width();
                            if (vc >= cached_pow2(iw)) return th_.false_term();
                            return self(self, aa->param(0), th_.bitvec_const(vc, iw), depth + 1);
                        }
                        if (an == smtlib::SIGN_EXTEND && aa->num_params() == 1) {
                            uint32_t iw = aa->param(0)->sort()->bitvec_width();
                            BigInt top = BigInt::smt_div(vc, cached_pow2(iw - 1));
                            const BigInt& top_all1 = cached_all1(lw - iw + 1);
                            if (!top.is_zero() && top != top_all1) return th_.false_term();
                            return self(self, aa->param(0), th_.bitvec_const(bv_mask(vc, iw), iw), depth + 1);
                        }
                        if (an == smtlib::CONCAT && aa->num_params() == 2) {
                            Term* clhs = aa->param(0);
                            Term* crhs = aa->param(1);
                            uint32_t clw = clhs->sort()->bitvec_width();
                            uint32_t crw = crhs->sort()->bitvec_width();
                            Term* hi_c = th_.bitvec_const(BigInt::smt_div(vc, cached_pow2(crw)), clw);
                            Term* lo_c = th_.bitvec_const(bv_mask(vc, crw), crw);
                            Term* eh = self(self, clhs, hi_c, depth + 1);
                            if (eh == th_.false_term()) return th_.false_term();
                            Term* el = self(self, crhs, lo_c, depth + 1);
                            if (el == th_.false_term()) return th_.false_term();
                            if (eh == th_.true_term()) return el;
                            if (el == th_.true_term()) return eh;
                            if (eh == el) return eh;
                            return th_.mk_and(eh, el);
                        }
                        if (an == smtlib::ITE && aa->num_params() == 3) {
                            Term* ic = aa->param(0);
                            Term* it = aa->param(1);
                            Term* ie = aa->param(2);
                            bool t_eq = (it == rhs_c);
                            bool e_eq = (ie == rhs_c);
                            bool t_dis = !t_eq && are_bv_provably_distinct(it, rhs_c);
                            bool e_dis = !e_eq && are_bv_provably_distinct(ie, rhs_c);
                            if (t_eq && e_eq) return th_.true_term();
                            if (t_dis && e_dis) return th_.false_term();
                            if (t_eq && e_dis) return ic;
                            if (t_dis && e_eq) return mk_not_s(ic);
                            if (t_eq) return mk_or_s(ic, self(self, ie, rhs_c, depth + 1));
                            if (e_eq) return mk_or_s(mk_not_s(ic), self(self, it, rhs_c, depth + 1));
                            if (t_dis) return mk_and_s(mk_not_s(ic), self(self, ie, rhs_c, depth + 1));
                            if (e_dis) return mk_and_s(ic, self(self, it, rhs_c, depth + 1));
                        }
                        return th_.mk_eq(lhs, rhs_c);
                    };
                    return simplify_eq_const(simplify_eq_const, ea, eb, 0);
                }

                // Non-constant equality rules from Bitwuzla rewrites_core.cpp
                // 1. Direct top-level BVADD common-child peeling preserves shared inner BVADD DAGs intact!
                {
                    Term* pa = ea;
                    Term* pb = eb;
                    bool peeled = false;
                    for (int step = 0; step < 16; ++step) {
                        if (pa == pb) return th_.true_term();
                        if (pa->is_constant() || pb->is_constant()) break;
                        if (!pa->is_application() || !pb->is_application()) break;
                        auto* aa = pa->as_app();
                        auto* ba = pb->as_app();
                        if (aa->function()->name() != smtlib::BVADD || ba->function()->name() != smtlib::BVADD ||
                            aa->num_params() != 2 || ba->num_params() != 2) break;
                        if (aa->param(0) == ba->param(0)) { pa = aa->param(1); pb = ba->param(1); peeled = true; continue; }
                        if (aa->param(0) == ba->param(1)) { pa = aa->param(1); pb = ba->param(0); peeled = true; continue; }
                        if (aa->param(1) == ba->param(0)) { pa = aa->param(0); pb = ba->param(1); peeled = true; continue; }
                        if (aa->param(1) == ba->param(1)) { pa = aa->param(0); pb = ba->param(0); peeled = true; continue; }
                        break;
                    }
                    if (peeled) return eq_self(eq_self, pa, pb, eq_depth + 1);
                }
                auto try_add_cancel = [&](Term* x, Term* y) -> Term* {
                    if (!x->is_application()) return nullptr;
                    auto* xa = x->as_app();
                    if (xa->function()->name() != smtlib::BVADD || xa->num_params() != 2) return nullptr;
                    Term* z = th_.bitvec_const(BigInt(0), w);
                    if (xa->param(0) == y) return eq_self(eq_self, xa->param(1), z, eq_depth + 1);
                    if (xa->param(1) == y) return eq_self(eq_self, xa->param(0), z, eq_depth + 1);
                    return nullptr;
                };
                if (Term* r = try_add_cancel(ea, eb)) return r;
                if (Term* r = try_add_cancel(eb, ea)) return r;
                if (ea->is_application() && eb->is_application()) {
                    auto* aa = ea->as_app();
                    auto* ba = eb->as_app();
                    std::string_view an = aa->function()->name();
                    std::string_view bn = ba->function()->name();
                    if (an == smtlib::BVADD && bn == smtlib::BVADD &&
                        aa->num_params() == 2 && ba->num_params() == 2) {
                        // Structure-preserving bounded multi-term BVADD cancellation:
                        // cancels matching summands while leaving untouched subtrees completely intact!
                        constexpr size_t kMaxAddExp = 48;
                        std::unordered_set<Term*, TermPtrHash, TermPtrEq> exp_a, exp_b;
                        auto collect_add = [&](Term* root, std::vector<Term*>& out,
                                               std::unordered_set<Term*, TermPtrHash, TermPtrEq>& exp_set) {
                            std::vector<Term*> st{root};
                            size_t used = 0;
                            while (!st.empty()) {
                                Term* x = st.back(); st.pop_back();
                                if (used < kMaxAddExp && x->is_application() &&
                                    x->as_app()->function()->name() == smtlib::BVADD) {
                                    ++used;
                                    exp_set.insert(x);
                                    auto xps = x->as_app()->parameters();
                                    for (size_t xi = xps.size(); xi > 0; --xi) st.push_back(xps[xi - 1]);
                                } else {
                                    out.push_back(x);
                                }
                            }
                        };
                        std::vector<Term*> la, rb;
                        collect_add(ea, la, exp_a);
                        collect_add(eb, rb, exp_b);
                        std::unordered_map<Term*, int, TermPtrHash, TermPtrEq> cnt_a;
                        for (Term* x : la) ++cnt_a[x];
                        std::unordered_map<Term*, int, TermPtrHash, TermPtrEq> cancel_a, cancel_b;
                        bool cancelled = false;
                        for (Term* x : rb) {
                            auto it = cnt_a.find(x);
                            if (it != cnt_a.end() && it->second > 0) {
                                --it->second;
                                ++cancel_a[x];
                                ++cancel_b[x];
                                cancelled = true;
                            }
                        }
                        if (cancelled) {
                            Sort* s2[2] = {ea->sort(), ea->sort()};
                            FunctionSymbol* bf = th_.get_function(smtlib::BVADD, s2);
                            auto strip = [&](auto&& self, Term* node,
                                             std::unordered_map<Term*, int, TermPtrHash, TermPtrEq>& to_c,
                                             const std::unordered_set<Term*, TermPtrHash, TermPtrEq>& exp_set) -> Term* {
                                auto it = to_c.find(node);
                                if (it != to_c.end() && it->second > 0) {
                                    --it->second;
                                    return nullptr;
                                }
                                if (!exp_set.count(node)) return node;
                                auto* na = node->as_app();
                                auto nps = na->parameters();
                                std::vector<Term*> kept;
                                kept.reserve(nps.size());
                                bool ch = false;
                                for (Term* cp : nps) {
                                    Term* nc = self(self, cp, to_c, exp_set);
                                    if (nc != cp) ch = true;
                                    if (nc) kept.push_back(nc);
                                }
                                if (!ch) return node;
                                if (kept.empty()) return nullptr;
                                Term* acc = kept[0];
                                for (size_t i = 1; i < kept.size(); ++i) acc = th_.term(bf, acc, kept[i]);
                                return acc;
                            };
                            Term* na = strip(strip, ea, cancel_a, exp_a);
                            Term* nb = strip(strip, eb, cancel_b, exp_b);
                            if (!na) na = th_.bitvec_const(BigInt(0), w);
                            if (!nb) nb = th_.bitvec_const(BigInt(0), w);
                            return eq_self(eq_self, na, nb, eq_depth + 1);
                        }
                        // Fold constants across both sides of (= (+ C1 X) (+ C2 Y)) AFTER common
                        // summands have been cancelled: isolates vars/concats and reconstructs shared (+ (C1-C2) X).
                        auto split_const_add = [](Term* t, Term*& out_c, Term*& out_x) -> bool {
                            if (!t->is_application()) return false;
                            auto* ta = t->as_app();
                            if (ta->function()->name() != smtlib::BVADD || ta->num_params() != 2) return false;
                            if (ta->param(0)->is_constant() && !ta->param(1)->is_constant()) {
                                out_c = ta->param(0); out_x = ta->param(1); return true;
                            }
                            if (ta->param(1)->is_constant() && !ta->param(0)->is_constant()) {
                                out_c = ta->param(1); out_x = ta->param(0); return true;
                            }
                            return false;
                        };
                        Term *ca = nullptr, *xa = nullptr, *cb = nullptr, *xb = nullptr;
                        if (split_const_add(ea, ca, xa) && split_const_add(eb, cb, xb)) {
                            BigInt va = bvv(ca), vb = bvv(cb);
                            if (va == vb) return eq_self(eq_self, xa, xb, eq_depth + 1);
                            bool xa_add = xa->is_application() && xa->as_app()->function()->name() == smtlib::BVADD;
                            bool xb_add = xb->is_application() && xb->as_app()->function()->name() == smtlib::BVADD;
                            bool attach_to_a = (xa_add && !xb_add) ||
                                               (xa_add == xb_add && (is_const_var(xb) || (!is_const_var(xa) && xa->id() > xb->id())));
                            Sort* s2[2] = {ea->sort(), ea->sort()};
                            FunctionSymbol* bf = th_.get_function(smtlib::BVADD, s2);
                            if (attach_to_a) {
                                BigInt d = bv_mask(va - vb, w);
                                Term* na = d.is_zero() ? xa : th_.term(bf, th_.bitvec_const(d, w), xa);
                                return eq_self(eq_self, na, xb, eq_depth + 1);
                            } else {
                                BigInt d = bv_mask(vb - va, w);
                                Term* nb = d.is_zero() ? xb : th_.term(bf, th_.bitvec_const(d, w), xb);
                                return eq_self(eq_self, xa, nb, eq_depth + 1);
                            }
                        }
                    }
                    if (an == smtlib::CONCAT && bn == smtlib::CONCAT &&
                        aa->num_params() == 2 && ba->num_params() == 2) {
                        if (aa->param(0)->sort()->bitvec_width() == ba->param(0)->sort()->bitvec_width()) {
                            if (aa->param(0) == ba->param(0)) return eq_self(eq_self, aa->param(1), ba->param(1), eq_depth + 1);
                            if (aa->param(1) == ba->param(1)) return eq_self(eq_self, aa->param(0), ba->param(0), eq_depth + 1);
                        }
                    }
                    if (an == smtlib::ZERO_EXTEND && bn == smtlib::ZERO_EXTEND &&
                        aa->num_params() == 1 && ba->num_params() == 1 &&
                        aa->param(0)->sort()->bitvec_width() == ba->param(0)->sort()->bitvec_width()) {
                        return eq_self(eq_self, aa->param(0), ba->param(0), eq_depth + 1);
                    }
                    if (an == smtlib::SIGN_EXTEND && bn == smtlib::SIGN_EXTEND &&
                        aa->num_params() == 1 && ba->num_params() == 1 &&
                        aa->param(0)->sort()->bitvec_width() == ba->param(0)->sort()->bitvec_width()) {
                        return eq_self(eq_self, aa->param(0), ba->param(0), eq_depth + 1);
                    }
                    if (an == smtlib::BVNOT && bn == smtlib::BVNOT &&
                        aa->num_params() == 1 && ba->num_params() == 1) {
                        return eq_self(eq_self, aa->param(0), ba->param(0), eq_depth + 1);
                    }
                    if (an == smtlib::BVNEG && bn == smtlib::BVNEG &&
                        aa->num_params() == 1 && ba->num_params() == 1) {
                        return eq_self(eq_self, aa->param(0), ba->param(0), eq_depth + 1);
                    }
                    // EQUAL_ITE with shared condition: simplify whenever at least one branch resolves directly.
                    if (an == smtlib::ITE && bn == smtlib::ITE &&
                        aa->num_params() == 3 && ba->num_params() == 3) {
                        Term* c1 = aa->param(0); Term* t1 = aa->param(1); Term* e1 = aa->param(2);
                        Term* c2 = ba->param(0); Term* t2 = ba->param(1); Term* e2 = ba->param(2);
                        if (is_bool_not_of(c1, c2)) { c2 = c1; std::swap(t2, e2); }
                        if (c1 == c2) {
                            if (t1 == t2) return mk_or_s(c1, eq_self(eq_self, e1, e2, eq_depth + 1));
                            if (e1 == e2) return mk_or_s(mk_not_s(c1), eq_self(eq_self, t1, t2, eq_depth + 1));
                            if (are_bv_provably_distinct(t1, t2)) {
                                return mk_and_s(mk_not_s(c1), eq_self(eq_self, e1, e2, eq_depth + 1));
                            }
                            if (are_bv_provably_distinct(e1, e2)) {
                                return mk_and_s(c1, eq_self(eq_self, t1, t2, eq_depth + 1));
                            }
                        }
                    }
                }
                // Bitwuzla (= a (ite c a b)) -> (or c (= a b)), (= a (ite c b a)) -> (or (not c) (= a b)),
                // and EQUAL_ITE_DIS when one branch is provably distinct from a.
                auto try_eq_ite = [&](Term* x, Term* y) -> Term* {
                    if (!y->is_application() || y->as_app()->function()->name() != smtlib::ITE ||
                        y->as_app()->num_params() != 3) return nullptr;
                    auto* ya = y->as_app();
                    Term* ic = ya->param(0);
                    Term* it = ya->param(1);
                    Term* ie = ya->param(2);
                    if (it == x) return mk_or_s(ic, eq_self(eq_self, x, ie, eq_depth + 1));
                    if (ie == x) return mk_or_s(mk_not_s(ic), eq_self(eq_self, x, it, eq_depth + 1));
                    if (are_bv_provably_distinct(it, x)) return mk_and_s(mk_not_s(ic), eq_self(eq_self, x, ie, eq_depth + 1));
                    if (are_bv_provably_distinct(ie, x)) return mk_and_s(ic, eq_self(eq_self, x, it, eq_depth + 1));
                    return nullptr;
                };
                if (Term* r = try_eq_ite(ea, eb)) return r;
                if (Term* r = try_eq_ite(eb, ea)) return r;
                // EQUAL_ITE_INVERTED (BV): (= a (bvnot (ite c a b))) -> (and (not c) (= a (bvnot b)))
                auto try_eq_ite_inv = [&](Term* x, Term* y) -> Term* {
                    if (!y->is_application() || y->as_app()->function()->name() != smtlib::BVNOT ||
                        y->as_app()->num_params() != 1) return nullptr;
                    Term* inner = y->as_app()->param(0);
                    if (!inner->is_application() || inner->as_app()->function()->name() != smtlib::ITE ||
                        inner->as_app()->num_params() != 3) return nullptr;
                    auto* ia = inner->as_app();
                    Sort* s1[1] = {x->sort()};
                    FunctionSymbol* notf = th_.get_function(smtlib::BVNOT, s1);
                    if (ia->param(1) == x) {
                        return mk_and_s(mk_not_s(ia->param(0)),
                                        eq_self(eq_self, x, th_.term(notf, ia->param(2)), eq_depth + 1));
                    }
                    if (ia->param(2) == x) {
                        return mk_and_s(ia->param(0),
                                        eq_self(eq_self, x, th_.term(notf, ia->param(1)), eq_depth + 1));
                    }
                    return nullptr;
                };
                if (Term* r = try_eq_ite_inv(ea, eb)) return r;
                if (Term* r = try_eq_ite_inv(eb, ea)) return r;
                if (ea->is_application() && eb->is_application()) {
                    auto* aa = ea->as_app();
                    auto* ba = eb->as_app();
                    std::string_view an = aa->function()->name();
                    std::string_view bn = ba->function()->name();
                    if (an == smtlib::CONCAT && aa->num_params() == 2 && bn != smtlib::CONCAT) {
                        uint32_t rw = aa->param(1)->sort()->bitvec_width();
                        Term* e_hi = mk_ext(eb, w - 1, rw);
                        Term* e_lo = mk_ext(eb, rw - 1, 0);
                        bool hi_simp = !(e_hi->is_application() && e_hi->as_app()->function()->name() == smtlib::EXTRACT);
                        bool lo_simp = !(e_lo->is_application() && e_lo->as_app()->function()->name() == smtlib::EXTRACT);
                        if (hi_simp && lo_simp) {
                            return mk_and_s(eq_self(eq_self, aa->param(0), e_hi, eq_depth + 1),
                                            eq_self(eq_self, aa->param(1), e_lo, eq_depth + 1));
                        }
                    }
                    if (bn == smtlib::CONCAT && ba->num_params() == 2 && an != smtlib::CONCAT) {
                        uint32_t rw = ba->param(1)->sort()->bitvec_width();
                        Term* e_hi = mk_ext(ea, w - 1, rw);
                        Term* e_lo = mk_ext(ea, rw - 1, 0);
                        bool hi_simp = !(e_hi->is_application() && e_hi->as_app()->function()->name() == smtlib::EXTRACT);
                        bool lo_simp = !(e_lo->is_application() && e_lo->as_app()->function()->name() == smtlib::EXTRACT);
                        if (hi_simp && lo_simp) {
                            return mk_and_s(eq_self(eq_self, ba->param(0), e_hi, eq_depth + 1),
                                            eq_self(eq_self, ba->param(1), e_lo, eq_depth + 1));
                        }
                    }
                }
                if (ea->id() > eb->id()) std::swap(ea, eb);
                return th_.mk_eq(ea, eb);
            };
            return simplify_bv_eq(simplify_bv_eq, a, b, 0);
        }
        // Array self-store equality: (= (store A i v) A) <=> (= (select A i) v)
        if (a->sort()->real_sort()->is_array_sort()) {
            auto try_eq_self_store = [&](Term* st_t, Term* arr_t) -> Term* {
                if (!st_t->is_application() || st_t->as_app()->function()->name() != smtlib::STORE ||
                    st_t->as_app()->num_params() != 3) return nullptr;
                auto* sa = st_t->as_app();
                if (sa->param(0) != arr_t) return nullptr;
                FunctionSymbol* sel_f = th_.get_select_fun(arr_t->sort()->real_sort());
                Term* sel = th_.term(sel_f, arr_t, sa->param(1));
                Term* val = sa->param(2);
                if (sel->id() > val->id()) std::swap(sel, val);
                return th_.mk_eq(sel, val);
            };
            if (Term* r = try_eq_self_store(a, b)) return r;
            if (Term* r = try_eq_self_store(b, a)) return r;
        }
        if (a->id() > b->id()) std::swap(a, b);
        return th_.mk_eq(a, b);
    }
    if (name == smtlib::DISTINCT && ps.size() == 2) {
        Term* a = ps[0]; Term* b = ps[1];
        if (a == b || constants_equal(a, b)) return th_.false_term();
        if (are_bv_provably_distinct(a, b)) return th_.true_term();
        if (a->sort()->is_bitvec_sort()) {
            int rc = check_bv_ring_eq(a, b, a->sort()->bitvec_width());
            if (rc > 0) return th_.false_term();
            if (rc < 0) return th_.true_term();
        }
        if (a->id() > b->id()) std::swap(a, b);
        return th_.mk_not(th_.mk_eq(a, b));
    }
    if (name == smtlib::DISTINCT && ps.size() > 2) {
        // DISTINCT_CARD: pigeonhole contradiction when arity exceeds sort cardinality.
        Sort* es = ps[0]->sort()->real_sort();
        if (es->is_bool_sort() && ps.size() > 2) return th_.false_term();
        if (es->is_rm_sort() && ps.size() > 5) return th_.false_term();
        if (es->is_fp_sort()) {
            uint32_t eb = es->fp_exp_width();
            uint32_t sb = es->fp_sig_width();
            if (eb + sb < 63) {
                uint64_t card = (uint64_t{1} << (eb + sb)) - (uint64_t{1} << sb) + 3ULL;
                if (ps.size() > card) return th_.false_term();
            }
        }
        if (es->is_bitvec_sort()) {
            uint32_t ew = es->bitvec_width();
            if (ew < 63 && ps.size() > (uint64_t{1} << ew)) return th_.false_term();
        }
        std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen;
        std::vector<Term*> seen_num_consts;
        bool all_const = true;
        for (Term* p : ps) {
            if (!seen.insert(p).second) return th_.false_term();
            if (p->is_constant() && p->sort()->is_numeric_sort()) {
                for (Term* prev : seen_num_consts) {
                    if (constants_equal(prev, p)) return th_.false_term();
                }
                seen_num_consts.push_back(p);
            } else if (!p->is_constant() && p != th_.true_term() && p != th_.false_term() &&
                       !Theory::is_rm_const(p)) {
                all_const = false;
            }
        }
        if (all_const) return th_.true_term();
        return th_.term(fn, ps);
    }

    // ----- Array rewrites (ARRAY_PROP_SELECT, swap-read, bounded ITE lift, shadowed-store elim) -----
    if (name == smtlib::SELECT && ps.size() == 2) {
        Term* arr = ps[0]; Term* idx = ps[1];
        std::unordered_map<std::pair<Term*, Term*>, Term*,
                           decltype([](const std::pair<Term*, Term*>& p) {
                               size_t h1 = std::hash<Term*>{}(p.first);
                               size_t h2 = std::hash<Term*>{}(p.second);
                               return h1 ^ (h2 + 0x9e3779b97f4a7c15ULL + (h1 << 6) + (h1 >> 2));
                           })> sel_memo;
        int lift_budget = 512;
        auto is_simple_idx = [](Term* x) -> bool {
            if (!x) return false;
            if (x->is_constant() || x->is_variable()) return true;
            if (!x->is_application()) return false;
            auto* xa = x->as_app();
            if (xa->num_params() == 0) return true;
            std::string_view xn = xa->function()->name();
            if ((xn == smtlib::BVADD || xn == smtlib::BVSUB) && xa->num_params() == 2) {
                return (xa->param(0)->is_constant() && xa->param(1)->is_application() &&
                        xa->param(1)->as_app()->num_params() == 0) ||
                       (xa->param(1)->is_constant() && xa->param(0)->is_application() &&
                        xa->param(0)->as_app()->num_params() == 0);
            }
            return false;
        };
        auto has_shared_store_base = [](Term* a1, Term* a2) -> bool {
            auto strip_stores = [](Term* a, int& cnt) -> Term* {
                cnt = 0;
                while (cnt < 8 && a->is_application() &&
                       a->as_app()->function()->name() == smtlib::STORE &&
                       a->as_app()->num_params() == 3) {
                    a = a->as_app()->param(0);
                    ++cnt;
                }
                return a;
            };
            int c1 = 0, c2 = 0;
            Term* b1 = strip_stores(a1, c1);
            Term* b2 = strip_stores(a2, c2);
            return (c1 + c2 > 0) && b1 == b2;
        };
        auto mk_ite_simp = [&](Term* c, Term* t, Term* e) -> Term* {
            if (c == th_.true_term()) return t;
            if (c == th_.false_term()) return e;
            for (int it = 0; it < 4; ++it) {
                if (t == e) return t;
                if (t->is_application() && t->as_app()->function()->name() == smtlib::ITE &&
                    t->as_app()->num_params() == 3) {
                    auto* ta = t->as_app();
                    if (ta->param(0) == c) { t = ta->param(1); continue; }
                    if (is_bool_not_of(ta->param(0), c)) { t = ta->param(2); continue; }
                }
                if (e->is_application() && e->as_app()->function()->name() == smtlib::ITE &&
                    e->as_app()->num_params() == 3) {
                    auto* ea = e->as_app();
                    if (ea->param(0) == c) { e = ea->param(2); continue; }
                    if (is_bool_not_of(ea->param(0), c)) { e = ea->param(1); continue; }
                }
                break;
            }
            return (t == e) ? t : th_.mk_ite(c, t, e);
        };
        auto has_lambda_head = [](auto&& self, Term* x, int d) -> bool {
            if (!x || d > 16) return false;
            while (x && x->is_annotated()) x = x->as_annot()->subterm();
            if (!x) return false;
            if (x->is_lambda()) return x->as_lambda()->variables().size() == 1;
            if (!x->is_application()) return false;
            auto* xa = x->as_app();
            std::string_view xn = xa->function()->name();
            if (xn == smtlib::STORE && xa->num_params() == 3) {
                return self(self, xa->param(0), d + 1);
            }
            if (xn == smtlib::ITE && xa->num_params() == 3) {
                return self(self, xa->param(1), d + 1) || self(self, xa->param(2), d + 1);
            }
            return false;
        };
        auto beta_reduce_lambda = [&](Term* lam, Term* arg) -> Term* {
            auto* lm = lam->as_lambda();
            std::unordered_map<TermVariable*, Term*> vmap;
            vmap.emplace(lm->variables()[0], arg);
            Term* beta = substitute_term(th_, lm->subterm(), vmap);
            struct BetaGuard {
                uint32_t& d;
                explicit BetaGuard(uint32_t& x) noexcept : d(x) { ++d; }
                ~BetaGuard() { --d; }
            } bg(beta_depth_);
            return rewrite(beta, subst, cur_term_req_);
        };
        auto is_unresolved_sel = [](Term* x) {
            return x && x->is_application() && x->as_app()->function()->name() == smtlib::SELECT &&
                   x->as_app()->param(0)->is_application() &&
                   (x->as_app()->param(0)->as_app()->function()->name() == smtlib::STORE ||
                    x->as_app()->param(0)->as_app()->function()->name() == smtlib::ITE);
        };
        auto resolve_sel = [&](auto&& self, Term* a, Term* i, int depth) -> Term* {
            while (a && a->is_annotated()) a = a->as_annot()->subterm();
            if (auto it = sel_memo.find({a, i}); it != sel_memo.end()) return it->second;
            if (depth > 256) return th_.term(fn, a, i);
            // Direct beta-reduction of `(select (lambda ((x T)) body) i)`
            if (a && a->is_lambda() && a->as_lambda()->variables().size() == 1 && beta_depth_ < 32) {
                Term* r = beta_reduce_lambda(a, i);
                sel_memo.emplace(std::pair{a, i}, r);
                return r;
            }
            // Lift select over ITE index when DAG budget permits and either both branches
            // resolve cleanly or the lifted select already appears inside `cond` (exposing
            // min/max without introducing new array reads).
            if (lift_budget > 0 && i->is_application() &&
                i->as_app()->function()->name() == smtlib::ITE &&
                i->as_app()->num_params() == 3) {
                auto* ia = i->as_app();
                Term* ic = ia->param(0);
                Term* t1 = ia->param(1);
                Term* t2 = ia->param(2);
                bool ok1 = is_simple_idx(t1) || (t1->is_application() && t1->as_app()->function()->name() == smtlib::ITE);
                bool ok2 = is_simple_idx(t2) || (t2->is_application() && t2->as_app()->function()->name() == smtlib::ITE);
                if (ok1 && ok2) {
                    int saved_budget = lift_budget;
                    --lift_budget;
                    Term* s1 = self(self, a, t1, depth + 1);
                    Term* s2 = self(self, a, t2, depth + 1);
                    auto cond_mentions = [](Term* cond, Term* x) -> bool {
                        if (!cond || !x || !cond->is_application()) return false;
                        for (Term* p : cond->as_app()->parameters()) {
                            if (p == x) return true;
                        }
                        return false;
                    };
                    bool reuses_cond_read = cond_mentions(ic, s1) && cond_mentions(ic, s2);
                    if (s1 == s2 || reuses_cond_read || (!is_unresolved_sel(s1) && !is_unresolved_sel(s2))) {
                        Term* r = mk_ite_simp(ic, s1, s2);
                        sel_memo.emplace(std::pair{a, i}, r);
                        return r;
                    }
                    lift_budget = saved_budget;
                }
            }
            // Lift select over conditional array update sharing a common store base,
            // OR when either branch exposes a lambda head that beta-reduces away.
            if (lift_budget > 0 && a->is_application() &&
                a->as_app()->function()->name() == smtlib::ITE &&
                a->as_app()->num_params() == 3) {
                auto* aa = a->as_app();
                bool lam_branch = has_lambda_head(has_lambda_head, aa->param(1), 0) ||
                                  has_lambda_head(has_lambda_head, aa->param(2), 0);
                if (lam_branch || has_shared_store_base(aa->param(1), aa->param(2))) {
                    int saved_budget = lift_budget;
                    --lift_budget;
                    Term* s1 = self(self, aa->param(1), i, depth + 1);
                    Term* s2 = self(self, aa->param(2), i, depth + 1);
                    if (lam_branch || s1 == s2 || (!is_unresolved_sel(s1) && !is_unresolved_sel(s2))) {
                        Term* r = mk_ite_simp(aa->param(0), s1, s2);
                        sel_memo.emplace(std::pair{a, i}, r);
                        return r;
                    }
                    lift_budget = saved_budget;
                }
            }
            Term* cur = a;
            Term* res = nullptr;
            while (cur && cur->is_application()) {
                auto* aa = cur->as_app();
                if (aa->function()->name() == smtlib::CONST_SYM && aa->num_params() == 1) {
                    res = aa->param(0);
                    break;
                }
                if (aa->function()->name() == smtlib::STORE && aa->num_params() == 3) {
                    Term* si = aa->param(1);
                    Term* sv = aa->param(2);
                    if (si == i || constants_equal(si, i)) {
                        res = sv;
                        break;
                    }
                    // Array-swap read identity (unconditionally sound even when i == si):
                    // select(store(store(A, i, A[j]), j, A[i]), i) == A[j].
                    Term* sa = aa->param(0);
                    if (sa->is_application() &&
                        sa->as_app()->function()->name() == smtlib::STORE &&
                        sa->as_app()->num_params() == 3) {
                        auto* sa2 = sa->as_app();
                        Term* si2 = sa2->param(1);
                        Term* sv2 = sa2->param(2);
                        if (si2 == i || constants_equal(si2, i)) {
                            Term* saa = sa2->param(0);
                            Term* old_i = self(self, saa, i, depth + 1);
                            Term* old_j = self(self, saa, si, depth + 1);
                            if ((sv == old_i || constants_equal(sv, old_i)) &&
                                (sv2 == old_j || constants_equal(sv2, old_j))) {
                                res = sv2;
                                break;
                            }
                        }
                    }
                    if (are_bv_provably_distinct(si, i)) {
                        cur = sa;
                        while (cur && cur->is_annotated()) cur = cur->as_annot()->subterm();
                        continue;
                    }
                    // Expand `select(store(base, si, sv), i)` into `ite(= i si, sv, select(base, i))`
                    // when `base` has a lambda head so the lambda can be statically beta-reduced away.
                    if (lift_budget > 0 && beta_depth_ < 32 &&
                        has_lambda_head(has_lambda_head, sa, 0)) {
                        --lift_budget;
                        Term* eq_cond = nullptr;
                        {
                            struct BetaGuard {
                                uint32_t& d;
                                explicit BetaGuard(uint32_t& x) noexcept : d(x) { ++d; }
                                ~BetaGuard() { --d; }
                            } bg(beta_depth_);
                            eq_cond = rewrite(th_.mk_eq(i, si), subst, cur_term_req_);
                        }
                        if (eq_cond == th_.true_term()) {
                            res = sv;
                            break;
                        }
                        if (eq_cond == th_.false_term()) {
                            cur = sa;
                            while (cur && cur->is_annotated()) cur = cur->as_annot()->subterm();
                            continue;
                        }
                        Term* rest = self(self, sa, i, depth + 1);
                        res = mk_ite_simp(eq_cond, sv, rest);
                        break;
                    }
                }
                break;
            }
            while (cur && cur->is_annotated()) cur = cur->as_annot()->subterm();
            if (!res && cur && cur->is_lambda() && cur->as_lambda()->variables().size() == 1 && beta_depth_ < 32) {
                res = beta_reduce_lambda(cur, i);
            }
            if (!res && cur != a && lift_budget > 0 && cur->is_application() &&
                cur->as_app()->function()->name() == smtlib::ITE &&
                cur->as_app()->num_params() == 3) {
                res = self(self, cur, i, depth + 1);
            }
            if (!res) res = (cur != a) ? th_.term(fn, cur, i) : th_.term(fn, a, i);
            sel_memo.emplace(std::pair{a, i}, res);
            return res;
        };
        return resolve_sel(resolve_sel, arr, idx, 0);
    }
    if (name == smtlib::STORE && ps.size() == 3) {
        Term* base = ps[0]; Term* idx = ps[1]; Term* val = ps[2];
        // Drop shadowed writes at the exact same index across provably-distinct intermediate stores.
        // Reordering non-distinct writes breaks sharing on large frame-equality chains (e.g. UA).
        std::vector<std::pair<Term*, Term*>> skipped;
        Term* cur = base;
        bool dropped = false;
        int hops = 0;
        while (hops++ < 16 && cur->is_application() &&
               cur->as_app()->function()->name() == smtlib::STORE &&
               cur->as_app()->num_params() == 3) {
            auto* sa = cur->as_app();
            if (sa->param(1) == idx || constants_equal(sa->param(1), idx)) {
                cur = sa->param(0);
                dropped = true;
                break;
            }
            if (are_bv_provably_distinct(sa->param(1), idx)) {
                skipped.emplace_back(sa->param(1), sa->param(2));
                cur = sa->param(0);
                continue;
            }
            break;
        }
        if (dropped) {
            Term* acc = cur;
            for (auto it = skipped.rbegin(); it != skipped.rend(); ++it) {
                acc = th_.term(fn, std::array<Term*, 3>{acc, it->first, it->second});
            }
            return th_.term(fn, std::array<Term*, 3>{acc, idx, val});
        }
        // (store (const v) idx v) -> (const v)
        if (base->is_application() && base->as_app()->function()->name() == smtlib::CONST_SYM &&
            base->as_app()->num_params() == 1 && base->as_app()->param(0) == val) {
            return base;
        }
        // (store arr idx (select arr idx)) -> arr
        if (val->is_application() && val->as_app()->function()->name() == smtlib::SELECT &&
            val->as_app()->num_params() == 2 &&
            val->as_app()->param(0) == base && val->as_app()->param(1) == idx) {
            return base;
        }
        return th_.term(fn, ps);
    }

    return nullptr;
}

} // namespace helix::bv

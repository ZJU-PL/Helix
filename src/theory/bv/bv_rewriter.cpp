#include "theory/bv/bv_rewriter.hpp"
#include "theory/bv/bv_rewriter_internal.hpp"
#include "theory/bv/aig.hpp"
#include "theory/fp/fp_rewriter.hpp"
#include "logic/bigint.hpp"
#include "logic/smtlib_constants.hpp"
#include "logic/term_utils.hpp"

#include <algorithm>
#include <array>
#include <cstdint>
#include <map>
#include <optional>
#include <string>

namespace helix::bv {

namespace rewriter_detail {

namespace {

// Exact bounded polynomial ring equality check over Z / 2^w Z for {bvadd, bvsub, bvneg, bvmul}.
// Returns  1 if a == b identically mod 2^w,
//         -1 if a - b is a nonzero constant mod 2^w (provably distinct),
//          0 otherwise (unknown / budget exceeded).
bool is_bv_ring_op(Term* t) noexcept {
    if (!t || !t->is_application()) return false;
    std::string_view n = t->as_app()->function()->name();
    return n == smtlib::BVADD || n == smtlib::BVSUB || n == smtlib::BVNEG ||
           n == smtlib::BVMUL || n == smtlib::BVSHL;
}

bool is_bv_ring_expandable(Term* t) noexcept {
    if (!t || !t->is_application()) return false;
    std::string_view n = t->as_app()->function()->name();
    return n == smtlib::BVADD || n == smtlib::BVSUB || n == smtlib::BVNEG ||
           n == smtlib::BVNOT || n == smtlib::BVMUL || n == smtlib::BVSHL ||
           n == smtlib::CONCAT;
}

struct DisjointSlice {
    uint32_t lo;
    uint32_t hi;
    Term* val;
};

// Appends all non-zero bit-slices of `t` placed at bit offset `offset` into `out`.
// Returns false if `t` cannot be decomposed into exact non-zero slices within budget/depth.
bool collect_nonzero_slices(Term* t,
                            uint32_t offset,
                            std::vector<DisjointSlice>& out,
                            int depth,
                            int& budget) {
    if (!t || depth > 12 || budget <= 0 || !t->sort()->is_bitvec_sort()) return false;
    --budget;
    uint32_t w = t->sort()->bitvec_width();
    if (w == 0) return false;
    if (t->is_constant()) {
        BigInt v = bv_mask(t->as_const()->rational().numerator(), w);
        if (v.is_zero()) return true;
        uint32_t lo = static_cast<uint32_t>(mpz_scan1(v.raw(), 0));
        uint32_t hi = static_cast<uint32_t>(mpz_sizeinbase(v.raw(), 2) - 1);
        out.push_back({offset + lo, offset + hi, t});
        return true;
    }
    if (t->is_application()) {
        auto* app = t->as_app();
        std::string_view fn = app->function()->name();
        if (fn == smtlib::ZERO_EXTEND && app->num_params() == 1) {
            return collect_nonzero_slices(app->param(0), offset, out, depth + 1, budget);
        }
        if (fn == smtlib::CONCAT && app->num_params() == 2) {
            std::vector<Term*> parts;
            std::vector<Term*> st{t};
            while (!st.empty()) {
                Term* x = st.back();
                st.pop_back();
                if (x->is_application() && x->as_app()->function()->name() == smtlib::CONCAT &&
                    x->as_app()->num_params() == 2) {
                    st.push_back(x->as_app()->param(1));
                    st.push_back(x->as_app()->param(0));
                } else {
                    parts.push_back(x);
                }
            }
            uint32_t pos = w;
            for (Term* p : parts) {
                uint32_t pw = p->sort()->bitvec_width();
                pos -= pw;
                if (is_bv_zero(p)) continue;
                if (!collect_nonzero_slices(p, offset + pos, out, depth + 1, budget)) return false;
            }
            return true;
        }
    }
    if (depth == 0) return false;
    out.push_back({offset, offset + w - 1, t});
    return true;
}

// Cheap zero-allocation base extraction for fast mismatch rejection.
Term* strip_add_sub_const_base(Term* t) noexcept {
    if (t->is_constant()) return nullptr;
    if (t->is_application()) {
        auto* a = t->as_app();
        std::string_view fn = a->function()->name();
        if (fn == smtlib::BVADD && a->num_params() == 2) {
            if (a->param(1)->is_constant()) return a->param(0);
            if (a->param(0)->is_constant()) return a->param(1);
        } else if (fn == smtlib::BVSUB && a->num_params() == 2 && a->param(1)->is_constant()) {
            return a->param(0);
        }
    }
    return t;
}

// Extract (base, const_offset mod 2^w) for a BV term (base==nullptr for constants).
void extract_bv_base_offset(Term* t, Term*& base, BigInt& offset, uint32_t w) {
    if (t->is_constant()) {
        base = nullptr;
        offset = bv_mask(t->as_const()->rational().numerator(), w);
        return;
    }
    if (t->is_application()) {
        auto* a = t->as_app();
        std::string_view fn = a->function()->name();
        if (fn == smtlib::BVADD && a->num_params() == 2) {
            if (a->param(1)->is_constant()) {
                base = a->param(0);
                offset = bv_mask(a->param(1)->as_const()->rational().numerator(), w);
                return;
            }
            if (a->param(0)->is_constant()) {
                base = a->param(1);
                offset = bv_mask(a->param(0)->as_const()->rational().numerator(), w);
                return;
            }
        } else if (fn == smtlib::BVSUB && a->num_params() == 2 && a->param(1)->is_constant()) {
            base = a->param(0);
            offset = bv_mask(cached_pow2(w) - a->param(1)->as_const()->rational().numerator(), w);
            return;
        }
    }
    base = t;
    offset = BigInt(0);
}

bool are_bv_provably_distinct_rec(Term* a, Term* b, int depth, int& budget) {
    if (a == b || depth > 32 || budget <= 0) return false;
    --budget;
    if (a->is_constant() && b->is_constant()) return !constants_equal(a, b);
    {
        fp::RoundingMode r1, r2;
        if (Theory::is_rm_const(a, &r1) && Theory::is_rm_const(b, &r2)) {
            return r1 != r2;
        }
    }
    if (is_bv_not_of(a, b) || is_bool_not_of(a, b)) return true;
    if (a->sort()->is_bitvec_sort() && b->sort()->is_bitvec_sort() &&
        a->sort()->bitvec_width() == b->sort()->bitvec_width()) {
        if (strip_add_sub_const_base(a) == strip_add_sub_const_base(b)) {
            uint32_t w = a->sort()->bitvec_width();
            Term *ba = nullptr, *bb = nullptr;
            BigInt oa, ob;
            extract_bv_base_offset(a, ba, oa, w);
            extract_bv_base_offset(b, bb, ob, w);
            if (ba == bb && oa != ob) return true;
        }
    }
    if (b->is_application() && b->as_app()->function()->name() == smtlib::ITE &&
        b->as_app()->num_params() == 3) {
        auto* ba = b->as_app();
        return are_bv_provably_distinct_rec(a, ba->param(1), depth + 1, budget) &&
               are_bv_provably_distinct_rec(a, ba->param(2), depth + 1, budget);
    }
    if (a->is_application() && a->as_app()->function()->name() == smtlib::ITE &&
        a->as_app()->num_params() == 3) {
        auto* aa = a->as_app();
        return are_bv_provably_distinct_rec(aa->param(1), b, depth + 1, budget) &&
               are_bv_provably_distinct_rec(aa->param(2), b, depth + 1, budget);
    }
    return false;
}

} // namespace

const BigInt& cached_pow2(uint32_t w) {
    if (w <= 1024) {
        thread_local std::vector<BigInt> tbl;
        thread_local std::vector<uint8_t> init;
        if (w >= tbl.size()) {
            tbl.resize(w + 1);
            init.resize(w + 1, 0);
        }
        if (!init[w]) {
            tbl[w] = BigInt::pow2(w);
            init[w] = 1;
        }
        return tbl[w];
    }
    thread_local std::unordered_map<uint32_t, BigInt> large_tbl;
    auto it = large_tbl.find(w);
    if (it == large_tbl.end()) {
        it = large_tbl.emplace(w, BigInt::pow2(w)).first;
    }
    return it->second;
}

const BigInt& cached_all1(uint32_t w) {
    if (w <= 1024) {
        thread_local std::vector<BigInt> tbl;
        thread_local std::vector<uint8_t> init;
        if (w >= tbl.size()) {
            tbl.resize(w + 1);
            init.resize(w + 1, 0);
        }
        if (!init[w]) {
            tbl[w] = cached_pow2(w) - BigInt(1);
            init[w] = 1;
        }
        return tbl[w];
    }
    thread_local std::unordered_map<uint32_t, BigInt> large_tbl;
    auto it = large_tbl.find(w);
    if (it == large_tbl.end()) {
        it = large_tbl.emplace(w, cached_pow2(w) - BigInt(1)).first;
    }
    return it->second;
}

int check_bv_ring_eq(Term* a, Term* b, uint32_t w) {
    if (w == 0 || w > 512) return 0;
    if (!is_bv_ring_op(a) && !is_bv_ring_op(b)) return 0;
    const BigInt& mod = cached_pow2(w);
    auto mask = [&](const BigInt& v) {
        BigInt r;
        mpz_fdiv_r_2exp(r.raw(), v.raw(), static_cast<mp_bitcnt_t>(w));
        return r;
    };
    using Monomial = std::vector<uint64_t>;
    using Poly = std::map<Monomial, BigInt>;
    constexpr size_t kMaxMonomials = 64;
    constexpr size_t kMaxMulPairs = 256;
    constexpr size_t kMaxDegree = 12;
    constexpr uint32_t kMaxDepth = 16;

    auto add_term = [&](Poly& dst, const Monomial& m, const BigInt& c) -> bool {
        BigInt mc = mask(c);
        if (mc.is_zero()) return true;
        auto it = dst.find(m);
        if (it == dst.end()) {
            if (dst.size() >= kMaxMonomials) return false;
            dst.emplace(m, std::move(mc));
        } else {
            BigInt s = mask(it->second + mc);
            if (s.is_zero()) dst.erase(it);
            else it->second = std::move(s);
        }
        return true;
    };

    auto poly_mul = [&](const Poly& x, const Poly& y) -> std::optional<Poly> {
        if (x.empty() || y.empty()) return Poly{};
        if (x.size() * y.size() > kMaxMulPairs) return std::nullopt;
        Poly out;
        Monomial prod;
        for (const auto& [mx, cx] : x) {
            for (const auto& [my, cy] : y) {
                if (mx.size() + my.size() > kMaxDegree) return std::nullopt;
                prod.clear();
                prod.reserve(mx.size() + my.size());
                std::merge(mx.begin(), mx.end(), my.begin(), my.end(), std::back_inserter(prod));
                if (!add_term(out, prod, cx * cy)) return std::nullopt;
            }
        }
        return out;
    };

    std::unordered_map<Term*, Poly, TermPtrHash, TermPtrEq> memo;
    size_t budget = 128;
    auto expand = [&](auto&& self, Term* t, uint32_t depth) -> std::optional<Poly> {
        if (depth > kMaxDepth || budget == 0) return std::nullopt;
        --budget;
        if (auto it = memo.find(t); it != memo.end()) return it->second;
        Poly res;
        if (t->is_constant()) {
            BigInt c = mask(t->as_const()->rational().numerator());
            if (!c.is_zero()) res.emplace(Monomial{}, std::move(c));
        } else if (is_bv_ring_expandable(t)) {
            auto* app = t->as_app();
            std::string_view n = app->function()->name();
            if (n == smtlib::BVNEG && app->num_params() == 1) {
                auto sub = self(self, app->param(0), depth + 1);
                if (!sub) return std::nullopt;
                for (const auto& [m, c] : *sub) {
                    res.emplace(m, mask(mod - c));
                }
            } else if (n == smtlib::BVNOT && app->num_params() == 1) {
                auto sub = self(self, app->param(0), depth + 1);
                if (!sub) return std::nullopt;
                if (!add_term(res, Monomial{}, cached_all1(w))) return std::nullopt;
                for (const auto& [m, c] : *sub) {
                    if (!add_term(res, m, mod - c)) return std::nullopt;
                }
            } else if (n == smtlib::BVADD && app->num_params() >= 1) {
                for (Term* p : app->parameters()) {
                    auto sub = self(self, p, depth + 1);
                    if (!sub) return std::nullopt;
                    for (const auto& [m, c] : *sub) {
                        if (!add_term(res, m, c)) return std::nullopt;
                    }
                }
            } else if (n == smtlib::BVSUB && app->num_params() == 2) {
                auto p0 = self(self, app->param(0), depth + 1);
                if (!p0) return std::nullopt;
                res = std::move(*p0);
                auto p1 = self(self, app->param(1), depth + 1);
                if (!p1) return std::nullopt;
                for (const auto& [m, c] : *p1) {
                    if (!add_term(res, m, mod - c)) return std::nullopt;
                }
            } else if (n == smtlib::BVMUL && app->num_params() >= 1) {
                auto p0 = self(self, app->param(0), depth + 1);
                if (!p0) return std::nullopt;
                res = std::move(*p0);
                for (size_t i = 1; i < app->num_params(); ++i) {
                    auto pi = self(self, app->param(i), depth + 1);
                    if (!pi) return std::nullopt;
                    auto pr = poly_mul(res, *pi);
                    if (!pr) return std::nullopt;
                    res = std::move(*pr);
                }
            } else if (n == smtlib::CONCAT && app->num_params() == 2 &&
                       app->param(1)->is_constant() &&
                       app->param(1)->as_const()->rational().numerator().is_zero() &&
                       app->param(0)->is_application() &&
                       app->param(0)->as_app()->function()->name() == smtlib::EXTRACT &&
                       app->param(0)->as_app()->num_params() == 1) {
                // (concat ((_ extract w-k-1 0) x) (_ bv0 k)) == 2^k * x (mod 2^w)
                auto* ex = app->param(0)->as_app();
                uint32_t k = app->param(1)->sort()->bitvec_width();
                uint32_t ehi = static_cast<uint32_t>(std::stoul(std::string(ex->function()->indices()[0])));
                uint32_t elo = static_cast<uint32_t>(std::stoul(std::string(ex->function()->indices()[1])));
                Term* inner = ex->param(0);
                if (elo == 0 && ehi + 1 + k == w && inner->sort()->bitvec_width() == w) {
                    auto sub = self(self, inner, depth + 1);
                    if (!sub) return std::nullopt;
                    const BigInt& scale = cached_pow2(k);
                    for (const auto& [m, c] : *sub) {
                        if (!add_term(res, m, c * scale)) return std::nullopt;
                    }
                } else {
                    res.emplace(Monomial{static_cast<uint64_t>(t->id())}, BigInt(1));
                }
            } else if (n == smtlib::BVSHL && app->num_params() == 2 && app->param(1)->is_constant()) {
                BigInt sh = app->param(1)->as_const()->rational().numerator();
                if (sh >= BigInt(w)) {
                    // 0 polynomial
                } else {
                    auto sub = self(self, app->param(0), depth + 1);
                    if (!sub) return std::nullopt;
                    const BigInt& scale = cached_pow2(static_cast<uint32_t>(sh.to_u64()));
                    for (const auto& [m, c] : *sub) {
                        if (!add_term(res, m, c * scale)) return std::nullopt;
                    }
                }
            } else if (n == smtlib::BVSHL && app->num_params() == 2) {
                // Exact ring identity over Z / 2^w Z for all a, s and w >= 1:
                //   bvshl(a, s) == a * bvshl(1, s)  (including s >= w where both sides are 0).
                auto sub = self(self, app->param(0), depth + 1);
                if (!sub) return std::nullopt;
                Poly sh_poly;
                sh_poly.emplace(Monomial{(1ULL << 32) | static_cast<uint64_t>(app->param(1)->id())}, BigInt(1));
                auto pr = poly_mul(*sub, sh_poly);
                if (!pr) return std::nullopt;
                res = std::move(*pr);
            } else {
                res.emplace(Monomial{static_cast<uint64_t>(t->id())}, BigInt(1));
            }
        } else {
            res.emplace(Monomial{static_cast<uint64_t>(t->id())}, BigInt(1));
        }
        memo.emplace(t, res);
        return res;
    };

    auto pa = expand(expand, a, 0);
    if (!pa) return 0;
    auto pb = expand(expand, b, 0);
    if (!pb) return 0;
    Poly diff = std::move(*pa);
    for (const auto& [m, c] : *pb) {
        if (!add_term(diff, m, mod - c)) return 0;
    }
    if (diff.empty()) return 1;
    if (diff.size() == 1 && diff.begin()->first.empty()) return -1;
    return 0;
}

Term* try_merge_disjoint_concat(Theory& th, const std::vector<Term*>& flat, uint32_t w) {
    if (flat.size() < 2) return nullptr;
    std::vector<DisjointSlice> slices;
    slices.reserve(flat.size() * 2);
    int budget = 64;
    for (Term* t : flat) {
        if (!collect_nonzero_slices(t, 0, slices, 0, budget)) return nullptr;
    }
    if (slices.empty()) return th.bitvec_const(BigInt(0), w);
    for (auto& s : slices) {
        if (s.val->is_constant()) {
            uint32_t sw = s.hi - s.lo + 1;
            if (s.val->sort()->bitvec_width() != sw) {
                BigInt cv = bv_mask(s.val->as_const()->rational().numerator(), s.val->sort()->bitvec_width());
                uint32_t base_lo = static_cast<uint32_t>(mpz_scan1(cv.raw(), 0));
                s.val = th.bitvec_const(BigInt::smt_div(cv, cached_pow2(base_lo)), sw);
            }
        }
    }
    std::sort(slices.begin(), slices.end(), [](const DisjointSlice& a, const DisjointSlice& b) {
        return a.lo < b.lo;
    });
    for (size_t i = 0; i + 1 < slices.size(); ++i) {
        if (slices[i].hi >= slices[i + 1].lo) return nullptr;
    }
    std::vector<Term*> parts; // LSB to MSB
    auto push_part = [&](Term* p) {
        if (!parts.empty() && parts.back()->is_constant() && p->is_constant()) {
            uint32_t lw = parts.back()->sort()->bitvec_width();
            uint32_t hw = p->sort()->bitvec_width();
            BigInt lv = bv_mask(parts.back()->as_const()->rational().numerator(), lw);
            BigInt hv = bv_mask(p->as_const()->rational().numerator(), hw);
            parts.back() = th.bitvec_const(hv * cached_pow2(lw) + lv, lw + hw);
        } else {
            parts.push_back(p);
        }
    };
    uint32_t pos = 0;
    for (const auto& s : slices) {
        if (s.lo > pos) {
            push_part(th.bitvec_const(BigInt(0), s.lo - pos));
        }
        push_part(s.val);
        pos = s.hi + 1;
    }
    if (pos < w) {
        push_part(th.bitvec_const(BigInt(0), w - pos));
    }
    Term* acc = parts[0];
    for (size_t i = 1; i < parts.size(); ++i) {
        Sort* sc[2] = {parts[i]->sort(), acc->sort()};
        acc = th.term(th.get_function(smtlib::CONCAT, sc), parts[i], acc);
    }
    return acc;
}

bool are_bv_provably_distinct(Term* a, Term* b) {
    int budget = 128;
    return are_bv_provably_distinct_rec(a, b, 0, budget);
}

} // namespace rewriter_detail

using namespace rewriter_detail;

BvRewriter::BvRewriter(Theory& th) : th_(th) {}

bool BvRewriter::are_bv_provably_distinct(Term* a, Term* b) {
    return helix::bv::are_bv_provably_distinct(a, b);
}

bool BvRewriter::occurs_in(Term* var, Term* t) {
    if (!t) return false;
    if (t == var) return true;
    if (t->is_constant()) return false;
    if (t->is_application() && t->as_app()->num_params() == 0) return false;
    std::unordered_set<Term*, TermPtrHash, TermPtrEq> vis;
    std::vector<Term*> st{t};
    while (!st.empty()) {
        Term* cur = st.back();
        st.pop_back();
        if (!cur) continue;
        if (cur == var) return true;
        if (!vis.insert(cur).second) continue;
        if (cur->is_annotated()) st.push_back(cur->as_annot()->subterm());
        else if (cur->is_let()) {
            st.push_back(cur->as_let()->subterm());
            for (Term* v : cur->as_let()->values()) st.push_back(v);
        } else if (cur->is_lambda()) {
            st.push_back(cur->as_lambda()->subterm());
        } else if (cur->is_application()) {
            for (Term* p : cur->as_app()->parameters()) st.push_back(p);
        }
    }
    return false;
}

bool BvRewriter::occurs_in_with_subst(
    Term* var, Term* t,
    const std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq>& cur_subst) {
    if (!t) return false;
    if (t == var) return true;
    if (t->is_constant()) return false;
    if (cur_subst.empty()) return occurs_in(var, t);
    if (t->is_application() && t->as_app()->num_params() == 0 && !cur_subst.count(t)) {
        return false;
    }
    std::unordered_set<Term*, TermPtrHash, TermPtrEq> vis;
    std::vector<Term*> st{t};
    while (!st.empty()) {
        Term* cur = st.back();
        st.pop_back();
        if (!cur) continue;
        if (cur == var) return true;
        if (!vis.insert(cur).second) continue;
        if (auto sit = cur_subst.find(cur); sit != cur_subst.end()) {
            st.push_back(sit->second);
            continue;
        }
        if (cur->is_annotated()) st.push_back(cur->as_annot()->subterm());
        else if (cur->is_let()) {
            st.push_back(cur->as_let()->subterm());
            for (Term* v : cur->as_let()->values()) st.push_back(v);
        } else if (cur->is_lambda()) {
            st.push_back(cur->as_lambda()->subterm());
        } else if (cur->is_application()) {
            for (Term* p : cur->as_app()->parameters()) st.push_back(p);
        }
    }
    return false;
}

bool BvRewriter::extract_substitution_candidate(
    Term* assertion,
    const std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq>& cur_subst,
    Term*& out_var, Term*& out_rhs) const {
    while (assertion->is_annotated()) assertion = assertion->as_annot()->subterm();
    if (assertion->is_application()) {
        auto* app = assertion->as_app();
        std::string_view fn = app->function()->name();
        if (is_const_var(assertion) && assertion->sort()->is_bool_sort()) {
            if (cur_subst.count(assertion)) return false;
            out_var = assertion;
            out_rhs = th_.true_term();
            return true;
        }
        if (fn == smtlib::NOT && app->num_params() == 1 &&
            is_const_var(app->param(0)) && app->param(0)->sort()->is_bool_sort()) {
            Term* v = app->param(0);
            if (cur_subst.count(v)) return false;
            out_var = v;
            out_rhs = th_.false_term();
            return true;
        }
        if (fn == smtlib::EQUALS && app->num_params() == 2) {
            Term* a = app->param(0);
            Term* b = app->param(1);
            if (a == b) return false;
            bool a_var = is_const_var(a) && !cur_subst.count(a);
            bool b_var = is_const_var(b) && !cur_subst.count(b);
            if (a_var && (b->is_constant() || b == th_.true_term() || b == th_.false_term() || Theory::is_rm_const(b))) {
                out_var = a; out_rhs = b; return true;
            }
            if (b_var && (a->is_constant() || a == th_.true_term() || a == th_.false_term() || Theory::is_rm_const(a))) {
                out_var = b; out_rhs = a; return true;
            }
            if (a_var && b_var) {
                if (a->id() > b->id()) { out_var = a; out_rhs = b; }
                else { out_var = b; out_rhs = a; }
                return true;
            }
            if (a_var) { out_var = a; out_rhs = b; return true; }
            if (b_var) { out_var = b; out_rhs = a; return true; }
        }
    }
    return false;
}

bool BvRewriter::extract_substitution(
    Term* assertion,
    const std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq>& cur_subst,
    Term*& out_var, Term*& out_rhs) const {
    Term *v = nullptr, *r = nullptr;
    if (!extract_substitution_candidate(assertion, cur_subst, v, r)) return false;
    if (occurs_in_with_subst(v, r, cur_subst)) return false;
    out_var = v;
    out_rhs = r;
    return true;
}

namespace {

bool get_linear_bv_term_aux(Theory& th,
                            Term* node,
                            uint32_t w,
                            const std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq>& cur_subst,
                            BigInt& factor,
                            Term*& out_var,
                            Term*& out_rhs,
                            uint32_t& bound) {
    if (!node || bound == 0 || !node->sort()->is_bitvec_sort()) return false;
    --bound;
    const BigInt& mod = cached_pow2(w);
    Sort* s = node->sort()->real_sort();
    if (node->is_application()) {
        auto* app = node->as_app();
        std::string_view fn = app->function()->name();
        if (fn == smtlib::BVNOT && app->num_params() == 1) {
            Term* tmp = nullptr;
            if (!get_linear_bv_term_aux(th, app->param(0), w, cur_subst, factor, out_var, tmp, bound)) {
                return false;
            }
            Sort* s1[1] = {s};
            out_rhs = th.term(th.get_function(smtlib::BVNOT, s1), tmp);
            factor = bv_mask(mod - factor, w);
            return true;
        }
        if (fn == smtlib::BVNEG && app->num_params() == 1) {
            Term* tmp = nullptr;
            if (!get_linear_bv_term_aux(th, app->param(0), w, cur_subst, factor, out_var, tmp, bound)) {
                return false;
            }
            Sort* s1[1] = {s};
            out_rhs = th.term(th.get_function(smtlib::BVNEG, s1), tmp);
            factor = bv_mask(mod - factor, w);
            return true;
        }
        if (fn == smtlib::BVADD && app->num_params() >= 2) {
            auto ps = app->parameters();
            Sort* s2[2] = {s, s};
            FunctionSymbol* addf = th.get_function(smtlib::BVADD, s2);
            for (size_t i = 0; i < ps.size(); ++i) {
                Term* tmp = nullptr;
                BigInt f;
                Term* v = nullptr;
                if (get_linear_bv_term_aux(th, ps[i], w, cur_subst, f, v, tmp, bound)) {
                    Term* acc = tmp;
                    for (size_t j = 0; j < ps.size(); ++j) {
                        if (j == i) continue;
                        acc = (acc == nullptr || is_bv_zero(acc)) ? ps[j] : th.term(addf, ps[j], acc);
                    }
                    factor = std::move(f);
                    out_var = v;
                    out_rhs = acc ? acc : th.bitvec_const(BigInt(0), w);
                    return true;
                }
            }
            return false;
        }
        if (fn == smtlib::BVSUB && app->num_params() == 2) {
            Sort* s2[2] = {s, s};
            Term* tmp = nullptr;
            BigInt f;
            Term* v = nullptr;
            if (get_linear_bv_term_aux(th, app->param(0), w, cur_subst, f, v, tmp, bound)) {
                // (f*v + tmp) - p1 = f*v + (tmp - p1)
                factor = std::move(f);
                out_var = v;
                out_rhs = is_bv_zero(tmp)
                              ? th.term(th.get_function(smtlib::BVNEG, std::span<Sort* const>(&s, 1)), app->param(1))
                              : th.term(th.get_function(smtlib::BVSUB, s2), tmp, app->param(1));
                return true;
            }
            if (get_linear_bv_term_aux(th, app->param(1), w, cur_subst, f, v, tmp, bound)) {
                // p0 - (f*v + tmp) = (-f)*v + (p0 - tmp)
                factor = bv_mask(mod - f, w);
                out_var = v;
                out_rhs = is_bv_zero(tmp)
                              ? app->param(0)
                              : th.term(th.get_function(smtlib::BVSUB, s2), app->param(0), tmp);
                return true;
            }
            return false;
        }
        if (fn == smtlib::BVMUL && app->num_params() == 2) {
            Term* c_t = nullptr;
            Term* inner = nullptr;
            if (app->param(0)->is_constant() &&
                mpz_odd_p(app->param(0)->as_const()->rational().numerator().raw())) {
                c_t = app->param(0);
                inner = app->param(1);
            } else if (app->param(1)->is_constant() &&
                       mpz_odd_p(app->param(1)->as_const()->rational().numerator().raw())) {
                c_t = app->param(1);
                inner = app->param(0);
            } else {
                return false;
            }
            Term* tmp = nullptr;
            if (!get_linear_bv_term_aux(th, inner, w, cur_subst, factor, out_var, tmp, bound)) {
                return false;
            }
            BigInt cv = bv_mask(c_t->as_const()->rational().numerator(), w);
            factor = bv_mask(factor * cv, w);
            Sort* s2[2] = {s, s};
            out_rhs = is_bv_zero(tmp) ? tmp : th.term(th.get_function(smtlib::BVMUL, s2), c_t, tmp);
            return true;
        }
    }
    if (is_const_var(node) && !cur_subst.count(node)) {
        out_var = node;
        out_rhs = th.bitvec_const(BigInt(0), w);
        factor = BigInt(1);
        return true;
    }
    return false;
}

} // namespace

bool BvRewriter::extract_linear_bv_substitution(
    Term* assertion,
    const std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq>& cur_subst,
    Term*& out_var, Term*& out_rhs) const {
    while (assertion && assertion->is_annotated()) assertion = assertion->as_annot()->subterm();
    if (!assertion || !assertion->is_application()) return false;
    auto* app = assertion->as_app();
    if (app->function()->name() != smtlib::EQUALS || app->num_params() != 2) return false;
    Term* left = app->param(0);
    Term* right = app->param(1);
    if (!left->sort()->is_bitvec_sort()) return false;
    if (is_const_var(left) || is_const_var(right)) return false;
    uint32_t w = left->sort()->bitvec_width();
    if (w == 0) return false;

    auto try_side = [&](Term* lin_side, Term* other_side) -> bool {
        BigInt factor;
        Term* var = nullptr;
        Term* tmp = nullptr;
        uint32_t bound = 100;
        if (!get_linear_bv_term_aux(th_, lin_side, w, cur_subst, factor, var, tmp, bound)) {
            return false;
        }
        if (!var || !mpz_odd_p(factor.raw())) return false;
        const BigInt& mod = cached_pow2(w);
        BigInt inv;
        if (!mpz_invert(inv.raw(), factor.raw(), mod.raw())) return false;
        Sort* s = lin_side->sort()->real_sort();
        Sort* s2[2] = {s, s};
        Term* diff = is_bv_zero(tmp)
                         ? other_side
                         : th_.term(th_.get_function(smtlib::BVSUB, s2), other_side, tmp);
        if (occurs_in(var, diff)) return false;
        inv = bv_mask(inv, w);
        Term* rhs = (inv == BigInt(1))
                        ? diff
                        : (inv == cached_all1(w)
                               ? th_.term(th_.get_function(smtlib::BVNEG, std::span<Sort* const>(&s, 1)), diff)
                               : th_.term(th_.get_function(smtlib::BVMUL, s2), diff, th_.bitvec_const(inv, w)));
        out_var = var;
        out_rhs = rhs;
        return true;
    };
    return try_side(left, right) || try_side(right, left);
}

bool BvRewriter::extract_bv_ineq_tightening(
    Term* assertion,
    const std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq>& cur_subst,
    Term*& out_var, Term*& out_rhs) const {
    while (assertion && assertion->is_annotated()) assertion = assertion->as_annot()->subterm();
    if (!assertion || !assertion->is_application()) return false;
    auto* app = assertion->as_app();
    std::string_view fn = app->function()->name();
    bool negated = false;
    if (fn == smtlib::NOT && app->num_params() == 1) {
        negated = true;
        Term* inner = app->param(0);
        while (inner && inner->is_annotated()) inner = inner->as_annot()->subterm();
        if (!inner || !inner->is_application()) return false;
        app = inner->as_app();
        fn = app->function()->name();
    }
    if (app->num_params() != 2) return false;
    enum class Cmp { NONE, ULT, ULE, UGT, UGE, SLT, SLE, SGT, SGE } cmp = Cmp::NONE;
    if (fn == smtlib::BVULT) cmp = negated ? Cmp::UGE : Cmp::ULT;
    else if (fn == smtlib::BVULE) cmp = negated ? Cmp::UGT : Cmp::ULE;
    else if (fn == smtlib::BVUGT) cmp = negated ? Cmp::ULE : Cmp::UGT;
    else if (fn == smtlib::BVUGE) cmp = negated ? Cmp::ULT : Cmp::UGE;
    else if (fn == smtlib::BVSLT) cmp = negated ? Cmp::SGE : Cmp::SLT;
    else if (fn == smtlib::BVSLE) cmp = negated ? Cmp::SGT : Cmp::SLE;
    else if (fn == smtlib::BVSGT) cmp = negated ? Cmp::SLE : Cmp::SGT;
    else if (fn == smtlib::BVSGE) cmp = negated ? Cmp::SLT : Cmp::SGE;
    else return false;

    Term* var = nullptr;
    Term* c_t = nullptr;
    if (is_const_var(app->param(0)) && app->param(1)->is_constant()) {
        var = app->param(0);
        c_t = app->param(1);
    } else if (is_const_var(app->param(1)) && app->param(0)->is_constant()) {
        var = app->param(1);
        c_t = app->param(0);
        switch (cmp) {
            case Cmp::ULT: cmp = Cmp::UGT; break;
            case Cmp::ULE: cmp = Cmp::UGE; break;
            case Cmp::UGT: cmp = Cmp::ULT; break;
            case Cmp::UGE: cmp = Cmp::ULE; break;
            case Cmp::SLT: cmp = Cmp::SGT; break;
            case Cmp::SLE: cmp = Cmp::SGE; break;
            case Cmp::SGT: cmp = Cmp::SLT; break;
            case Cmp::SGE: cmp = Cmp::SLE; break;
            default: break;
        }
    } else {
        return false;
    }
    if (!var->sort()->is_bitvec_sort() || cur_subst.count(var)) return false;
    uint32_t w = var->sort()->bitvec_width();
    if (w < 2) return false;
    BigInt val = bv_mask(c_t->as_const()->rational().numerator(), w);

    auto count_leading_zeros = [&](const BigInt& v, uint32_t bw) -> uint32_t {
        if (v.is_zero()) return bw;
        uint32_t bl = static_cast<uint32_t>(mpz_sizeinbase(v.raw(), 2));
        return bl >= bw ? 0u : (bw - bl);
    };
    auto count_leading_ones = [&](const BigInt& v, uint32_t bw) -> uint32_t {
        return count_leading_zeros(cached_all1(bw) - v, bw);
    };

    BigInt prefix_val(0);
    uint32_t prefix_w = 0;
    if (cmp == Cmp::ULT || cmp == Cmp::ULE) {
        uint32_t clz = count_leading_zeros(val, w);
        if (clz == 0 || clz >= w) return false;
        prefix_w = clz;
        prefix_val = BigInt(0);
    } else if (cmp == Cmp::UGT || cmp == Cmp::UGE) {
        uint32_t clo = count_leading_ones(val, w);
        if (clo == 0 || clo >= w) return false;
        prefix_w = clo;
        prefix_val = cached_all1(clo);
    } else if (cmp == Cmp::SLT || cmp == Cmp::SLE) {
        if (mpz_tstbit(val.raw(), static_cast<mp_bitcnt_t>(w - 1)) == 0) return false;
        BigInt lo = bv_mask(val, w - 1);
        uint32_t clz = count_leading_zeros(lo, w - 1);
        if (clz >= w - 1) return false;
        prefix_w = clz + 1;
        prefix_val = cached_pow2(clz); // 100..0 (min_signed of width clz+1)
    } else {
        if (mpz_tstbit(val.raw(), static_cast<mp_bitcnt_t>(w - 1)) != 0) return false;
        BigInt lo = bv_mask(val, w - 1);
        uint32_t clo = count_leading_ones(lo, w - 1);
        if (clo >= w - 1) return false;
        prefix_w = clo + 1;
        prefix_val = cached_all1(clo); // 011..1 (max_signed of width clo+1)
    }
    if (prefix_w == 0 || prefix_w >= w) return false;
    uint32_t rem_w = w - prefix_w;
    Sort* rem_s = th_.get_bitvec_sort(rem_w);
    Term* fresh = th_.term(th_.get_or_create_fresh_aux_fun("@bvtight", {}, rem_s));
    Term* pfx = th_.bitvec_const(prefix_val, prefix_w);
    Sort* sc[2] = {pfx->sort(), rem_s};
    out_var = var;
    out_rhs = th_.term(th_.get_function(smtlib::CONCAT, sc), pfx, fresh);
    return true;
}

Term* BvRewriter::rewrite(Term* root,
                          const std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq>& subst,
                          TerminationRequest* term_req) {
    if (!root) return root;
    struct TermReqGuard {
        TerminationRequest*& slot;
        TerminationRequest* prev;
        uint64_t& steps;
        uint64_t prev_steps;
        ~TermReqGuard() {
            slot = prev;
            steps = prev_steps;
        }
    } guard{cur_term_req_, cur_term_req_, extract_steps_, extract_steps_};
    cur_term_req_ = term_req;
    extract_steps_ = 0;
    // Fully iterative rewriter with O(1) flat let-binding stack and let-safe closed-subterm caching.
    enum class Phase : uint8_t { Enter, AppExit, LetBind, LetExit, LambdaExit };
    struct Frame {
        Term* t;
        Phase phase;
        bool outer_empty;
    };
    std::vector<Frame> st;
    std::vector<Term*> rstack;
    std::vector<uint8_t> dstack; // 1 if result depended on an enclosing let/lambda binding
    std::unordered_map<TermVariable*, std::vector<Term*>> let_bindings;
    std::vector<std::vector<TermVariable*>> scope_vars;
    std::vector<std::vector<TermVariable*>> lambda_vars_stack;
    std::vector<uint32_t> env_stack;
    std::unordered_map<Term*, std::pair<uint32_t, Term*>, TermPtrHash, TermPtrEq> let_cache;
    uint32_t cur_env_id = 0;
    uint32_t next_env_id = 0;
    size_t active_bindings = 0;
    uint64_t steps = 0;

    st.push_back({root, Phase::Enter, true});
    while (!st.empty()) {
        if (term_req && (++steps & 4095u) == 0 && term_req->is_termination_requested()) {
            throw BvTimeout{};
        }
        Frame fr = st.back();
        st.pop_back();
        Term* t = fr.t;

        if (fr.phase == Phase::Enter) {
            while (t->is_annotated()) t = t->as_annot()->subterm();
            if (t == th_.true_term() || t == th_.false_term() || t->is_constant()) {
                rstack.push_back(t);
                dstack.push_back(0);
                continue;
            }
            if (t->is_variable()) {
                auto it = let_bindings.find(t->as_var());
                if (it != let_bindings.end() && !it->second.empty()) {
                    rstack.push_back(it->second.back());
                    dstack.push_back(1);
                } else {
                    rstack.push_back(t);
                    dstack.push_back(0);
                }
                continue;
            }
            if (t->is_let()) {
                bool outer_empty = (active_bindings == 0);
                if (outer_empty) {
                    if (auto cit = cache_.find(t); cit != cache_.end()) {
                        rstack.push_back(cit->second);
                        dstack.push_back(0);
                        continue;
                    }
                } else if (auto lit = let_cache.find(t); lit != let_cache.end() && lit->second.first == cur_env_id) {
                    rstack.push_back(lit->second.second);
                    dstack.push_back(1);
                    continue;
                }
                auto* lt = t->as_let();
                st.push_back({t, Phase::LetBind, outer_empty});
                const auto& vals = lt->values();
                for (size_t i = vals.size(); i > 0; --i) {
                    st.push_back({vals[i - 1], Phase::Enter, outer_empty});
                }
                continue;
            }
            // Apply global variable substitutions even inside `let` bodies (subst keys are closed 0-ary constants).
            if (!subst.empty()) {
                if (auto sit = subst.find(t); sit != subst.end()) {
                    Term* cur = sit->second;
                    int guard = 0;
                    while (guard++ < 64) {
                        auto it2 = subst.find(cur);
                        if (it2 == subst.end()) break;
                        cur = it2->second;
                    }
                    st.push_back({cur, Phase::Enter, active_bindings == 0});
                    continue;
                }
            }
            if (auto cit = cache_.find(t); cit != cache_.end()) {
                rstack.push_back(cit->second);
                dstack.push_back(0);
                continue;
            }
            if (active_bindings > 0) {
                if (auto lit = let_cache.find(t); lit != let_cache.end() && lit->second.first == cur_env_id) {
                    rstack.push_back(lit->second.second);
                    dstack.push_back(1);
                    continue;
                }
            }
            if (t->is_lambda()) {
                bool outer_empty = (active_bindings == 0);
                if (outer_empty) {
                    if (auto cit = cache_.find(t); cit != cache_.end()) {
                        rstack.push_back(cit->second);
                        dstack.push_back(0);
                        continue;
                    }
                } else if (auto lit = let_cache.find(t); lit != let_cache.end() && lit->second.first == cur_env_id) {
                    rstack.push_back(lit->second.second);
                    dstack.push_back(1);
                    continue;
                }
                auto* lm = t->as_lambda();
                auto bvars = lm->variables();
                std::unordered_set<TermVariable*> shadowed(bvars.begin(), bvars.end());
                std::unordered_set<TermVariable*> forbidden;
                if (active_bindings > 0) {
                    for (TermVariable* fv : lm->subterm()->free_vars()) {
                        if (shadowed.count(fv)) continue;
                        auto bit = let_bindings.find(fv);
                        if (bit != let_bindings.end() && !bit->second.empty()) {
                            for (TermVariable* rfv : bit->second.back()->free_vars()) {
                                forbidden.insert(rfv);
                            }
                        }
                    }
                }
                scope_vars.emplace_back();
                scope_vars.back().reserve(bvars.size());
                std::vector<TermVariable*> new_vars;
                new_vars.reserve(bvars.size());
                for (TermVariable* v : bvars) {
                    TermVariable* nv = forbidden.count(v)
                        ? th_.create_fresh_term_variable(v->name(), v->sort())
                        : v;
                    let_bindings[v].push_back(nv);
                    scope_vars.back().push_back(v);
                    new_vars.push_back(nv);
                    ++active_bindings;
                }
                lambda_vars_stack.push_back(std::move(new_vars));
                env_stack.push_back(cur_env_id);
                cur_env_id = ++next_env_id;
                st.push_back({t, Phase::LambdaExit, outer_empty});
                st.push_back({lm->subterm(), Phase::Enter, false});
                continue;
            }
            if (!t->is_application()) {
                rstack.push_back(t);
                dstack.push_back(0);
                continue;
            }
            auto* app = t->as_app();
            st.push_back({t, Phase::AppExit, active_bindings == 0});
            size_t n = app->num_params();
            for (size_t i = n; i > 0; --i) {
                st.push_back({app->param(i - 1), Phase::Enter, active_bindings == 0});
            }
        } else if (fr.phase == Phase::LetBind) {
            auto* lt = t->as_let();
            size_t n = lt->variables().size();
            size_t base = rstack.size() - n;
            scope_vars.emplace_back();
            scope_vars.back().reserve(n);
            for (size_t i = 0; i < n; ++i) {
                TermVariable* v = lt->variables()[i];
                let_bindings[v].push_back(rstack[base + i]);
                scope_vars.back().push_back(v);
                ++active_bindings;
            }
            env_stack.push_back(cur_env_id);
            cur_env_id = ++next_env_id;
            rstack.resize(base);
            dstack.resize(base);
            st.push_back({t, Phase::LetExit, fr.outer_empty});
            st.push_back({lt->subterm(), Phase::Enter, false});
        } else if (fr.phase == Phase::LetExit) {
            auto& vars = scope_vars.back();
            for (auto it = vars.rbegin(); it != vars.rend(); ++it) {
                auto bit = let_bindings.find(*it);
                if (bit != let_bindings.end()) {
                    bit->second.pop_back();
                    if (bit->second.empty()) let_bindings.erase(bit);
                }
                --active_bindings;
            }
            scope_vars.pop_back();
            cur_env_id = env_stack.back();
            env_stack.pop_back();
            Term* res = rstack.back();
            if (fr.outer_empty) {
                cache_[t] = res;
                dstack.back() = 0;
            } else {
                let_cache[t] = {cur_env_id, res};
                dstack.back() = 1;
            }
        } else if (fr.phase == Phase::LambdaExit) {
            auto& vars = scope_vars.back();
            for (auto it = vars.rbegin(); it != vars.rend(); ++it) {
                auto bit = let_bindings.find(*it);
                if (bit != let_bindings.end()) {
                    bit->second.pop_back();
                    if (bit->second.empty()) let_bindings.erase(bit);
                }
                --active_bindings;
            }
            scope_vars.pop_back();
            cur_env_id = env_stack.back();
            env_stack.pop_back();
            std::vector<TermVariable*> new_vars = std::move(lambda_vars_stack.back());
            lambda_vars_stack.pop_back();
            auto* lm = t->as_lambda();
            Term* new_body = rstack.back();
            bool vars_changed = (new_vars.size() != lm->variables().size());
            if (!vars_changed) {
                for (size_t i = 0; i < new_vars.size(); ++i) {
                    if (new_vars[i] != lm->variables()[i]) { vars_changed = true; break; }
                }
            }
            Term* res = (new_body != lm->subterm() || vars_changed)
                ? th_.lambda(new_vars, new_body)
                : t;
            rstack.back() = res;
            if (fr.outer_empty) {
                cache_[t] = res;
                dstack.back() = 0;
            } else {
                let_cache[t] = {cur_env_id, res};
                dstack.back() = 1;
            }
        } else { // Phase::AppExit
            auto* app = t->as_app();
            size_t n = app->num_params();
            size_t base = rstack.size() - n;
            std::vector<Term*> nps(rstack.begin() + static_cast<std::ptrdiff_t>(base), rstack.end());
            uint8_t any_dep = 0;
            for (size_t i = base; i < dstack.size(); ++i) any_dep |= dstack[i];
            rstack.resize(base);
            dstack.resize(base);
            Term* res = rewrite_app(app, nps, subst);
            if (!any_dep) cache_[t] = res;
            else if (active_bindings > 0) let_cache[t] = {cur_env_id, res};
            rstack.push_back(res);
            dstack.push_back(any_dep);
        }
    }
    return rstack.back();
}

Term* BvRewriter::rewrite_rec(
    Term* t,
    const std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq>& subst,
    const std::unordered_map<TermVariable*, Term*>&) {
    return rewrite(t, subst);
}

Term* BvRewriter::rewrite_app(
    ApplicationTerm* app,
    std::vector<Term*>& ps,
    const std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq>& subst) {
    FunctionSymbol* fn = app->function();
    if (fn->is_uninterpreted() && !fn->is_constructor() && !fn->is_selector() && !fn->is_tester()) {
        return th_.term(fn, ps);
    }
    std::string_view name = fn->name();

    if (!name.empty() && (name[0] == 'f' || name[0] == 't')) {
        if (Term* fp_r = fp::rewrite_fp_app(th_, fn, ps)) {
            return fp_r;
        }
    }

    if (Term* r = rewrite_app_core_array(app, ps, subst)) return r;
    if (app->sort()->real_sort()->is_bitvec_sort()) {
        if (Term* r = rewrite_app_bv_bitops(app, ps, subst)) return r;
        if (Term* r = rewrite_app_bv_arith(app, ps, subst)) return r;
    }
    if (Term* r = rewrite_app_bv_cmp(app, ps)) return r;

    return ps.empty() ? static_cast<Term*>(app) : th_.term(fn, ps);
}

} // namespace helix::bv

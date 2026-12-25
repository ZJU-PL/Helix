#include "theory/bv/bv_rewriter.hpp"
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

uint32_t idx_u32(std::string_view s) {
    return static_cast<uint32_t>(std::stoul(std::string(s)));
}

BigInt bv_mask(const BigInt& v, uint32_t w) {
    if (w == 0) return BigInt(0);
    BigInt res;
    mpz_fdiv_r_2exp(res.raw(), v.raw(), static_cast<mp_bitcnt_t>(w));
    return res;
}

BigInt bv_signed(const BigInt& u, uint32_t w) {
    if (w == 0) return BigInt(0);
    if (mpz_tstbit(u.raw(), static_cast<mp_bitcnt_t>(w - 1)) == 0) return u;
    return u - cached_pow2(w);
}

bool is_bv_zero(const Term* t) {
    return t->is_constant() && t->sort()->is_bitvec_sort() &&
           t->as_const()->rational().numerator().is_zero();
}

bool is_bv_one(const Term* t) {
    return t->is_constant() && t->sort()->is_bitvec_sort() &&
           mpz_cmp_ui(t->as_const()->rational().numerator().raw(), 1) == 0;
}

bool is_bv_all1(const Term* t) {
    if (!t->is_constant() || !t->sort()->is_bitvec_sort()) return false;
    uint32_t w = t->sort()->bitvec_width();
    const BigInt num = t->as_const()->rational().numerator();
    const mpz_t& v = num.raw();
    return mpz_sgn(v) > 0 && mpz_popcount(v) == static_cast<mp_bitcnt_t>(w) &&
           mpz_sizeinbase(v, 2) == w;
}

bool is_bv_pow2(const Term* t, uint32_t& out_k) {
    if (!t->is_constant() || !t->sort()->is_bitvec_sort()) return false;
    const BigInt num = t->as_const()->rational().numerator();
    const mpz_t& v = num.raw();
    if (mpz_sgn(v) <= 0 || mpz_popcount(v) != 1) return false;
    mp_bitcnt_t k = mpz_scan1(v, 0);
    if (k >= t->sort()->bitvec_width()) return false;
    out_k = static_cast<uint32_t>(k);
    return true;
}

bool is_bv_not_of(const Term* a, const Term* b) {
    if (a->is_application() && a->as_app()->function()->name() == smtlib::BVNOT &&
        a->as_app()->num_params() == 1 && a->as_app()->param(0) == b) return true;
    if (b->is_application() && b->as_app()->function()->name() == smtlib::BVNOT &&
        b->as_app()->num_params() == 1 && b->as_app()->param(0) == a) return true;
    return false;
}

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

// Conservative sound unsigned interval [lo, hi] for a BV term (0 <= lo <= val <= hi < 2^w).
void bv_unsigned_interval(Term* t, uint32_t w, BigInt& lo, BigInt& hi, int depth, int& budget) {
    if (!t || depth > 12 || budget <= 0 || w == 0 || !t->sort()->is_bitvec_sort()) {
        lo = BigInt(0);
        hi = cached_all1(w);
        return;
    }
    --budget;
    if (t->is_constant()) {
        lo = hi = bv_mask(t->as_const()->rational().numerator(), w);
        return;
    }
    if (t->is_application()) {
        auto* app = t->as_app();
        std::string_view fn = app->function()->name();
        if (fn == smtlib::ZERO_EXTEND && app->num_params() == 1) {
            uint32_t iw = app->param(0)->sort()->bitvec_width();
            bv_unsigned_interval(app->param(0), iw, lo, hi, depth + 1, budget);
            return;
        }
        if (fn == smtlib::CONCAT && app->num_params() == 2) {
            uint32_t lw = app->param(0)->sort()->bitvec_width();
            uint32_t rw = app->param(1)->sort()->bitvec_width();
            BigInt ll, lh, rl, rh;
            bv_unsigned_interval(app->param(0), lw, ll, lh, depth + 1, budget);
            bv_unsigned_interval(app->param(1), rw, rl, rh, depth + 1, budget);
            lo = ll * cached_pow2(rw) + rl;
            hi = lh * cached_pow2(rw) + rh;
            return;
        }
        if (fn == smtlib::BVLSHR && app->num_params() == 2 && app->param(1)->is_constant()) {
            BigInt sh = bv_mask(app->param(1)->as_const()->rational().numerator(), w);
            if (sh >= BigInt(w)) {
                lo = hi = BigInt(0);
                return;
            }
            uint32_t k = static_cast<uint32_t>(sh.to_u64());
            BigInt al, ah;
            bv_unsigned_interval(app->param(0), w, al, ah, depth + 1, budget);
            lo = BigInt::smt_div(al, cached_pow2(k));
            hi = BigInt::smt_div(ah, cached_pow2(k));
            return;
        }
        if (fn == smtlib::BVAND && app->num_params() == 2) {
            BigInt al, ah, bl, bh;
            bv_unsigned_interval(app->param(0), w, al, ah, depth + 1, budget);
            bv_unsigned_interval(app->param(1), w, bl, bh, depth + 1, budget);
            lo = BigInt(0);
            hi = (ah < bh) ? ah : bh;
            return;
        }
        if (fn == smtlib::BVADD && app->num_params() == 2) {
            BigInt al, ah, bl, bh;
            bv_unsigned_interval(app->param(0), w, al, ah, depth + 1, budget);
            bv_unsigned_interval(app->param(1), w, bl, bh, depth + 1, budget);
            BigInt sum_hi = ah + bh;
            if (sum_hi < cached_pow2(w)) {
                lo = al + bl;
                hi = sum_hi;
                return;
            }
        }
        if (fn == smtlib::ITE && app->num_params() == 3) {
            BigInt tl, th_, el, eh;
            bv_unsigned_interval(app->param(1), w, tl, th_, depth + 1, budget);
            bv_unsigned_interval(app->param(2), w, el, eh, depth + 1, budget);
            lo = (tl < el) ? tl : el;
            hi = (th_ > eh) ? th_ : eh;
            return;
        }
    }
    lo = BigInt(0);
    hi = cached_all1(w);
}

Term* strip_leading_zero_ext(Term* t, uint32_t& out_iw) {
    if (!t || !t->is_application()) return nullptr;
    auto* app = t->as_app();
    std::string_view fn = app->function()->name();
    if (fn == smtlib::ZERO_EXTEND && app->num_params() == 1) {
        out_iw = app->param(0)->sort()->bitvec_width();
        return app->param(0);
    }
    if (fn == smtlib::CONCAT && app->num_params() == 2 && is_bv_zero(app->param(0))) {
        out_iw = app->param(1)->sort()->bitvec_width();
        return app->param(1);
    }
    return nullptr;
}

bool is_bool_not_of(const Term* a, const Term* b) {
    if (a->is_application() && a->as_app()->function()->name() == smtlib::NOT &&
        a->as_app()->num_params() == 1 && a->as_app()->param(0) == b) return true;
    if (b->is_application() && b->as_app()->function()->name() == smtlib::NOT &&
        b->as_app()->num_params() == 1 && b->as_app()->param(0) == a) return true;
    return false;
}

bool is_const_var(const Term* t) {
    return t->is_application() && t->as_app()->num_params() == 0 &&
           t->as_app()->function()->is_uninterpreted() && !t->as_app()->function()->is_defined();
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

// Sound syntactic disequality check (handles constants, bvnot, and base+const1 != base+const2!).
bool constants_equal(const Term* a, const Term* b) {
    if (a == b) return true;
    if (!a || !b) return false;
    fp::RoundingMode r1, r2;
    if (Theory::is_rm_const(a, &r1) && Theory::is_rm_const(b, &r2)) {
        return r1 == r2;
    }
    if (!a->is_constant() || !b->is_constant()) return false;
    const auto* ca = a->as_const();
    const auto* cb = b->as_const();
    if (a->sort()->is_numeric_sort() && b->sort()->is_numeric_sort()) {
        return ca->rational() == cb->rational();
    }
    if (a->sort()->is_bitvec_sort() && b->sort()->is_bitvec_sort() &&
        a->sort()->bitvec_width() == b->sort()->bitvec_width()) {
        return ca->rational() == cb->rational();
    }
    if (a->sort()->is_fp_sort() && b->sort()->is_fp_sort() &&
        a->sort()->equals_sort(b->sort())) {
        return ca->rational() == cb->rational();
    }
    return false;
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

bool are_bv_provably_distinct(Term* a, Term* b) {
    int budget = 128;
    return are_bv_provably_distinct_rec(a, b, 0, budget);
}

bool is_const_or_extract(const Term* t) {
    if (t->is_constant()) return true;
    if (t->is_application()) {
        std::string_view fn = t->as_app()->function()->name();
        if (fn == smtlib::EXTRACT || fn == smtlib::ZERO_EXTEND || fn == smtlib::SIGN_EXTEND ||
            fn == smtlib::CONCAT) return true;
    }
    return false;
}

} // namespace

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

FunctionSymbol* BvRewriter::get_extract_fn(Sort* arg_sort, uint32_t hi, uint32_t lo) {
    ExtractFnKey key{arg_sort, (static_cast<uint64_t>(hi) << 32) | lo};
    if (auto it = extract_fn_cache_.find(key); it != extract_fn_cache_.end()) {
        return it->second;
    }
    std::array<std::string, 2> idxs{std::to_string(hi), std::to_string(lo)};
    std::array<std::string_view, 2> svs{idxs[0], idxs[1]};
    std::array<Sort*, 1> s1{arg_sort};
    FunctionSymbol* fn = th_.get_function_with_result(smtlib::EXTRACT, svs, nullptr, s1);
    if (extract_fn_cache_.size() < 65536) {
        extract_fn_cache_.emplace(key, fn);
    }
    return fn;
}

Term* BvRewriter::rewrite_extract(FunctionSymbol* fn, Term* arg, uint32_t hi, uint32_t lo, uint32_t depth) {
    constexpr uint32_t kMaxExtractDepth = 32;
    if (cur_term_req_ && (++extract_steps_ & 4095u) == 0 &&
        cur_term_req_->is_termination_requested()) {
        throw BvTimeout{};
    }
    uint32_t aw = arg->sort()->bitvec_width();
    if (lo == 0 && hi == aw - 1) return arg;
    uint32_t out_w = hi - lo + 1;
    if (arg->is_constant()) {
        BigInt v = arg->as_const()->rational().numerator();
        return th_.bitvec_const(bv_mask(BigInt::smt_div(v, cached_pow2(lo)), out_w), out_w);
    }
    if (!arg->is_application()) {
        return th_.term(fn ? fn : get_extract_fn(arg->sort(), hi, lo), arg);
    }
    ExtractKey key{arg, (static_cast<uint64_t>(hi) << 32) | lo};
    if (auto cit = extract_cache_.find(key); cit != extract_cache_.end()) {
        return cit->second;
    }
    if (depth >= kMaxExtractDepth) {
        return th_.term(fn ? fn : get_extract_fn(arg->sort(), hi, lo), arg);
    }
    auto compute = [&]() -> Term* {
    auto* ia = arg->as_app();
    std::string_view iname = ia->function()->name();
    auto make_extract = [&](Term* x, uint32_t ehi, uint32_t elo) -> Term* {
        return rewrite_extract(nullptr, x, ehi, elo, depth + 1);
    };
    auto make_concat = [&](Term* hi_t, Term* lo_t) -> Term* {
        Sort* s2[2] = {hi_t->sort(), lo_t->sort()};
        return th_.term(th_.get_function(smtlib::CONCAT, s2), hi_t, lo_t);
    };
    auto make_bvnot = [&](Term* x) -> Term* {
        Sort* s1[1] = {x->sort()};
        return th_.term(th_.get_function(smtlib::BVNOT, s1), x);
    };

    if (iname == smtlib::EXTRACT && ia->num_params() == 1) {
        uint32_t lo2 = idx_u32(ia->function()->indices()[1]);
        return make_extract(ia->param(0), hi + lo2, lo + lo2);
    }
    if (iname == smtlib::ZERO_EXTEND && ia->num_params() == 1) {
        Term* inner = ia->param(0);
        uint32_t iw = inner->sort()->bitvec_width();
        if (lo >= iw) return th_.bitvec_const(BigInt(0), out_w);
        if (hi < iw) return make_extract(inner, hi, lo);
        return make_concat(th_.bitvec_const(BigInt(0), hi - iw + 1), make_extract(inner, iw - 1, lo));
    }
    if (iname == smtlib::SIGN_EXTEND && ia->num_params() == 1) {
        Term* inner = ia->param(0);
        uint32_t iw = inner->sort()->bitvec_width();
        if (hi < iw) return make_extract(inner, hi, lo);
        if (lo >= iw - 1) {
            Term* sign = make_extract(inner, iw - 1, iw - 1);
            if (out_w == 1) return sign;
            std::string rep_s = std::to_string(out_w);
            std::array<std::string_view, 1> svs{rep_s};
            std::array<Sort*, 1> s1{sign->sort()};
            return th_.term(th_.get_function_with_result(smtlib::REPEAT, svs, nullptr, s1), sign);
        }
        std::string rep_s = std::to_string(hi - iw + 1);
        std::array<std::string_view, 1> svs{rep_s};
        Term* sign = make_extract(inner, iw - 1, iw - 1);
        std::array<Sort*, 1> s1{sign->sort()};
        Term* pad = (hi - iw + 1 == 1) ? sign : th_.term(th_.get_function_with_result(smtlib::REPEAT, svs, nullptr, s1), sign);
        return make_concat(pad, make_extract(inner, iw - 1, lo));
    }
    if (iname == smtlib::CONCAT && ia->num_params() == 2) {
        Term* left = ia->param(0);  // high bits
        Term* right = ia->param(1); // low bits
        uint32_t rw = right->sort()->bitvec_width();
        if (hi < rw) return make_extract(right, hi, lo);
        if (lo >= rw) return make_extract(left, hi - rw, lo - rw);
        // Spanning boundary: concat upper slice of left with lower slice of right
        return make_concat(make_extract(left, hi - rw, 0), make_extract(right, rw - 1, lo));
    }
    if (iname == smtlib::BVNOT && ia->num_params() == 1) {
        Term* inner = ia->param(0);
        // Push extract through (bvnot (concat a b)) and (bvnot ((_ extract ...) x))
        if (inner->is_application()) {
            auto* i2 = inner->as_app();
            std::string_view n2 = i2->function()->name();
            if (n2 == smtlib::EXTRACT && i2->num_params() == 1) {
                uint32_t lo2 = idx_u32(i2->function()->indices()[1]);
                return make_bvnot(make_extract(i2->param(0), hi + lo2, lo + lo2));
            }
            if (n2 == smtlib::CONCAT && i2->num_params() == 2) {
                uint32_t rw = i2->param(1)->sort()->bitvec_width();
                if (hi < rw) return make_bvnot(make_extract(i2->param(1), hi, lo));
                if (lo >= rw) return make_bvnot(make_extract(i2->param(0), hi - rw, lo - rw));
                return make_concat(make_bvnot(make_extract(i2->param(0), hi - rw, 0)),
                                   make_bvnot(make_extract(i2->param(1), rw - 1, lo)));
            }
        }
        return make_bvnot(make_extract(inner, hi, lo));
    }
    if (iname == smtlib::BVSHL && ia->num_params() == 2 && ia->param(1)->is_constant()) {
        BigInt kb = ia->param(1)->as_const()->rational().numerator();
        if (kb >= BigInt(aw) || kb > BigInt(hi)) return th_.bitvec_const(BigInt(0), out_w);
        uint32_t k = static_cast<uint32_t>(kb.to_u64());
        if (k == 0) return make_extract(ia->param(0), hi, lo);
        if (lo >= k) return make_extract(ia->param(0), hi - k, lo - k);
        return make_concat(make_extract(ia->param(0), hi - k, 0), th_.bitvec_const(BigInt(0), k - lo));
    }
    if (iname == smtlib::BVLSHR && ia->num_params() == 2 && ia->param(1)->is_constant()) {
        BigInt kb = ia->param(1)->as_const()->rational().numerator();
        if (kb >= BigInt(aw) || kb >= BigInt(aw - lo)) return th_.bitvec_const(BigInt(0), out_w);
        uint32_t k = static_cast<uint32_t>(kb.to_u64());
        if (k == 0) return make_extract(ia->param(0), hi, lo);
        if (k < aw - hi) return make_extract(ia->param(0), hi + k, lo + k);
        return make_concat(th_.bitvec_const(BigInt(0), hi + k - (aw - 1)), make_extract(ia->param(0), aw - 1, lo + k));
    }
    if (iname == smtlib::BVASHR && ia->num_params() == 2 && ia->param(1)->is_constant()) {
        BigInt kb = ia->param(1)->as_const()->rational().numerator();
        if (kb == BigInt(0)) return make_extract(ia->param(0), hi, lo);
        if (kb < BigInt(aw)) {
            uint32_t k = static_cast<uint32_t>(kb.to_u64());
            if (k < aw - hi) return make_extract(ia->param(0), hi + k, lo + k);
        }
    }
    if (iname == smtlib::ITE && ia->num_params() == 3 &&
        (is_const_or_extract(ia->param(1)) || is_const_or_extract(ia->param(2)))) {
        Term* t1 = make_extract(ia->param(1), hi, lo);
        Term* t2 = make_extract(ia->param(2), hi, lo);
        if (t1 == t2) return t1;
        return th_.mk_ite(ia->param(0), t1, t2);
    }
    if ((iname == smtlib::BVAND || iname == smtlib::BVOR || iname == smtlib::BVXOR) &&
        ia->num_params() == 2) {
        auto is_const_val_extract = [](const Term* t) noexcept {
            return t->is_constant() ||
                   (t->is_application() && t->as_app()->function()->name() == smtlib::EXTRACT);
        };
        if (is_const_val_extract(ia->param(0)) || is_const_val_extract(ia->param(1))) {
            Term* a = make_extract(ia->param(0), hi, lo);
            Term* b = make_extract(ia->param(1), hi, lo);
            if (a->id() > b->id()) std::swap(a, b);
            Sort* s2[2] = {a->sort(), b->sort()};
            return th_.term(th_.get_function(iname, s2), a, b);
        }
    }
    if (lo == 0 && iname == smtlib::BVNEG && ia->num_params() == 1 && out_w < aw) {
        Term* a = make_extract(ia->param(0), hi, 0);
        Sort* s1[1] = {a->sort()};
        return th_.term(th_.get_function(smtlib::BVNEG, s1), a);
    }
    if (lo == 0 && (iname == smtlib::BVADD || iname == smtlib::BVSUB || iname == smtlib::BVMUL) &&
        ia->num_params() >= 2 &&
        (out_w <= aw / 2 || (ia->num_params() == 2 && (ia->param(0)->is_constant() || ia->param(1)->is_constant())))) {
        auto ps_ext = ia->parameters();
        std::vector<Term*> ex_ps;
        ex_ps.reserve(ps_ext.size());
        for (Term* p : ps_ext) ex_ps.push_back(make_extract(p, hi, 0));
        if (iname == smtlib::BVADD || iname == smtlib::BVMUL) {
            std::sort(ex_ps.begin(), ex_ps.end(), [](Term* x, Term* y) { return x->id() < y->id(); });
        }
        Sort* s2[2] = {ex_ps[0]->sort(), ex_ps[0]->sort()};
        FunctionSymbol* ef = th_.get_function(iname, s2);
        Term* acc = ex_ps[0];
        for (size_t i = 1; i < ex_ps.size(); ++i) {
            acc = th_.term(ef, acc, ex_ps[i]);
        }
        return acc;
    }
    return th_.term(fn ? fn : get_extract_fn(arg->sort(), hi, lo), arg);
    };
    Term* res = compute();
    extract_cache_.emplace(key, res);
    return res;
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

    // ----- BV constant folding & Bitwuzla-style algebraic rewrites -----
    Sort* rs = app->sort()->real_sort();
    if (rs->is_bitvec_sort()) {
        uint32_t w = rs->bitvec_width();
        const BigInt& mod = cached_pow2(w);
        const BigInt& all1 = cached_all1(w);
        auto bv_val = [](Term* x) { return x->as_const()->rational().numerator(); };
        auto mk_bvneg = [&](Term* x) -> Term* {
            if (x->is_constant()) return th_.bitvec_const(bv_mask(mod - bv_val(x), w), w);
            if (x->is_application() && x->as_app()->num_params() == 1) {
                std::string_view xn = x->as_app()->function()->name();
                if (xn == smtlib::BVNEG) return x->as_app()->param(0);
                if (xn == smtlib::BVNOT && w >= 2) {
                    Term* inner = x->as_app()->param(0);
                    if (inner->is_constant()) return th_.bitvec_const(bv_mask(bv_val(inner) + BigInt(1), w), w);
                    Sort* s2[2] = {rs, rs};
                    return th_.term(th_.get_function(smtlib::BVADD, s2), th_.bitvec_const(BigInt(1), w), inner);
                }
            }
            Sort* s1[1] = {rs};
            return th_.term(th_.get_function(smtlib::BVNEG, s1), x);
        };

        if (name == smtlib::BVNOT && ps.size() == 1) {
            if (ps[0]->is_constant()) return th_.bitvec_const(all1 - bv_val(ps[0]), w);
            if (ps[0]->is_application() && ps[0]->as_app()->function()->name() == smtlib::BVNOT &&
                ps[0]->as_app()->num_params() == 1) {
                return ps[0]->as_app()->param(0);
            }
            // BV_NOT_BV_NEG: (bvnot (bvneg x)) == x - 1 == x + all1 (mod 2^w)
            if (w >= 2 && ps[0]->is_application() && ps[0]->as_app()->function()->name() == smtlib::BVNEG &&
                ps[0]->as_app()->num_params() == 1) {
                Term* inner = ps[0]->as_app()->param(0);
                if (inner->is_constant()) return th_.bitvec_const(bv_mask(bv_val(inner) + all1, w), w);
                Sort* s2[2] = {rs, rs};
                return th_.term(th_.get_function(smtlib::BVADD, s2), th_.bitvec_const(all1, w), inner);
            }
            // De Morgan shrinkage (massive win on Alive2 undef masks!):
            // (bvnot (bvor (bvnot x) y)) -> (bvand x (bvnot y)) when at least one child is a bvnot
            if (ps[0]->is_application() && ps[0]->as_app()->num_params() == 2) {
                auto* ia = ps[0]->as_app();
                std::string_view inn = ia->function()->name();
                if (inn == smtlib::BVOR || inn == smtlib::BVAND) {
                    Term* x0 = ia->param(0);
                    Term* x1 = ia->param(1);
                    bool n0 = x0->is_application() && x0->as_app()->function()->name() == smtlib::BVNOT && x0->as_app()->num_params() == 1;
                    bool n1 = x1->is_application() && x1->as_app()->function()->name() == smtlib::BVNOT && x1->as_app()->num_params() == 1;
                    if (n0 || n1) {
                        Sort* s1[1] = {rs};
                        Sort* s2[2] = {rs, rs};
                        FunctionSymbol* notf = th_.get_function(smtlib::BVNOT, s1);
                        Term* nx0 = n0 ? x0->as_app()->param(0) : th_.term(notf, x0);
                        Term* nx1 = n1 ? x1->as_app()->param(0) : th_.term(notf, x1);
                        return th_.term(th_.get_function(inn == smtlib::BVOR ? smtlib::BVAND : smtlib::BVOR, s2), nx0, nx1);
                    }
                }
            }
            return th_.term(fn, ps[0]);
        }
        if (name == smtlib::BVNEG && ps.size() == 1) {
            return mk_bvneg(ps[0]);
        }
        if (name == smtlib::BVAND) {
            BigInt cmask = all1;
            std::vector<Term*> flat;
            std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen;
            size_t expanded = 0;
            bool simplified = false;
            constexpr size_t MAX_FLAT = 16;
            for (Term* p : ps) {
                std::vector<Term*> st{p};
                while (!st.empty()) {
                    Term* x = st.back(); st.pop_back();
                    if (x->is_constant()) {
                        cmask = cmask & bv_val(x);
                        simplified = true;
                        if (cmask.is_zero()) return th_.bitvec_const(BigInt(0), w);
                        continue;
                    }
                    if (expanded < MAX_FLAT && x->is_application() && x->as_app()->function()->name() == smtlib::BVAND) {
                        ++expanded;
                        for (Term* xp : x->as_app()->parameters()) st.push_back(xp);
                        continue;
                    }
                    if (seen.insert(x).second) flat.push_back(x);
                    else simplified = true;
                }
            }
            for (Term* x : flat) {
                if (x->is_application() && x->as_app()->function()->name() == smtlib::BVNOT &&
                    seen.count(x->as_app()->param(0))) {
                    return th_.bitvec_const(BigInt(0), w);
                }
            }
            // Absorption: (and a (or a b)) -> a, plus BV_AND_XOR / BV_AND_XNOR.
            if (flat.size() == 2 && cmask == all1) {
                auto absorbs = [](Term* x, Term* y) {
                    if (!y->is_application() || y->as_app()->function()->name() != smtlib::BVOR ||
                        y->as_app()->num_params() != 2) return false;
                    return y->as_app()->param(0) == x || y->as_app()->param(1) == x;
                };
                if (absorbs(flat[0], flat[1])) return flat[0];
                if (absorbs(flat[1], flat[0])) return flat[1];
                auto try_and_xor = [&](Term* x, Term* y) -> Term* {
                    if (!y->is_application()) return nullptr;
                    bool inv_xor = false;
                    Term* xy = y;
                    if (xy->as_app()->function()->name() == smtlib::BVNOT && xy->as_app()->num_params() == 1) {
                        inv_xor = true;
                        xy = xy->as_app()->param(0);
                    }
                    if (!xy->is_application() || xy->as_app()->function()->name() != smtlib::BVXOR ||
                        xy->as_app()->num_params() != 2) return nullptr;
                    Term* u = xy->as_app()->param(0);
                    Term* v = xy->as_app()->param(1);
                    Sort* s1[1] = {rs};
                    Sort* s2[2] = {rs, rs};
                    FunctionSymbol* notf = th_.get_function(smtlib::BVNOT, s1);
                    FunctionSymbol* andf = th_.get_function(smtlib::BVAND, s2);
                    auto mk_res = [&](Term* other, bool neg_other) -> Term* {
                        Term* rhs = neg_other ? th_.term(notf, other) : other;
                        return th_.term(andf, x, rhs);
                    };
                    if (x == u) return mk_res(v, !inv_xor);
                    if (x == v) return mk_res(u, !inv_xor);
                    if (is_bv_not_of(x, u)) return mk_res(v, inv_xor);
                    if (is_bv_not_of(x, v)) return mk_res(u, inv_xor);
                    return nullptr;
                };
                if (Term* r = try_and_xor(flat[0], flat[1])) return r;
                if (Term* r = try_and_xor(flat[1], flat[0])) return r;
                // BV_AND_CONCAT: simplify aligned concat pairs with all-zero/all-one padding halves
                // (plus De Morgan bvnot(concat) duals).
                auto try_and_concat = [&](Term* x, Term* y) -> Term* {
                    bool inv_x = x->is_application() && x->as_app()->function()->name() == smtlib::BVNOT &&
                                 x->as_app()->num_params() == 1;
                    bool inv_y = y->is_application() && y->as_app()->function()->name() == smtlib::BVNOT &&
                                 y->as_app()->num_params() == 1;
                    if (inv_x != inv_y) return nullptr;
                    Term* cx = inv_x ? x->as_app()->param(0) : x;
                    Term* cy = inv_y ? y->as_app()->param(0) : y;
                    if (!cx->is_application() || cx->as_app()->function()->name() != smtlib::CONCAT ||
                        cx->as_app()->num_params() != 2) return nullptr;
                    if (!cy->is_application() || cy->as_app()->function()->name() != smtlib::CONCAT ||
                        cy->as_app()->num_params() != 2) return nullptr;
                    Term* x_hi = cx->as_app()->param(0);
                    Term* x_lo = cx->as_app()->param(1);
                    Term* y_hi = cy->as_app()->param(0);
                    Term* y_lo = cy->as_app()->param(1);
                    if (x_hi->sort() != y_hi->sort()) return nullptr;
                    if (!x_hi->is_constant() || !y_lo->is_constant()) return nullptr;
                    if (!inv_x) {
                        if (is_bv_zero(x_hi)) {
                            if (is_bv_zero(y_lo)) return th_.bitvec_const(BigInt(0), w);
                            if (is_bv_all1(y_lo)) return x;
                        }
                        if (is_bv_all1(x_hi) && is_bv_all1(y_lo)) {
                            Sort* sc[2] = {y_hi->sort(), x_lo->sort()};
                            return th_.term(th_.get_function(smtlib::CONCAT, sc), y_hi, x_lo);
                        }
                    } else {
                        Sort* s1[1] = {rs};
                        if (is_bv_all1(x_hi)) {
                            if (is_bv_all1(y_lo)) return th_.bitvec_const(BigInt(0), w);
                            if (is_bv_zero(y_lo)) return x;
                        }
                        if (is_bv_zero(x_hi) && is_bv_zero(y_lo)) {
                            Sort* sc[2] = {y_hi->sort(), x_lo->sort()};
                            Term* inner = th_.term(th_.get_function(smtlib::CONCAT, sc), y_hi, x_lo);
                            return th_.term(th_.get_function(smtlib::BVNOT, s1), inner);
                        }
                    }
                    return nullptr;
                };
                if (Term* r = try_and_concat(flat[0], flat[1])) return r;
                if (Term* r = try_and_concat(flat[1], flat[0])) return r;
            }
            if (flat.empty()) return th_.bitvec_const(cmask, w);
            // Contiguous bitmask (bvand #b0..01..10..0 x) -> zero-padded extract (enables extract pushdown into concat/bvmul/bvadd!)
            if (cmask != all1 && w >= 2) {
                uint32_t lo = static_cast<uint32_t>(mpz_scan1(cmask.raw(), 0));
                uint32_t hi = static_cast<uint32_t>(mpz_sizeinbase(cmask.raw(), 2)) - 1u;
                if (hi < w && mpz_popcount(cmask.raw()) == static_cast<mp_bitcnt_t>(hi - lo + 1u)) {
                    std::sort(flat.begin(), flat.end(), [](Term* a, Term* b) { return a->id() < b->id(); });
                    Term* inner = flat[0];
                    if (flat.size() > 1) {
                        Sort* s2[2] = {rs, rs};
                        FunctionSymbol* bf = th_.get_function(smtlib::BVAND, s2);
                        for (size_t i = 1; i < flat.size(); ++i) inner = th_.term(bf, inner, flat[i]);
                    }
                    Term* res = rewrite_extract(nullptr, inner, hi, lo);
                    if (res->is_constant()) {
                        BigInt v = bv_val(res);
                        if (lo > 0) v = v * cached_pow2(lo);
                        return th_.bitvec_const(v, w);
                    }
                    if (lo > 0) {
                        Term* lo_z = th_.bitvec_const(BigInt(0), lo);
                        Sort* sc[2] = {res->sort(), lo_z->sort()};
                        res = th_.term(th_.get_function(smtlib::CONCAT, sc), res, lo_z);
                    }
                    if (hi + 1u < w) {
                        Term* hi_z = th_.bitvec_const(BigInt(0), w - 1u - hi);
                        Sort* sc[2] = {hi_z->sort(), res->sort()};
                        res = th_.term(th_.get_function(smtlib::CONCAT, sc), hi_z, res);
                    }
                    return res;
                }
            }
            if (!simplified && expanded > 0 && ps.size() == 2 && flat.size() > 2) {
                Term* a0 = ps[0]; Term* a1 = ps[1];
                if (a0->id() > a1->id()) std::swap(a0, a1);
                return th_.term(fn, a0, a1);
            }
            std::sort(flat.begin(), flat.end(), [](Term* a, Term* b) { return a->id() < b->id(); });
            if (cmask != all1) flat.push_back(th_.bitvec_const(cmask, w));
            if (flat.size() == 1) return flat[0];
            Sort* s2[2] = {rs, rs};
            FunctionSymbol* bf = th_.get_function(smtlib::BVAND, s2);
            Term* acc = flat[0];
            for (size_t i = 1; i < flat.size(); ++i) acc = th_.term(bf, acc, flat[i]);
            return acc;
        }
        if (name == smtlib::BVOR) {
            BigInt cmask(0);
            std::vector<Term*> flat;
            std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen;
            size_t expanded = 0;
            bool simplified = false;
            constexpr size_t MAX_FLAT = 16;
            for (Term* p : ps) {
                std::vector<Term*> st{p};
                while (!st.empty()) {
                    Term* x = st.back(); st.pop_back();
                    if (x->is_constant()) {
                        cmask = cmask | bv_val(x);
                        simplified = true;
                        if (cmask == all1) return th_.bitvec_const(all1, w);
                        continue;
                    }
                    if (expanded < MAX_FLAT && x->is_application() && x->as_app()->function()->name() == smtlib::BVOR) {
                        ++expanded;
                        for (Term* xp : x->as_app()->parameters()) st.push_back(xp);
                        continue;
                    }
                    if (seen.insert(x).second) flat.push_back(x);
                    else simplified = true;
                }
            }
            for (Term* x : flat) {
                if (x->is_application() && x->as_app()->function()->name() == smtlib::BVNOT &&
                    seen.count(x->as_app()->param(0))) {
                    return th_.bitvec_const(all1, w);
                }
            }
            // Absorption: (or a (and a b)) -> a
            if (flat.size() == 2 && cmask.is_zero()) {
                auto absorbs = [](Term* x, Term* y) {
                    if (!y->is_application() || y->as_app()->function()->name() != smtlib::BVAND ||
                        y->as_app()->num_params() != 2) return false;
                    return y->as_app()->param(0) == x || y->as_app()->param(1) == x;
                };
                if (absorbs(flat[0], flat[1])) return flat[0];
                if (absorbs(flat[1], flat[0])) return flat[1];
            }
            if (flat.empty()) return th_.bitvec_const(cmask, w);
            // Generalized n-ary disjoint-interval BVOR -> zero-gate concat (subsumes NORM_BV_OR_CONCAT!)
            if (cmask.is_zero() && flat.size() >= 2) {
                if (Term* merged = try_merge_disjoint_concat(th_, flat, w)) {
                    return merged;
                }
            }
            if (!simplified && expanded > 0 && ps.size() == 2 && flat.size() > 2) {
                Term* a0 = ps[0]; Term* a1 = ps[1];
                if (a0->id() > a1->id()) std::swap(a0, a1);
                return th_.term(fn, a0, a1);
            }
            std::sort(flat.begin(), flat.end(), [](Term* a, Term* b) { return a->id() < b->id(); });
            if (!cmask.is_zero()) flat.push_back(th_.bitvec_const(cmask, w));
            if (flat.size() == 1) return flat[0];
            Sort* s2[2] = {rs, rs};
            FunctionSymbol* bf = th_.get_function(smtlib::BVOR, s2);
            Term* acc = flat[0];
            for (size_t i = 1; i < flat.size(); ++i) acc = th_.term(bf, acc, flat[i]);
            return acc;
        }
        if (name == smtlib::BVXOR) {
            BigInt cmask(0);
            std::unordered_set<Term*, TermPtrHash, TermPtrEq> odd;
            std::vector<Term*> order;
            size_t expanded = 0;
            bool simplified = false;
            constexpr size_t MAX_FLAT = 16;
            for (Term* p : ps) {
                std::vector<Term*> st{p};
                while (!st.empty()) {
                    Term* x = st.back(); st.pop_back();
                    if (x->is_constant()) { cmask = cmask ^ bv_val(x); simplified = true; continue; }
                    if (x->is_application() && x->as_app()->function()->name() == smtlib::BVNOT &&
                        x->as_app()->num_params() == 1) {
                        cmask = cmask ^ all1;
                        simplified = true;
                        st.push_back(x->as_app()->param(0));
                        continue;
                    }
                    if (expanded < MAX_FLAT && x->is_application() && x->as_app()->function()->name() == smtlib::BVXOR) {
                        ++expanded;
                        for (Term* xp : x->as_app()->parameters()) st.push_back(xp);
                        continue;
                    }
                    if (!odd.erase(x)) { odd.insert(x); order.push_back(x); }
                    else simplified = true;
                }
            }
            std::vector<Term*> flat;
            for (Term* x : order) if (odd.count(x)) { flat.push_back(x); odd.erase(x); }
            if (flat.empty()) return th_.bitvec_const(cmask, w);
            if (!simplified && expanded > 0 && ps.size() == 2 && flat.size() > 2) {
                Term* a0 = ps[0]; Term* a1 = ps[1];
                if (a0->id() > a1->id()) std::swap(a0, a1);
                return th_.term(fn, a0, a1);
            }
            // Bitwuzla NORM_BV_XOR_CONCAT: (bvxor (concat 0 a) (concat b 0)) -> (concat b a)
            if (flat.size() == 2 && cmask.is_zero() &&
                flat[0]->is_application() && flat[1]->is_application() &&
                flat[0]->as_app()->function()->name() == smtlib::CONCAT &&
                flat[1]->as_app()->function()->name() == smtlib::CONCAT &&
                flat[0]->as_app()->num_params() == 2 && flat[1]->as_app()->num_params() == 2) {
                auto* c0 = flat[0]->as_app();
                auto* c1 = flat[1]->as_app();
                if (c0->param(0)->sort()->bitvec_width() == c1->param(0)->sort()->bitvec_width()) {
                    if (is_bv_zero(c0->param(0)) && is_bv_zero(c1->param(1))) {
                        Sort* sc[2] = {c1->param(0)->sort(), c0->param(1)->sort()};
                        return th_.term(th_.get_function(smtlib::CONCAT, sc), c1->param(0), c0->param(1));
                    }
                    if (is_bv_zero(c0->param(1)) && is_bv_zero(c1->param(0))) {
                        Sort* sc[2] = {c0->param(0)->sort(), c1->param(1)->sort()};
                        return th_.term(th_.get_function(smtlib::CONCAT, sc), c0->param(0), c1->param(1));
                    }
                }
            }
            std::sort(flat.begin(), flat.end(), [](Term* a, Term* b) { return a->id() < b->id(); });
            Sort* s2[2] = {rs, rs};
            FunctionSymbol* bf = th_.get_function(smtlib::BVXOR, s2);
            Term* acc = flat[0];
            for (size_t i = 1; i < flat.size(); ++i) acc = th_.term(bf, acc, flat[i]);
            if (cmask == all1) {
                Sort* s1[1] = {rs};
                return th_.term(th_.get_function(smtlib::BVNOT, s1), acc);
            }
            if (!cmask.is_zero()) acc = th_.term(bf, acc, th_.bitvec_const(cmask, w));
            return acc;
        }
        if (name == smtlib::BVADD) {
            // 1. O(1) constant hoisting & peeling on binary BVADD preserves shared DAG subterms
            //    (critical for nested let-bound prefix-sum chains like (bvadd C @def_k)!).
            if (ps.size() == 2) {
                if (ps[0]->is_constant() && ps[1]->is_constant()) {
                    return th_.bitvec_const(bv_mask(bv_val(ps[0]) + bv_val(ps[1]), w), w);
                }
                BigInt c_hoist(0);
                Term* rem[2] = {ps[0], ps[1]};
                bool peeled = false;
                auto peel_const = [&](Term*& t) {
                    int g = 0;
                    while (g++ < 8) {
                        if (t->is_constant()) {
                            c_hoist = bv_mask(c_hoist + bv_val(t), w);
                            t = nullptr;
                            peeled = true;
                            return;
                        }
                        if (!t->is_application()) return;
                        auto* ta = t->as_app();
                        std::string_view tn = ta->function()->name();
                        if (tn == smtlib::BVADD && ta->num_params() == 2) {
                            if (ta->param(0)->is_constant()) {
                                c_hoist = bv_mask(c_hoist + bv_val(ta->param(0)), w);
                                t = ta->param(1);
                                peeled = true;
                                continue;
                            }
                            if (ta->param(1)->is_constant()) {
                                c_hoist = bv_mask(c_hoist + bv_val(ta->param(1)), w);
                                t = ta->param(0);
                                peeled = true;
                                continue;
                            }
                        }
                        if (tn == smtlib::BVSUB && ta->num_params() == 2 && ta->param(1)->is_constant()) {
                            c_hoist = bv_mask(c_hoist - bv_val(ta->param(1)), w);
                            t = ta->param(0);
                            peeled = true;
                            continue;
                        }
                        return;
                    }
                };
                peel_const(rem[0]);
                peel_const(rem[1]);
                if (!rem[0] && !rem[1]) return th_.bitvec_const(c_hoist, w);
                if (!rem[0] || !rem[1]) {
                    Term* single = rem[0] ? rem[0] : rem[1];
                    if (c_hoist.is_zero()) return single;
                    if (c_hoist == BigInt(1) && single->is_application() &&
                        single->as_app()->function()->name() == smtlib::BVNOT &&
                        single->as_app()->num_params() == 1) {
                        return mk_bvneg(single->as_app()->param(0));
                    }
                    // BV_ADD_ITE2: (+ C (ite cond C1 C2)) -> (ite cond (C+C1) (C+C2))
                    if (single->is_application() && single->as_app()->function()->name() == smtlib::ITE &&
                        single->as_app()->num_params() == 3 &&
                        single->as_app()->param(1)->is_constant() &&
                        single->as_app()->param(2)->is_constant()) {
                        auto* ia = single->as_app();
                        Term* nt = th_.bitvec_const(bv_mask(c_hoist + bv_val(ia->param(1)), w), w);
                        Term* ne = th_.bitvec_const(bv_mask(c_hoist + bv_val(ia->param(2)), w), w);
                        return (nt == ne) ? nt : th_.mk_ite(ia->param(0), nt, ne);
                    }
                    Sort* s2[2] = {rs, rs};
                    return th_.term(th_.get_function(smtlib::BVADD, s2), th_.bitvec_const(c_hoist, w), single);
                }
                if (rem[0] == rem[1]) {
                    Sort* s2[2] = {rs, rs};
                    Term* dbl = nullptr;
                    if (w == 1) {
                        dbl = th_.bitvec_const(BigInt(0), 1);
                    } else {
                        Term* lo = rewrite_extract(nullptr, rem[0], w - 2, 0);
                        Term* z = th_.bitvec_const(BigInt(0), 1);
                        Sort* sc[2] = {lo->sort(), z->sort()};
                        dbl = th_.term(th_.get_function(smtlib::CONCAT, sc), lo, z);
                    }
                    if (c_hoist.is_zero()) return dbl;
                    return th_.term(th_.get_function(smtlib::BVADD, s2), th_.bitvec_const(c_hoist, w), dbl);
                }
                if (is_bv_not_of(rem[0], rem[1])) {
                    return th_.bitvec_const(bv_mask(c_hoist + all1, w), w);
                }
                if (c_hoist.is_zero()) {
                    // (~a) + (a urem b) == ~(a - (a urem b)) == ~((a udiv b) * b) for all a, b (incl. b == 0).
                    auto try_not_add_urem = [&](Term* nt, Term* rt) -> Term* {
                        if (!nt->is_application() || nt->as_app()->function()->name() != smtlib::BVNOT ||
                            nt->as_app()->num_params() != 1) return nullptr;
                        if (!rt->is_application() || rt->as_app()->function()->name() != smtlib::BVUREM ||
                            rt->as_app()->num_params() != 2) return nullptr;
                        Term* a_t = nt->as_app()->param(0);
                        if (rt->as_app()->param(0) != a_t) return nullptr;
                        Term* b_t = rt->as_app()->param(1);
                        Sort* s1[1] = {rs};
                        Sort* s2[2] = {rs, rs};
                        Term* q_t = th_.term(th_.get_function(smtlib::BVUDIV, s2), a_t, b_t);
                        Term* m0 = q_t;
                        Term* m1 = b_t;
                        if (m0->id() > m1->id()) std::swap(m0, m1);
                        Term* prod = th_.term(th_.get_function(smtlib::BVMUL, s2), m0, m1);
                        return th_.term(th_.get_function(smtlib::BVNOT, s1), prod);
                    };
                    if (Term* r = try_not_add_urem(rem[0], rem[1])) return r;
                    if (Term* r = try_not_add_urem(rem[1], rem[0])) return r;
                    // BV_ADD_ITE1: (bvadd (ite c a b) (ite c d e)) (or both bvnot-wrapped) when a==d or b==e
                    auto peel_inv_ite_bv = [](Term* x, bool& inv, ApplicationTerm*& ite_a) -> bool {
                        inv = false;
                        Term* cur = x;
                        if (cur->is_application() && cur->as_app()->function()->name() == smtlib::BVNOT &&
                            cur->as_app()->num_params() == 1) {
                            inv = true;
                            cur = cur->as_app()->param(0);
                        }
                        if (cur->is_application() && cur->as_app()->function()->name() == smtlib::ITE &&
                            cur->as_app()->num_params() == 3) {
                            ite_a = cur->as_app();
                            return true;
                        }
                        return false;
                    };
                    bool inv0 = false, inv1 = false;
                    ApplicationTerm *it0 = nullptr, *it1 = nullptr;
                    if (peel_inv_ite_bv(rem[0], inv0, it0) && peel_inv_ite_bv(rem[1], inv1, it1) &&
                        inv0 == inv1 && it0->param(0) == it1->param(0) &&
                        (it0->param(1) == it1->param(1) || it0->param(2) == it1->param(2))) {
                        Sort* s1[1] = {rs};
                        Sort* s2[2] = {rs, rs};
                        FunctionSymbol* notf = th_.get_function(smtlib::BVNOT, s1);
                        FunctionSymbol* addf = th_.get_function(smtlib::BVADD, s2);
                        auto opt_inv = [&](Term* x) { return inv0 ? th_.term(notf, x) : x; };
                        Term* tb = th_.term(addf, opt_inv(it0->param(1)), opt_inv(it1->param(1)));
                        Term* eb = th_.term(addf, opt_inv(it0->param(2)), opt_inv(it1->param(2)));
                        return (tb == eb) ? tb : th_.mk_ite(it0->param(0), tb, eb);
                    }
                    // BV_ADD_ITE2 (general): (bvadd x (ite c 0 e)) -> (ite c x (bvadd x e))
                    auto try_add_ite_zero = [&](Term* ite_t, Term* other) -> Term* {
                        if (!ite_t->is_application() || ite_t->as_app()->function()->name() != smtlib::ITE ||
                            ite_t->as_app()->num_params() != 3) return nullptr;
                        auto* ia = ite_t->as_app();
                        Sort* s2[2] = {rs, rs};
                        FunctionSymbol* addf = th_.get_function(smtlib::BVADD, s2);
                        if (is_bv_zero(ia->param(1))) {
                            return th_.mk_ite(ia->param(0), other, th_.term(addf, ia->param(2), other));
                        }
                        if (is_bv_zero(ia->param(2))) {
                            return th_.mk_ite(ia->param(0), th_.term(addf, ia->param(1), other), other);
                        }
                        return nullptr;
                    };
                    if (Term* r = try_add_ite_zero(rem[0], rem[1])) return r;
                    if (Term* r = try_add_ite_zero(rem[1], rem[0])) return r;
                }
                // Check disjoint-interval concat merge on unflattened binary args before anything else.
                if (c_hoist.is_zero()) {
                    if (Term* merged = try_merge_disjoint_concat(th_, ps, w)) return merged;
                }
                // Quick check if rem[0]/rem[1] cancel structurally via topological queue;
                // if NO non-constant term merges/cancels, keep the peeled binary node intact!
                auto try_cancel_binary = [&]() -> Term* {
                    BigInt csum = c_hoist;
                    std::map<uint32_t, std::pair<Term*, BigInt>, std::greater<uint32_t>> work;
                    std::unordered_map<Term*, BigInt, TermPtrHash, TermPtrEq> coeffs;
                    std::vector<Term*> order;
                    size_t expanded = 0;
                    bool nonconst_cancelled = false;
                    constexpr size_t MAX_FLAT = 16;
                    auto add_w = [&](Term* x, const BigInt& c) {
                        BigInt cm = bv_mask(c, w);
                        if (cm.is_zero()) { nonconst_cancelled = true; return; }
                        if (x->is_constant()) {
                            csum = bv_mask(csum + cm * bv_val(x), w);
                            return;
                        }
                        auto it = work.find(x->id());
                        if (it == work.end()) work.emplace(x->id(), std::make_pair(x, cm));
                        else {
                            BigInt s = bv_mask(it->second.second + cm, w);
                            if (s.is_zero()) { nonconst_cancelled = true; work.erase(it); }
                            else it->second.second = std::move(s);
                        }
                    };
                    add_w(rem[0], BigInt(1));
                    add_w(rem[1], BigInt(1));
                    while (!work.empty()) {
                        auto it = work.begin();
                        Term* x = it->second.first;
                        BigInt mult = std::move(it->second.second);
                        work.erase(it);
                        if (expanded < MAX_FLAT && x->is_application()) {
                            auto* xa = x->as_app();
                            std::string_view xn = xa->function()->name();
                            if (xn == smtlib::BVADD) {
                                ++expanded;
                                for (Term* xp : xa->parameters()) add_w(xp, mult);
                                continue;
                            }
                            if (xn == smtlib::BVNEG && xa->num_params() == 1) {
                                ++expanded;
                                add_w(xa->param(0), mod - mult);
                                continue;
                            }
                            if (xn == smtlib::BVNOT && xa->num_params() == 1) {
                                // bvnot(a) == -a - 1 (mod 2^w)
                                ++expanded;
                                csum = bv_mask(csum + mult * all1, w);
                                add_w(xa->param(0), mod - mult);
                                continue;
                            }
                            if (xn == smtlib::BVSUB && xa->num_params() == 2) {
                                ++expanded;
                                add_w(xa->param(0), mult);
                                add_w(xa->param(1), mod - mult);
                                continue;
                            }
                            if (xn == smtlib::BVMUL && xa->num_params() == 2) {
                                if (xa->param(1)->is_constant()) {
                                    ++expanded;
                                    add_w(xa->param(0), mult * bv_val(xa->param(1)));
                                    continue;
                                }
                                if (xa->param(0)->is_constant()) {
                                    ++expanded;
                                    add_w(xa->param(1), mult * bv_val(xa->param(0)));
                                    continue;
                                }
                            }
                        }
                        auto oit = coeffs.find(x);
                        if (oit == coeffs.end()) { coeffs.emplace(x, mult); order.push_back(x); }
                        else {
                            BigInt s = bv_mask(oit->second + mult, w);
                            if (s.is_zero()) nonconst_cancelled = true;
                            oit->second = std::move(s);
                        }
                    }
                    if (!nonconst_cancelled) return nullptr;
                    // Never shatter a shared binary BVADD DAG into a larger flat sum:
                    // only commit when cancellation genuinely collapses the result to <= 2 non-const terms!
                    size_t live_terms = 0;
                    for (Term* x : order) {
                        if (!coeffs[x].is_zero()) ++live_terms;
                    }
                    if (live_terms > 2) return nullptr;
                    Sort* s2[2] = {rs, rs};
                    std::sort(order.begin(), order.end(), [](Term* a, Term* b) { return a->id() < b->id(); });
                    std::vector<Term*> flat;
                    flat.reserve(live_terms);
                    for (Term* x : order) {
                        BigInt c = coeffs[x];
                        if (c.is_zero()) continue;
                        if (c == BigInt(1)) flat.push_back(x);
                        else if (c == all1) flat.push_back(mk_bvneg(x));
                        else {
                            uint32_t k = 0;
                            Term* ct = th_.bitvec_const(c, w);
                            if (is_bv_pow2(ct, k) && k >= 1 && k < w) {
                                Term* lo = rewrite_extract(nullptr, x, w - k - 1, 0);
                                Term* z = th_.bitvec_const(BigInt(0), k);
                                Sort* sc[2] = {lo->sort(), z->sort()};
                                flat.push_back(th_.term(th_.get_function(smtlib::CONCAT, sc), lo, z));
                            } else {
                                flat.push_back(th_.term(th_.get_function(smtlib::BVMUL, s2), x, ct));
                            }
                        }
                    }
                    if (flat.empty()) return th_.bitvec_const(csum, w);
                    if (flat.size() == 1 && csum == BigInt(1) && flat[0]->is_application() &&
                        flat[0]->as_app()->function()->name() == smtlib::BVNOT &&
                        flat[0]->as_app()->num_params() == 1) {
                        return mk_bvneg(flat[0]->as_app()->param(0));
                    }
                    if (csum.is_zero() && flat.size() >= 2) {
                        if (Term* merged = try_merge_disjoint_concat(th_, flat, w)) return merged;
                    }
                    if (w == 1 && flat.size() == 2 && csum.is_zero()) {
                        return th_.term(th_.get_function(smtlib::BVXOR, s2), flat[0], flat[1]);
                    }
                    FunctionSymbol* bf = th_.get_function(smtlib::BVADD, s2);
                    Term* acc = flat[0];
                    for (size_t i = 1; i < flat.size(); ++i) acc = th_.term(bf, acc, flat[i]);
                    if (!csum.is_zero()) acc = th_.term(bf, th_.bitvec_const(csum, w), acc);
                    return acc;
                };
                if (Term* r = try_cancel_binary()) return r;
                if (rem[0]->id() > rem[1]->id()) std::swap(rem[0], rem[1]);
                Sort* s2[2] = {rs, rs};
                FunctionSymbol* bf = th_.get_function(smtlib::BVADD, s2);
                Term* core = th_.term(bf, rem[0], rem[1]);
                if (w == 1 && c_hoist.is_zero()) {
                    core = th_.term(th_.get_function(smtlib::BVXOR, s2), rem[0], rem[1]);
                }
                if (peeled && !c_hoist.is_zero()) return th_.term(bf, th_.bitvec_const(c_hoist, w), core);
                return core;
            }
            // N-ary BVADD (ps.size() >= 3): full topological max-id combination with constant hoisted to top.
            BigInt csum(0);
            std::unordered_map<Term*, BigInt, TermPtrHash, TermPtrEq> coeffs;
            std::vector<Term*> order;
            std::map<uint32_t, std::pair<Term*, BigInt>, std::greater<uint32_t>> work;
            size_t expanded = 0;
            constexpr size_t MAX_FLAT = 16;
            auto add_work = [&](Term* x, const BigInt& c) {
                BigInt cm = bv_mask(c, w);
                if (cm.is_zero()) return;
                if (x->is_constant()) {
                    csum = bv_mask(csum + cm * bv_val(x), w);
                    return;
                }
                auto it = work.find(x->id());
                if (it == work.end()) {
                    work.emplace(x->id(), std::make_pair(x, cm));
                } else {
                    BigInt s = bv_mask(it->second.second + cm, w);
                    if (s.is_zero()) work.erase(it);
                    else it->second.second = std::move(s);
                }
            };
            auto add_coeff = [&](Term* t, const BigInt& c) {
                BigInt cm = bv_mask(c, w);
                if (cm.is_zero()) return;
                auto it = coeffs.find(t);
                if (it == coeffs.end()) {
                    coeffs.emplace(t, cm);
                    order.push_back(t);
                } else {
                    it->second = bv_mask(it->second + cm, w);
                }
            };
            for (Term* p : ps) add_work(p, BigInt(1));
            while (!work.empty()) {
                auto it = work.begin();
                Term* x = it->second.first;
                BigInt mult = std::move(it->second.second);
                work.erase(it);
                if (expanded < MAX_FLAT && x->is_application()) {
                    auto* xa = x->as_app();
                    std::string_view xn = xa->function()->name();
                    if (xn == smtlib::BVADD) {
                        ++expanded;
                        for (Term* xp : xa->parameters()) add_work(xp, mult);
                        continue;
                    }
                    if (xn == smtlib::BVNEG && xa->num_params() == 1) {
                        ++expanded;
                        add_work(xa->param(0), mod - mult);
                        continue;
                    }
                    if (xn == smtlib::BVSUB && xa->num_params() == 2) {
                        ++expanded;
                        add_work(xa->param(0), mult);
                        add_work(xa->param(1), mod - mult);
                        continue;
                    }
                    if (xn == smtlib::BVMUL && xa->num_params() == 2) {
                        if (xa->param(1)->is_constant()) {
                            ++expanded;
                            add_work(xa->param(0), mult * bv_val(xa->param(1)));
                            continue;
                        }
                        if (xa->param(0)->is_constant()) {
                            ++expanded;
                            add_work(xa->param(1), mult * bv_val(xa->param(0)));
                            continue;
                        }
                    }
                }
                add_coeff(x, mult);
            }
            std::vector<Term*> flat;
            flat.reserve(order.size());
            std::sort(order.begin(), order.end(), [](Term* a, Term* b) { return a->id() < b->id(); });
            Sort* s1[1] = {rs};
            Sort* s2[2] = {rs, rs};
            for (Term* x : order) {
                BigInt c = coeffs[x];
                if (c.is_zero()) continue;
                if (c == BigInt(1)) {
                    flat.push_back(x);
                } else if (c == all1) {
                    flat.push_back(th_.term(th_.get_function(smtlib::BVNEG, s1), x));
                } else {
                    uint32_t k = 0;
                    Term* ct = th_.bitvec_const(c, w);
                    if (is_bv_pow2(ct, k) && k >= 1 && k < w) {
                        Term* lo = rewrite_extract(nullptr, x, w - k - 1, 0);
                        Term* z = th_.bitvec_const(BigInt(0), k);
                        Sort* sc[2] = {lo->sort(), z->sort()};
                        flat.push_back(th_.term(th_.get_function(smtlib::CONCAT, sc), lo, z));
                    } else {
                        flat.push_back(th_.term(th_.get_function(smtlib::BVMUL, s2), x, ct));
                    }
                }
            }
            if (flat.empty()) return th_.bitvec_const(csum, w);
            if (flat.size() == 1 && csum.is_zero()) return flat[0];
            if (flat.size() == 1 && csum == BigInt(1) && flat[0]->is_application() &&
                flat[0]->as_app()->function()->name() == smtlib::BVNOT &&
                flat[0]->as_app()->num_params() == 1) {
                return th_.term(th_.get_function(smtlib::BVNEG, s1), flat[0]->as_app()->param(0));
            }
            if (flat.size() == 2 && csum.is_zero() && is_bv_not_of(flat[0], flat[1])) {
                return th_.bitvec_const(all1, w);
            }
            // (~a) + (a urem b) == ~(a - (a urem b)) == ~((a udiv b) * b) for all a, b (incl. b == 0).
            if (flat.size() == 2 && csum.is_zero()) {
                auto try_not_add_urem = [&](Term* nt, Term* rt) -> Term* {
                    if (!nt->is_application() || nt->as_app()->function()->name() != smtlib::BVNOT ||
                        nt->as_app()->num_params() != 1) return nullptr;
                    if (!rt->is_application() || rt->as_app()->function()->name() != smtlib::BVUREM ||
                        rt->as_app()->num_params() != 2) return nullptr;
                    Term* a_t = nt->as_app()->param(0);
                    if (rt->as_app()->param(0) != a_t) return nullptr;
                    Term* b_t = rt->as_app()->param(1);
                    Term* q_t = th_.term(th_.get_function(smtlib::BVUDIV, s2), a_t, b_t);
                    Term* m0 = q_t;
                    Term* m1 = b_t;
                    if (m0->id() > m1->id()) std::swap(m0, m1);
                    Term* prod = th_.term(th_.get_function(smtlib::BVMUL, s2), m0, m1);
                    return th_.term(th_.get_function(smtlib::BVNOT, s1), prod);
                };
                if (Term* r = try_not_add_urem(flat[0], flat[1])) return r;
                if (Term* r = try_not_add_urem(flat[1], flat[0])) return r;
            }
            if (csum.is_zero() && flat.size() >= 2) {
                if (Term* merged = try_merge_disjoint_concat(th_, flat, w)) {
                    return merged;
                }
            }
            if (w == 1 && flat.size() == 2 && csum.is_zero()) {
                return th_.term(th_.get_function(smtlib::BVXOR, s2), flat[0], flat[1]);
            }
            FunctionSymbol* bf = th_.get_function(smtlib::BVADD, s2);
            Term* acc = flat[0];
            for (size_t i = 1; i < flat.size(); ++i) acc = th_.term(bf, acc, flat[i]);
            if (!csum.is_zero()) acc = th_.term(bf, th_.bitvec_const(csum, w), acc);
            return acc;
        }
        if (name == smtlib::BVSUB && ps.size() == 2) {
            if (ps[0]->is_constant() && ps[1]->is_constant()) {
                return th_.bitvec_const(bv_mask(bv_val(ps[0]) - bv_val(ps[1]), w), w);
            }
            if (ps[0] == ps[1]) return th_.bitvec_const(BigInt(0), w);
            if (is_bv_zero(ps[1])) return ps[0];
            if (is_bv_zero(ps[0])) {
                Sort* s1[1] = {rs};
                return th_.term(th_.get_function(smtlib::BVNEG, s1), ps[1]);
            }
            // a - (a urem b) == (a udiv b) * b for all a, b (incl. b == 0).
            if (ps[1]->is_application() && ps[1]->as_app()->function()->name() == smtlib::BVUREM &&
                ps[1]->as_app()->num_params() == 2 && ps[1]->as_app()->param(0) == ps[0]) {
                Sort* s2[2] = {rs, rs};
                Term* b_t = ps[1]->as_app()->param(1);
                Term* q_t = th_.term(th_.get_function(smtlib::BVUDIV, s2), ps[0], b_t);
                Term* m0 = q_t;
                Term* m1 = b_t;
                if (m0->id() > m1->id()) std::swap(m0, m1);
                return th_.term(th_.get_function(smtlib::BVMUL, s2), m0, m1);
            }
            return th_.term(fn, ps[0], ps[1]);
        }
        if (name == smtlib::BVMUL) {
            // BV_MUL_BV1: 1-bit bvmul is bvand.
            if (w == 1 && ps.size() == 2) {
                Sort* s2[2] = {rs, rs};
                return th_.term(th_.get_function(smtlib::BVAND, s2), ps[0], ps[1]);
            }
            // BV_MUL_ITE: (bvmul x (ite c 0 e)) -> (ite c 0 (bvmul x e)).
            if (ps.size() == 2) {
                auto try_mul_ite_zero = [&](Term* ite_t, Term* other) -> Term* {
                    if (!ite_t->is_application() || ite_t->as_app()->function()->name() != smtlib::ITE ||
                        ite_t->as_app()->num_params() != 3) return nullptr;
                    auto* ia = ite_t->as_app();
                    Sort* s2[2] = {rs, rs};
                    FunctionSymbol* mulf = th_.get_function(smtlib::BVMUL, s2);
                    if (is_bv_zero(ia->param(1))) {
                        return th_.mk_ite(ia->param(0), ia->param(1), th_.term(mulf, ia->param(2), other));
                    }
                    if (is_bv_zero(ia->param(2))) {
                        return th_.mk_ite(ia->param(0), th_.term(mulf, ia->param(1), other), ia->param(2));
                    }
                    return nullptr;
                };
                if (Term* r = try_mul_ite_zero(ps[0], ps[1])) return r;
                if (Term* r = try_mul_ite_zero(ps[1], ps[0])) return r;
            }
            // BV_MUL_CONST_ADD: (bvmul c (bvadd a d)) -> (bvadd (bvmul c a) (c*d)) when a or d is constant.
            if (ps.size() == 2) {
                auto try_mul_const_add = [&](Term* ct, Term* add_t) -> Term* {
                    if (!ct->is_constant() || !add_t->is_application() ||
                        add_t->as_app()->function()->name() != smtlib::BVADD ||
                        add_t->as_app()->num_params() != 2) return nullptr;
                    Term* a0 = add_t->as_app()->param(0);
                    Term* a1 = add_t->as_app()->param(1);
                    if (!a0->is_constant() && !a1->is_constant()) return nullptr;
                    BigInt cv = bv_val(ct);
                    Term* k_t = a0->is_constant() ? a0 : a1;
                    Term* v_t = a0->is_constant() ? a1 : a0;
                    Term* c_prod = th_.bitvec_const(bv_mask(cv * bv_val(k_t), w), w);
                    Sort* s2[2] = {rs, rs};
                    Term* m = th_.term(th_.get_function(smtlib::BVMUL, s2), v_t, ct);
                    return th_.term(th_.get_function(smtlib::BVADD, s2), c_prod, m);
                };
                if (Term* r = try_mul_const_add(ps[0], ps[1])) return r;
                if (Term* r = try_mul_const_add(ps[1], ps[0])) return r;
            }
            BigInt cprod(1);
            std::vector<Term*> flat;
            size_t expanded = 0;
            size_t const_hits = 0;
            bool stripped_neg = false;
            constexpr size_t MAX_FLAT = 8;
            for (Term* p : ps) {
                std::vector<Term*> st{p};
                while (!st.empty()) {
                    Term* x = st.back(); st.pop_back();
                    if (x->is_constant()) {
                        cprod = bv_mask(cprod * bv_val(x), w);
                        ++const_hits;
                        if (cprod.is_zero()) return th_.bitvec_const(BigInt(0), w);
                        continue;
                    }
                    if (x->is_application() && x->as_app()->function()->name() == smtlib::BVNEG &&
                        x->as_app()->num_params() == 1) {
                        cprod = bv_mask(mod - cprod, w);
                        stripped_neg = true;
                        st.push_back(x->as_app()->param(0));
                        continue;
                    }
                    if (expanded < MAX_FLAT && x->is_application() && x->as_app()->function()->name() == smtlib::BVMUL) {
                        ++expanded;
                        for (Term* xp : x->as_app()->parameters()) st.push_back(xp);
                        continue;
                    }
                    flat.push_back(x);
                }
            }
            if (flat.empty()) return th_.bitvec_const(cprod, w);
            if (!stripped_neg && const_hits < 2 && expanded > 0 && ps.size() == 2 &&
                (flat.size() + (cprod == BigInt(1) ? 0 : 1)) > 2) {
                Sort* s2[2] = {rs, rs};
                Term* a0 = ps[0]; Term* a1 = ps[1];
                if (a0->id() > a1->id()) std::swap(a0, a1);
                return th_.term(th_.get_function(smtlib::BVMUL, s2), a0, a1);
            }
            std::sort(flat.begin(), flat.end(), [](Term* a, Term* b) { return a->id() < b->id(); });
            Sort* s2[2] = {rs, rs};
            FunctionSymbol* bf = th_.get_function(smtlib::BVMUL, s2);
            Term* acc = flat[0];
            for (size_t i = 1; i < flat.size(); ++i) acc = th_.term(bf, acc, flat[i]);
            if (cprod == BigInt(1)) return acc;
            if (cprod == all1) {
                return mk_bvneg(acc);
            }
            // BV_MUL_CONST_SHL: (bvmul c1 (bvshl c2 a)) -> (bvshl (c1*c2) a)
            // Must run before pow2 concat lowering so (bvmul 2^k (bvshl c2 a)) folds directly.
            if (acc->is_application() && acc->as_app()->function()->name() == smtlib::BVSHL &&
                acc->as_app()->num_params() == 2 && acc->as_app()->param(0)->is_constant()) {
                BigInt nc = bv_mask(cprod * bv_val(acc->as_app()->param(0)), w);
                if (nc.is_zero()) return th_.bitvec_const(BigInt(0), w);
                return th_.term(th_.get_function(smtlib::BVSHL, s2),
                                th_.bitvec_const(nc, w), acc->as_app()->param(1));
            }
            // Power-of-2 and negated power-of-2 multiplication -> zero-gate concat(extract, 0)
            Term* ct = th_.bitvec_const(cprod, w);
            uint32_t k = 0;
            if (is_bv_pow2(ct, k) && k >= 1 && k < w) {
                Term* lo = rewrite_extract(nullptr, acc, w - k - 1, 0);
                Term* z = th_.bitvec_const(BigInt(0), k);
                Sort* sc[2] = {lo->sort(), z->sort()};
                return th_.term(th_.get_function(smtlib::CONCAT, sc), lo, z);
            }
            Term* nct = th_.bitvec_const(bv_mask(mod - cprod, w), w);
            if (is_bv_pow2(nct, k) && k >= 1 && k < w) {
                Term* lo = rewrite_extract(nullptr, acc, w - k - 1, 0);
                Term* z = th_.bitvec_const(BigInt(0), k);
                Sort* sc[2] = {lo->sort(), z->sort()};
                return mk_bvneg(th_.term(th_.get_function(smtlib::CONCAT, sc), lo, z));
            }
            return th_.term(bf, acc, ct);
        }
        if (name == smtlib::BVUDIV && ps.size() == 2) {
            if (is_bv_zero(ps[1])) return th_.bitvec_const(all1, w);
            if (is_bv_one(ps[1])) return ps[0];
            if (ps[0]->is_constant() && ps[1]->is_constant()) {
                return th_.bitvec_const(BigInt::smt_div(bv_val(ps[0]), bv_val(ps[1])), w);
            }
            if (is_bv_zero(ps[0])) {
                Term* z = th_.bitvec_const(BigInt(0), w);
                return th_.mk_ite(th_.mk_eq(ps[1], z), th_.bitvec_const(all1, w), z);
            }
            if (ps[0] == ps[1]) {
                if (w == 1) return th_.bitvec_const(all1, 1);
                Term* z = th_.bitvec_const(BigInt(0), w);
                return th_.mk_ite(th_.mk_eq(ps[0], z), th_.bitvec_const(all1, w),
                                  th_.bitvec_const(BigInt(1), w));
            }
            uint32_t k = 0;
            if (is_bv_pow2(ps[1], k) && k >= 1) {
                if (k >= w) return th_.bitvec_const(BigInt(0), w);
                Term* hi = rewrite_extract(nullptr, ps[0], w - 1, k);
                Term* z = th_.bitvec_const(BigInt(0), k);
                Sort* sc[2] = {z->sort(), hi->sort()};
                return th_.term(th_.get_function(smtlib::CONCAT, sc), z, hi);
            }
            return th_.term(fn, ps[0], ps[1]);
        }
        if (name == smtlib::BVUREM && ps.size() == 2) {
            if (is_bv_zero(ps[1])) return ps[0];
            if (is_bv_one(ps[1])) return th_.bitvec_const(BigInt(0), w);
            if (ps[0] == ps[1]) return th_.bitvec_const(BigInt(0), w);
            if (is_bv_zero(ps[0])) return th_.bitvec_const(BigInt(0), w);
            if (ps[0]->is_constant() && ps[1]->is_constant()) {
                return th_.bitvec_const(BigInt::smt_mod(bv_val(ps[0]), bv_val(ps[1])), w);
            }
            // (a urem b) urem (a udiv b) == a urem (a udiv b) for all a, b (incl. b == 0, q == 0).
            if (ps[0]->is_application() && ps[0]->as_app()->function()->name() == smtlib::BVUREM &&
                ps[0]->as_app()->num_params() == 2 &&
                ps[1]->is_application() && ps[1]->as_app()->function()->name() == smtlib::BVUDIV &&
                ps[1]->as_app()->num_params() == 2 &&
                ps[0]->as_app()->param(0) == ps[1]->as_app()->param(0) &&
                ps[0]->as_app()->param(1) == ps[1]->as_app()->param(1)) {
                return th_.term(fn, ps[0]->as_app()->param(0), ps[1]);
            }
            // (~(a urem b)) urem b == (~a) urem b for all a, b (incl. b == 0).
            if (ps[0]->is_application() && ps[0]->as_app()->function()->name() == smtlib::BVNOT &&
                ps[0]->as_app()->num_params() == 1) {
                Term* inner = ps[0]->as_app()->param(0);
                if (inner->is_application() && inner->as_app()->function()->name() == smtlib::BVUREM &&
                    inner->as_app()->num_params() == 2 && inner->as_app()->param(1) == ps[1]) {
                    Sort* s1[1] = {rs};
                    return th_.term(fn, th_.term(th_.get_function(smtlib::BVNOT, s1), inner->as_app()->param(0)), ps[1]);
                }
            }
            uint32_t k = 0;
            if (is_bv_pow2(ps[1], k) && k >= 1) {
                if (k >= w) return ps[0];
                Term* lo = rewrite_extract(nullptr, ps[0], k - 1, 0);
                Term* z = th_.bitvec_const(BigInt(0), w - k);
                Sort* sc[2] = {z->sort(), lo->sort()};
                return th_.term(th_.get_function(smtlib::CONCAT, sc), z, lo);
            }
            return th_.term(fn, ps[0], ps[1]);
        }
        if (name == smtlib::BVSDIV && ps.size() == 2) {
            if (is_bv_one(ps[1])) return ps[0];
            if (is_bv_all1(ps[1])) {
                Sort* s1[1] = {rs};
                return th_.term(th_.get_function(smtlib::BVNEG, s1), ps[0]);
            }
            if (ps[0]->is_constant() && ps[1]->is_constant()) {
                BigInt a = bv_val(ps[0]), b = bv_val(ps[1]);
                bool sa = a >= cached_pow2(w - 1), sb = b >= cached_pow2(w - 1);
                BigInt aa = sa ? (mod - a) : a, ab = sb ? (mod - b) : b;
                BigInt u = ab.is_zero() ? all1 : BigInt::smt_div(aa, ab);
                return th_.bitvec_const(bv_mask(sa == sb ? u : (mod - u), w), w);
            }
            return th_.term(fn, ps[0], ps[1]);
        }
        if (name == smtlib::BVSREM && ps.size() == 2) {
            if (is_bv_zero(ps[1])) return ps[0];
            if (is_bv_one(ps[1]) || is_bv_all1(ps[1]) || ps[0] == ps[1]) return th_.bitvec_const(BigInt(0), w);
            if (ps[0]->is_constant() && ps[1]->is_constant()) {
                BigInt a = bv_val(ps[0]), b = bv_val(ps[1]);
                bool sa = a >= cached_pow2(w - 1), sb = b >= cached_pow2(w - 1);
                BigInt aa = sa ? (mod - a) : a, ab = sb ? (mod - b) : b;
                BigInt u = ab.is_zero() ? aa : BigInt::smt_mod(aa, ab);
                return th_.bitvec_const(bv_mask(sa ? (mod - u) : u, w), w);
            }
            return th_.term(fn, ps[0], ps[1]);
        }
        if (name == smtlib::BVSMOD && ps.size() == 2) {
            if (is_bv_zero(ps[1])) return ps[0];
            if (is_bv_one(ps[1]) || ps[0] == ps[1]) return th_.bitvec_const(BigInt(0), w);
            uint32_t k = 0;
            if (is_bv_pow2(ps[1], k) && k >= 1 && k + 1 < w) {
                // For strictly positive 2^k (k <= w - 2), bvsmod(x, 2^k) == x mod 2^k for all x.
                Term* lo = rewrite_extract(nullptr, ps[0], k - 1, 0);
                Term* z = th_.bitvec_const(BigInt(0), w - k);
                Sort* sc[2] = {z->sort(), lo->sort()};
                return th_.term(th_.get_function(smtlib::CONCAT, sc), z, lo);
            }
            if (ps[0]->is_constant() && ps[1]->is_constant()) {
                BigInt a = bv_val(ps[0]), b = bv_val(ps[1]);
                bool sa = a >= cached_pow2(w - 1), sb = b >= cached_pow2(w - 1);
                BigInt aa = sa ? (mod - a) : a, ab = sb ? (mod - b) : b;
                BigInt u = ab.is_zero() ? aa : BigInt::smt_mod(aa, ab);
                if (u.is_zero()) return th_.bitvec_const(BigInt(0), w);
                if (!sa && !sb) return th_.bitvec_const(bv_mask(u, w), w);
                if (sa && !sb) return th_.bitvec_const(bv_mask((mod - u) + b, w), w);
                if (!sa && sb) return th_.bitvec_const(bv_mask(u + b, w), w);
                return th_.bitvec_const(bv_mask(mod - u, w), w);
            }
            return th_.term(fn, ps[0], ps[1]);
        }
        if (name == smtlib::BVSHL && ps.size() == 2) {
            auto mk_const_shl = [&](Term* x, const BigInt& sh) -> Term* {
                if (sh.is_zero()) return x;
                if (sh >= BigInt(w)) return th_.bitvec_const(BigInt(0), w);
                uint32_t k = static_cast<uint32_t>(sh.to_u64());
                if (x->is_constant()) {
                    return th_.bitvec_const(bv_mask(bv_val(x) * cached_pow2(k), w), w);
                }
                // Constant shift-left -> zero-gate concat(extract, 0).
                Term* lo = rewrite_extract(nullptr, x, w - k - 1, 0);
                Term* z = th_.bitvec_const(BigInt(0), k);
                Sort* sc[2] = {lo->sort(), z->sort()};
                return th_.term(th_.get_function(smtlib::CONCAT, sc), lo, z);
            };
            if (is_bv_zero(ps[0]) || is_bv_zero(ps[1])) return ps[0];
            // NORM_BV_SHL_NEG: (bvshl (bvneg a) b) -> (bvneg (bvshl a b))
            if (ps[0]->is_application() && ps[0]->as_app()->function()->name() == smtlib::BVNEG &&
                ps[0]->as_app()->num_params() == 1) {
                Term* inner_shl = th_.term(fn, ps[0]->as_app()->param(0), ps[1]);
                return mk_bvneg(inner_shl);
            }
            if (ps[1]->is_constant()) {
                return mk_const_shl(ps[0], bv_val(ps[1]));
            }
            // Shift by constant-branch ITE -> single MUX over zero-gate shifted wires.
            if (ps[1]->is_application() && ps[1]->as_app()->function()->name() == smtlib::ITE &&
                ps[1]->as_app()->num_params() == 3 &&
                ps[1]->as_app()->param(1)->is_constant() &&
                ps[1]->as_app()->param(2)->is_constant()) {
                auto* ia = ps[1]->as_app();
                Term* tb = mk_const_shl(ps[0], bv_val(ia->param(1)));
                Term* eb = mk_const_shl(ps[0], bv_val(ia->param(2)));
                return (tb == eb) ? tb : th_.mk_ite(ia->param(0), tb, eb);
            }
            return th_.term(fn, ps[0], ps[1]);
        }
        if (name == smtlib::BVLSHR && ps.size() == 2) {
            auto mk_const_lshr = [&](Term* x, const BigInt& sh) -> Term* {
                if (sh.is_zero()) return x;
                if (sh >= BigInt(w)) return th_.bitvec_const(BigInt(0), w);
                uint32_t k = static_cast<uint32_t>(sh.to_u64());
                if (x->is_constant()) {
                    return th_.bitvec_const(BigInt::smt_div(bv_val(x), cached_pow2(k)), w);
                }
                Term* hi = rewrite_extract(nullptr, x, w - 1, k);
                Term* z = th_.bitvec_const(BigInt(0), k);
                Sort* sc[2] = {z->sort(), hi->sort()};
                return th_.term(th_.get_function(smtlib::CONCAT, sc), z, hi);
            };
            if (is_bv_zero(ps[0]) || is_bv_zero(ps[1])) return ps[0];
            // For all w >= 1 and 0 <= x < 2^w, x < 2^x so floor(x / 2^x) == 0.
            if (ps[0] == ps[1]) return th_.bitvec_const(BigInt(0), w);
            // BV_SHR_NOT: (bvlshr (bvnot a) a) -> (bvlshr ~0 a) since bits >= a of a are 0.
            if (is_bv_not_of(ps[0], ps[1])) {
                return th_.term(fn, th_.bitvec_const(all1, w), ps[1]);
            }
            if (ps[1]->is_constant()) {
                return mk_const_lshr(ps[0], bv_val(ps[1]));
            }
            if (ps[1]->is_application() && ps[1]->as_app()->function()->name() == smtlib::ITE &&
                ps[1]->as_app()->num_params() == 3 &&
                ps[1]->as_app()->param(1)->is_constant() &&
                ps[1]->as_app()->param(2)->is_constant()) {
                auto* ia = ps[1]->as_app();
                Term* tb = mk_const_lshr(ps[0], bv_val(ia->param(1)));
                Term* eb = mk_const_lshr(ps[0], bv_val(ia->param(2)));
                return (tb == eb) ? tb : th_.mk_ite(ia->param(0), tb, eb);
            }
            return th_.term(fn, ps[0], ps[1]);
        }
        if (name == smtlib::BVASHR && ps.size() == 2) {
            auto mk_const_ashr = [&](Term* x, const BigInt& sh) -> Term* {
                if (sh.is_zero()) return x;
                if (x->is_constant()) {
                    BigInt a = bv_val(x);
                    bool neg = a >= cached_pow2(w - 1);
                    if (sh >= BigInt(w)) return th_.bitvec_const(neg ? all1 : BigInt(0), w);
                    uint32_t k = static_cast<uint32_t>(sh.to_u64());
                    BigInt q = BigInt::smt_div(a, cached_pow2(k));
                    return th_.bitvec_const(bv_mask(neg ? (mod - cached_pow2(w - k) + q) : q, w), w);
                }
                Term* msb = rewrite_extract(nullptr, x, w - 1, w - 1);
                if (sh >= BigInt(w)) {
                    if (w == 1) return x;
                    std::string rep_s = std::to_string(w);
                    std::array<std::string_view, 1> svs{rep_s};
                    std::array<Sort*, 1> s1{msb->sort()};
                    return th_.term(th_.get_function_with_result(smtlib::REPEAT, svs, nullptr, s1), msb);
                }
                uint32_t k = static_cast<uint32_t>(sh.to_u64());
                Term* hi = rewrite_extract(nullptr, x, w - 1, k);
                Term* sign_fill = msb;
                if (k > 1) {
                    std::string rep_s = std::to_string(k);
                    std::array<std::string_view, 1> svs{rep_s};
                    std::array<Sort*, 1> s1{msb->sort()};
                    sign_fill = th_.term(th_.get_function_with_result(smtlib::REPEAT, svs, nullptr, s1), msb);
                }
                Sort* sc[2] = {sign_fill->sort(), hi->sort()};
                return th_.term(th_.get_function(smtlib::CONCAT, sc), sign_fill, hi);
            };
            if (is_bv_zero(ps[0]) || is_bv_all1(ps[0]) || is_bv_zero(ps[1])) return ps[0];
            if (ps[0] == ps[1]) {
                if (w == 1) return ps[0];
                if (ps[0]->is_constant()) {
                    bool neg = bv_val(ps[0]) >= cached_pow2(w - 1);
                    return th_.bitvec_const(neg ? all1 : BigInt(0), w);
                }
                // For all w >= 1: x >= 0 => x < 2^x (result 0); x < 0 => unsigned(x) >= 2^(w-1) >= w (result all1).
                Term* msb = rewrite_extract(nullptr, ps[0], w - 1, w - 1);
                std::string rep_s = std::to_string(w);
                std::array<std::string_view, 1> svs{rep_s};
                std::array<Sort*, 1> s1{msb->sort()};
                return th_.term(th_.get_function_with_result(smtlib::REPEAT, svs, nullptr, s1), msb);
            }
            if (ps[1]->is_constant()) {
                return mk_const_ashr(ps[0], bv_val(ps[1]));
            }
            if (ps[1]->is_application() && ps[1]->as_app()->function()->name() == smtlib::ITE &&
                ps[1]->as_app()->num_params() == 3 &&
                ps[1]->as_app()->param(1)->is_constant() &&
                ps[1]->as_app()->param(2)->is_constant()) {
                auto* ia = ps[1]->as_app();
                Term* tb = mk_const_ashr(ps[0], bv_val(ia->param(1)));
                Term* eb = mk_const_ashr(ps[0], bv_val(ia->param(2)));
                return (tb == eb) ? tb : th_.mk_ite(ia->param(0), tb, eb);
            }
            return th_.term(fn, ps[0], ps[1]);
        }
        if (name == smtlib::BVCOMP && ps.size() == 2) {
            if (ps[0] == ps[1]) return th_.bitvec_const(BigInt(1), 1);
            if (ps[0]->is_constant() && ps[1]->is_constant()) return th_.bitvec_const(BigInt(0), 1);
            if (is_bv_not_of(ps[0], ps[1])) return th_.bitvec_const(BigInt(0), 1);
            return th_.term(fn, ps[0], ps[1]);
        }
        if (name == smtlib::BVNAND && ps.size() == 2) {
            if (ps[0] == ps[1] || is_bv_all1(ps[1])) { Sort* s1[1] = {rs}; return th_.term(th_.get_function(smtlib::BVNOT, s1), ps[0]); }
            if (is_bv_all1(ps[0])) { Sort* s1[1] = {rs}; return th_.term(th_.get_function(smtlib::BVNOT, s1), ps[1]); }
            if (is_bv_zero(ps[0]) || is_bv_zero(ps[1]) || is_bv_not_of(ps[0], ps[1])) return th_.bitvec_const(all1, w);
            if (ps[0]->is_constant() && ps[1]->is_constant()) return th_.bitvec_const(all1 - (bv_val(ps[0]) & bv_val(ps[1])), w);
            if (ps[0]->id() > ps[1]->id()) std::swap(ps[0], ps[1]);
            return th_.term(fn, ps[0], ps[1]);
        }
        if (name == smtlib::BVNOR && ps.size() == 2) {
            if (ps[0] == ps[1] || is_bv_zero(ps[1])) { Sort* s1[1] = {rs}; return th_.term(th_.get_function(smtlib::BVNOT, s1), ps[0]); }
            if (is_bv_zero(ps[0])) { Sort* s1[1] = {rs}; return th_.term(th_.get_function(smtlib::BVNOT, s1), ps[1]); }
            if (is_bv_all1(ps[0]) || is_bv_all1(ps[1]) || is_bv_not_of(ps[0], ps[1])) return th_.bitvec_const(BigInt(0), w);
            if (ps[0]->is_constant() && ps[1]->is_constant()) return th_.bitvec_const(all1 - (bv_val(ps[0]) | bv_val(ps[1])), w);
            if (ps[0]->id() > ps[1]->id()) std::swap(ps[0], ps[1]);
            return th_.term(fn, ps[0], ps[1]);
        }
        if (name == smtlib::BVXNOR && ps.size() == 2) {
            if (ps[0] == ps[1]) return th_.bitvec_const(all1, w);
            if (is_bv_not_of(ps[0], ps[1])) return th_.bitvec_const(BigInt(0), w);
            if (is_bv_all1(ps[0])) return ps[1];
            if (is_bv_all1(ps[1])) return ps[0];
            if (is_bv_zero(ps[0])) { Sort* s1[1] = {rs}; return th_.term(th_.get_function(smtlib::BVNOT, s1), ps[1]); }
            if (is_bv_zero(ps[1])) { Sort* s1[1] = {rs}; return th_.term(th_.get_function(smtlib::BVNOT, s1), ps[0]); }
            if (ps[0]->is_constant() && ps[1]->is_constant()) return th_.bitvec_const(all1 - (bv_val(ps[0]) ^ bv_val(ps[1])), w);
            if (ps[0]->id() > ps[1]->id()) std::swap(ps[0], ps[1]);
            return th_.term(fn, ps[0], ps[1]);
        }
        if (name == smtlib::CONCAT && ps.size() == 2) {
            // Flatten concat chains and merge adjacent constants + adjacent extracts (Bitwuzla BV_CONCAT_EXTRACT!)
            std::vector<Term*> parts;
            std::vector<Term*> st{ps[1], ps[0]}; // pop high bits first
            while (!st.empty()) {
                Term* x = st.back(); st.pop_back();
                if (x->is_application() && x->as_app()->function()->name() == smtlib::CONCAT &&
                    x->as_app()->num_params() == 2) {
                    st.push_back(x->as_app()->param(1));
                    st.push_back(x->as_app()->param(0));
                    continue;
                }
                if (!parts.empty()) {
                    Term* prev = parts.back();
                    if (prev->is_constant() && x->is_constant()) {
                        uint32_t lw = x->sort()->bitvec_width();
                        uint32_t nw = prev->sort()->bitvec_width() + lw;
                        parts.back() = th_.bitvec_const(bv_val(prev) * cached_pow2(lw) + bv_val(x), nw);
                        continue;
                    }
                    bool inv_p = prev->is_application() && prev->as_app()->function()->name() == smtlib::BVNOT &&
                                 prev->as_app()->num_params() == 1;
                    bool inv_x = x->is_application() && x->as_app()->function()->name() == smtlib::BVNOT &&
                                 x->as_app()->num_params() == 1;
                    if (inv_p && inv_x) {
                        Term* ep = prev->as_app()->param(0);
                        Term* ex = x->as_app()->param(0);
                        if (ep->is_application() && ex->is_application() &&
                            ep->as_app()->function()->name() == smtlib::EXTRACT &&
                            ex->as_app()->function()->name() == smtlib::EXTRACT &&
                            ep->as_app()->num_params() == 1 && ex->as_app()->num_params() == 1 &&
                            ep->as_app()->param(0) == ex->as_app()->param(0) &&
                            idx_u32(ep->as_app()->function()->indices()[1]) ==
                                idx_u32(ex->as_app()->function()->indices()[0]) + 1) {
                            Term* merged = rewrite_extract(nullptr, ep->as_app()->param(0),
                                                           idx_u32(ep->as_app()->function()->indices()[0]),
                                                           idx_u32(ex->as_app()->function()->indices()[1]));
                            Sort* ns1[1] = {merged->sort()};
                            parts.back() = th_.term(th_.get_function(smtlib::BVNOT, ns1), merged);
                            continue;
                        }
                        // NORM_BV_CONCAT_BV_NOT: (concat (bvnot a) (bvnot b)) -> (bvnot (concat a b)).
                        Sort* sc[2] = {ep->sort(), ex->sort()};
                        Term* inner = th_.term(th_.get_function(smtlib::CONCAT, sc), ep, ex);
                        Sort* ns1[1] = {inner->sort()};
                        parts.back() = th_.term(th_.get_function(smtlib::BVNOT, ns1), inner);
                        continue;
                    }
                    if (!inv_p && !inv_x) {
                        if (prev->is_application() && x->is_application() &&
                            prev->as_app()->function()->name() == smtlib::EXTRACT &&
                            x->as_app()->function()->name() == smtlib::EXTRACT &&
                            prev->as_app()->num_params() == 1 && x->as_app()->num_params() == 1 &&
                            prev->as_app()->param(0) == x->as_app()->param(0)) {
                            uint32_t u1 = idx_u32(prev->as_app()->function()->indices()[0]);
                            uint32_t l1 = idx_u32(prev->as_app()->function()->indices()[1]);
                            uint32_t u2 = idx_u32(x->as_app()->function()->indices()[0]);
                            uint32_t l2 = idx_u32(x->as_app()->function()->indices()[1]);
                            if (l1 == u2 + 1) {
                                parts.back() = rewrite_extract(nullptr, prev->as_app()->param(0), u1, l2);
                                continue;
                            }
                        }
                    }
                }
                parts.push_back(x);
            }
            if (parts.size() == 1) return parts[0];
            Term* acc = parts.back();
            for (size_t i = parts.size() - 1; i > 0; --i) {
                Sort* sc[2] = {parts[i - 1]->sort(), acc->sort()};
                acc = th_.term(th_.get_function(smtlib::CONCAT, sc), parts[i - 1], acc);
            }
            // BV_CONCAT_AND: push binary bvand with a constant operand out of concat.
            if (parts.size() == 2) {
                auto try_cat_and = [&](Term* side, Term* other, bool on_left) -> Term* {
                    bool inv = side->is_application() && side->as_app()->function()->name() == smtlib::BVNOT &&
                               side->as_app()->num_params() == 1;
                    Term* inner = inv ? side->as_app()->param(0) : side;
                    if (!inner->is_application() || inner->as_app()->function()->name() != smtlib::BVAND ||
                        inner->as_app()->num_params() != 2) return nullptr;
                    Term* c0 = inner->as_app()->param(0);
                    Term* c1 = inner->as_app()->param(1);
                    if (!c0->is_constant() && !c1->is_constant()) return nullptr;
                    Sort* s1_o[1] = {other->sort()};
                    Term* o_adj = inv ? th_.term(th_.get_function(smtlib::BVNOT, s1_o), other) : other;
                    auto mk_c = [&](Term* a_t, Term* b_t) -> Term* {
                        Term* l_t = on_left ? a_t : b_t;
                        Term* r_t = on_left ? b_t : a_t;
                        Sort* sc[2] = {l_t->sort(), r_t->sort()};
                        return th_.term(th_.get_function(smtlib::CONCAT, sc), l_t, r_t);
                    };
                    Sort* s2[2] = {rs, rs};
                    Term* res = th_.term(th_.get_function(smtlib::BVAND, s2), mk_c(c0, o_adj), mk_c(c1, o_adj));
                    if (inv) {
                        Sort* ns1[1] = {rs};
                        res = th_.term(th_.get_function(smtlib::BVNOT, ns1), res);
                    }
                    return res;
                };
                if (Term* r = try_cat_and(parts[0], parts[1], true)) return r;
                if (Term* r = try_cat_and(parts[1], parts[0], false)) return r;
            }
            return acc;
        }
        if (name == smtlib::EXTRACT && ps.size() == 1) {
            return rewrite_extract(fn, ps[0], idx_u32(fn->indices()[0]), idx_u32(fn->indices()[1]));
        }
        if (name == smtlib::ZERO_EXTEND && ps.size() == 1) {
            if (idx_u32(fn->indices()[0]) == 0) return ps[0];
            if (ps[0]->is_constant()) return th_.bitvec_const(bv_val(ps[0]), w);
            return th_.term(fn, ps[0]);
        }
        if (name == smtlib::SIGN_EXTEND && ps.size() == 1) {
            if (idx_u32(fn->indices()[0]) == 0) return ps[0];
            if (ps[0]->is_constant()) return th_.bitvec_const(bv_mask(bv_signed(bv_val(ps[0]), ps[0]->sort()->bitvec_width()), w), w);
            return th_.term(fn, ps[0]);
        }
        if (name == smtlib::REPEAT && ps.size() == 1) {
            uint32_t k = idx_u32(fn->indices()[0]);
            if (k == 1) return ps[0];
            if (ps[0]->is_constant()) {
                uint32_t pw = ps[0]->sort()->bitvec_width();
                BigInt inner = bv_val(ps[0]), r = inner;
                for (uint32_t i = 1; i < k; ++i) r = r * cached_pow2(pw) + inner;
                return th_.bitvec_const(r, w);
            }
            return th_.term(fn, ps[0]);
        }
        if ((name == smtlib::ROTATE_LEFT || name == smtlib::ROTATE_RIGHT) && ps.size() == 1) {
            uint32_t k = idx_u32(fn->indices()[0]) % w;
            if (k == 0) return ps[0];
            uint32_t kl = (name == smtlib::ROTATE_RIGHT) ? ((w - k) % w) : k;
            if (ps[0]->is_constant()) {
                BigInt a = bv_val(ps[0]);
                return th_.bitvec_const(bv_mask(a * cached_pow2(kl), w) + BigInt::smt_div(a, cached_pow2(w - kl)), w);
            }
            if (w >= 2 && kl > 0) {
                Term* hi = rewrite_extract(nullptr, ps[0], w - kl - 1, 0);
                Term* lo = rewrite_extract(nullptr, ps[0], w - 1, w - kl);
                Sort* sc[2] = {hi->sort(), lo->sort()};
                return th_.term(th_.get_function(smtlib::CONCAT, sc), hi, lo);
            }
            return th_.term(fn, ps[0]);
        }
    }

    // ----- BV comparisons -----
    if ((name == smtlib::BVULT || name == smtlib::BVULE || name == smtlib::BVUGT || name == smtlib::BVUGE ||
         name == smtlib::BVSLT || name == smtlib::BVSLE || name == smtlib::BVSGT || name == smtlib::BVSGE) &&
        ps.size() == 2) {
        Term* a = ps[0]; Term* b = ps[1];
        if (a == b) {
            bool eq_true = (name == smtlib::BVULE || name == smtlib::BVUGE ||
                            name == smtlib::BVSLE || name == smtlib::BVSGE);
            return eq_true ? th_.true_term() : th_.false_term();
        }
        if (name == smtlib::BVULT && is_bv_zero(b)) return th_.false_term();
        if (name == smtlib::BVULE && (is_bv_zero(a) || is_bv_all1(b))) return th_.true_term();
        if (name == smtlib::BVUGT && is_bv_zero(a)) return th_.false_term();
        if (name == smtlib::BVUGE && (is_bv_all1(a) || is_bv_zero(b))) return th_.true_term();
        if (name == smtlib::BVSLT || name == smtlib::BVSLE ||
            name == smtlib::BVSGT || name == smtlib::BVSGE) {
            uint32_t pw = a->sort()->bitvec_width();
            auto is_min_s = [&](const Term* t) {
                return t->is_constant() &&
                       t->as_const()->rational().numerator() == cached_pow2(pw - 1);
            };
            auto is_max_s = [&](const Term* t) {
                return t->is_constant() &&
                       t->as_const()->rational().numerator() == cached_pow2(pw - 1) - BigInt(1);
            };
            if (name == smtlib::BVSLT && (is_min_s(b) || is_max_s(a))) return th_.false_term();
            if (name == smtlib::BVSLE && (is_min_s(a) || is_max_s(b))) return th_.true_term();
            if (name == smtlib::BVSGT && (is_min_s(a) || is_max_s(b))) return th_.false_term();
            if (name == smtlib::BVSGE && (is_min_s(b) || is_max_s(a))) return th_.true_term();
        }
        if (a->is_constant() && b->is_constant()) {
            uint32_t pw = a->sort()->bitvec_width();
            BigInt va = a->as_const()->rational().numerator();
            BigInt vb = b->as_const()->rational().numerator();
            bool r = false;
            if (name == smtlib::BVULT) r = va < vb;
            else if (name == smtlib::BVULE) r = va <= vb;
            else if (name == smtlib::BVUGT) r = va > vb;
            else if (name == smtlib::BVUGE) r = va >= vb;
            else {
                BigInt sa = bv_signed(va, pw), sb = bv_signed(vb, pw);
                if (name == smtlib::BVSLT) r = sa < sb;
                else if (name == smtlib::BVSLE) r = sa <= sb;
                else if (name == smtlib::BVSGT) r = sa > sb;
                else r = sa >= sb;
            }
            return r ? th_.true_term() : th_.false_term();
        }
        // Conservative unsigned interval folding + leading-zero narrowing + wrap-around identities.
        {
            uint32_t pw = a->sort()->bitvec_width();
            if (name == smtlib::BVULT || name == smtlib::BVULE ||
                name == smtlib::BVUGT || name == smtlib::BVUGE) {
                BigInt al, ah, bl, bh;
                int budget_a = 64, budget_b = 64;
                bv_unsigned_interval(a, pw, al, ah, 0, budget_a);
                bv_unsigned_interval(b, pw, bl, bh, 0, budget_b);
                if (name == smtlib::BVULT) {
                    if (ah < bl) return th_.true_term();
                    if (al >= bh) return th_.false_term();
                } else if (name == smtlib::BVULE) {
                    if (ah <= bl) return th_.true_term();
                    if (al > bh) return th_.false_term();
                } else if (name == smtlib::BVUGT) {
                    if (al > bh) return th_.true_term();
                    if (ah <= bl) return th_.false_term();
                } else {
                    if (al >= bh) return th_.true_term();
                    if (ah < bl) return th_.false_term();
                }
                auto try_strip_cmp_const = [&](Term* x, Term* c_t, std::string_view cmp_op) -> Term* {
                    if (!c_t->is_constant()) return nullptr;
                    uint32_t iw = 0;
                    Term* inner = strip_leading_zero_ext(x, iw);
                    if (!inner || iw == 0 || iw >= pw) return nullptr;
                    BigInt vc = bv_mask(c_t->as_const()->rational().numerator(), pw);
                    if (vc >= cached_pow2(iw)) {
                        bool is_lt_or_le = (cmp_op == smtlib::BVULT || cmp_op == smtlib::BVULE);
                        return is_lt_or_le ? th_.true_term() : th_.false_term();
                    }
                    Sort* s2[2] = {inner->sort(), inner->sort()};
                    return th_.term(th_.get_function(cmp_op, s2), inner, th_.bitvec_const(vc, iw));
                };
                if (Term* r = try_strip_cmp_const(a, b, name)) return r;
                std::string_view flipped = (name == smtlib::BVULT) ? smtlib::BVUGT :
                                           (name == smtlib::BVULE) ? smtlib::BVUGE :
                                           (name == smtlib::BVUGT) ? smtlib::BVULT : smtlib::BVULE;
                if (Term* r = try_strip_cmp_const(b, a, flipped)) return r;
                auto try_add_self_cmp = [&](Term* x, Term* add_t, bool x_on_lhs) -> Term* {
                    if (!add_t->is_application() || add_t->as_app()->function()->name() != smtlib::BVADD ||
                        add_t->as_app()->num_params() != 2) return nullptr;
                    auto* aa = add_t->as_app();
                    Term* c_t = nullptr;
                    if (aa->param(0) == x && aa->param(1)->is_constant()) c_t = aa->param(1);
                    else if (aa->param(1) == x && aa->param(0)->is_constant()) c_t = aa->param(0);
                    else return nullptr;
                    BigInt cv = bv_mask(c_t->as_const()->rational().numerator(), pw);
                    if (cv.is_zero()) return nullptr;
                    BigInt thresh = cached_pow2(pw) - cv;
                    Sort* s2[2] = {x->sort(), x->sort()};
                    bool lt_side = (x_on_lhs && (name == smtlib::BVULT || name == smtlib::BVULE)) ||
                                   (!x_on_lhs && (name == smtlib::BVUGT || name == smtlib::BVUGE));
                    return th_.term(th_.get_function(lt_side ? smtlib::BVULT : smtlib::BVUGE, s2),
                                    x, th_.bitvec_const(thresh, pw));
                };
                if (Term* r = try_add_self_cmp(a, b, true)) return r;
                if (Term* r = try_add_self_cmp(b, a, false)) return r;
            }
        }
        // Bitwuzla BV_ULT_CONCAT / BV_SLT_CONCAT / ZERO_EXTEND / SIGN_EXTEND prefix/suffix stripping!
        if (a->is_application() && b->is_application()) {
            auto* aa = a->as_app();
            auto* ba = b->as_app();
            std::string_view an = aa->function()->name();
            std::string_view bn = ba->function()->name();
            if (an == smtlib::CONCAT && bn == smtlib::CONCAT &&
                aa->num_params() == 2 && ba->num_params() == 2 &&
                aa->param(0)->sort()->bitvec_width() == ba->param(0)->sort()->bitvec_width()) {
                if (aa->param(0) == ba->param(0)) {
                    // Same high prefix (sign bit matches too!): always reduces to unsigned compare on low bits!
                    std::string_view ucmp = name;
                    if (name == smtlib::BVSLT) ucmp = smtlib::BVULT;
                    else if (name == smtlib::BVSLE) ucmp = smtlib::BVULE;
                    else if (name == smtlib::BVSGT) ucmp = smtlib::BVUGT;
                    else if (name == smtlib::BVSGE) ucmp = smtlib::BVUGE;
                    Sort* s2[2] = {aa->param(1)->sort(), ba->param(1)->sort()};
                    return th_.term(th_.get_function(ucmp, s2), aa->param(1), ba->param(1));
                }
                if (aa->param(1) == ba->param(1)) {
                    Sort* s2[2] = {aa->param(0)->sort(), ba->param(0)->sort()};
                    return th_.term(th_.get_function(name, s2), aa->param(0), ba->param(0));
                }
                if (aa->param(0)->is_constant() && ba->param(0)->is_constant()) {
                    BigInt va = aa->param(0)->as_const()->rational().numerator();
                    BigInt vb = ba->param(0)->as_const()->rational().numerator();
                    uint32_t hw = aa->param(0)->sort()->bitvec_width();
                    if (name == smtlib::BVULT || name == smtlib::BVULE) return (va < vb) ? th_.true_term() : th_.false_term();
                    if (name == smtlib::BVUGT || name == smtlib::BVUGE) return (va > vb) ? th_.true_term() : th_.false_term();
                    BigInt sa = bv_signed(va, hw), sb = bv_signed(vb, hw);
                    if (name == smtlib::BVSLT || name == smtlib::BVSLE) return (sa < sb) ? th_.true_term() : th_.false_term();
                    if (name == smtlib::BVSGT || name == smtlib::BVSGE) return (sa > sb) ? th_.true_term() : th_.false_term();
                }
            }
            if (an == smtlib::ZERO_EXTEND && bn == smtlib::ZERO_EXTEND &&
                aa->num_params() == 1 && ba->num_params() == 1 &&
                aa->param(0)->sort()->bitvec_width() == ba->param(0)->sort()->bitvec_width()) {
                std::string_view ucmp = name;
                if (name == smtlib::BVSLT) ucmp = smtlib::BVULT;
                else if (name == smtlib::BVSLE) ucmp = smtlib::BVULE;
                else if (name == smtlib::BVSGT) ucmp = smtlib::BVUGT;
                else if (name == smtlib::BVSGE) ucmp = smtlib::BVUGE;
                Sort* s2[2] = {aa->param(0)->sort(), ba->param(0)->sort()};
                return th_.term(th_.get_function(ucmp, s2), aa->param(0), ba->param(0));
            }
            if (an == smtlib::SIGN_EXTEND && bn == smtlib::SIGN_EXTEND &&
                aa->num_params() == 1 && ba->num_params() == 1 &&
                aa->param(0)->sort()->bitvec_width() == ba->param(0)->sort()->bitvec_width()) {
                Sort* s2[2] = {aa->param(0)->sort(), ba->param(0)->sort()};
                return th_.term(th_.get_function(name, s2), aa->param(0), ba->param(0));
            }
        }
        // Unsigned division Galois-connection canonicalizations (sound for ALL a, b, c incl. 0):
        //   (bvudiv a b) < c  <==>  (bvudiv a c) < b
        //   (bvudiv a b) >= c <==>  b <= (bvudiv a c)
        //   a < ~(bvudiv a b) <==>  (bvudiv a b) < ~a  <==>  (bvudiv a ~a) < b
        {
            Sort* s2[2] = {a->sort(), a->sort()};
            auto is_udiv2 = [](Term* t) noexcept {
                return t->is_application() && t->as_app()->function()->name() == smtlib::BVUDIV &&
                       t->as_app()->num_params() == 2;
            };
            auto mk_udiv_lt_canon = [&](Term* num, Term* den, Term* rhs) -> Term* {
                if (rhs->id() < den->id()) {
                    Term* swapped = th_.term(th_.get_function(smtlib::BVUDIV, s2), num, rhs);
                    return th_.term(th_.get_function(smtlib::BVULT, s2), swapped, den);
                }
                return th_.term(th_.get_function(smtlib::BVULT, s2),
                                th_.term(th_.get_function(smtlib::BVUDIV, s2), num, den), rhs);
            };
            auto mk_udiv_le_canon = [&](Term* b_t, Term* num, Term* c_t) -> Term* {
                if (b_t->id() < c_t->id()) {
                    Term* swapped = th_.term(th_.get_function(smtlib::BVUDIV, s2), num, b_t);
                    return th_.term(th_.get_function(smtlib::BVULE, s2), c_t, swapped);
                }
                return th_.term(th_.get_function(smtlib::BVULE, s2),
                                b_t, th_.term(th_.get_function(smtlib::BVUDIV, s2), num, c_t));
            };
            if (name == smtlib::BVULT) {
                if (b->is_application() && b->as_app()->function()->name() == smtlib::BVNOT &&
                    b->as_app()->num_params() == 1 && is_udiv2(b->as_app()->param(0)) &&
                    b->as_app()->param(0)->as_app()->param(0) == a) {
                    Sort* s1[1] = {a->sort()};
                    Term* nota = th_.term(th_.get_function(smtlib::BVNOT, s1), a);
                    return mk_udiv_lt_canon(a, b->as_app()->param(0)->as_app()->param(1), nota);
                }
                if (is_udiv2(a) && b->id() < a->as_app()->param(1)->id()) {
                    return mk_udiv_lt_canon(a->as_app()->param(0), a->as_app()->param(1), b);
                }
            } else if (name == smtlib::BVUGT) {
                if (a->is_application() && a->as_app()->function()->name() == smtlib::BVNOT &&
                    a->as_app()->num_params() == 1 && is_udiv2(a->as_app()->param(0)) &&
                    a->as_app()->param(0)->as_app()->param(0) == b) {
                    Sort* s1[1] = {a->sort()};
                    Term* notb = th_.term(th_.get_function(smtlib::BVNOT, s1), b);
                    return mk_udiv_lt_canon(b, a->as_app()->param(0)->as_app()->param(1), notb);
                }
                if (is_udiv2(b)) {
                    return mk_udiv_lt_canon(b->as_app()->param(0), b->as_app()->param(1), a);
                }
            } else if (name == smtlib::BVUGE && is_udiv2(a)) {
                return mk_udiv_le_canon(a->as_app()->param(1), a->as_app()->param(0), b);
            } else if (name == smtlib::BVULE && is_udiv2(b) && a->id() < b->as_app()->param(1)->id()) {
                return mk_udiv_le_canon(a, b->as_app()->param(0), b->as_app()->param(1));
            }
        }
        // BV_SLT_BV_UDIV1: (bvslt 0 (bvudiv c t)) with msb(c) == 0 -> (and (bvule t c) (bvult 0 t))
        if (name == smtlib::BVSLT && is_bv_zero(a) && b->is_application() &&
            b->as_app()->function()->name() == smtlib::BVUDIV && b->as_app()->num_params() == 2 &&
            b->as_app()->param(0)->is_constant()) {
            uint32_t pw = a->sort()->bitvec_width();
            BigInt cval = b->as_app()->param(0)->as_const()->rational().numerator();
            if (cval < cached_pow2(pw - 1)) {
                if (cval.is_zero()) return th_.false_term();
                Term* ct = b->as_app()->param(0);
                Term* tt = b->as_app()->param(1);
                Sort* s2[2] = {a->sort(), a->sort()};
                return th_.mk_and(th_.term(th_.get_function(smtlib::BVULE, s2), tt, ct),
                                  th_.term(th_.get_function(smtlib::BVULT, s2), a, tt));
            }
        }
        // BV_ULT_ITE / BV_SLT_ITE: lift shared-condition ITE when one branch matches.
        if ((name == smtlib::BVULT || name == smtlib::BVULE || name == smtlib::BVUGT || name == smtlib::BVUGE ||
             name == smtlib::BVSLT || name == smtlib::BVSLE || name == smtlib::BVSGT || name == smtlib::BVSGE)) {
            auto peel_inv_ite_c = [](Term* x, bool& inv, ApplicationTerm*& ite_a) -> bool {
                inv = false;
                Term* cur = x;
                if (cur->is_application() && cur->as_app()->function()->name() == smtlib::BVNOT &&
                    cur->as_app()->num_params() == 1) {
                    inv = true;
                    cur = cur->as_app()->param(0);
                }
                if (cur->is_application() && cur->as_app()->function()->name() == smtlib::ITE &&
                    cur->as_app()->num_params() == 3) {
                    ite_a = cur->as_app();
                    return true;
                }
                return false;
            };
            bool ia0 = false, ia1 = false;
            ApplicationTerm *it0 = nullptr, *it1 = nullptr;
            if (peel_inv_ite_c(a, ia0, it0) && peel_inv_ite_c(b, ia1, it1) &&
                ia0 == ia1 && it0->param(0) == it1->param(0) &&
                (it0->param(1) == it1->param(1) || it0->param(2) == it1->param(2))) {
                Sort* s1[1] = {a->sort()};
                FunctionSymbol* notf = th_.get_function(smtlib::BVNOT, s1);
                auto opt_inv = [&](Term* x) { return ia0 ? th_.term(notf, x) : x; };
                Term* ct = th_.term(fn, opt_inv(it0->param(1)), opt_inv(it1->param(1)));
                Term* ce = th_.term(fn, opt_inv(it0->param(2)), opt_inv(it1->param(2)));
                return (ct == ce) ? ct : th_.mk_ite(it0->param(0), ct, ce);
            }
        }
        // Canonicalize > / >= to < / <= so matching conditions share a single Term*.
        if (name == smtlib::BVUGT || name == smtlib::BVUGE || name == smtlib::BVSGT || name == smtlib::BVSGE) {
            std::string_view canon = (name == smtlib::BVUGT) ? smtlib::BVULT :
                                     (name == smtlib::BVUGE) ? smtlib::BVULE :
                                     (name == smtlib::BVSGT) ? smtlib::BVSLT : smtlib::BVSLE;
            Sort* s2[2] = {b->sort(), a->sort()};
            return th_.term(th_.get_function(canon, s2), b, a);
        }
        return th_.term(fn, a, b);
    }

    // ----- SMT-LIB 2.6 overflow predicates (identities & constant folding) -----
    if (name == smtlib::BVNEGO && ps.size() == 1 && ps[0]->is_constant()) {
        uint32_t pw = ps[0]->sort()->bitvec_width();
        return (ps[0]->as_const()->rational().numerator() == cached_pow2(pw - 1)) ? th_.true_term() : th_.false_term();
    }
    if ((name == smtlib::BVUADDO || name == smtlib::BVSADDO) && ps.size() == 2 &&
        (is_bv_zero(ps[0]) || is_bv_zero(ps[1]))) {
        return th_.false_term();
    }
    if ((name == smtlib::BVUSUBO || name == smtlib::BVSSUBO) && ps.size() == 2 &&
        (is_bv_zero(ps[1]) || ps[0] == ps[1])) {
        return th_.false_term();
    }
    if (name == smtlib::BVUMULO && ps.size() == 2 &&
        (is_bv_zero(ps[0]) || is_bv_zero(ps[1]) || is_bv_one(ps[0]) || is_bv_one(ps[1]))) {
        return th_.false_term();
    }
    if (name == smtlib::BVSMULO && ps.size() == 2) {
        if (is_bv_zero(ps[0]) || is_bv_zero(ps[1])) return th_.false_term();
        // On 1-bit signed BV, #b1 represents -1, and (-1)*(-1) = +1 overflows [-1, 0].
        uint32_t pw = ps[0]->sort()->bitvec_width();
        if (pw >= 2 && (is_bv_one(ps[0]) || is_bv_one(ps[1]))) return th_.false_term();
    }
    if (name == smtlib::BVSDIVO && ps.size() == 2 && is_bv_zero(ps[1])) {
        return th_.false_term();
    }
    if ((name == smtlib::BVUADDO || name == smtlib::BVSADDO || name == smtlib::BVUSUBO ||
         name == smtlib::BVSSUBO || name == smtlib::BVUMULO || name == smtlib::BVSMULO ||
         name == smtlib::BVSDIVO) && ps.size() == 2 && ps[0]->is_constant() && ps[1]->is_constant()) {
        uint32_t pw = ps[0]->sort()->bitvec_width();
        const BigInt& mod = cached_pow2(pw);
        const BigInt& max_s = cached_all1(pw - 1);
        BigInt min_s = -cached_pow2(pw - 1);
        BigInt va = ps[0]->as_const()->rational().numerator();
        BigInt vb = ps[1]->as_const()->rational().numerator();
        BigInt sa = bv_signed(va, pw), sb = bv_signed(vb, pw);
        bool r = false;
        if (name == smtlib::BVUADDO) r = (va + vb) >= mod;
        else if (name == smtlib::BVSADDO) { BigInt s = sa + sb; r = s > max_s || s < min_s; }
        else if (name == smtlib::BVUSUBO) r = va < vb;
        else if (name == smtlib::BVSSUBO) { BigInt s = sa - sb; r = s > max_s || s < min_s; }
        else if (name == smtlib::BVUMULO) r = (va * vb) >= mod;
        else if (name == smtlib::BVSMULO) { BigInt p = sa * sb; r = p > max_s || p < min_s; }
        else r = (va == cached_pow2(pw - 1) && vb == cached_all1(pw));
        return r ? th_.true_term() : th_.false_term();
    }

    return ps.empty() ? static_cast<Term*>(app) : th_.term(fn, ps);
}

} // namespace helix::bv

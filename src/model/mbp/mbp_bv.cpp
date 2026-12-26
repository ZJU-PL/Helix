#include "model/mbp/mbp_internal.hpp"
#include "logic/smtlib_constants.hpp"

#include <algorithm>
#include <array>
#include <cstddef>
#include <deque>
#include <string>
#include <unordered_map>
#include <utility>
#include <vector>

namespace helix::mbp {

namespace {

using namespace detail;

Term* mk_bv_rot(Theory& th, std::string_view op, uint32_t k, Term* a) {
    uint32_t w = a->sort()->real_sort()->bitvec_width();
    if (w == 0) return a;
    k %= w;
    if (k == 0) return a;
    std::string ks = std::to_string(k);
    std::array<std::string_view, 1> idxs{ks};
    std::array<Sort*, 1> s1{a->sort()};
    return th.term(th.get_function_with_result(op, idxs, nullptr, s1), a);
}

Term* mk_bv_repeat(Theory& th, uint32_t k, Term* a) {
    if (k <= 1) return a;
    std::string ks = std::to_string(k);
    std::array<std::string_view, 1> idxs{ks};
    std::array<Sort*, 1> s1{a->sort()};
    return th.term(th.get_function_with_result(smtlib::REPEAT, idxs, nullptr, s1), a);
}

BigInt bv_norm(const BigInt& x, uint32_t w) {
    BigInt m = BigInt::pow2(w);
    BigInt r = BigInt::smt_mod(x, m);
    if (r.is_negative()) r += m;
    return r;
}

BigInt bv_to_signed(const BigInt& u, uint32_t w) {
    BigInt half = BigInt::pow2(w - 1);
    if (u >= half) return u - BigInt::pow2(w);
    return u;
}

// Multiplicative inverse of an odd BigInt `a` modulo 2^w via quadratic Hensel lifting.
bool bv_odd_inverse(const BigInt& a_in, uint32_t w, BigInt& out_inv) {
    BigInt a = bv_norm(a_in, w);
    if (BigInt::smt_mod(a, BigInt(2)).is_zero()) return false;
    BigInt mod = BigInt::pow2(w);
    BigInt inv(1);
    for (uint32_t bits = 1; bits < w; bits *= 2) {
        // inv = inv * (2 - a * inv) mod 2^w
        inv = bv_norm(inv * (BigInt(2) - a * inv), w);
    }
    if (bv_norm(a * inv, w) != BigInt(1)) return false;
    out_inv = inv;
    return true;
}

// Collect linear BV sum over `bvadd` / `bvsub` / `bvneg` / `bvmul(const, _)` mod 2^w.
void collect_bv_affine(Term* raw,
                       const BigInt& sign_mult,
                       uint32_t w,
                       std::unordered_map<Term*, BigInt, TermPtrHash, TermPtrEq>& coeffs,
                       BigInt& const_acc) {
    Term* t = strip_ann(raw);
    if (!t) return;
    if (t->is_constant() && t->as_const()->is_bitvec()) {
        const_acc = bv_norm(const_acc + sign_mult * t->as_const()->as_bigint(), w);
        return;
    }
    if (t->is_application()) {
        auto* app = t->as_app();
        std::string_view nm = app->function()->name();
        auto ps = app->parameters();
        if (nm == smtlib::BVADD && ps.size() >= 2) {
            for (Term* p : ps) collect_bv_affine(p, sign_mult, w, coeffs, const_acc);
            return;
        }
        if (nm == smtlib::BVSUB && ps.size() == 2) {
            collect_bv_affine(ps[0], sign_mult, w, coeffs, const_acc);
            collect_bv_affine(ps[1], bv_norm(-sign_mult, w), w, coeffs, const_acc);
            return;
        }
        if (nm == smtlib::BVNEG && ps.size() == 1) {
            collect_bv_affine(ps[0], bv_norm(-sign_mult, w), w, coeffs, const_acc);
            return;
        }
        if (nm == smtlib::BVMUL && ps.size() == 2) {
            if (ps[0]->is_constant() && ps[0]->as_const()->is_bitvec()) {
                collect_bv_affine(ps[1], bv_norm(sign_mult * ps[0]->as_const()->as_bigint(), w),
                                  w, coeffs, const_acc);
                return;
            }
            if (ps[1]->is_constant() && ps[1]->as_const()->is_bitvec()) {
                collect_bv_affine(ps[0], bv_norm(sign_mult * ps[1]->as_const()->as_bigint(), w),
                                  w, coeffs, const_acc);
                return;
            }
        }
    }
    auto it = coeffs.find(t);
    if (it == coeffs.end()) {
        BigInt c = bv_norm(sign_mult, w);
        if (!c.is_zero()) coeffs.emplace(t, std::move(c));
    } else {
        BigInt nc = bv_norm(it->second + sign_mult, w);
        if (nc.is_zero()) coeffs.erase(it);
        else it->second = std::move(nc);
    }
}

Term* build_bv_affine_term(Theory& th,
                           uint32_t w,
                           const std::unordered_map<Term*, BigInt, TermPtrHash, TermPtrEq>& coeffs,
                           const BigInt& const_acc) {
    std::vector<Term*> vars;
    vars.reserve(coeffs.size());
    for (const auto& [v, _] : coeffs) vars.push_back(v);
    std::sort(vars.begin(), vars.end());

    BigInt mod = BigInt::pow2(w);
    BigInt neg_one = mod - BigInt(1);
    std::vector<Term*> parts;
    for (Term* v : vars) {
        const BigInt& c = coeffs.at(v);
        if (c.is_zero()) continue;
        if (c == BigInt(1)) {
            parts.push_back(v);
        } else if (c == neg_one) {
            parts.push_back(mk_bv_un(th, smtlib::BVNEG, v));
        } else {
            parts.push_back(mk_bv_bin(th, smtlib::BVMUL, th.bitvec_const(c, w), v));
        }
    }
    BigInt cn = bv_norm(const_acc, w);
    if (!cn.is_zero() || parts.empty()) {
        parts.push_back(th.bitvec_const(cn, w));
    }
    Term* acc = parts[0];
    for (size_t i = 1; i < parts.size(); ++i) {
        acc = mk_bv_bin(th, smtlib::BVADD, acc, parts[i]);
    }
    return simplify_mbp_term(th, acc);
}

// Factor a nonzero BV constant `c` mod 2^w as `2^k * odd` with `0 <= k < w` and `odd` odd.
bool bv_factor_pow2(const BigInt& c_in, uint32_t w, uint32_t& out_k, BigInt& out_odd) {
    BigInt c = bv_norm(c_in, w);
    if (c.is_zero()) return false;
    uint32_t k = 0;
    while (k < w && c.is_even()) {
        c = c >> 1;
        ++k;
    }
    out_k = k;
    out_odd = c;
    return true;
}

// Extract unit-coefficient affine BV offset `expr = v + offset` (mod 2^w) where `offset` is `v`-free.
bool extract_bv_unit_offset(Theory& th,
                            Term* expr,
                            Term* v,
                            uint32_t w,
                            Term*& out_offset,
                            bool& out_is_zero_offset) {
    expr = strip_ann(expr);
    if (expr == v) {
        out_offset = th.bitvec_const(BigInt(0), w);
        out_is_zero_offset = true;
        return true;
    }
    std::unordered_map<Term*, BigInt, TermPtrHash, TermPtrEq> coeffs;
    BigInt c_acc(0);
    collect_bv_affine(expr, BigInt(1), w, coeffs, c_acc);
    auto it = coeffs.find(v);
    if (it == coeffs.end() || it->second != BigInt(1)) return false;
    for (const auto& [k, _] : coeffs) {
        if (k != v && contains_term(k, v)) return false;
    }
    coeffs.erase(it);
    out_is_zero_offset = coeffs.empty() && c_acc.is_zero();
    out_offset = build_bv_affine_term(th, w, coeffs, c_acc);
    return true;
}

// Try to solve `cur = target` for a single-occurrence BV variable `v` via word-level inversion.
// May append exact side conditions to `side_conds` and smaller-width fresh BV vars to `fresh_bv_queue`.
bool invert_bv_eq_for_var(Theory& th,
                          MbpEval& meval,
                          Term* cur,
                          Term* target,
                          Term* v,
                          Term*& out_v_rhs,
                          std::vector<Term*>& side_conds,
                          std::deque<Term*>& fresh_bv_queue,
                          TermSet& bv_elim_set) {
    cur = strip_ann(cur);
    target = strip_ann(target);
    if (cur == v) {
        out_v_rhs = simplify_mbp_term(th, target);
        return true;
    }
    if (!cur->is_application()) return false;
    auto* app = cur->as_app();
    FunctionSymbol* fn = app->function();
    std::string_view nm = fn->name();
    auto ps = app->parameters();

    if (nm == smtlib::BVNOT && ps.size() == 1) {
        return invert_bv_eq_for_var(th, meval, ps[0], mk_bv_un(th, smtlib::BVNOT, target),
                                    v, out_v_rhs, side_conds, fresh_bv_queue, bv_elim_set);
    }
    if (nm == smtlib::BVNEG && ps.size() == 1) {
        return invert_bv_eq_for_var(th, meval, ps[0], mk_bv_un(th, smtlib::BVNEG, target),
                                    v, out_v_rhs, side_conds, fresh_bv_queue, bv_elim_set);
    }
    if (nm == smtlib::BVADD && ps.size() >= 2) {
        size_t hit = ps.size();
        for (size_t i = 0; i < ps.size(); ++i) {
            if (contains_term(ps[i], v)) {
                if (hit != ps.size()) return false;
                hit = i;
            }
        }
        if (hit == ps.size()) return false;
        Term* nt = target;
        for (size_t i = 0; i < ps.size(); ++i) {
            if (i != hit) nt = mk_bv_bin(th, smtlib::BVSUB, nt, ps[i]);
        }
        return invert_bv_eq_for_var(th, meval, ps[hit], nt, v, out_v_rhs, side_conds, fresh_bv_queue, bv_elim_set);
    }
    if (nm == smtlib::BVSUB && ps.size() == 2) {
        bool in0 = contains_term(ps[0], v);
        bool in1 = contains_term(ps[1], v);
        if (in0 && !in1) {
            return invert_bv_eq_for_var(th, meval, ps[0], mk_bv_bin(th, smtlib::BVADD, target, ps[1]),
                                        v, out_v_rhs, side_conds, fresh_bv_queue, bv_elim_set);
        }
        if (!in0 && in1) {
            return invert_bv_eq_for_var(th, meval, ps[1], mk_bv_bin(th, smtlib::BVSUB, ps[0], target),
                                        v, out_v_rhs, side_conds, fresh_bv_queue, bv_elim_set);
        }
        return false;
    }
    if (nm == smtlib::BVXOR && ps.size() >= 2) {
        size_t hit = ps.size();
        for (size_t i = 0; i < ps.size(); ++i) {
            if (contains_term(ps[i], v)) {
                if (hit != ps.size()) return false;
                hit = i;
            }
        }
        if (hit == ps.size()) return false;
        Term* nt = target;
        for (size_t i = 0; i < ps.size(); ++i) {
            if (i != hit) nt = mk_bv_bin(th, smtlib::BVXOR, nt, ps[i]);
        }
        return invert_bv_eq_for_var(th, meval, ps[hit], nt, v, out_v_rhs, side_conds, fresh_bv_queue, bv_elim_set);
    }
    if (nm == smtlib::BVMUL && ps.size() == 2) {
        uint32_t w = cur->sort()->real_sort()->bitvec_width();
        int cidx = -1;
        if (ps[0]->is_constant() && ps[0]->as_const()->is_bitvec() && !contains_term(ps[0], v)) {
            cidx = 0;
        } else if (ps[1]->is_constant() && ps[1]->as_const()->is_bitvec() && !contains_term(ps[1], v)) {
            cidx = 1;
        }
        if (cidx >= 0) {
            Term* sub = ps[1 - cidx];
            BigInt coeff = ps[cidx]->as_const()->as_bigint();
            uint32_t k = 0;
            BigInt odd;
            if (!bv_factor_pow2(coeff, w, k, odd)) return false;
            if (k == 0) {
                BigInt inv;
                if (bv_odd_inverse(odd, w, inv)) {
                    return invert_bv_eq_for_var(th, meval, sub,
                                                mk_bv_bin(th, smtlib::BVMUL, th.bitvec_const(inv, w), target),
                                                v, out_v_rhs, side_conds, fresh_bv_queue, bv_elim_set);
                }
            } else if (k < w) {
                // Exact decomposition for even-coefficient multiplication:
                //   (2^k * odd) * sub = target (mod 2^w)
                //   <=> target[k-1:0] = 0 /\ exists f_hi:BV(k). sub = concat(f_hi, odd^{-1} * target[w-1:k])
                uint32_t w_lo = w - k;
                BigInt inv_lo;
                if (!bv_odd_inverse(odd, w_lo, inv_lo)) return false;
                Term* sub_val = meval.eval(sub);
                if (!sub_val || !sub_val->is_constant() || !sub_val->as_const()->is_bitvec()) return false;
                BigInt sval = sub_val->as_const()->as_bigint();
                side_conds.push_back(simplify_mbp_term(
                    th, th.mk_eq(mk_bv_extract(th, target, k - 1, 0), th.bitvec_const(BigInt(0), k))));
                BigInt hi_bits = bv_norm(sval >> w_lo, k);
                Term* f_hi = th.create_fresh_term_variable("mbp_bv", th.get_bitvec_sort(k));
                meval.set_fresh(f_hi, th.bitvec_const(hi_bits, k));
                fresh_bv_queue.push_back(f_hi);
                bv_elim_set.insert(f_hi);
                Term* tgt_hi = mk_bv_extract(th, target, w - 1, k);
                Term* sub_lo = inv_lo.is_one()
                                   ? tgt_hi
                                   : mk_bv_bin(th, smtlib::BVMUL, th.bitvec_const(inv_lo, w_lo), tgt_hi);
                Term* recon = mk_bv_concat(th, f_hi, sub_lo);
                return invert_bv_eq_for_var(th, meval, sub, recon, v, out_v_rhs,
                                            side_conds, fresh_bv_queue, bv_elim_set);
            }
        }
        return false;
    }
    if ((nm == smtlib::BVSHL || nm == smtlib::BVLSHR || nm == smtlib::BVASHR) && ps.size() == 2) {
        if (contains_term(ps[0], v) && ps[1]->is_constant() && ps[1]->as_const()->is_bitvec()) {
            uint32_t w = cur->sort()->real_sort()->bitvec_width();
            const BigInt& sh = ps[1]->as_const()->as_bigint();
            if (sh.is_zero()) {
                return invert_bv_eq_for_var(th, meval, ps[0], target, v, out_v_rhs,
                                            side_conds, fresh_bv_queue, bv_elim_set);
            }
            Term* sub_val = meval.eval(ps[0]);
            if (!sub_val || !sub_val->is_constant() || !sub_val->as_const()->is_bitvec()) return false;
            BigInt sval = sub_val->as_const()->as_bigint();
            if (sh >= BigInt(w)) {
                if (nm != smtlib::BVASHR) return false;
                if (w == 1) {
                    return invert_bv_eq_for_var(th, meval, ps[0], target, v, out_v_rhs,
                                                side_conds, fresh_bv_queue, bv_elim_set);
                }
                Term* sbit = mk_bv_extract(th, target, 0, 0);
                side_conds.push_back(simplify_mbp_term(th, th.mk_eq(target, mk_bv_repeat(th, w, sbit))));
                BigInt lo_bits = bv_norm(sval, w - 1);
                Term* f_lo = th.create_fresh_term_variable("mbp_bv", th.get_bitvec_sort(w - 1));
                meval.set_fresh(f_lo, th.bitvec_const(lo_bits, w - 1));
                fresh_bv_queue.push_back(f_lo);
                bv_elim_set.insert(f_lo);
                return invert_bv_eq_for_var(th, meval, ps[0], mk_bv_concat(th, sbit, f_lo),
                                            v, out_v_rhs, side_conds, fresh_bv_queue, bv_elim_set);
            }
            uint32_t k = static_cast<uint32_t>(sh.to_u64());
            if (nm == smtlib::BVSHL) {
                side_conds.push_back(simplify_mbp_term(
                    th, th.mk_eq(mk_bv_extract(th, target, k - 1, 0), th.bitvec_const(BigInt(0), k))));
                BigInt hi_bits = bv_norm(sval >> (w - k), k);
                Term* f_hi = th.create_fresh_term_variable("mbp_bv", th.get_bitvec_sort(k));
                meval.set_fresh(f_hi, th.bitvec_const(hi_bits, k));
                fresh_bv_queue.push_back(f_hi);
                bv_elim_set.insert(f_hi);
                Term* recon = mk_bv_concat(th, f_hi, mk_bv_extract(th, target, w - 1, k));
                return invert_bv_eq_for_var(th, meval, ps[0], recon, v, out_v_rhs,
                                            side_conds, fresh_bv_queue, bv_elim_set);
            }
            if (nm == smtlib::BVLSHR) {
                side_conds.push_back(simplify_mbp_term(
                    th, th.mk_eq(mk_bv_extract(th, target, w - 1, w - k), th.bitvec_const(BigInt(0), k))));
                BigInt lo_bits = bv_norm(sval, k);
                Term* f_lo = th.create_fresh_term_variable("mbp_bv", th.get_bitvec_sort(k));
                meval.set_fresh(f_lo, th.bitvec_const(lo_bits, k));
                fresh_bv_queue.push_back(f_lo);
                bv_elim_set.insert(f_lo);
                Term* recon = mk_bv_concat(th, mk_bv_extract(th, target, w - 1 - k, 0), f_lo);
                return invert_bv_eq_for_var(th, meval, ps[0], recon, v, out_v_rhs,
                                            side_conds, fresh_bv_queue, bv_elim_set);
            }
            // BVASHR with 1 <= k < w: top k bits of target must match bit (w - 1 - k)
            Term* sign_bit = mk_bv_extract(th, target, w - 1 - k, w - 1 - k);
            side_conds.push_back(simplify_mbp_term(
                th, th.mk_eq(mk_bv_extract(th, target, w - 1, w - k), mk_bv_repeat(th, k, sign_bit))));
            BigInt lo_bits = bv_norm(sval, k);
            Term* f_lo = th.create_fresh_term_variable("mbp_bv", th.get_bitvec_sort(k));
            meval.set_fresh(f_lo, th.bitvec_const(lo_bits, k));
            fresh_bv_queue.push_back(f_lo);
            bv_elim_set.insert(f_lo);
            Term* recon = mk_bv_concat(th, mk_bv_extract(th, target, w - 1 - k, 0), f_lo);
            return invert_bv_eq_for_var(th, meval, ps[0], recon, v, out_v_rhs,
                                        side_conds, fresh_bv_queue, bv_elim_set);
        }
        return false;
    }
    if ((nm == smtlib::BVAND || nm == smtlib::BVOR) && ps.size() >= 2) {
        size_t hit = ps.size();
        uint32_t w = cur->sort()->real_sort()->bitvec_width();
        bool is_and = (nm == smtlib::BVAND);
        BigInt all1 = BigInt::pow2(w) - BigInt(1);
        BigInt mask = is_and ? all1 : BigInt(0);
        bool all_other_const = true;
        for (size_t i = 0; i < ps.size(); ++i) {
            if (contains_term(ps[i], v)) {
                if (hit != ps.size()) return false;
                hit = i;
            } else if (ps[i]->is_constant() && ps[i]->as_const()->is_bitvec()) {
                BigInt cm = bv_norm(ps[i]->as_const()->as_bigint(), w);
                mask = is_and ? (mask & cm) : (mask | cm);
            } else {
                all_other_const = false;
                break;
            }
        }
        if (hit != ps.size() && all_other_const) {
            if ((is_and && mask == all1) || (!is_and && mask.is_zero())) {
                return invert_bv_eq_for_var(th, meval, ps[hit], target, v, out_v_rhs,
                                            side_conds, fresh_bv_queue, bv_elim_set);
            }
            if ((is_and && mask.is_zero()) || (!is_and && mask == all1)) {
                return false;
            }
            Term* sub_val = meval.eval(ps[hit]);
            if (!sub_val || !sub_val->is_constant() || !sub_val->as_const()->is_bitvec()) return false;
            BigInt sval = sub_val->as_const()->as_bigint();

            struct BitRun {
                uint32_t lo = 0;
                uint32_t hi = 0;
                bool forced = false;
            };
            std::vector<BitRun> runs;
            uint32_t forced_cnt = 0;
            for (uint32_t b = 0; b < w;) {
                bool bit_is_one = mask.test_bit(b);
                bool forced = is_and ? !bit_is_one : bit_is_one;
                uint32_t e = b;
                while (e + 1 < w) {
                    bool nb = mask.test_bit(e + 1);
                    if ((is_and ? !nb : nb) != forced) break;
                    ++e;
                }
                runs.push_back(BitRun{b, e, forced});
                if (forced) ++forced_cnt;
                b = e + 1;
            }
            if (forced_cnt > 16) return false;

            Term* recon = nullptr;
            for (size_t ri = runs.size(); ri-- > 0;) {
                const BitRun& run = runs[ri];
                uint32_t rw = run.hi - run.lo + 1;
                Term* piece = nullptr;
                if (run.forced) {
                    BigInt exp_val = is_and ? BigInt(0) : (BigInt::pow2(rw) - BigInt(1));
                    side_conds.push_back(simplify_mbp_term(
                        th, th.mk_eq(mk_bv_extract(th, target, run.hi, run.lo),
                                     th.bitvec_const(exp_val, rw))));
                    BigInt slice_v = bv_norm(sval >> run.lo, rw);
                    Term* fr = th.create_fresh_term_variable("mbp_bv", th.get_bitvec_sort(rw));
                    meval.set_fresh(fr, th.bitvec_const(slice_v, rw));
                    fresh_bv_queue.push_back(fr);
                    bv_elim_set.insert(fr);
                    piece = fr;
                } else {
                    piece = mk_bv_extract(th, target, run.hi, run.lo);
                }
                recon = recon ? mk_bv_concat(th, recon, piece) : piece;
            }
            return invert_bv_eq_for_var(th, meval, ps[hit], recon, v, out_v_rhs,
                                        side_conds, fresh_bv_queue, bv_elim_set);
        }
        return false;
    }
    if (nm == smtlib::CONCAT && ps.size() == 2) {
        uint32_t w_lo = ps[1]->sort()->real_sort()->bitvec_width();
        uint32_t w_tot = target->sort()->real_sort()->bitvec_width();
        bool in0 = contains_term(ps[0], v);
        bool in1 = contains_term(ps[1], v);
        if (in0 && !in1) {
            side_conds.push_back(simplify_mbp_term(th, th.mk_eq(ps[1], mk_bv_extract(th, target, w_lo - 1, 0))));
            return invert_bv_eq_for_var(th, meval, ps[0], mk_bv_extract(th, target, w_tot - 1, w_lo),
                                        v, out_v_rhs, side_conds, fresh_bv_queue, bv_elim_set);
        }
        if (!in0 && in1) {
            side_conds.push_back(simplify_mbp_term(th, th.mk_eq(ps[0], mk_bv_extract(th, target, w_tot - 1, w_lo))));
            return invert_bv_eq_for_var(th, meval, ps[1], mk_bv_extract(th, target, w_lo - 1, 0),
                                        v, out_v_rhs, side_conds, fresh_bv_queue, bv_elim_set);
        }
        return false;
    }
    if (nm == smtlib::EXTRACT && ps.size() == 1 && fn->indices().size() == 2) {
        uint32_t hi = static_cast<uint32_t>(std::stoul(std::string(fn->indices()[0])));
        uint32_t lo = static_cast<uint32_t>(std::stoul(std::string(fn->indices()[1])));
        uint32_t w_sub = ps[0]->sort()->real_sort()->bitvec_width();
        Term* sub_val = meval.eval(ps[0]);
        if (!sub_val || !sub_val->is_constant() || !sub_val->as_const()->is_bitvec()) return false;
        BigInt sval = sub_val->as_const()->as_bigint();

        Term* recon = target;
        // Introduce fresh smaller-width BV variables for unconstrained upper/lower slices
        // (guaranteed termination because their widths are strictly smaller than w_sub).
        if (hi + 1 < w_sub) {
            uint32_t w_hi = w_sub - 1 - hi;
            BigInt hi_bits = bv_norm(BigInt::smt_div(sval, BigInt::pow2(hi + 1)), w_hi);
            Term* f_hi = th.create_fresh_term_variable("mbp_bv", th.get_bitvec_sort(w_hi));
            meval.set_fresh(f_hi, th.bitvec_const(hi_bits, w_hi));
            fresh_bv_queue.push_back(f_hi);
            bv_elim_set.insert(f_hi);
            recon = mk_bv_concat(th, f_hi, recon);
        }
        if (lo > 0) {
            BigInt lo_bits = bv_norm(sval, lo);
            Term* f_lo = th.create_fresh_term_variable("mbp_bv", th.get_bitvec_sort(lo));
            meval.set_fresh(f_lo, th.bitvec_const(lo_bits, lo));
            fresh_bv_queue.push_back(f_lo);
            bv_elim_set.insert(f_lo);
            recon = mk_bv_concat(th, recon, f_lo);
        }
        return invert_bv_eq_for_var(th, meval, ps[0], recon, v, out_v_rhs, side_conds, fresh_bv_queue, bv_elim_set);
    }
    if (nm == smtlib::ZERO_EXTEND && ps.size() == 1 && fn->indices().size() == 1) {
        uint32_t k = static_cast<uint32_t>(std::stoul(std::string(fn->indices()[0])));
        uint32_t w_sub = ps[0]->sort()->real_sort()->bitvec_width();
        if (k > 0) {
            side_conds.push_back(simplify_mbp_term(
                th, th.mk_eq(mk_bv_extract(th, target, w_sub + k - 1, w_sub), th.bitvec_const(BigInt(0), k))));
        }
        return invert_bv_eq_for_var(th, meval, ps[0], mk_bv_extract(th, target, w_sub - 1, 0),
                                    v, out_v_rhs, side_conds, fresh_bv_queue, bv_elim_set);
    }
    if (nm == smtlib::SIGN_EXTEND && ps.size() == 1 && fn->indices().size() == 1) {
        uint32_t k = static_cast<uint32_t>(std::stoul(std::string(fn->indices()[0])));
        uint32_t w_sub = ps[0]->sort()->real_sort()->bitvec_width();
        if (k > 0) {
            Term* sign_bit = mk_bv_extract(th, target, w_sub - 1, w_sub - 1);
            Term* ext_expected = mk_bv_repeat(th, k, sign_bit);
            side_conds.push_back(simplify_mbp_term(
                th, th.mk_eq(mk_bv_extract(th, target, w_sub + k - 1, w_sub), ext_expected)));
        }
        return invert_bv_eq_for_var(th, meval, ps[0], mk_bv_extract(th, target, w_sub - 1, 0),
                                    v, out_v_rhs, side_conds, fresh_bv_queue, bv_elim_set);
    }
    if (nm == smtlib::ROTATE_LEFT && ps.size() == 1 && fn->indices().size() == 1) {
        uint32_t k = static_cast<uint32_t>(std::stoul(std::string(fn->indices()[0])));
        return invert_bv_eq_for_var(th, meval, ps[0], mk_bv_rot(th, smtlib::ROTATE_RIGHT, k, target),
                                    v, out_v_rhs, side_conds, fresh_bv_queue, bv_elim_set);
    }
    if (nm == smtlib::ROTATE_RIGHT && ps.size() == 1 && fn->indices().size() == 1) {
        uint32_t k = static_cast<uint32_t>(std::stoul(std::string(fn->indices()[0])));
        return invert_bv_eq_for_var(th, meval, ps[0], mk_bv_rot(th, smtlib::ROTATE_LEFT, k, target),
                                    v, out_v_rhs, side_conds, fresh_bv_queue, bv_elim_set);
    }
    return false;
}

// Bound projection for BV variable `v`, supporting:
//  - pure unsigned or pure signed bounds on `v`
//  - mixed signed + unsigned bounds on `v` (via model sign-bit half-range split)
//  - affine-offset bounds (`bvadd(v, c) <op> b`, `bvsub(v, c) <op> b`, and `!=`) via
//    exact modular wraparound interval splitting!
bool try_project_bv_bounds(Theory& th,
                           const MbpEval& meval,
                           std::vector<Term*>& lits,
                           Term* v) {
    uint32_t w = v->sort()->real_sort()->bitvec_width();
    Term* v_val_t = meval.eval(v);
    if (!v_val_t || !v_val_t->is_constant() || !v_val_t->as_const()->is_bitvec()) return false;
    BigInt v_u = bv_norm(v_val_t->as_const()->as_bigint(), w);

    struct RawBound {
        bool is_signed = false;
        bool is_lower = false; // true: bound <(=) v + offset; false: v + offset <(=) bound
        bool is_strict = false;
        Term* offset = nullptr;
        bool zero_offset = true;
        Term* bound = nullptr;
    };

    bool saw_unsigned = false;
    bool saw_signed = false;
    bool saw_nonzero_offset = false;
    std::vector<RawBound> raw_specs;
    std::vector<Term*> kept;
    std::vector<Term*> diseq_others;

    for (Term* lit : lits) {
        if (!contains_term(lit, v)) {
            kept.push_back(lit);
            continue;
        }
        bool neg = false;
        Term* atom = strip_ann(lit);
        while (is_bool_op(atom, smtlib::NOT) && atom->as_app()->num_params() == 1) {
            neg = !neg;
            atom = strip_ann(atom->as_app()->param(0));
        }
        if (!atom->is_application() || atom->as_app()->num_params() != 2) return false;
        auto* app = atom->as_app();
        std::string_view nm = app->function()->name();
        Term* a = strip_ann(app->param(0));
        Term* b = strip_ann(app->param(1));
        if (!a->sort()->real_sort()->is_bitvec_sort() ||
            a->sort()->real_sort()->bitvec_width() != w) {
            return false;
        }

        if (nm == smtlib::EQUALS) {
            if (!neg) return false; // Positive equalities handled earlier
            // Support affine disequalities `(v + c != b)` -> `(v != b - c)` and `(c - v != b)` -> `(v != c - b)`.
            std::unordered_map<Term*, BigInt, TermPtrHash, TermPtrEq> coeffs;
            BigInt c_acc(0);
            collect_bv_affine(a, BigInt(1), w, coeffs, c_acc);
            collect_bv_affine(b, bv_norm(BigInt(-1), w), w, coeffs, c_acc);
            auto it = coeffs.find(v);
            if (it == coeffs.end()) return false;
            for (const auto& [k, _] : coeffs) {
                if (k != v && contains_term(k, v)) return false;
            }
            BigInt inv;
            if (!bv_odd_inverse(it->second, w, inv)) return false;
            BigInt scale = bv_norm(-inv, w);
            coeffs.erase(it);
            for (auto& [_, c] : coeffs) c = bv_norm(c * scale, w);
            c_acc = bv_norm(c_acc * scale, w);
            diseq_others.push_back(build_bv_affine_term(th, w, coeffs, c_acc));
            continue;
        }

        bool a_has_v = contains_term(a, v);
        bool b_has_v = contains_term(b, v);
        if (a_has_v == b_has_v) return false;

        Term* v_side = a_has_v ? a : b;
        Term* other = a_has_v ? b : a;
        Term* offset = nullptr;
        bool zero_off = true;
        if (!extract_bv_unit_offset(th, v_side, v, w, offset, zero_off)) return false;

        // Canonicalize comparison with `v + offset` vs `other`.
        bool is_s = false;
        bool v_is_left = a_has_v;
        bool lt_dir = false; // true: left <(=) right; false: left >(=) right
        bool strict = false;

        if (nm == smtlib::BVULT)      { is_s = false; lt_dir = true;  strict = true;  }
        else if (nm == smtlib::BVULE) { is_s = false; lt_dir = true;  strict = false; }
        else if (nm == smtlib::BVUGT) { is_s = false; lt_dir = false; strict = true;  }
        else if (nm == smtlib::BVUGE) { is_s = false; lt_dir = false; strict = false; }
        else if (nm == smtlib::BVSLT) { is_s = true;  lt_dir = true;  strict = true;  }
        else if (nm == smtlib::BVSLE) { is_s = true;  lt_dir = true;  strict = false; }
        else if (nm == smtlib::BVSGT) { is_s = true;  lt_dir = false; strict = true;  }
        else if (nm == smtlib::BVSGE) { is_s = true;  lt_dir = false; strict = false; }
        else return false;

        if (neg) {
            lt_dir = !lt_dir;
            strict = !strict;
        }
        if (!v_is_left) lt_dir = !lt_dir;
        if (is_s) saw_signed = true;
        else saw_unsigned = true;
        if (!zero_off) saw_nonzero_offset = true;
        raw_specs.push_back(RawBound{is_s, !lt_dir, strict, offset, zero_off, other});
    }

    struct PlainBound {
        bool is_lower = false;
        bool is_strict = false;
        Term* bound = nullptr;
    };

    const bool pure_signed = saw_signed && !saw_unsigned && !saw_nonzero_offset;
    const bool use_signed = pure_signed;
    std::vector<PlainBound> specs;
    std::vector<Term*> guards;

    BigInt mod_w = BigInt::pow2(w);
    BigInt half_u = BigInt::pow2(w - 1);
    BigInt max_pos_u = half_u - BigInt(1);
    Term* half_t = th.bitvec_const(half_u, w);
    Term* max_pos_t = th.bitvec_const(max_pos_u, w);

    if (pure_signed || (!saw_signed && !saw_nonzero_offset)) {
        // Fast path: all bounds are plain `v <op> other` in one unified ordering (signed or unsigned).
        for (const RawBound& rb : raw_specs) {
            specs.push_back(PlainBound{rb.is_lower, rb.is_strict, rb.bound});
        }
    } else {
        // Unified unsigned reduction:
        //  1) Plain signed bounds (zero_offset && is_signed): condition on v's model sign bit so
        //     signed and unsigned orders coincide on that half-range.
        //  2) Affine-offset bounds (signed or unsigned): convert signed via `x <=_s y <=> x + 2^(w-1) <=_u y + 2^(w-1)`,
        //     then split each `v + c'` on its model wraparound status (`v <=_u ~c'` vs `v >_u ~c'`).
        bool added_sign_half = false;
        bool v_is_neg = (v_u >= half_u);

        auto ensure_sign_half = [&]() {
            if (added_sign_half) return;
            added_sign_half = true;
            if (v_is_neg) {
                specs.push_back(PlainBound{true, false, half_t});     // half_u <=_u v
            } else {
                specs.push_back(PlainBound{false, false, max_pos_t}); // v <=_u max_pos_u
            }
        };

        for (const RawBound& rb : raw_specs) {
            if (rb.zero_offset && !rb.is_signed) {
                specs.push_back(PlainBound{rb.is_lower, rb.is_strict, rb.bound});
                continue;
            }
            if (rb.zero_offset && rb.is_signed) {
                ensure_sign_half();
                Term* ov = meval.eval(rb.bound);
                if (!ov || !ov->is_constant() || !ov->as_const()->is_bitvec()) return false;
                BigInt o_u = bv_norm(ov->as_const()->as_bigint(), w);
                bool o_neg = (o_u >= half_u);
                if (!v_is_neg) {
                    // v in [0, MAX_POS]
                    if (rb.is_lower) {
                        if (o_neg) {
                            // other <_s 0 <=_s v holds automatically when other >=_u HALF
                            guards.push_back(simplify_mbp_term(th, mk_bv_bin(th, smtlib::BVUGE, rb.bound, half_t)));
                        } else {
                            guards.push_back(simplify_mbp_term(th, mk_bv_bin(th, smtlib::BVULE, rb.bound, max_pos_t)));
                            specs.push_back(PlainBound{true, rb.is_strict, rb.bound});
                        }
                    } else {
                        if (o_neg) return false; // Impossible in valid model
                        guards.push_back(simplify_mbp_term(th, mk_bv_bin(th, smtlib::BVULE, rb.bound, max_pos_t)));
                        specs.push_back(PlainBound{false, rb.is_strict, rb.bound});
                    }
                } else {
                    // v in [HALF, MAX_U] (negative)
                    if (rb.is_lower) {
                        if (!o_neg) return false; // Impossible in valid model
                        guards.push_back(simplify_mbp_term(th, mk_bv_bin(th, smtlib::BVUGE, rb.bound, half_t)));
                        specs.push_back(PlainBound{true, rb.is_strict, rb.bound});
                    } else {
                        if (!o_neg) {
                            // v <_s 0 <=_s other holds automatically when other <_u HALF
                            guards.push_back(simplify_mbp_term(th, mk_bv_bin(th, smtlib::BVULT, rb.bound, half_t)));
                        } else {
                            guards.push_back(simplify_mbp_term(th, mk_bv_bin(th, smtlib::BVUGE, rb.bound, half_t)));
                            specs.push_back(PlainBound{false, rb.is_strict, rb.bound});
                        }
                    }
                }
                continue;
            }

            // Nonzero affine offset: `v + c <op> b` (reduce signed to unsigned via +HALF).
            Term* c_term = rb.is_signed
                               ? simplify_mbp_term(th, mk_bv_bin(th, smtlib::BVADD, rb.offset, half_t))
                               : rb.offset;
            Term* b_term = rb.is_signed
                               ? simplify_mbp_term(th, mk_bv_bin(th, smtlib::BVADD, rb.bound, half_t))
                               : rb.bound;
            Term* cv = meval.eval(c_term);
            Term* bv = meval.eval(b_term);
            if (!cv || !cv->is_constant() || !cv->as_const()->is_bitvec()) return false;
            if (!bv || !bv->is_constant() || !bv->as_const()->is_bitvec()) return false;
            BigInt c_u = bv_norm(cv->as_const()->as_bigint(), w);
            BigInt b_u = bv_norm(bv->as_const()->as_bigint(), w);

            if (c_u.is_zero() && c_term->is_constant()) {
                specs.push_back(PlainBound{rb.is_lower, rb.is_strict, b_term});
                continue;
            }

            Term* not_c = simplify_mbp_term(th, mk_bv_un(th, smtlib::BVNOT, c_term));
            Term* b_sub_c = simplify_mbp_term(th, mk_bv_bin(th, smtlib::BVSUB, b_term, c_term));
            bool wraps = (v_u + c_u >= mod_w);

            if (!wraps) {
                // No unsigned overflow: v <=_u (~c), so (v + c) = v +_Z c in [c, 2^w - 1].
                specs.push_back(PlainBound{false, false, not_c}); // v <=_u ~c
                if (!rb.is_lower) {
                    // v + c <=_u b (or <_u b) -> requires c <=_u b and v <=_u (b - c) (or <_u)
                    if (c_u > b_u) return false;
                    guards.push_back(simplify_mbp_term(th, mk_bv_bin(th, smtlib::BVULE, c_term, b_term)));
                    specs.push_back(PlainBound{false, rb.is_strict, b_sub_c});
                } else {
                    // b <=_u v + c (or <_u v + c)
                    if (!rb.is_strict && b_u <= c_u) {
                        guards.push_back(simplify_mbp_term(th, mk_bv_bin(th, smtlib::BVULE, b_term, c_term)));
                    } else if (rb.is_strict && b_u < c_u) {
                        guards.push_back(simplify_mbp_term(th, mk_bv_bin(th, smtlib::BVULT, b_term, c_term)));
                    } else {
                        guards.push_back(simplify_mbp_term(th, mk_bv_bin(th, smtlib::BVULE, c_term, b_term)));
                        specs.push_back(PlainBound{true, rb.is_strict, b_sub_c});
                    }
                }
            } else {
                // Unsigned wraparound: v >_u (~c), so (v + c) = v -_Z (2^w - c) in [0, c - 1].
                specs.push_back(PlainBound{true, true, not_c}); // ~c <_u v
                if (!rb.is_lower) {
                    // v + c <=_u b (or <_u b)
                    if (b_u >= c_u) {
                        // Since v + c <_u c <=_u b, holds automatically!
                        guards.push_back(simplify_mbp_term(th, mk_bv_bin(th, smtlib::BVULE, c_term, b_term)));
                    } else {
                        guards.push_back(simplify_mbp_term(th, mk_bv_bin(th, smtlib::BVULT, b_term, c_term)));
                        specs.push_back(PlainBound{false, rb.is_strict, b_sub_c});
                    }
                } else {
                    // b <=_u v + c (or <_u v + c) -> requires b <_u c and (b - c) <=_u v (or <_u)
                    if (b_u >= c_u) return false;
                    guards.push_back(simplify_mbp_term(th, mk_bv_bin(th, smtlib::BVULT, b_term, c_term)));
                    specs.push_back(PlainBound{true, rb.is_strict, b_sub_c});
                }
            }
        }
    }

    auto ord_val = [&](const BigInt& u) -> BigInt {
        return use_signed ? bv_to_signed(u, w) : u;
    };
    BigInt v_ord = ord_val(v_u);

    // Split disequalities `v != other` into strict bounds using model ordering.
    for (Term* other : diseq_others) {
        Term* ov = meval.eval(other);
        if (!ov || !ov->is_constant() || !ov->as_const()->is_bitvec()) return false;
        BigInt o_ord = ord_val(bv_norm(ov->as_const()->as_bigint(), w));
        if (v_ord == o_ord) return false;
        if (v_ord > o_ord) {
            specs.push_back(PlainBound{true, true, other});  // other < v
        } else {
            specs.push_back(PlainBound{false, true, other}); // v < other
        }
    }

    // Tighten strict bounds to non-strict bounds with overflow/underflow guards.
    Term* one = th.bitvec_const(BigInt(1), w);
    BigInt min_u = use_signed ? half_u : BigInt(0);
    BigInt max_u = use_signed ? max_pos_u : (mod_w - BigInt(1));
    Term* min_t = th.bitvec_const(min_u, w);
    Term* max_t = th.bitvec_const(max_u, w);

    std::vector<std::pair<Term*, BigInt>> lbs, ubs;

    for (const PlainBound& sp : specs) {
        Term* bv = meval.eval(sp.bound);
        if (!bv || !bv->is_constant() || !bv->as_const()->is_bitvec()) return false;
        BigInt b_ord = ord_val(bv_norm(bv->as_const()->as_bigint(), w));
        if (sp.is_lower) {
            if (sp.is_strict) {
                guards.push_back(simplify_mbp_term(th, th.mk_not(th.mk_eq(sp.bound, max_t))));
                Term* tight = simplify_mbp_term(th, mk_bv_bin(th, smtlib::BVADD, sp.bound, one));
                lbs.emplace_back(tight, b_ord + BigInt(1));
            } else {
                lbs.emplace_back(sp.bound, b_ord);
            }
        } else {
            if (sp.is_strict) {
                guards.push_back(simplify_mbp_term(th, th.mk_not(th.mk_eq(sp.bound, min_t))));
                Term* tight = simplify_mbp_term(th, mk_bv_bin(th, smtlib::BVSUB, sp.bound, one));
                ubs.emplace_back(tight, b_ord - BigInt(1));
            } else {
                ubs.emplace_back(sp.bound, b_ord);
            }
        }
    }

    std::string_view le_op = use_signed ? smtlib::BVSLE : smtlib::BVULE;
    Term* witness = nullptr;
    if (!lbs.empty()) {
        size_t best = 0;
        for (size_t i = 1; i < lbs.size(); ++i) {
            if (lbs[i].second > lbs[best].second) best = i;
        }
        witness = lbs[best].first;
    } else if (!ubs.empty()) {
        size_t best = 0;
        for (size_t i = 1; i < ubs.size(); ++i) {
            if (ubs[i].second < ubs[best].second) best = i;
        }
        witness = ubs[best].first;
    }

    for (Term* g : guards) kept.push_back(g);
    if (witness) {
        for (const auto& [lb, _] : lbs) {
            if (lb != witness) kept.push_back(simplify_mbp_term(th, mk_bv_bin(th, le_op, lb, witness)));
        }
        for (const auto& [ub, _] : ubs) {
            if (ub != witness) kept.push_back(simplify_mbp_term(th, mk_bv_bin(th, le_op, witness, ub)));
        }
    }
    dedup_and_clean_lits(th, kept);
    lits.swap(kept);
    return true;
}

} // namespace

// ---------------------- project_bv_cube ----------------------

bool project_bv_cube(Theory& th,
                     const EvalFn& eval_fn,
                     const std::vector<Term*>& literals,
                     const std::vector<Term*>& elim_vars,
                     std::vector<Term*>& out_literals) {
    using namespace detail;
    out_literals.clear();
    MbpEval meval(th, eval_fn);
    std::vector<Term*> cur = literals;
    dedup_and_clean_lits(th, cur);

    std::deque<Term*> bv_queue;
    TermSet bv_elim_set;
    for (Term* v : elim_vars) {
        if (v && v->sort()->real_sort()->is_bitvec_sort() && bv_elim_set.insert(v).second) {
            bv_queue.push_back(v);
        }
    }
    if (bv_queue.empty()) {
        out_literals = std::move(cur);
        return true;
    }

    size_t steps = 0;
    constexpr size_t kMaxBvSteps = 256;

    while (!bv_queue.empty() && steps++ < kMaxBvSteps) {
        normalize_cube_for_elim(th, meval, cur, bv_elim_set);
        apply_exact_eq_substitutions(th, cur, bv_elim_set);

        Term* v = bv_queue.front();
        bv_queue.pop_front();
        if (!bv_elim_set.count(v)) continue;

        bool still_present = false;
        for (Term* l : cur) {
            if (contains_term(l, v)) { still_present = true; break; }
        }
        if (!still_present) {
            bv_elim_set.erase(v);
            continue;
        }

        // 1. Word-level equality inversion (affine BV equations OR single-occurrence invertible paths).
        bool eliminated = false;
        for (size_t i = 0; i < cur.size() && !eliminated; ++i) {
            bool neg = false;
            Term *lhs = nullptr, *rhs = nullptr;
            if (!parse_eq_lit(cur[i], neg, lhs, rhs) || neg) continue;
            if (!lhs->sort()->real_sort()->is_bitvec_sort()) continue;
            if (!contains_term(lhs, v) && !contains_term(rhs, v)) continue;

            uint32_t w = lhs->sort()->real_sort()->bitvec_width();

            // 1a. Try affine BV equation solver over bvadd/bvsub/bvneg/bvmul(const, _).
            if (w == v->sort()->real_sort()->bitvec_width()) {
                std::unordered_map<Term*, BigInt, TermPtrHash, TermPtrEq> coeffs;
                BigInt c_acc(0);
                collect_bv_affine(lhs, BigInt(1), w, coeffs, c_acc);
                collect_bv_affine(rhs, bv_norm(BigInt(-1), w), w, coeffs, c_acc);
                bool nested_v = false;
                for (const auto& [k, _] : coeffs) {
                    if (k != v && contains_term(k, v)) { nested_v = true; break; }
                }
                if (!nested_v) {
                    auto it = coeffs.find(v);
                    if (it == coeffs.end()) {
                        // v cancelled out completely! Replace equality with v-free affine equation.
                        Term* zero = th.bitvec_const(BigInt(0), w);
                        cur[i] = simplify_mbp_term(th, th.mk_eq(build_bv_affine_term(th, w, coeffs, c_acc), zero));
                        dedup_and_clean_lits(th, cur);
                        continue;
                    }
                    BigInt cv = it->second;
                    BigInt inv;
                    if (bv_odd_inverse(cv, w, inv)) {
                        // cv * v + rest = 0 => v = (-inv) * rest (mod 2^w)
                        BigInt scale = bv_norm(-inv, w);
                        coeffs.erase(it);
                        for (auto& [_, c] : coeffs) c = bv_norm(c * scale, w);
                        c_acc = bv_norm(c_acc * scale, w);
                        Term* v_rhs = build_bv_affine_term(th, w, coeffs, c_acc);
                        TermMap sub{{v, v_rhs}};
                        cur.erase(cur.begin() + static_cast<std::ptrdiff_t>(i));
                        for (Term*& l : cur) l = simplify_mbp_term(th, subst_ground_terms(th, l, sub));
                        bv_elim_set.erase(v);
                        dedup_and_clean_lits(th, cur);
                        eliminated = true;
                        break;
                    }
                    uint32_t k = 0;
                    BigInt odd;
                    if (bv_factor_pow2(cv, w, k, odd) && k > 0 && k < w) {
                        // Even coefficient: (2^k * odd) * v = -rest (mod 2^w)
                        uint32_t w_lo = w - k;
                        BigInt inv_lo;
                        Term* v_val = meval.eval(v);
                        if (bv_odd_inverse(odd, w_lo, inv_lo) &&
                            v_val && v_val->is_constant() && v_val->as_const()->is_bitvec()) {
                            coeffs.erase(it);
                            for (auto& [_, c] : coeffs) c = bv_norm(-c, w);
                            c_acc = bv_norm(-c_acc, w);
                            Term* target = build_bv_affine_term(th, w, coeffs, c_acc);
                            Term* low_cond = simplify_mbp_term(
                                th, th.mk_eq(mk_bv_extract(th, target, k - 1, 0),
                                             th.bitvec_const(BigInt(0), k)));
                            BigInt sval = v_val->as_const()->as_bigint();
                            BigInt hi_bits = bv_norm(sval >> w_lo, k);
                            Term* f_hi = th.create_fresh_term_variable("mbp_bv", th.get_bitvec_sort(k));
                            meval.set_fresh(f_hi, th.bitvec_const(hi_bits, k));
                            if (bv_elim_set.insert(f_hi).second) bv_queue.push_back(f_hi);
                            Term* tgt_hi = mk_bv_extract(th, target, w - 1, k);
                            Term* sub_lo = inv_lo.is_one()
                                               ? tgt_hi
                                               : mk_bv_bin(th, smtlib::BVMUL, th.bitvec_const(inv_lo, w_lo), tgt_hi);
                            Term* v_rhs = simplify_mbp_term(th, mk_bv_concat(th, f_hi, sub_lo));
                            TermMap sub{{v, v_rhs}};
                            cur.erase(cur.begin() + static_cast<std::ptrdiff_t>(i));
                            for (Term*& l : cur) l = simplify_mbp_term(th, subst_ground_terms(th, l, sub));
                            cur.push_back(low_cond);
                            bv_elim_set.erase(v);
                            dedup_and_clean_lits(th, cur);
                            eliminated = true;
                            break;
                        }
                    }
                }
            }

            // 1b. Single-occurrence word-level path inversion (bvnot, bvneg, bvadd, bvsub, bvxor,
            //     bvmul(odd_const), concat, extract, zero_extend, sign_extend, rotate_left/right).
            uint32_t cnt_l = count_occurrences(lhs, v);
            uint32_t cnt_r = count_occurrences(rhs, v);
            if ((cnt_l == 1 && cnt_r == 0) || (cnt_r == 1 && cnt_l == 0)) {
                Term* v_side = (cnt_l == 1) ? lhs : rhs;
                Term* o_side = (cnt_l == 1) ? rhs : lhs;
                Term* v_rhs = nullptr;
                std::vector<Term*> side_conds;
                std::deque<Term*> added_fresh;
                TermSet added_set;
                if (invert_bv_eq_for_var(th, meval, v_side, o_side, v, v_rhs, side_conds, added_fresh, added_set) &&
                    v_rhs && !contains_term(v_rhs, v)) {
                    for (Term* fv : added_fresh) {
                        if (bv_elim_set.insert(fv).second) bv_queue.push_back(fv);
                    }
                    TermMap sub{{v, v_rhs}};
                    cur.erase(cur.begin() + static_cast<std::ptrdiff_t>(i));
                    for (Term*& l : cur) l = simplify_mbp_term(th, subst_ground_terms(th, l, sub));
                    for (Term* sc : side_conds) {
                        cur.push_back(simplify_mbp_term(th, subst_ground_terms(th, sc, sub)));
                    }
                    bv_elim_set.erase(v);
                    dedup_and_clean_lits(th, cur);
                    eliminated = true;
                    break;
                }
            }
        }
        if (eliminated) continue;

        // 2. Pure unsigned or pure signed bound projection for `v`.
        if (try_project_bv_bounds(th, meval, cur, v)) {
            bv_elim_set.erase(v);
            continue;
        }

        // 3. Clean sound model-value fallback for nonlinear / bitwise / mixed-sign BV ops.
        Term* mv = meval.eval(v);
        if (!mv || !mv->is_constant() || !mv->as_const()->is_bitvec()) return false;
        TermMap sub{{v, mv}};
        for (Term*& l : cur) l = simplify_mbp_term(th, subst_ground_terms(th, l, sub));
        bv_elim_set.erase(v);
        dedup_and_clean_lits(th, cur);
    }

    if (!bv_queue.empty()) return false;
    for (Term* v : elim_vars) {
        if (!v || !v->sort()->real_sort()->is_bitvec_sort()) continue;
        for (Term* l : cur) {
            if (contains_term(l, v)) return false;
        }
    }

    dedup_and_clean_lits(th, cur);
    out_literals = std::move(cur);
    return true;
}

} // namespace helix::mbp

#include "theory/bv/bv_theory.hpp"
#include "theory/bv/bv_theory_internal.hpp"
#include "logic/smtlib_constants.hpp"
#include "logic/term_utils.hpp"
#include "theory/bv/bv_abstraction_lemmas.hpp"

#include <algorithm>
#include <cassert>
#include <functional>

namespace helix::bv {

using bv_detail::is_opaque_sort;
using bv_detail::unblasted_bv_const_val;

bool BvTheory::refine_model() {
    struct ModelQueryGuard {
        bool& flag;
        explicit ModelQueryGuard(bool& f) noexcept : flag(f) { flag = true; }
        ~ModelQueryGuard() noexcept { flag = false; }
    } mq_guard(in_model_query_);

    bool added = false;
    ++round_val_gen_;
    if (round_val_gen_ == 0) {
        round_val_cache_.clear();
        round_val_gen_ = 1;
    }
    const uint32_t rv_gen = round_val_gen_;
    std::vector<std::vector<AigLit>> pending_emit;

    // Canonical deduplicated theory-lemma emitter (drops tautologies & duplicate clauses).
    // Clauses are buffered and flushed to SAT at the end of refine_model() so the live SAT
    // model can be queried lazily via solver_->val() without snapshotting all max_var_ variables.
    auto emit = [&](const std::vector<AigLit>& lits) -> bool {
        std::vector<AigLit> canon;
        canon.reserve(lits.size());
        for (AigLit l : lits) {
            if (l == AIG_TRUE) return false;
            if (l == AIG_FALSE) continue;
            // Only skip if strictly assigned TRUE in the SAT model (never drop on unassigned/0!).
            if (enc_->value3(l) == 1) return false;
            canon.push_back(l);
        }
        std::sort(canon.begin(), canon.end());
        canon.erase(std::unique(canon.begin(), canon.end()), canon.end());
        for (size_t i = 0; i + 1 < canon.size(); ++i) {
            if (aig_->mk_not(canon[i]) == canon[i + 1]) return false;
        }
        if (!emitted_lemmas_.insert(canon).second) return false;
        pending_emit.push_back(std::move(canon));
        added = true;
        return true;
    };
    auto flush_pending = [&]() {
        if (pending_emit.empty() && deferred_fp_valid_lits_.empty()) return;
        sat_->release_model();
        for (const auto& cl : pending_emit) {
            // Theory lemmas are globally valid tautologies -> permanent (guard = 0)!
            enc_->assert_or(cl, 0);
        }
        pending_emit.clear();
        if (!deferred_fp_valid_lits_.empty()) {
            assert_deferred_fp_valid_lits();
        }
    };

    // 1. Union-find over opaque terms (Array and uninterpreted sorts) from TRUE equality vars
    std::vector<uint32_t> parent(opaque_terms_.size());
    for (uint32_t i = 0; i < parent.size(); ++i) parent[i] = i;
    std::vector<std::vector<std::pair<uint32_t, AigLit>>> eq_adj(opaque_terms_.size());
    auto ensure_op = [&](uint32_t id) {
        if (id >= parent.size()) {
            size_t old_n = parent.size();
            size_t new_n = static_cast<size_t>(id) + 1;
            parent.resize(new_n);
            for (size_t i = old_n; i < new_n; ++i) parent[i] = static_cast<uint32_t>(i);
            eq_adj.resize(new_n);
        }
    };
    auto uf_find = [&](uint32_t x) {
        ensure_op(x);
        while (parent[x] != x) { parent[x] = parent[parent[x]]; x = parent[x]; }
        return x;
    };
    for (const auto& pk : opaque_eq_list_) {
        AigLit el = opaque_eq_cache_.at(pk);
        if (el != AIG_TRUE && !enc_->value(el)) continue;
        uint32_t ia = opaque_id_.at(pk.a);
        uint32_t ib = opaque_id_.at(pk.b);
        uint32_t ra = uf_find(ia), rb = uf_find(ib);
        if (ra != rb) parent[ra] = rb;
        eq_adj[ia].push_back({ib, el});
        eq_adj[ib].push_back({ia, el});
    }
    // Native active opaque ITE edges (no artificial `ite = branch` equality variables needed).
    for (const auto& ie : ite_opaque_apps_) {
        bool cv = enc_->value(ie.cond);
        Term* target = cv ? ie.then_term : ie.else_term;
        AigLit edge_lit = cv ? ie.cond : aig_->mk_not(ie.cond);
        uint32_t ia = opaque_id_.at(ie.ite_term);
        uint32_t ib = opaque_id_.at(target);
        uint32_t ra = uf_find(ia), rb = uf_find(ib);
        if (ra != rb) parent[ra] = rb;
        eq_adj[ia].push_back({ib, edge_lit});
        eq_adj[ib].push_back({ia, edge_lit});
    }
    auto explain_opaque_eq = [&](Term* a, Term* b, std::vector<AigLit>& out_neg_reasons) {
        if (a == b) return;
        uint32_t src = opaque_id_.at(a), dst = opaque_id_.at(b);
        ensure_op(std::max(src, dst));
        const size_t n_op_cur = parent.size();
        std::vector<int32_t> prev_node(n_op_cur, -1);
        std::vector<AigLit> prev_lit(n_op_cur, AIG_NULL);
        std::vector<uint32_t> q{src};
        prev_node[src] = static_cast<int32_t>(src);
        for (size_t qi = 0; qi < q.size(); ++qi) {
            uint32_t u = q[qi];
            if (u == dst) break;
            for (const auto& [v, lit] : eq_adj[u]) {
                if (prev_node[v] != -1) continue;
                prev_node[v] = static_cast<int32_t>(u);
                prev_lit[v] = lit;
                q.push_back(v);
            }
        }
        uint32_t cur = dst;
        while (cur != src && prev_node[cur] != -1) {
            if (prev_lit[cur] != AIG_TRUE && prev_lit[cur] != AIG_NULL) {
                out_neg_reasons.push_back(aig_->mk_not(prev_lit[cur]));
            }
            cur = static_cast<uint32_t>(prev_node[cur]);
        }
    };
    auto opaque_equal = [&](Term* a, Term* b) {
        if (a == b) return true;
        auto ia = opaque_id_.find(a);
        auto ib = opaque_id_.find(b);
        if (ia == opaque_id_.end() || ib == opaque_id_.end()) return false;
        return uf_find(ia->second) == uf_find(ib->second);
    };
    auto get_val_key = [&](Term* p) -> const BvValKey& {
        auto [it, ins] = round_val_cache_.try_emplace(p, 0u, BvValKey{});
        if (!ins && it->second.first == rv_gen) return it->second.second;
        Sort* rs = p->sort()->real_sort();
        auto is_uninterp_const = [](Term* x) noexcept {
            return x->is_application() && x->as_app()->num_params() == 0 &&
                   x->as_app()->function()->is_uninterpreted();
        };
        BvValKey k;
        if (rs->is_bool_sort()) {
            if (p == th_.true_term()) k = BvValKey::make_bool(true);
            else if (p == th_.false_term()) k = BvValKey::make_bool(false);
            else if (auto bit = bool_cache_.find(p); bit != bool_cache_.end()) {
                k = BvValKey::make_bool(enc_->value(bit->second));
            } else if (is_uninterp_const(p)) {
                k = BvValKey::make_bool(false);
            } else {
                LetEnv empty;
                k = BvValKey::make_bool(enc_->value(encode_bool(p, empty)));
            }
        } else if (rs->is_bitvec_sort()) {
            Term* q = bv_merge_.find(p);
            if (!q) q = p;
            if (q->is_constant()) {
                k = BvValKey::make_bv(FastBv::from_bigint(q->as_const()->rational().numerator(), rs->bitvec_width()));
            } else if (auto bit = bv_cache_.find(q); bit != bv_cache_.end()) {
                k = BvValKey::make_bv(bb_->eval_fast_bv(bit->second, *enc_));
            } else if (is_uninterp_const(q)) {
                // Unconstrained 0-arity BV symbol not yet bit-blasted uses a deterministic distinct
                // default (matching eval_uf) so deferred store indices avoid colliding with 0 / ~0.
                uint32_t w = rs->bitvec_width();
                uint64_t dv = unblasted_bv_const_val(q->as_app()->function(), w);
                k = BvValKey::make_bv(FastBv::from_u64(dv, w));
            } else {
                LetEnv empty;
                k = BvValKey::make_bv(bb_->eval_fast_bv(encode_bv(q, empty), *enc_));
            }
        } else if (rs->is_rm_sort()) {
            fp::RoundingMode rm_c;
            if (Theory::is_rm_const(p, &rm_c)) {
                k = BvValKey::make_rm(static_cast<uint64_t>(rm_c));
            } else {
                Term* rv = eval_rm_from_sat(p);
                fp::RoundingMode rm_v = fp::RoundingMode::RNE;
                Theory::is_rm_const(rv, &rm_v);
                k = BvValKey::make_rm(static_cast<uint64_t>(rm_v));
            }
        } else if (rs->is_fp_sort()) {
            uint32_t fw = rs->fp_ieee_bv_width();
            if (p->is_constant()) {
                k = BvValKey::make_fp(FastBv::from_bigint(p->as_const()->as_bigint(), fw));
            } else {
                Term* fv = eval_fp_from_sat(p);
                k = BvValKey::make_fp(FastBv::from_bigint(fv->as_const()->as_bigint(), fw));
            }
        } else {
            k = BvValKey::make_opaque(uf_find(opaque_id_.at(p)));
        }
        it->second.first = rv_gen;
        it->second.second = std::move(k);
        return it->second.second;
    };
    auto term_equal_now = [&](Term* a, Term* b) -> bool {
        if (a == b) return true;
        return get_val_key(a) == get_val_key(b);
    };
    auto add_neq_reason = [&](Term* a, Term* b, std::vector<AigLit>& cl) {
        if (a == b) return;
        if (is_opaque_sort(a->sort())) explain_opaque_eq(a, b, cl);
        else cl.push_back(mk_term_neq_encoded(a, b));
    };

    // 2. Transitivity of opaque equality variables (active ITE edges are already in eq_adj).
    for (const auto& pk : opaque_eq_list_) {
        AigLit el = opaque_eq_cache_.at(pk);
        if (enc_->value(el)) continue;
        if (opaque_equal(pk.a, pk.b)) {
            std::vector<AigLit> cl;
            explain_opaque_eq(pk.a, pk.b, cl);
            cl.push_back(el);
            emit(cl);
        }
    }

    // 4. Tight lemmas-on-demand checks via standalone BvFunSolver & BvArraySolver
    BvRefinementCtx ctx;
    ctx.check_timeout = [this]() { check_timeout(); };
    ctx.emit = emit;
    ctx.opaque_rep = [&](Term* t) { return uf_find(opaque_id_.at(t)); };
    ctx.opaque_equal = opaque_equal;
    ctx.term_equal_now = term_equal_now;
    ctx.val_key = get_val_key;
    ctx.explain_opaque_eq = explain_opaque_eq;
    ctx.add_neq_reason = add_neq_reason;
    ctx.mk_term_eq_encoded = [this](Term* a, Term* b) { return mk_term_eq_encoded(a, b); };
    ctx.mk_term_neq_encoded = [this](Term* a, Term* b) { return mk_term_neq_encoded(a, b); };
    ctx.get_or_create_select_term = [this](Term* a, Term* i) { return get_or_create_select_term(a, i); };
    ctx.opaque_eq_list = [this]() -> const std::vector<TermPairKey>& { return opaque_eq_list_; };
    ctx.opaque_eq_lit = [this](const TermPairKey& pk) { return opaque_eq_cache_.at(pk); };
    ctx.sat_value = [this](AigLit l) { return enc_->value(l); };
    ctx.opaque_terms = [this]() -> const std::vector<Term*>& { return opaque_terms_; };
    ctx.fresh_witness = [this](Sort* s, std::string_view prefix) {
        FunctionSymbol* df = th_.get_or_create_fresh_aux_fun(
            std::string(prefix) + std::to_string(fresh_ctr_++), {}, s);
        return th_.term(df);
    };
    ctx.mk_bv_const = [this](const BigInt& v, uint32_t w) { return mk_bv_const(v, w); };
    ctx.mk_finite_val = [this](uint64_t idx, Sort* s) { return make_nth_finite_val(idx, s); };
    ctx.instantiate_lambda = [this](Term* body, TermVariable* var, Term* idx_t) -> Term* {
        std::unordered_map<TermVariable*, Term*> vmap;
        vmap.emplace(var, idx_t);
        Term* sub = substitute_term(th_, body, vmap);
        Term* rw = rewriter_.rewrite(sub, subst_map_, term_req_);
        Sort* es = rw->sort()->real_sort();
        LetEnv empty;
        if (es->is_bool_sort()) (void)encode_bool(rw, empty);
        else if (es->is_bitvec_sort()) (void)encode_bv(rw, empty);
        else if (es->is_fp_sort()) encode_fp_term(rw, empty);
        else if (es->is_rm_sort()) encode_rm_term(rw, empty);
        else rw = canonicalize_opaque(rw, empty);
        return rw;
    };
    ctx.eval_term = [this](Term* t) { LetEnv empty; return eval_term_rec(t, empty); };
    ctx.mark_added = [&]() { added = true; };

    fun_solver_.check(ctx);
    array_solver_.check(ctx);
    if (added || !deferred_fp_valid_lits_.empty()) {
        flush_pending();
        return true;
    }
    bool lazy_added = refine_lazy_bv_ops(emit);
    bool had_deferred = !deferred_fp_valid_lits_.empty();
    flush_pending();
    return lazy_added || had_deferred;
}

namespace {

bool try_const_bits(const Bits& bits, BigInt& out) {
    for (AigLit l : bits) {
        if (!aig_is_const(l)) return false;
    }
    BigInt v(0);
    for (size_t i = bits.size(); i > 0; --i) {
        v = v << 1;
        if (bits[i - 1] == AIG_TRUE) v += BigInt(1);
    }
    out = std::move(v);
    return true;
}

bool is_exact_pow2(const BigInt& v, uint32_t w, uint32_t& out_k) {
    if (v.is_zero()) return false;
    size_t bl = v.bit_length();
    if (bl == 0 || bl > w) return false;
    uint32_t k = static_cast<uint32_t>(bl - 1);
    if (v == BigInt::pow2(k)) {
        out_k = k;
        return true;
    }
    return false;
}

Bits shl_const_bits(const Bits& a, uint32_t k) {
    size_t w = a.size();
    Bits res(w, AIG_FALSE);
    for (size_t i = k; i < w; ++i) res[i] = a[i - k];
    return res;
}

Bits lshr_const_bits(const Bits& a, uint32_t k) {
    size_t w = a.size();
    Bits res(w, AIG_FALSE);
    for (size_t i = k; i < w; ++i) res[i - k] = a[i];
    return res;
}

Bits low_mask_bits(const Bits& a, uint32_t k) {
    size_t w = a.size();
    Bits res(w, AIG_FALSE);
    size_t lim = std::min<size_t>(k, w);
    for (size_t i = 0; i < lim; ++i) res[i] = a[i];
    return res;
}

BigInt eval_exact_lazy_op(uint8_t op_raw, uint32_t w, const BigInt& va, const BigInt& vb) {
    BigInt mod = BigInt::pow2(w);
    BigInt half = BigInt::pow2(w - 1);
    switch (op_raw) {
        case 0: // MUL
            return BigInt::smt_mod(va * vb, mod);
        case 1: // UDIV
            return vb.is_zero() ? (mod - BigInt(1)) : BigInt::smt_div(va, vb);
        case 2: // UREM
            return vb.is_zero() ? va : BigInt::smt_mod(va, vb);
        case 3: { // SDIV
            bool sa = va >= half, sb = vb >= half;
            BigInt aa = sa ? (mod - va) : va;
            BigInt ab = sb ? (mod - vb) : vb;
            BigInt u = ab.is_zero() ? (mod - BigInt(1)) : BigInt::smt_div(aa, ab);
            return BigInt::smt_mod(sa == sb ? u : (mod - u), mod);
        }
        case 4: { // SREM
            bool sa = va >= half, sb = vb >= half;
            BigInt aa = sa ? (mod - va) : va;
            BigInt ab = sb ? (mod - vb) : vb;
            BigInt u = ab.is_zero() ? aa : BigInt::smt_mod(aa, ab);
            return BigInt::smt_mod(sa ? (mod - u) : u, mod);
        }
        case 5: { // SMOD
            bool sa = va >= half, sb = vb >= half;
            BigInt aa = sa ? (mod - va) : va;
            BigInt ab = sb ? (mod - vb) : vb;
            BigInt u = ab.is_zero() ? aa : BigInt::smt_mod(aa, ab);
            if (u.is_zero()) return BigInt(0);
            if (!sa && !sb) return u;
            if (sa && !sb) return BigInt::smt_mod((mod - u) + vb, mod);
            if (!sa && sb) return BigInt::smt_mod(u + vb, mod);
            return BigInt::smt_mod(mod - u, mod);
        }
        case 6: // UMULO
            return (va * vb >= mod) ? BigInt(1) : BigInt(0);
        default: { // SMULO
            BigInt sa = (va >= half) ? (va - mod) : va;
            BigInt sb = (vb >= half) ? (vb - mod) : vb;
            BigInt prod = sa * sb;
            return (prod >= half || prod < -half) ? BigInt(1) : BigInt(0);
        }
    }
}

} // namespace

Bits BvTheory::encode_lazy_bv_op(LazyBvOp op, uint32_t w, Bits a_bits, Bits b_bits) {
    if ((op == LazyBvOp::MUL || op == LazyBvOp::UMULO || op == LazyBvOp::SMULO) && a_bits > b_bits) {
        std::swap(a_bits, b_bits);
    }

    BigInt ca, cb;
    bool a_is_c = try_const_bits(a_bits, ca);
    bool b_is_c = try_const_bits(b_bits, cb);
    if (a_is_c && b_is_c) {
        uint32_t ow = (op == LazyBvOp::UMULO || op == LazyBvOp::SMULO) ? 1u : w;
        return bb_->bv_const(eval_exact_lazy_op(static_cast<uint8_t>(op), w, ca, cb), ow);
    }

    BigInt mod = BigInt::pow2(w);
    BigInt ones = mod - BigInt(1);
    BigInt half = BigInt::pow2(w - 1);
    uint32_t pk = 0;
    if (op == LazyBvOp::UMULO) {
        if ((a_is_c && (ca.is_zero() || ca.is_one())) ||
            (b_is_c && (cb.is_zero() || cb.is_one()))) {
            return Bits(1, AIG_FALSE);
        }
    } else if (op == LazyBvOp::SMULO) {
        if ((a_is_c && (ca.is_zero() || ca.is_one())) ||
            (b_is_c && (cb.is_zero() || cb.is_one()))) {
            return Bits(1, AIG_FALSE);
        }
        if (a_is_c && ca == ones) return Bits(1, bb_->bv_eq(b_bits, bb_->bv_const(half, w)));
        if (b_is_c && cb == ones) return Bits(1, bb_->bv_eq(a_bits, bb_->bv_const(half, w)));
    } else if (op == LazyBvOp::MUL) {
        if (a_is_c) {
            if (ca.is_zero()) return Bits(w, AIG_FALSE);
            if (ca.is_one()) return b_bits;
            if (ca == ones) return bb_->bv_neg(b_bits);
            if (is_exact_pow2(ca, w, pk)) return shl_const_bits(b_bits, pk);
            if (w <= 128) return bb_->bv_mul(a_bits, b_bits);
        }
        if (b_is_c) {
            if (cb.is_zero()) return Bits(w, AIG_FALSE);
            if (cb.is_one()) return a_bits;
            if (cb == ones) return bb_->bv_neg(a_bits);
            if (is_exact_pow2(cb, w, pk)) return shl_const_bits(a_bits, pk);
            if (w <= 128) return bb_->bv_mul(a_bits, b_bits);
        }
    } else if (op == LazyBvOp::UDIV) {
        if (b_is_c) {
            if (cb.is_zero()) return Bits(w, AIG_TRUE);
            if (cb.is_one()) return a_bits;
            if (is_exact_pow2(cb, w, pk)) return lshr_const_bits(a_bits, pk);
        }
        if (a_is_c && ca.is_zero()) {
            return bb_->bv_ite(bb_->bv_eq(b_bits, Bits(w, AIG_FALSE)),
                               Bits(w, AIG_TRUE), Bits(w, AIG_FALSE));
        }
        if (a_bits == b_bits) {
            return bb_->bv_ite(bb_->bv_eq(a_bits, Bits(w, AIG_FALSE)),
                               Bits(w, AIG_TRUE), bb_->bv_const(BigInt(1), w));
        }
    } else if (op == LazyBvOp::UREM) {
        if (b_is_c) {
            if (cb.is_zero()) return a_bits;
            if (cb.is_one()) return Bits(w, AIG_FALSE);
            if (is_exact_pow2(cb, w, pk)) return low_mask_bits(a_bits, pk);
        }
        if (a_bits == b_bits || (a_is_c && ca.is_zero())) return Bits(w, AIG_FALSE);
    } else if (op == LazyBvOp::SDIV) {
        if (b_is_c) {
            if (cb.is_zero()) {
                return bb_->bv_ite(a_bits.back(), bb_->bv_const(BigInt(1), w), Bits(w, AIG_TRUE));
            }
            if (cb.is_one()) return a_bits;
            if (cb == ones) return bb_->bv_neg(a_bits);
        }
        if (a_bits == b_bits) {
            return bb_->bv_ite(bb_->bv_eq(a_bits, Bits(w, AIG_FALSE)),
                               Bits(w, AIG_TRUE), bb_->bv_const(BigInt(1), w));
        }
    } else { // SREM / SMOD
        if (b_is_c) {
            if (cb.is_zero()) return a_bits;
            if (cb.is_one() || cb == ones) return Bits(w, AIG_FALSE);
        }
        if (a_bits == b_bits || (a_is_c && ca.is_zero())) return Bits(w, AIG_FALSE);
    }

    LazyBvOpKey key{op, w, a_bits, b_bits};
    if (auto it = lazy_bv_op_map_.find(key); it != lazy_bv_op_map_.end()) {
        return lazy_bv_ops_[it->second].out_bits;
    }
    uint32_t ow = (op == LazyBvOp::UMULO || op == LazyBvOp::SMULO) ? 1u : w;
    Bits out_bits = bb_->bv_var(ow);
    size_t idx = lazy_bv_ops_.size();
    lazy_bv_ops_.push_back({op, w, std::move(a_bits), std::move(b_bits), out_bits});
    lazy_bv_op_map_.emplace(std::move(key), idx);
    return out_bits;
}

Bits BvTheory::blast_lazy_bv_op(const LazyBvOpEntry& e) {
    check_timeout();
    // Fold level-0 permanently fixed SAT literals into constants before building wide
    // multiplier/divider circuits (disabled in LRAT mode to keep original clauses self-contained).
    auto fold_fixed = [&](const Bits& bs) -> Bits {
        if (lrat_mode_ || sat_lrat_active_ || !sat_ || !enc_) return bs;
        Bits out = bs;
        for (AigLit& l : out) {
            if (aig_is_const(l)) continue;
            int32_t sl = enc_->encoded_sat_lit(l);
            if (sl == 0) continue;
            int fx = sat_->fixed(sl);
            if (fx > 0) l = AIG_TRUE;
            else if (fx < 0) l = AIG_FALSE;
        }
        return out;
    };
    Bits fa = fold_fixed(e.a_bits);
    Bits fb = fold_fixed(e.b_bits);
    uint32_t w = e.width;

    BigInt ca, cb;
    bool a_is_c = try_const_bits(fa, ca);
    bool b_is_c = try_const_bits(fb, cb);
    if (a_is_c && b_is_c) {
        uint32_t ow = (e.op == LazyBvOp::UMULO || e.op == LazyBvOp::SMULO) ? 1u : w;
        return bb_->bv_const(eval_exact_lazy_op(static_cast<uint8_t>(e.op), w, ca, cb), ow);
    }
    BigInt mod = BigInt::pow2(w);
    BigInt ones = mod - BigInt(1);
    BigInt half = BigInt::pow2(w - 1);
    uint32_t pk = 0;

    if (e.op == LazyBvOp::MUL) {
        if (a_is_c) {
            if (ca.is_zero()) return Bits(w, AIG_FALSE);
            if (ca.is_one()) return fb;
            if (ca == ones) return bb_->bv_neg(fb);
            if (is_exact_pow2(ca, w, pk)) return shl_const_bits(fb, pk);
        }
        if (b_is_c) {
            if (cb.is_zero()) return Bits(w, AIG_FALSE);
            if (cb.is_one()) return fa;
            if (cb == ones) return bb_->bv_neg(fa);
            if (is_exact_pow2(cb, w, pk)) return shl_const_bits(fa, pk);
        }
        if (fa == fb) return bb_->bv_mul_square(fa);
        return bb_->bv_mul(fa, fb);
    }
    if (e.op == LazyBvOp::UMULO) {
        if ((a_is_c && (ca.is_zero() || ca.is_one())) ||
            (b_is_c && (cb.is_zero() || cb.is_one()))) {
            return Bits(1, AIG_FALSE);
        }
        return Bits(1, bb_->bv_umulo(fa, fb));
    }
    if (e.op == LazyBvOp::SMULO) {
        if ((a_is_c && (ca.is_zero() || ca.is_one())) ||
            (b_is_c && (cb.is_zero() || cb.is_one()))) {
            return Bits(1, AIG_FALSE);
        }
        if (a_is_c && ca == ones) return Bits(1, bb_->bv_eq(fb, bb_->bv_const(half, w)));
        if (b_is_c && cb == ones) return Bits(1, bb_->bv_eq(fa, bb_->bv_const(half, w)));
        return Bits(1, bb_->bv_smulo(fa, fb));
    }
    if (e.op == LazyBvOp::UDIV || e.op == LazyBvOp::UREM) {
        if (e.op == LazyBvOp::UDIV) {
            if (b_is_c) {
                if (cb.is_zero()) return Bits(w, AIG_TRUE);
                if (cb.is_one()) return fa;
                if (is_exact_pow2(cb, w, pk)) return lshr_const_bits(fa, pk);
            }
            if (a_is_c && ca.is_zero()) {
                return bb_->bv_ite(bb_->bv_eq(fb, Bits(w, AIG_FALSE)),
                                   Bits(w, AIG_TRUE), Bits(w, AIG_FALSE));
            }
            if (fa == fb) {
                return bb_->bv_ite(bb_->bv_eq(fa, Bits(w, AIG_FALSE)),
                                   Bits(w, AIG_TRUE), bb_->bv_const(BigInt(1), w));
            }
        } else {
            if (b_is_c) {
                if (cb.is_zero()) return fa;
                if (cb.is_one()) return Bits(w, AIG_FALSE);
                if (is_exact_pow2(cb, w, pk)) return low_mask_bits(fa, pk);
            }
            if (fa == fb || (a_is_c && ca.is_zero())) return Bits(w, AIG_FALSE);
        }
        BitsPairKey orig_pk{e.a_bits, e.b_bits};
        auto it = lazy_udiv_rem_bits_.find(orig_pk);
        if (it == lazy_udiv_rem_bits_.end()) {
            BitsPairKey bpk{fa, fb};
            it = lazy_udiv_rem_bits_.find(bpk);
            if (it == lazy_udiv_rem_bits_.end()) {
                Bits q, r;
                bb_->bv_udiv_urem(fa, fb, q, r);
                auto val = std::make_pair(std::move(q), std::move(r));
                if (fa != e.a_bits || fb != e.b_bits) {
                    lazy_udiv_rem_bits_.emplace(std::move(orig_pk), val);
                }
                it = lazy_udiv_rem_bits_.emplace(std::move(bpk), std::move(val)).first;
            }
        }
        return (e.op == LazyBvOp::UDIV) ? it->second.first : it->second.second;
    }
    if (e.op == LazyBvOp::SDIV) {
        if (b_is_c) {
            if (cb.is_zero()) {
                return bb_->bv_ite(fa.back(), bb_->bv_const(BigInt(1), w), Bits(w, AIG_TRUE));
            }
            if (cb.is_one()) return fa;
            if (cb == ones) return bb_->bv_neg(fa);
        }
        if (fa == fb) {
            return bb_->bv_ite(bb_->bv_eq(fa, Bits(w, AIG_FALSE)),
                               Bits(w, AIG_TRUE), bb_->bv_const(BigInt(1), w));
        }
    } else {
        if (b_is_c) {
            if (cb.is_zero()) return fa;
            if (cb.is_one() || cb == ones) return Bits(w, AIG_FALSE);
        }
        if (fa == fb || (a_is_c && ca.is_zero())) return Bits(w, AIG_FALSE);
    }
    BitsPairKey orig_pk{e.a_bits, e.b_bits};
    auto it = lazy_sdiv_rem_bits_.find(orig_pk);
    if (it == lazy_sdiv_rem_bits_.end()) {
        BitsPairKey bpk{fa, fb};
        it = lazy_sdiv_rem_bits_.find(bpk);
        if (it == lazy_sdiv_rem_bits_.end()) {
            AigLit sa = fa.back(), sb = fb.back();
            Bits abs_a = bb_->bv_ite(sa, bb_->bv_neg(fa), fa);
            Bits abs_b = bb_->bv_ite(sb, bb_->bv_neg(fb), fb);
            SignedDivCacheEntry se;
            se.sa = sa;
            se.sb = sb;
            bb_->bv_udiv_urem(abs_a, abs_b, se.uq, se.ur);
            if (fa != e.a_bits || fb != e.b_bits) {
                lazy_sdiv_rem_bits_.emplace(std::move(orig_pk), se);
            }
            it = lazy_sdiv_rem_bits_.emplace(std::move(bpk), std::move(se)).first;
        }
    }
    const SignedDivCacheEntry& se = it->second;
    if (e.op == LazyBvOp::SDIV) {
        return bb_->bv_ite(aig_->mk_iff(se.sa, se.sb), se.uq, bb_->bv_neg(se.uq));
    }
    if (e.op == LazyBvOp::SREM) {
        return bb_->bv_ite(se.sa, bb_->bv_neg(se.ur), se.ur);
    }
    Bits r2 = bb_->bv_ite(se.sa, bb_->bv_neg(se.ur), se.ur);
    Bits zero(w, AIG_FALSE);
    AigLit keep_r2 = aig_->mk_or(aig_->mk_iff(se.sa, se.sb), bb_->bv_eq(se.ur, zero));
    if (keep_r2 == AIG_TRUE) return r2;
    return bb_->bv_ite(keep_r2, r2, bb_->bv_add(r2, fb));
}

bool BvTheory::refine_lazy_bv_ops(const std::function<bool(const std::vector<AigLit>&)>& emit) {
    if (lazy_bv_ops_.empty()) return false;
    struct Violated {
        size_t idx;
        BigInt va;
        BigInt vb;
        BigInt vo;
        BigInt target;
    };
    std::vector<Violated> violated;
    for (size_t i = 0; i < lazy_bv_ops_.size(); ++i) {
        const auto& e = lazy_bv_ops_[i];
        if (e.blasted) continue;
        check_timeout();
        BigInt va = bb_->eval_bits(e.a_bits, *enc_);
        BigInt vb = bb_->eval_bits(e.b_bits, *enc_);
        BigInt vo = bb_->eval_bits(e.out_bits, *enc_);
        BigInt target = eval_exact_lazy_op(static_cast<uint8_t>(e.op), e.width, va, vb);
        if (vo != target) {
            violated.push_back({i, std::move(va), std::move(vb), std::move(vo), std::move(target)});
        }
    }
    if (violated.empty()) return false;

    enum class Tier2Kind : uint8_t { ValueInst, BlastMulSquare, BlastFull };
    struct Tier2Item {
        size_t vpos;
        Tier2Kind kind;
    };
    std::vector<Tier2Item> tier2_buf;
    tier2_buf.reserve(violated.size());

    bool tier1_added = false;
    auto mk_or_all = [&](const std::vector<AigLit>& lits) -> AigLit {
        AigLit acc = AIG_FALSE;
        for (AigLit l : lits) acc = aig_->mk_or(acc, l);
        return acc;
    };

    // Tier 1 (Bitwuzla-style): for each violated op, emit at most ONE violated word-level
    // abstraction lemma in priority order (POW2 -> NEG_POW2 -> MUL3_IC -> MUL4_ODD -> MUL5..19,
    // UDIV1_POW2 -> UDIV2..5 -> UDIV6..36, UREM1_POW2 -> UREM2..6 -> UREM8..15).
    // If no word-level lemma is violated for an op, queue its Tier-2 action (VALUE / MUL_SQUARE /
    // BITBLAST) into tier2_buf, which is flushed in batch only when Tier 1 emits nothing.
    constexpr uint8_t kMaxCheapRounds = 16;
    for (size_t vi = 0; vi < violated.size(); ++vi) {
        const auto& v = violated[vi];
        auto& e = lazy_bv_ops_[v.idx];
        uint32_t w = e.width;
        BigInt mod = BigInt::pow2(w);
        BigInt ones = mod - BigInt(1);
        BigInt half = BigInt::pow2(w - 1);
        Bits zero(w, AIG_FALSE);
        Bits all1(w, AIG_TRUE);
        uint32_t pk = 0;
        bool op_added = false;

        auto emit_op = [&](const std::vector<AigLit>& cl) -> bool {
            if (emit(cl)) {
                tier1_added = true;
                op_added = true;
                return true;
            }
            return false;
        };
        auto try_core_op = [&](unsigned bit, bool cond, auto&& build_clause) -> bool {
            if (op_added || !cond) return false;
            uint32_t mask_bit = 1u << bit;
            if (e.core_lemma_mask & mask_bit) return false;
            e.core_lemma_mask |= mask_bit;
            return emit_op(build_clause());
        };
        auto bv_neg_val = [&](const BigInt& x) -> BigInt {
            return x.is_zero() ? BigInt(0) : (mod - x);
        };
        auto is_exact_neg_pow2 = [&](const BigInt& x, uint32_t& out_k) -> bool {
            if (x.is_zero() || x == half) return false;
            return is_exact_pow2(mod - x, w, out_k);
        };

        if (e.op == LazyBvOp::MUL) {
            // Fast 0-factor guards (O(w))
            try_core_op(0, v.va.is_zero(), [&]() {
                return std::vector<AigLit>{aig_->mk_not(bb_->bv_eq(e.a_bits, zero)), bb_->bv_eq(e.out_bits, zero)};
            });
            try_core_op(1, v.vb.is_zero(), [&]() {
                return std::vector<AigLit>{aig_->mk_not(bb_->bv_eq(e.b_bits, zero)), bb_->bv_eq(e.out_bits, zero)};
            });
            // MUL1_POW2: (a == 2^k) => (out == b << k)  [includes k == 0, i.e., a == 1 => out == b]
            if (!op_added && is_exact_pow2(v.va, w, pk)) {
                emit_op({aig_->mk_not(bb_->bv_eq(e.a_bits, bb_->bv_const(v.va, w))),
                         bb_->bv_eq(e.out_bits, pk == 0 ? e.b_bits : shl_const_bits(e.b_bits, pk))});
            }
            if (!op_added && is_exact_pow2(v.vb, w, pk)) {
                emit_op({aig_->mk_not(bb_->bv_eq(e.b_bits, bb_->bv_const(v.vb, w))),
                         bb_->bv_eq(e.out_bits, pk == 0 ? e.a_bits : shl_const_bits(e.a_bits, pk))});
            }
            // MUL2_NEG_POW2: (a == -2^k) => (out == (-b) << k)  [includes k == 0, i.e., a == ~0 => out == -b]
            if (!op_added && is_exact_neg_pow2(v.va, pk)) {
                Bits nb = bb_->bv_neg(e.b_bits);
                emit_op({aig_->mk_not(bb_->bv_eq(e.a_bits, bb_->bv_const(v.va, w))),
                         bb_->bv_eq(e.out_bits, pk == 0 ? nb : shl_const_bits(nb, pk))});
            }
            if (!op_added && is_exact_neg_pow2(v.vb, pk)) {
                Bits na = bb_->bv_neg(e.a_bits);
                emit_op({aig_->mk_not(bb_->bv_eq(e.b_bits, bb_->bv_const(v.vb, w))),
                         bb_->bv_eq(e.out_bits, pk == 0 ? na : shl_const_bits(na, pk))});
            }
            // MUL3_IC: (= (bvand (bvor (bvneg b) b) out) out)  [both directions]
            try_core_op(2, ((bv_neg_val(v.vb) | v.vb) & v.vo) != v.vo, [&]() {
                return std::vector<AigLit>{
                    bb_->bv_eq(bb_->bv_and(bb_->bv_or(bb_->bv_neg(e.b_bits), e.b_bits), e.out_bits), e.out_bits)};
            });
            if (e.a_bits != e.b_bits) {
                try_core_op(3, ((bv_neg_val(v.va) | v.va) & v.vo) != v.vo, [&]() {
                    return std::vector<AigLit>{
                        bb_->bv_eq(bb_->bv_and(bb_->bv_or(bb_->bv_neg(e.a_bits), e.a_bits), e.out_bits), e.out_bits)};
                });
            }
            // MUL4_ODD: out[0] <=> (a[0] & b[0])
            try_core_op(4, (v.va.is_odd() && v.vb.is_odd()) != v.vo.is_odd(), [&]() {
                return std::vector<AigLit>{aig_->mk_iff(aig_->mk_and(e.a_bits[0], e.b_bits[0]), e.out_bits[0])};
            });
            // MUL5..MUL19 (at most one violated lemma)
            if (!op_added && w >= 3) {
                emit_violated_mul_lemmas(*aig_, *bb_, w, e.a_bits, e.b_bits, e.out_bits,
                                         v.va, v.vb, v.vo, e.word_lemma_mask, emit_op);
            }
        } else if (e.op == LazyBvOp::UDIV) {
            // UDIV1_POW2 / UDIV37: (b == 2^k) => (out == a >> k)
            if (!op_added && is_exact_pow2(v.vb, w, pk)) {
                emit_op({aig_->mk_not(bb_->bv_eq(e.b_bits, bb_->bv_const(v.vb, w))),
                         bb_->bv_eq(e.out_bits, pk == 0 ? e.a_bits : lshr_const_bits(e.a_bits, pk))});
            }
            // UDIV2: (a == b && b != 0) => out == 1
            try_core_op(0, v.va == v.vb && !v.vb.is_zero() && !v.vo.is_one(), [&]() {
                return std::vector<AigLit>{aig_->mk_not(bb_->bv_eq(e.a_bits, e.b_bits)), bb_->bv_eq(e.b_bits, zero),
                                           bb_->bv_eq(e.out_bits, bb_->bv_const(BigInt(1), w))};
            });
            // UDIV3: b == 0 => out == ~0
            try_core_op(1, v.vb.is_zero() && v.vo != ones, [&]() {
                return std::vector<AigLit>{aig_->mk_not(bb_->bv_eq(e.b_bits, zero)), bb_->bv_eq(e.out_bits, all1)};
            });
            // UDIV4: (a == 0 && b != 0) => out == 0
            try_core_op(2, v.va.is_zero() && !v.vb.is_zero() && !v.vo.is_zero(), [&]() {
                return std::vector<AigLit>{aig_->mk_not(bb_->bv_eq(e.a_bits, zero)), bb_->bv_eq(e.b_bits, zero),
                                           bb_->bv_eq(e.out_bits, zero)};
            });
            // UDIV5: b != 0 => out <=u a
            try_core_op(3, !v.vb.is_zero() && v.vo > v.va, [&]() {
                return std::vector<AigLit>{bb_->bv_eq(e.b_bits, zero), bb_->bv_ule(e.out_bits, e.a_bits)};
            });
            // Cheap O(w) monotonicity / boundary lemmas
            try_core_op(4, v.vb > v.va && !v.vo.is_zero(), [&]() {
                return std::vector<AigLit>{aig_->mk_not(bb_->bv_ult(e.a_bits, e.b_bits)), bb_->bv_eq(e.out_bits, zero)};
            });
            try_core_op(5, v.va >= v.vb && v.vo.is_zero(), [&]() {
                return std::vector<AigLit>{bb_->bv_ult(e.a_bits, e.b_bits), aig_->mk_not(bb_->bv_eq(e.out_bits, zero))};
            });
            try_core_op(6, v.vb > BigInt(1) && !v.va.is_zero() && v.vo >= v.va, [&]() {
                return std::vector<AigLit>{bb_->bv_ule(e.b_bits, bb_->bv_const(BigInt(1), w)),
                                           bb_->bv_eq(e.a_bits, zero),
                                           bb_->bv_ult(e.out_bits, e.a_bits)};
            });
            try_core_op(7, v.vb >= half && v.va >= v.vb && !v.vo.is_one(), [&]() {
                return std::vector<AigLit>{aig_->mk_not(e.b_bits.back()),
                                           bb_->bv_ult(e.a_bits, e.b_bits),
                                           bb_->bv_eq(e.out_bits, bb_->bv_const(BigInt(1), w))};
            });
            // For very wide (> 128-bit) dividers, keep O(w) constant-shift sandwich bounds
            if (!op_added && w > 128 && e.cheap_rounds < kMaxCheapRounds && !v.vb.is_zero() && v.va >= v.vb) {
                uint32_t q = static_cast<uint32_t>(v.vb.bit_length());
                if (q >= 2 && v.vo > (v.va >> (q - 1))) {
                    if (emit_op({aig_->mk_not(e.b_bits[q - 1]),
                                 bb_->bv_ule(e.out_bits, lshr_const_bits(e.a_bits, q - 1))})) {
                        ++e.cheap_rounds;
                    }
                }
                if (!op_added && q >= 1 && q < w && v.vo < (v.va >> q)) {
                    std::vector<AigLit> hi_b;
                    for (uint32_t t = q; t < w; ++t) hi_b.push_back(e.b_bits[t]);
                    if (emit_op({bb_->bv_eq(e.b_bits, zero), mk_or_all(hi_b),
                                 bb_->bv_ule(lshr_const_bits(e.a_bits, q), e.out_bits)})) {
                        ++e.cheap_rounds;
                    }
                }
            }
            // UDIV6..UDIV36 (at most one violated lemma)
            if (!op_added && w >= 3) {
                emit_violated_udiv_lemmas(*aig_, *bb_, w, e.a_bits, e.b_bits, e.out_bits,
                                          v.va, v.vb, v.vo, e.word_lemma_mask, emit_op);
            }
        } else if (e.op == LazyBvOp::UREM) {
            // UREM1_POW2: (b == 2^k) => (out == low_mask(a, k))  [k == 0 => out == 0]
            if (!op_added && is_exact_pow2(v.vb, w, pk)) {
                emit_op({aig_->mk_not(bb_->bv_eq(e.b_bits, bb_->bv_const(v.vb, w))),
                         bb_->bv_eq(e.out_bits, pk == 0 ? zero : low_mask_bits(e.a_bits, pk))});
            }
            // UREM2: b != 0 => out <u b
            try_core_op(0, !v.vb.is_zero() && v.vo >= v.vb, [&]() {
                return std::vector<AigLit>{bb_->bv_eq(e.b_bits, zero), bb_->bv_ult(e.out_bits, e.b_bits)};
            });
            // UREM3: a == 0 => out == 0
            try_core_op(1, v.va.is_zero() && !v.vo.is_zero(), [&]() {
                return std::vector<AigLit>{aig_->mk_not(bb_->bv_eq(e.a_bits, zero)), bb_->bv_eq(e.out_bits, zero)};
            });
            // UREM4: b == 0 => out == a
            try_core_op(2, v.vb.is_zero() && v.vo != v.va, [&]() {
                return std::vector<AigLit>{aig_->mk_not(bb_->bv_eq(e.b_bits, zero)), bb_->bv_eq(e.out_bits, e.a_bits)};
            });
            // UREM5: a == b => out == 0
            try_core_op(3, v.va == v.vb && !v.vo.is_zero(), [&]() {
                return std::vector<AigLit>{aig_->mk_not(bb_->bv_eq(e.a_bits, e.b_bits)), bb_->bv_eq(e.out_bits, zero)};
            });
            // UREM6: a <u b => out == a
            try_core_op(4, v.vb > v.va && v.vo != v.va, [&]() {
                return std::vector<AigLit>{aig_->mk_not(bb_->bv_ult(e.a_bits, e.b_bits)), bb_->bv_eq(e.out_bits, e.a_bits)};
            });
            // out <=u a (holds unconditionally including b == 0)
            try_core_op(5, v.vo > v.va, [&]() {
                return std::vector<AigLit>{bb_->bv_ule(e.out_bits, e.a_bits)};
            });
            // UREM8..UREM15 (at most one violated lemma)
            if (!op_added && w >= 3) {
                emit_violated_urem_lemmas(*aig_, *bb_, w, e.a_bits, e.b_bits, e.out_bits,
                                          v.va, v.vb, v.vo, e.word_lemma_mask, emit_op);
            }
        } else if (e.op == LazyBvOp::SDIV) {
            if (e.cheap_rounds < kMaxCheapRounds) {
                if (v.vb.is_zero()) {
                    if (v.va >= half) {
                        emit_op({aig_->mk_not(bb_->bv_eq(e.b_bits, zero)), aig_->mk_not(e.a_bits.back()),
                                 bb_->bv_eq(e.out_bits, bb_->bv_const(BigInt(1), w))});
                    } else {
                        emit_op({aig_->mk_not(bb_->bv_eq(e.b_bits, zero)), e.a_bits.back(),
                                 bb_->bv_eq(e.out_bits, all1)});
                    }
                } else if (v.vb.is_one()) {
                    emit_op({aig_->mk_not(bb_->bv_eq(e.b_bits, bb_->bv_const(BigInt(1), w))),
                             bb_->bv_eq(e.out_bits, e.a_bits)});
                } else if (v.vb == ones) {
                    emit_op({aig_->mk_not(bb_->bv_eq(e.b_bits, all1)),
                             bb_->bv_eq(e.out_bits, bb_->bv_neg(e.a_bits))});
                } else if (v.va.is_zero()) {
                    emit_op({aig_->mk_not(bb_->bv_eq(e.a_bits, zero)), bb_->bv_eq(e.b_bits, zero),
                             bb_->bv_eq(e.out_bits, zero)});
                } else if (v.va == v.vb) {
                    emit_op({aig_->mk_not(bb_->bv_eq(e.a_bits, e.b_bits)), bb_->bv_eq(e.b_bits, zero),
                             bb_->bv_eq(e.out_bits, bb_->bv_const(BigInt(1), w))});
                } else if (v.va == BigInt::smt_mod(mod - v.vb, mod) && v.va != half) {
                    emit_op({aig_->mk_not(bb_->bv_eq(e.a_bits, bb_->bv_neg(e.b_bits))),
                             bb_->bv_eq(e.b_bits, zero),
                             bb_->bv_eq(e.a_bits, bb_->bv_const(half, w)),
                             bb_->bv_eq(e.out_bits, all1)});
                }
                if (op_added) ++e.cheap_rounds;
            }
        } else if (e.op == LazyBvOp::UMULO) {
            if (e.cheap_rounds < kMaxCheapRounds) {
                AigLit ol = e.out_bits[0];
                if (v.va.is_zero() || v.va.is_one()) {
                    emit_op({aig_->mk_not(bb_->bv_eq(e.a_bits, bb_->bv_const(v.va, w))), aig_->mk_not(ol)});
                } else if (v.vb.is_zero() || v.vb.is_one()) {
                    emit_op({aig_->mk_not(bb_->bv_eq(e.b_bits, bb_->bv_const(v.vb, w))), aig_->mk_not(ol)});
                } else {
                    uint32_t p = static_cast<uint32_t>(v.va.bit_length());
                    uint32_t q = static_cast<uint32_t>(v.vb.bit_length());
                    if (!v.vo.is_zero() && p + q <= w) {
                        std::vector<AigLit> cl;
                        for (uint32_t t = p; t < w; ++t) cl.push_back(e.a_bits[t]);
                        for (uint32_t t = q; t < w; ++t) cl.push_back(e.b_bits[t]);
                        cl.push_back(aig_->mk_not(ol));
                        emit_op(cl);
                    } else if (v.vo.is_zero() && p >= 1 && q >= 1 && p + q - 2 >= w) {
                        emit_op({aig_->mk_not(e.a_bits[p - 1]), aig_->mk_not(e.b_bits[q - 1]), ol});
                    }
                }
                if (op_added) ++e.cheap_rounds;
            }
        } else if (e.op == LazyBvOp::SMULO) {
            if (e.cheap_rounds < kMaxCheapRounds) {
                AigLit ol = e.out_bits[0];
                if (v.va.is_zero() || v.va.is_one()) {
                    emit_op({aig_->mk_not(bb_->bv_eq(e.a_bits, bb_->bv_const(v.va, w))), aig_->mk_not(ol)});
                } else if (v.vb.is_zero() || v.vb.is_one()) {
                    emit_op({aig_->mk_not(bb_->bv_eq(e.b_bits, bb_->bv_const(v.vb, w))), aig_->mk_not(ol)});
                } else if (v.va == ones) {
                    emit_op({aig_->mk_not(bb_->bv_eq(e.a_bits, all1)),
                             aig_->mk_iff(ol, bb_->bv_eq(e.b_bits, bb_->bv_const(half, w)))});
                } else if (v.vb == ones) {
                    emit_op({aig_->mk_not(bb_->bv_eq(e.b_bits, all1)),
                             aig_->mk_iff(ol, bb_->bv_eq(e.a_bits, bb_->bv_const(half, w)))});
                } else {
                    bool sa = v.va >= half, sb = v.vb >= half;
                    BigInt ma = sa ? (mod - v.va) : v.va;
                    BigInt mb = sb ? (mod - v.vb) : v.vb;
                    uint32_t p = static_cast<uint32_t>(ma.bit_length());
                    uint32_t q = static_cast<uint32_t>(mb.bit_length());
                    if (!v.vo.is_zero() && p + q <= w - 2) {
                        std::vector<AigLit> cl;
                        for (uint32_t t = p; t < w; ++t) cl.push_back(sa ? aig_->mk_not(e.a_bits[t]) : e.a_bits[t]);
                        for (uint32_t t = q; t < w; ++t) cl.push_back(sb ? aig_->mk_not(e.b_bits[t]) : e.b_bits[t]);
                        cl.push_back(aig_->mk_not(ol));
                        emit_op(cl);
                    } else if (v.vo.is_zero() && !sa && !sb && p >= 1 && q >= 1 && p + q - 2 >= w - 1) {
                        emit_op({e.a_bits.back(), e.b_bits.back(),
                                 aig_->mk_not(e.a_bits[p - 1]), aig_->mk_not(e.b_bits[q - 1]), ol});
                    }
                }
                if (op_added) ++e.cheap_rounds;
            }
        } else { // SREM / SMOD
            if (e.cheap_rounds < kMaxCheapRounds) {
                if (v.vb.is_zero()) {
                    emit_op({aig_->mk_not(bb_->bv_eq(e.b_bits, zero)), bb_->bv_eq(e.out_bits, e.a_bits)});
                } else if (v.vb.is_one()) {
                    emit_op({aig_->mk_not(bb_->bv_eq(e.b_bits, bb_->bv_const(BigInt(1), w))),
                             bb_->bv_eq(e.out_bits, zero)});
                } else if (v.vb == ones) {
                    emit_op({aig_->mk_not(bb_->bv_eq(e.b_bits, all1)), bb_->bv_eq(e.out_bits, zero)});
                } else if (v.va.is_zero()) {
                    emit_op({aig_->mk_not(bb_->bv_eq(e.a_bits, zero)), bb_->bv_eq(e.out_bits, zero)});
                } else if (v.va == v.vb) {
                    emit_op({aig_->mk_not(bb_->bv_eq(e.a_bits, e.b_bits)), bb_->bv_eq(e.out_bits, zero)});
                } else if (v.va == BigInt::smt_mod(mod - v.vb, mod)) {
                    emit_op({aig_->mk_not(bb_->bv_eq(e.a_bits, bb_->bv_neg(e.b_bits))),
                             bb_->bv_eq(e.out_bits, zero)});
                } else if (e.op == LazyBvOp::SREM) {
                    if (v.va < half && v.vo > v.va) {
                        emit_op({e.a_bits.back(), bb_->bv_ule(e.out_bits, e.a_bits)});
                    } else if (v.va >= half && (v.vo < half ? !v.vo.is_zero() : v.vo < v.va)) {
                        bool a1 = emit_op({aig_->mk_not(e.a_bits.back()), bb_->bv_sle(e.a_bits, e.out_bits)});
                        bool a2 = emit_op({aig_->mk_not(e.a_bits.back()), bb_->bv_sle(e.out_bits, zero)});
                        op_added = a1 || a2;
                    }
                } else if (e.op == LazyBvOp::SMOD) {
                    BigInt sa = (v.va >= half) ? (v.va - mod) : v.va;
                    BigInt sb = (v.vb >= half) ? (v.vb - mod) : v.vb;
                    BigInt so = (v.vo >= half) ? (v.vo - mod) : v.vo;
                    if (sa.is_negative() && so < sa) {
                        emit_op({aig_->mk_not(e.a_bits.back()), bb_->bv_sle(e.a_bits, e.out_bits)});
                    }
                    if (!op_added && !sb.is_zero() && !sb.is_negative()) {
                        if (so.is_negative() || so >= sb) {
                            bool a1 = emit_op({bb_->bv_eq(e.b_bits, zero), e.b_bits.back(), bb_->bv_sle(zero, e.out_bits)});
                            bool a2 = emit_op({bb_->bv_eq(e.b_bits, zero), e.b_bits.back(), bb_->bv_slt(e.out_bits, e.b_bits)});
                            op_added = a1 || a2;
                        }
                        if (!op_added && !sa.is_negative() && so > sa) {
                            emit_op({bb_->bv_eq(e.b_bits, zero), e.b_bits.back(), e.a_bits.back(),
                                     bb_->bv_ule(e.out_bits, e.a_bits)});
                        }
                    } else if (!op_added && sb.is_negative() && (so <= sb || so > BigInt(0))) {
                        bool a1 = emit_op({aig_->mk_not(e.b_bits.back()), bb_->bv_slt(e.b_bits, e.out_bits)});
                        bool a2 = emit_op({aig_->mk_not(e.b_bits.back()), bb_->bv_sle(e.out_bits, zero)});
                        op_added = a1 || a2;
                    }
                }
                if (op_added) ++e.cheap_rounds;
            }
        }

        // If no Tier-1 word-level lemma was violated for this op, queue its Tier-2 fallback.
        if (!op_added) {
            uint32_t val_limit = std::min<uint32_t>(256u, std::max<uint32_t>(1u, e.width / 8u));
            if (e.val_inst_cnt < val_limit) {
                tier2_buf.push_back({vi, Tier2Kind::ValueInst});
            } else if (e.op == LazyBvOp::MUL && !e.sq_blasted && e.a_bits != e.b_bits &&
                       e.val_inst_sq_cnt > 0 && e.val_inst_sq_cnt >= e.val_inst_cnt && v.va == v.vb) {
                tier2_buf.push_back({vi, Tier2Kind::BlastMulSquare});
            } else {
                tier2_buf.push_back({vi, Tier2Kind::BlastFull});
            }
        }
    }

    if (tier1_added) return true;

    // Tier 1.5: pure UF congruence across unblasted entries sharing (op, width).
    // Runs after Tier-1 word lemmas converge so trivial (0,0)/(1,1) assignments do not spam
    // quadratic congruence clauses while pure congruence UNSAT formulas close without blasting.
    {
        struct OpValKey {
            uint8_t op;
            uint32_t width;
            std::string va;
            std::string vb;
            bool operator==(const OpValKey& o) const noexcept {
                return op == o.op && width == o.width && va == o.va && vb == o.vb;
            }
        };
        struct OpValKeyHash {
            size_t operator()(const OpValKey& k) const noexcept {
                size_t h = std::hash<std::string>{}(k.va);
                h ^= std::hash<std::string>{}(k.vb) + 0x9e3779b97f4a7c15ULL + (h << 6) + (h >> 2);
                h ^= (static_cast<size_t>(k.op) << 32) ^ k.width;
                return h;
            }
        };
        bool cong_added = false;
        std::unordered_map<OpValKey, std::vector<std::pair<size_t, BigInt>>, OpValKeyHash> groups;
        for (size_t i = 0; i < lazy_bv_ops_.size(); ++i) {
            const auto& e = lazy_bv_ops_[i];
            if (e.blasted) continue;
            BigInt va = bb_->eval_bits(e.a_bits, *enc_);
            BigInt vb = bb_->eval_bits(e.b_bits, *enc_);
            BigInt vo = bb_->eval_bits(e.out_bits, *enc_);
            OpValKey gk{static_cast<uint8_t>(e.op), e.width, va.to_string(16), vb.to_string(16)};
            auto& bucket = groups[gk];
            for (const auto& [pi, pvo] : bucket) {
                if (pvo != vo) {
                    const auto& pe = lazy_bv_ops_[pi];
                    std::vector<AigLit> cl;
                    if (pe.a_bits != e.a_bits) cl.push_back(aig_->mk_not(bb_->bv_eq(pe.a_bits, e.a_bits)));
                    if (pe.b_bits != e.b_bits) cl.push_back(aig_->mk_not(bb_->bv_eq(pe.b_bits, e.b_bits)));
                    cl.push_back(bb_->bv_eq(pe.out_bits, e.out_bits));
                    if (emit(cl)) cong_added = true;
                }
            }
            bucket.emplace_back(i, std::move(vo));
        }
        if (cong_added) return true;
    }

    // Tier 2 (batched flush): emit all VALUE & MUL_SQUARE lemmas while the SAT model is live,
    // then release the model once and batch-blast all violated BlastFull ops with width <= 128
    // (or a single narrowest op when only ultra-wide > 128-bit ops remain).
    bool tier2_added = false;
    std::vector<size_t> narrow_blasts;
    std::vector<size_t> wide_blasts;
    for (const auto& item : tier2_buf) {
        const auto& v = violated[item.vpos];
        auto& e = lazy_bv_ops_[v.idx];
        if (item.kind == Tier2Kind::ValueInst) {
            uint32_t ow = static_cast<uint32_t>(e.out_bits.size());
            if (emit({aig_->mk_not(bb_->bv_eq(e.a_bits, bb_->bv_const(v.va, e.width))),
                      aig_->mk_not(bb_->bv_eq(e.b_bits, bb_->bv_const(v.vb, e.width))),
                      bb_->bv_eq(e.out_bits, bb_->bv_const(v.target, ow))})) {
                ++e.val_inst_cnt;
                if (e.op == LazyBvOp::MUL && v.va == v.vb) {
                    ++e.val_inst_sq_cnt;
                }
                tier2_added = true;
            } else {
                // Defensive fallback: never leave a violated op unrefined if emit skipped.
                if (e.width <= 128) narrow_blasts.push_back(item.vpos);
                else wide_blasts.push_back(item.vpos);
            }
        } else if (item.kind == Tier2Kind::BlastMulSquare) {
            Bits sq_bits = bb_->bv_mul_square(e.a_bits);
            e.sq_blasted = true;
            if (emit({aig_->mk_not(bb_->bv_eq(e.a_bits, e.b_bits)),
                      bb_->bv_eq(e.out_bits, sq_bits)})) {
                tier2_added = true;
            } else {
                // Square lemma already emitted or satisfied; fall back to full blast.
                if (e.width <= 128) narrow_blasts.push_back(item.vpos);
                else wide_blasts.push_back(item.vpos);
            }
        } else {
            if (e.width <= 128) narrow_blasts.push_back(item.vpos);
            else wide_blasts.push_back(item.vpos);
        }
    }

    if (!narrow_blasts.empty()) {
        sat_->release_model();
        for (size_t vp : narrow_blasts) {
            auto& e = lazy_bv_ops_[violated[vp].idx];
            if (e.blasted) continue;
            Bits exact_bits = blast_lazy_bv_op(e);
            AigLit eq_lit = bb_->bv_eq(e.out_bits, exact_bits);
            enc_->assert_aig(eq_lit, 0);
            e.blasted = true;
            tier2_added = true;
        }
    } else if (!tier2_added && !wide_blasts.empty()) {
        size_t best_vp = wide_blasts[0];
        for (size_t i = 1; i < wide_blasts.size(); ++i) {
            const auto& ea = lazy_bv_ops_[violated[best_vp].idx];
            const auto& eb = lazy_bv_ops_[violated[wide_blasts[i]].idx];
            bool a_mul = (ea.op == LazyBvOp::MUL);
            bool b_mul = (eb.op == LazyBvOp::MUL);
            if ((b_mul && !a_mul) || (a_mul == b_mul && eb.width < ea.width)) {
                best_vp = wide_blasts[i];
            }
        }
        auto& e = lazy_bv_ops_[violated[best_vp].idx];
        sat_->release_model();
        Bits exact_bits = blast_lazy_bv_op(e);
        AigLit eq_lit = bb_->bv_eq(e.out_bits, exact_bits);
        enc_->assert_aig(eq_lit, 0);
        e.blasted = true;
        tier2_added = true;
    }

    return tier2_added;
}

} // namespace helix::bv

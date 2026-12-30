#include "convert/bv_to_int.hpp"
#include "logic/bigint.hpp"
#include "logic/smtlib_constants.hpp"

namespace helix {

BvToIntUtils::BvToIntUtils(Theory& theory) : th_(theory), int_sort_(nullptr) {}

bool BvToIntUtils::sort_has_bv(const Sort* s) noexcept {
    if (!s) return false;
    const Sort* rs = s->real_sort();
    if (rs->is_bitvec_sort()) return true;
    if (rs->is_array_sort()) return sort_has_bv(rs->args()[0]) || sort_has_bv(rs->args()[1]);
    return false;
}

void BvToIntUtils::ensure_int_sort() {
    if (!int_sort_) {
        int_sort_ = th_.int_sort();
        if (!int_sort_) {
            SortSymbol* sym = th_.declare_internal_sort(smtlib::INT, 0,
                SortSymbol::FLAG_INTERNAL | SortSymbol::FLAG_NUMERIC | SortSymbol::FLAG_INFINITE);
            int_sort_ = th_.get_sort(sym, {}, {});
        }
    }
}

Sort* BvToIntUtils::lift_sort(Sort* s) {
    ensure_int_sort();
    Sort* rs = s->real_sort();
    if (rs->is_bitvec_sort()) return int_sort_;
    if (rs->is_array_sort()) return th_.get_array_sort(lift_sort(rs->args()[0]), lift_sort(rs->args()[1]));
    return rs;
}

Term* BvToIntUtils::lift_array(Term* arr) {
    ensure_int_sort();
    Sort* orig_s = arr->sort()->real_sort();
    if (!orig_s->is_array_sort() || !sort_has_bv(orig_s)) return arr;
    if (auto it = arr_cache_.find(arr); it != arr_cache_.end()) return it->second;
    Sort* idx_s = orig_s->args()[0]->real_sort();
    Sort* elem_s = orig_s->args()[1]->real_sort();
    uint32_t idx_bw = idx_s->is_bitvec_sort() ? idx_s->bitvec_width() : 0;
    uint32_t elem_bw = elem_s->is_bitvec_sort() ? elem_s->bitvec_width() : 0;
    Sort* ls = lift_sort(orig_s);
    Term* res = nullptr;
    if (arr->is_application()) {
        auto* app = arr->as_app();
        std::string_view fn = app->function()->name();
        auto ps = app->parameters();
        if (fn == smtlib::STORE && ps.size() == 3) {
            Term* la = lift_array(ps[0]);
            Term* li = ps[1]->sort()->is_bitvec_sort() ? to_uint(ps[1]) : lower_term(ps[1]);
            Term* lv = ps[2]->sort()->is_bitvec_sort() ? to_uint(ps[2]) : lower_term(ps[2]);
            res = th_.term(th_.get_store_fun(ls), la, li, lv);
        } else if (fn == smtlib::CONST_SYM && ps.size() == 1) {
            Term* lv = ps[0]->sort()->is_bitvec_sort() ? to_uint(ps[0]) : lower_term(ps[0]);
            res = th_.term(th_.get_const_array_fun(ls), lv);
        } else if (fn == smtlib::SELECT && ps.size() == 2) {
            Term* la = lift_array(ps[0]);
            Term* li = ps[1]->sort()->is_bitvec_sort() ? to_uint(ps[1]) : lower_term(ps[1]);
            res = th_.term(th_.get_select_fun(la->sort()), la, li);
        } else if (fn == smtlib::ITE && ps.size() == 3) {
            res = th_.mk_ite(lower_term(ps[0]), lift_array(ps[1]), lift_array(ps[2]));
        } else if (app->function()->is_uninterpreted() && app->num_params() > 0) {
            std::vector<Sort*> int_ps;
            std::vector<Term*> int_args;
            int_ps.reserve(ps.size());
            int_args.reserve(ps.size());
            for (Term* p : ps) {
                if (p->sort()->is_bitvec_sort()) {
                    int_ps.push_back(int_sort_);
                    int_args.push_back(to_uint(p));
                } else if (sort_has_bv(p->sort())) {
                    int_ps.push_back(lift_sort(p->sort()));
                    int_args.push_back(lift_array(p));
                } else {
                    int_ps.push_back(p->sort());
                    int_args.push_back(lower_term(p));
                }
            }
            std::string mname = "@bvuf." + std::string(app->function()->name());
            FunctionSymbol* mf = th_.get_or_create_instantiated_fun(
                mname, {}, int_ps, ls,
                FunctionSymbol::INTERNAL | FunctionSymbol::UNINTERPRETEDINTERNAL);
            res = th_.term(mf, int_args);
        } else if (app->num_params() == 0) {
            std::string mname = "@bvarr." + std::string(app->function()->name());
            FunctionSymbol* mf = th_.get_or_create_instantiated_fun(
                mname, {}, {}, ls,
                FunctionSymbol::INTERNAL | FunctionSymbol::UNINTERPRETEDINTERNAL);
            res = th_.term(mf);
        }
    }
    if (!res) {
        std::string mname = "@bvarr.t" + std::to_string(arr->id());
        FunctionSymbol* mf = th_.get_or_create_instantiated_fun(
            mname, {}, {}, ls,
            FunctionSymbol::INTERNAL | FunctionSymbol::UNINTERPRETEDINTERNAL);
        res = th_.term(mf);
    }
    bv_array_meta_.push_back({res, idx_bw, elem_bw});
    if (arr_cache_.emplace(arr, res).second) arr_cache_undo_.push_back(arr);
    return res;
}

Term* BvToIntUtils::mk_pow2(uint32_t w) {
    ensure_int_sort();
    return th_.numeral(BigInt::pow2(w), int_sort_);
}

Term* BvToIntUtils::mod_pow2(Term* x, uint32_t w) {
    if (w == 0) return th_.numeral(0, int_sort_);
    BigInt m = BigInt::pow2(w);
    if (x->is_constant()) {
        BigInt v = BigInt::smt_mod(x->as_const()->rational().numerator(), m);
        return th_.numeral(v, int_sort_);
    }
    Sort* i2[2] = {int_sort_, int_sort_};
    FunctionSymbol* mod_f = th_.get_function(smtlib::MOD, i2);
    return th_.term(mod_f, x, th_.numeral(m, int_sort_));
}

void BvToIntUtils::push() {
    uint_cache_marks_.push_back(uint_cache_undo_.size());
    arr_cache_marks_.push_back(arr_cache_undo_.size());
    bounded_marks_.push_back(bounded_undo_.size());
    bit_vars_marks_.push_back(bit_vars_undo_.size());
    bits_emitted_marks_.push_back(bits_emitted_undo_.size());
}

void BvToIntUtils::pop() {
    if (!uint_cache_marks_.empty()) {
        size_t m = uint_cache_marks_.back();
        uint_cache_marks_.pop_back();
        while (uint_cache_undo_.size() > m) {
            uint_cache_.erase(uint_cache_undo_.back());
            uint_cache_undo_.pop_back();
        }
    }
    if (!arr_cache_marks_.empty()) {
        size_t m = arr_cache_marks_.back();
        arr_cache_marks_.pop_back();
        while (arr_cache_undo_.size() > m) {
            arr_cache_.erase(arr_cache_undo_.back());
            arr_cache_undo_.pop_back();
        }
    }
    if (!bounded_marks_.empty()) {
        size_t m = bounded_marks_.back();
        bounded_marks_.pop_back();
        while (bounded_undo_.size() > m) {
            bounded_.erase(bounded_undo_.back());
            bounded_undo_.pop_back();
        }
    }
    if (!bit_vars_marks_.empty()) {
        size_t m = bit_vars_marks_.back();
        bit_vars_marks_.pop_back();
        while (bit_vars_undo_.size() > m) {
            bit_vars_.erase(bit_vars_undo_.back());
            bit_vars_undo_.pop_back();
        }
    }
    if (!bits_emitted_marks_.empty()) {
        size_t m = bits_emitted_marks_.back();
        bits_emitted_marks_.pop_back();
        while (bits_emitted_undo_.size() > m) {
            bits_emitted_.erase(bits_emitted_undo_.back());
            bits_emitted_undo_.pop_back();
        }
    }
}

void BvToIntUtils::reset() {
    saw_incomplete_ = false;
    range_axioms_.clear();
    bv_array_meta_.clear();
    uint_cache_.clear();
    uint_cache_undo_.clear();
    uint_cache_marks_.clear();
    arr_cache_.clear();
    arr_cache_undo_.clear();
    arr_cache_marks_.clear();
    bounded_.clear();
    bounded_undo_.clear();
    bounded_marks_.clear();
    bit_vars_.clear();
    bit_vars_undo_.clear();
    bit_vars_marks_.clear();
    bits_emitted_.clear();
    bits_emitted_undo_.clear();
    bits_emitted_marks_.clear();
}

void BvToIntUtils::ensure_range(Term* int_term, uint32_t w) {
    if (int_term->is_constant()) return;
    if (!bounded_.insert(int_term).second) return;
    bounded_undo_.push_back(int_term);
    Sort* i2[2] = {int_sort_, int_sort_};
    FunctionSymbol* leq_f = th_.get_function(smtlib::LEQ, i2);
    FunctionSymbol* lt_f  = th_.get_function(smtlib::LT, i2);
    range_axioms_.push_back(th_.term(leq_f, th_.numeral(0, int_sort_), int_term));
    range_axioms_.push_back(th_.term(lt_f, int_term, mk_pow2(w)));
}

Term* BvToIntUtils::sum_bits(const std::vector<Term*>& bits, uint32_t w) {
    ensure_int_sort();
    BigInt const_sum(0);
    std::vector<Term*> parts;
    parts.reserve(w);
    Term* zero = th_.numeral(0, int_sort_);
    for (uint32_t i = 0; i < w; ++i) {
        Term* b = bits[i];
        if (b == th_.false_term()) continue;
        if (b == th_.true_term()) {
            const_sum = const_sum + BigInt::pow2(i);
            continue;
        }
        parts.push_back(th_.mk_ite(b, mk_pow2(i), zero));
    }
    if (!const_sum.is_zero() || parts.empty()) {
        parts.push_back(th_.numeral(const_sum, int_sort_));
    }
    if (parts.size() == 1) return parts[0];
    Sort* i2[2] = {int_sort_, int_sort_};
    FunctionSymbol* add_f = th_.get_function(smtlib::PLUS, i2);
    while (parts.size() > 1) {
        std::vector<Term*> next;
        next.reserve((parts.size() + 1) / 2);
        for (size_t i = 0; i < parts.size(); i += 2) {
            if (i + 1 < parts.size()) next.push_back(th_.term(add_f, parts[i], parts[i + 1]));
            else next.push_back(parts[i]);
        }
        parts.swap(next);
    }
    return parts[0];
}

std::vector<Term*> BvToIntUtils::get_bits(Term* x, uint32_t w) {
    ensure_int_sort();
    if (x->is_constant()) {
        BigInt v = x->as_const()->rational().numerator();
        std::vector<Term*> bits(w);
        for (uint32_t i = 0; i < w; ++i) {
            bits[i] = v.test_bit(i) ? th_.true_term() : th_.false_term();
        }
        return bits;
    }
    // Recognize (bvnot a) lowered as (- (2^w - 1) a): flip a's bits directly!
    if (x->is_application() && w > 0) {
        auto* app = x->as_app();
        if (app->function()->name() == smtlib::MINUS && app->num_params() == 2 &&
            app->param(0)->is_constant() &&
            app->param(0)->as_const()->rational().numerator() == BigInt::pow2(w) - BigInt(1)) {
            auto inner = get_bits(app->param(1), w);
            for (Term*& b : inner) b = th_.mk_not(b);
            return inner;
        }
    }
    auto it = bit_vars_.find(x);
    if (it != bit_vars_.end() && it->second.width == w) {
        if (!it->second.is_definitional && bits_emitted_.insert(x).second) {
            bits_emitted_undo_.push_back(x);
            range_axioms_.push_back(th_.mk_eq(x, sum_bits(it->second.bits, w)));
        }
        return it->second.bits;
    }
    std::vector<Term*> bits;
    bits.reserve(w);
    for (uint32_t i = 0; i < w; ++i) {
        FunctionSymbol* bf = th_.get_or_create_fresh_aux_fun("@bvbit", {}, th_.bool_sort());
        bits.push_back(th_.term(bf));
    }
    if (bit_vars_.emplace(x, BitCacheEntry{w, bits, false}).second) {
        bit_vars_undo_.push_back(x);
    }
    if (bits_emitted_.insert(x).second) {
        bits_emitted_undo_.push_back(x);
        range_axioms_.push_back(th_.mk_eq(x, sum_bits(bits, w)));
    }
    return bits;
}

Term* BvToIntUtils::to_sint(Term* bv) {
    uint32_t w = bv->sort()->bitvec_width();
    Term* u = to_uint(bv);
    if (w == 0) return th_.numeral(0, int_sort_);
    BigInt half = BigInt::pow2(w - 1);
    BigInt full = BigInt::pow2(w);
    Sort* i2[2] = {int_sort_, int_sort_};
    FunctionSymbol* lt_f = th_.get_function(smtlib::LT, i2);
    FunctionSymbol* sub_f = th_.get_function(smtlib::MINUS, i2);
    if (u->is_constant()) {
        BigInt v = u->as_const()->rational().numerator();
        if (v >= half) v = v - full;
        return th_.numeral(v, int_sort_);
    }
    return th_.mk_ite(th_.term(lt_f, u, th_.numeral(half, int_sort_)),
                      u, th_.term(sub_f, u, th_.numeral(full, int_sort_)));
}

Term* BvToIntUtils::mk_int_and(Term* a, Term* b, uint32_t w) {
    if (w == 0) return th_.numeral(0, int_sort_);
    if (a == b) return a;
    if (a->is_constant() && b->is_constant()) {
        BigInt va = a->as_const()->rational().numerator();
        BigInt vb = b->as_const()->rational().numerator();
        return th_.numeral(va & vb, int_sort_);
    }
    // If one operand is a constant bitmask, decompose into exact linear sum of contiguous 1-bit runs!
    // (x & mask) = sum_{run [lo..hi]} ((x div 2^lo) mod 2^(hi-lo+1)) * 2^lo
    if (a->is_constant() && !b->is_constant()) std::swap(a, b);
    if (b->is_constant() && w <= 256) {
        BigInt mask = b->as_const()->rational().numerator();
        if (mask.is_zero()) return th_.numeral(0, int_sort_);
        if (mask == BigInt::pow2(w) - BigInt(1)) return a;
        Sort* i2[2] = {int_sort_, int_sort_};
        FunctionSymbol* add_f = th_.get_function(smtlib::PLUS, i2);
        FunctionSymbol* mul_f = th_.get_function(smtlib::MUL, i2);
        FunctionSymbol* div_f = th_.get_function(smtlib::DIV, i2);
        Term* acc = nullptr;
        uint32_t bit = 0;
        while (bit < w) {
            if (!mask.test_bit(bit)) { ++bit; continue; }
            uint32_t lo = bit;
            while (bit < w && mask.test_bit(bit)) ++bit;
            uint32_t len = bit - lo;
            Term* shifted = (lo == 0) ? a : th_.term(div_f, a, mk_pow2(lo));
            Term* slice = mod_pow2(shifted, len);
            Term* part = (lo == 0) ? slice : th_.term(mul_f, slice, mk_pow2(lo));
            acc = acc ? th_.term(add_f, acc, part) : part;
        }
        if (acc) return acc;
    }
    if (w <= 64) {
        auto ba = get_bits(a, w);
        auto bb = get_bits(b, w);
        std::vector<Term*> out(w);
        for (uint32_t i = 0; i < w; ++i) {
            Term* x = ba[i];
            Term* y = bb[i];
            if (x == y) out[i] = x;
            else if (x == th_.mk_not(y) || y == th_.mk_not(x)) out[i] = th_.false_term();
            else out[i] = th_.mk_and(x, y);
        }
        Term* res = sum_bits(out, w);
        if (!res->is_constant() && bit_vars_.try_emplace(res, BitCacheEntry{w, std::move(out), true}).second) {
            bit_vars_undo_.push_back(res);
        }
        return res;
    }
    // Wide non-constant fallback (>64 bits): keep canonicalized (& a b) with sound bounds and mark incomplete.
    if (a->id() > b->id()) std::swap(a, b);
    saw_incomplete_ = true;
    Sort* i2[2] = {int_sort_, int_sort_};
    FunctionSymbol* and_f = th_.get_function(smtlib::INTAND, i2);
    Term* res = th_.term(and_f, a, b);
    if (bounded_.insert(res).second) {
        bounded_undo_.push_back(res);
        FunctionSymbol* leq_f = th_.get_function(smtlib::LEQ, i2);
        FunctionSymbol* add_f = th_.get_function(smtlib::PLUS, i2);
        FunctionSymbol* sub_f = th_.get_function(smtlib::MINUS, i2);
        range_axioms_.push_back(th_.term(leq_f, th_.numeral(0, int_sort_), res));
        range_axioms_.push_back(th_.term(leq_f, res, a));
        range_axioms_.push_back(th_.term(leq_f, res, b));
        range_axioms_.push_back(th_.term(leq_f, th_.term(sub_f, th_.term(add_f, a, b), res),
                                         th_.numeral(BigInt::pow2(w) - BigInt(1), int_sort_)));
    }
    return res;
}

Term* BvToIntUtils::mk_int_or(Term* a, Term* b, uint32_t w) {
    if (w == 0) return th_.numeral(0, int_sort_);
    if (a == b) return a;
    BigInt all1 = BigInt::pow2(w) - BigInt(1);
    if (a->is_constant() && b->is_constant()) {
        return th_.numeral(a->as_const()->rational().numerator() | b->as_const()->rational().numerator(), int_sort_);
    }
    if (a->is_constant() && !b->is_constant()) std::swap(a, b);
    if (b->is_constant()) {
        BigInt vb = b->as_const()->rational().numerator();
        if (vb.is_zero()) return a;
        if (vb == all1) return b;
        Sort* i2[2] = {int_sort_, int_sort_};
        return th_.term(th_.get_function(smtlib::MINUS, i2),
                        th_.term(th_.get_function(smtlib::PLUS, i2), a, b),
                        mk_int_and(a, b, w));
    }
    if (w <= 64) {
        auto ba = get_bits(a, w);
        auto bb = get_bits(b, w);
        std::vector<Term*> out(w);
        for (uint32_t i = 0; i < w; ++i) {
            Term* x = ba[i];
            Term* y = bb[i];
            if (x == y) out[i] = x;
            else if (x == th_.mk_not(y) || y == th_.mk_not(x)) out[i] = th_.true_term();
            else out[i] = th_.mk_or(x, y);
        }
        Term* res = sum_bits(out, w);
        if (!res->is_constant() && bit_vars_.try_emplace(res, BitCacheEntry{w, std::move(out), true}).second) {
            bit_vars_undo_.push_back(res);
        }
        return res;
    }
    Sort* i2[2] = {int_sort_, int_sort_};
    return th_.term(th_.get_function(smtlib::MINUS, i2),
                    th_.term(th_.get_function(smtlib::PLUS, i2), a, b),
                    mk_int_and(a, b, w));
}

Term* BvToIntUtils::mk_int_xor(Term* a, Term* b, uint32_t w) {
    if (w == 0) return th_.numeral(0, int_sort_);
    if (a == b) return th_.numeral(0, int_sort_);
    BigInt all1 = BigInt::pow2(w) - BigInt(1);
    if (a->is_constant() && b->is_constant()) {
        return th_.numeral(a->as_const()->rational().numerator() ^ b->as_const()->rational().numerator(), int_sort_);
    }
    if (a->is_constant() && !b->is_constant()) std::swap(a, b);
    if (b->is_constant()) {
        BigInt vb = b->as_const()->rational().numerator();
        if (vb.is_zero()) return a;
        Sort* i2[2] = {int_sort_, int_sort_};
        if (vb == all1) return th_.term(th_.get_function(smtlib::MINUS, i2), b, a);
        return th_.term(th_.get_function(smtlib::MINUS, i2),
                        th_.term(th_.get_function(smtlib::PLUS, i2), a, b),
                        th_.term(th_.get_function(smtlib::MUL, i2), th_.numeral(2, int_sort_), mk_int_and(a, b, w)));
    }
    if (w <= 64) {
        auto ba = get_bits(a, w);
        auto bb = get_bits(b, w);
        std::vector<Term*> out(w);
        for (uint32_t i = 0; i < w; ++i) {
            Term* x = ba[i];
            Term* y = bb[i];
            if (x == y) out[i] = th_.false_term();
            else if (x == th_.mk_not(y) || y == th_.mk_not(x)) out[i] = th_.true_term();
            else out[i] = th_.mk_xor(x, y);
        }
        Term* res = sum_bits(out, w);
        if (!res->is_constant() && bit_vars_.try_emplace(res, BitCacheEntry{w, std::move(out), true}).second) {
            bit_vars_undo_.push_back(res);
        }
        return res;
    }
    Sort* i2[2] = {int_sort_, int_sort_};
    return th_.term(th_.get_function(smtlib::MINUS, i2),
                    th_.term(th_.get_function(smtlib::PLUS, i2), a, b),
                    th_.term(th_.get_function(smtlib::MUL, i2), th_.numeral(2, int_sort_), mk_int_and(a, b, w)));
}

Term* BvToIntUtils::to_uint(Term* bv) {
    if (!bv->sort()->is_bitvec_sort()) return bv;
    auto it = uint_cache_.find(bv);
    if (it != uint_cache_.end()) return it->second;

    uint32_t w = bv->sort()->bitvec_width();
    Sort* i2[2] = {int_sort_, int_sort_};
    FunctionSymbol* add_f = th_.get_function(smtlib::PLUS, i2);
    FunctionSymbol* sub_f = th_.get_function(smtlib::MINUS, i2);
    FunctionSymbol* mul_f = th_.get_function(smtlib::MUL, i2);
    FunctionSymbol* div_f = th_.get_function(smtlib::DIV, i2);
    FunctionSymbol* mod_f = th_.get_function(smtlib::MOD, i2);
    FunctionSymbol* lt_f  = th_.get_function(smtlib::LT, i2);

    Term* res = nullptr;
    if (bv->is_constant()) {
        res = th_.numeral(bv->as_const()->rational().numerator(), int_sort_);
    } else if (bv->is_application()) {
        auto* app = bv->as_app();
        std::string_view fn = app->function()->name();
        auto ps = app->parameters();
        if (fn == smtlib::INT_TO_BV || fn == smtlib::NAT2BV || fn == "int2bv") {
            res = mod_pow2(lower_term(ps[0]), w);
        } else if (fn == smtlib::BVADD) {
            BigInt mod = BigInt::pow2(w);
            bool all_const = true;
            BigInt csum(0);
            Term* acc = nullptr;
            for (Term* p : ps) {
                Term* u = to_uint(p);
                if (u->is_constant()) {
                    csum = BigInt::smt_mod(csum + u->as_const()->rational().numerator(), mod);
                } else {
                    all_const = false;
                }
                acc = acc ? th_.term(add_f, acc, u) : u;
            }
            res = all_const ? th_.numeral(csum, int_sort_) : mod_pow2(acc, w);
        } else if (fn == smtlib::BVSUB) {
            Term* a = to_uint(ps[0]);
            Term* b = to_uint(ps[1]);
            if (a->is_constant() && b->is_constant()) {
                BigInt mod = BigInt::pow2(w);
                res = th_.numeral(BigInt::smt_mod(a->as_const()->rational().numerator() - b->as_const()->rational().numerator(), mod), int_sort_);
            } else {
                res = mod_pow2(th_.term(sub_f, a, b), w);
            }
        } else if (fn == smtlib::BVNEG) {
            Term* a = to_uint(ps[0]);
            if (a->is_constant()) {
                BigInt mod = BigInt::pow2(w);
                res = th_.numeral(BigInt::smt_mod(mod - a->as_const()->rational().numerator(), mod), int_sort_);
            } else {
                res = mod_pow2(th_.term(sub_f, mk_pow2(w), a), w);
            }
        } else if (fn == smtlib::BVNOT) {
            Term* a = to_uint(ps[0]);
            BigInt maxb = BigInt::pow2(w) - BigInt(1);
            if (a->is_constant()) {
                res = th_.numeral(maxb - a->as_const()->rational().numerator(), int_sort_);
            } else {
                res = th_.term(sub_f, th_.numeral(maxb, int_sort_), a);
            }
        } else if (fn == smtlib::BVMUL) {
            BigInt mod = BigInt::pow2(w);
            bool all_const = true;
            BigInt cprod(1);
            Term* acc = nullptr;
            for (Term* p : ps) {
                Term* u = to_uint(p);
                if (u->is_constant()) {
                    cprod = BigInt::smt_mod(cprod * u->as_const()->rational().numerator(), mod);
                } else {
                    all_const = false;
                }
                acc = acc ? th_.term(mul_f, acc, u) : u;
            }
            res = all_const ? th_.numeral(cprod, int_sort_) : mod_pow2(acc, w);
        } else if (fn == smtlib::BVUDIV) {
            Term* a = to_uint(ps[0]);
            Term* b = to_uint(ps[1]);
            BigInt all1_v = BigInt::pow2(w) - BigInt(1);
            if (a->is_constant() && b->is_constant()) {
                BigInt va = a->as_const()->rational().numerator();
                BigInt vb = b->as_const()->rational().numerator();
                res = th_.numeral(vb.is_zero() ? all1_v : BigInt::smt_div(va, vb), int_sort_);
            } else {
                Term* zero = th_.numeral(0, int_sort_);
                Term* all1 = th_.numeral(all1_v, int_sort_);
                res = th_.mk_ite(th_.mk_eq(b, zero), all1, th_.term(div_f, a, b));
            }
        } else if (fn == smtlib::BVUREM) {
            Term* a = to_uint(ps[0]);
            Term* b = to_uint(ps[1]);
            if (a == b) {
                res = th_.numeral(0, int_sort_);
            } else if (a->is_constant() && b->is_constant()) {
                BigInt va = a->as_const()->rational().numerator();
                BigInt vb = b->as_const()->rational().numerator();
                res = th_.numeral(vb.is_zero() ? va : BigInt::smt_mod(va, vb), int_sort_);
            } else {
                Term* zero = th_.numeral(0, int_sort_);
                res = th_.mk_ite(th_.mk_eq(b, zero), a, th_.term(mod_f, a, b));
            }
        } else if (fn == smtlib::BVSDIV) {
            Term* a = to_uint(ps[0]);
            Term* b = to_uint(ps[1]);
            BigInt half = BigInt::pow2(w - 1);
            BigInt full = BigInt::pow2(w);
            Term* zero = th_.numeral(0, int_sort_);
            Term* one = th_.numeral(1, int_sort_);
            Term* all1 = th_.numeral(full - BigInt(1), int_sort_);
            Term* neg_a = th_.term(lt_f, a, th_.numeral(half, int_sort_));
            Term* neg_b = th_.term(lt_f, b, th_.numeral(half, int_sort_));
            Term* abs_a = th_.mk_ite(neg_a, a, th_.term(sub_f, th_.numeral(full, int_sort_), a));
            Term* abs_b = th_.mk_ite(neg_b, b, th_.term(sub_f, th_.numeral(full, int_sort_), b));
            Term* q = th_.term(div_f, abs_a, abs_b);
            Term* neg_q = mod_pow2(th_.term(sub_f, th_.numeral(full, int_sort_), q), w);
            Term* b0 = th_.mk_eq(b, zero);
            Term* b0_res = th_.mk_ite(neg_a, all1, one);
            res = th_.mk_ite(b0, b0_res, th_.mk_ite(th_.mk_eq(neg_a, neg_b), q, neg_q));
        } else if (fn == smtlib::BVSREM) {
            Term* a = to_uint(ps[0]);
            Term* b = to_uint(ps[1]);
            BigInt half = BigInt::pow2(w - 1);
            BigInt full = BigInt::pow2(w);
            Term* zero = th_.numeral(0, int_sort_);
            Term* nonneg_a = th_.term(lt_f, a, th_.numeral(half, int_sort_));
            Term* nonneg_b = th_.term(lt_f, b, th_.numeral(half, int_sort_));
            Term* abs_a = th_.mk_ite(nonneg_a, a, th_.term(sub_f, th_.numeral(full, int_sort_), a));
            Term* abs_b = th_.mk_ite(nonneg_b, b, th_.term(sub_f, th_.numeral(full, int_sort_), b));
            Term* r = th_.term(mod_f, abs_a, abs_b);
            Term* neg_r = mod_pow2(th_.term(sub_f, th_.numeral(full, int_sort_), r), w);
            res = th_.mk_ite(th_.mk_eq(b, zero), a, th_.mk_ite(nonneg_a, r, neg_r));
        } else if (fn == smtlib::BVSMOD) {
            Term* a = to_uint(ps[0]);
            Term* b = to_uint(ps[1]);
            BigInt half = BigInt::pow2(w - 1);
            BigInt full = BigInt::pow2(w);
            Term* zero = th_.numeral(0, int_sort_);
            Term* full_t = th_.numeral(full, int_sort_);
            Term* nonneg_a = th_.term(lt_f, a, th_.numeral(half, int_sort_));
            Term* nonneg_b = th_.term(lt_f, b, th_.numeral(half, int_sort_));
            Term* abs_a = th_.mk_ite(nonneg_a, a, th_.term(sub_f, full_t, a));
            Term* abs_b = th_.mk_ite(nonneg_b, b, th_.term(sub_f, full_t, b));
            Term* u = th_.term(mod_f, abs_a, abs_b);
            Term* pos_neg = mod_pow2(th_.term(sub_f, u, abs_b), w);
            Term* neg_pos = mod_pow2(th_.term(sub_f, abs_b, u), w);
            Term* neg_neg = mod_pow2(th_.term(sub_f, full_t, u), w);
            Term* body = th_.mk_ite(th_.mk_eq(u, zero), zero,
                th_.mk_ite(nonneg_a, th_.mk_ite(nonneg_b, u, pos_neg),
                           th_.mk_ite(nonneg_b, neg_pos, neg_neg)));
            res = th_.mk_ite(th_.mk_eq(b, zero), a, body);
        } else if (fn == smtlib::CONCAT) {
            uint32_t rw = ps[1]->sort()->bitvec_width();
            res = th_.term(add_f, th_.term(mul_f, to_uint(ps[0]), mk_pow2(rw)), to_uint(ps[1]));
        } else if (fn == smtlib::EXTRACT) {
            uint32_t hi = static_cast<uint32_t>(std::stoul(std::string(app->function()->indices()[0])));
            uint32_t lo = static_cast<uint32_t>(std::stoul(std::string(app->function()->indices()[1])));
            Term* shifted = (lo == 0) ? to_uint(ps[0]) : th_.term(div_f, to_uint(ps[0]), mk_pow2(lo));
            res = mod_pow2(shifted, hi - lo + 1);
        } else if (fn == smtlib::ZERO_EXTEND) {
            res = to_uint(ps[0]);
        } else if (fn == smtlib::SIGN_EXTEND) {
            uint32_t k = static_cast<uint32_t>(std::stoul(std::string(app->function()->indices()[0])));
            res = mod_pow2(to_sint(ps[0]), ps[0]->sort()->bitvec_width() + k);
        } else if (fn == smtlib::REPEAT) {
            uint32_t k = static_cast<uint32_t>(std::stoul(std::string(app->function()->indices()[0])));
            uint32_t pw = ps[0]->sort()->bitvec_width();
            Term* inner = to_uint(ps[0]);
            Term* acc = inner;
            for (uint32_t i = 1; i < k; ++i) {
                acc = th_.term(add_f, th_.term(mul_f, acc, mk_pow2(pw)), inner);
            }
            res = acc;
        } else if (fn == smtlib::BVAND) {
            BigInt all1 = BigInt::pow2(w) - BigInt(1);
            BigInt cmask = all1;
            std::vector<Term*> uniq;
            std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen;
            for (Term* p : ps) {
                Term* u = to_uint(p);
                if (u->is_constant()) {
                    cmask = cmask & u->as_const()->rational().numerator();
                } else if (seen.insert(u).second) {
                    uniq.push_back(u);
                }
            }
            if (cmask.is_zero() || uniq.empty()) {
                res = th_.numeral(cmask, int_sort_);
            } else {
                Term* acc = uniq[0];
                for (size_t i = 1; i < uniq.size(); ++i) acc = mk_int_and(acc, uniq[i], w);
                if (cmask != all1) acc = mk_int_and(acc, th_.numeral(cmask, int_sort_), w);
                res = acc;
            }
        } else if (fn == smtlib::BVOR) {
            BigInt all1 = BigInt::pow2(w) - BigInt(1);
            BigInt cmask(0);
            std::vector<Term*> uniq;
            std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen;
            for (Term* p : ps) {
                Term* u = to_uint(p);
                if (u->is_constant()) {
                    cmask = cmask | u->as_const()->rational().numerator();
                } else if (seen.insert(u).second) {
                    uniq.push_back(u);
                }
            }
            if (cmask == all1 || uniq.empty()) {
                res = th_.numeral(cmask, int_sort_);
            } else {
                Term* acc = uniq[0];
                for (size_t i = 1; i < uniq.size(); ++i) acc = mk_int_or(acc, uniq[i], w);
                if (!cmask.is_zero()) acc = mk_int_or(acc, th_.numeral(cmask, int_sort_), w);
                res = acc;
            }
        } else if (fn == smtlib::BVXOR) {
            BigInt cmask(0);
            std::unordered_set<Term*, TermPtrHash, TermPtrEq> odd;
            std::vector<Term*> order;
            for (Term* p : ps) {
                Term* u = to_uint(p);
                if (u->is_constant()) {
                    cmask = cmask ^ u->as_const()->rational().numerator();
                } else if (!odd.erase(u)) {
                    odd.insert(u);
                    order.push_back(u);
                }
            }
            Term* acc = nullptr;
            for (Term* u : order) {
                if (!odd.erase(u)) continue;
                acc = acc ? mk_int_xor(acc, u, w) : u;
            }
            if (!acc) {
                res = th_.numeral(cmask, int_sort_);
            } else if (!cmask.is_zero()) {
                res = mk_int_xor(acc, th_.numeral(cmask, int_sort_), w);
            } else {
                res = acc;
            }
        } else if (fn == smtlib::BVNAND) {
            Term* maxv = th_.numeral(BigInt::pow2(w) - BigInt(1), int_sort_);
            res = th_.term(sub_f, maxv, mk_int_and(to_uint(ps[0]), to_uint(ps[1]), w));
        } else if (fn == smtlib::BVNOR) {
            Term* maxv = th_.numeral(BigInt::pow2(w) - BigInt(1), int_sort_);
            res = th_.term(sub_f, maxv, mk_int_or(to_uint(ps[0]), to_uint(ps[1]), w));
        } else if (fn == smtlib::BVXNOR) {
            Term* maxv = th_.numeral(BigInt::pow2(w) - BigInt(1), int_sort_);
            res = th_.term(sub_f, maxv, mk_int_xor(to_uint(ps[0]), to_uint(ps[1]), w));
        } else if (fn == smtlib::BVCOMP) {
            Term* a = to_uint(ps[0]);
            Term* b = to_uint(ps[1]);
            if (a == b) {
                res = th_.numeral(1, int_sort_);
            } else if (a->is_constant() && b->is_constant()) {
                res = th_.numeral(a->as_const()->rational() == b->as_const()->rational() ? 1 : 0, int_sort_);
            } else {
                res = th_.mk_ite(th_.mk_eq(a, b), th_.numeral(1, int_sort_), th_.numeral(0, int_sort_));
            }
        } else if (fn == smtlib::BVSHL) {
            Term* a = to_uint(ps[0]);
            Term* b = to_uint(ps[1]);
            if (b->is_constant()) {
                BigInt sh = b->as_const()->rational().numerator();
                if (sh >= BigInt(w)) res = th_.numeral(0, int_sort_);
                else if (w > 256) {
                    saw_incomplete_ = true;
                    FunctionSymbol* sf = th_.get_or_create_fresh_aux_fun("@bvshl", {}, int_sort_);
                    res = th_.term(sf);
                    ensure_range(res, w);
                } else res = mod_pow2(th_.term(mul_f, a, mk_pow2(static_cast<uint32_t>(sh.to_u64()))), w);
            } else if (w > 64) {
                saw_incomplete_ = true;
                FunctionSymbol* sf = th_.get_or_create_fresh_aux_fun("@bvshl", {}, int_sort_);
                res = th_.term(sf);
                ensure_range(res, w);
            } else {
                Term* acc = th_.numeral(0, int_sort_);
                for (int32_t k = static_cast<int32_t>(w) - 1; k >= 0; --k) {
                    acc = th_.mk_ite(th_.mk_eq(b, th_.numeral(k, int_sort_)),
                                     mod_pow2(th_.term(mul_f, a, mk_pow2(static_cast<uint32_t>(k))), w), acc);
                }
                res = acc;
            }
        } else if (fn == smtlib::BVLSHR) {
            Term* a = to_uint(ps[0]);
            Term* b = to_uint(ps[1]);
            if (b->is_constant()) {
                BigInt sh = b->as_const()->rational().numerator();
                if (sh >= BigInt(w)) res = th_.numeral(0, int_sort_);
                else if (sh.is_zero()) res = a;
                else if (w > 256) {
                    saw_incomplete_ = true;
                    FunctionSymbol* sf = th_.get_or_create_fresh_aux_fun("@bvlshr", {}, int_sort_);
                    res = th_.term(sf);
                    ensure_range(res, w);
                } else res = th_.term(div_f, a, mk_pow2(static_cast<uint32_t>(sh.to_u64())));
            } else if (w > 64) {
                saw_incomplete_ = true;
                FunctionSymbol* sf = th_.get_or_create_fresh_aux_fun("@bvlshr", {}, int_sort_);
                res = th_.term(sf);
                ensure_range(res, w);
            } else {
                Term* acc = th_.numeral(0, int_sort_);
                for (int32_t k = static_cast<int32_t>(w) - 1; k >= 0; --k) {
                    Term* val = (k == 0) ? a : th_.term(div_f, a, mk_pow2(static_cast<uint32_t>(k)));
                    acc = th_.mk_ite(th_.mk_eq(b, th_.numeral(k, int_sort_)), val, acc);
                }
                res = acc;
            }
        } else if (fn == smtlib::BVASHR) {
            Term* a = to_uint(ps[0]);
            Term* b = to_uint(ps[1]);
            if (w > 64) {
                saw_incomplete_ = true;
                FunctionSymbol* sf = th_.get_or_create_fresh_aux_fun("@bvashr", {}, int_sort_);
                res = th_.term(sf);
                ensure_range(res, w);
            } else {
                Term* neg_a = th_.term(th_.get_function(smtlib::GEQ, i2), a, mk_pow2(w - 1));
                BigInt full = BigInt::pow2(w);
                Term* all1 = th_.numeral(full - BigInt(1), int_sort_);
                Term* zero = th_.numeral(0, int_sort_);
                if (b->is_constant()) {
                    BigInt sh = b->as_const()->rational().numerator();
                    if (sh >= BigInt(w)) res = th_.mk_ite(neg_a, all1, zero);
                    else if (sh.is_zero()) res = a;
                    else {
                        uint32_t k = static_cast<uint32_t>(sh.to_u64());
                        Term* q = th_.term(div_f, a, mk_pow2(k));
                        Term* fill = th_.numeral(full - BigInt::pow2(w - k), int_sort_);
                        res = th_.mk_ite(neg_a, th_.term(add_f, fill, q), q);
                    }
                } else {
                    Term* acc = th_.mk_ite(neg_a, all1, zero);
                    for (int32_t k = static_cast<int32_t>(w) - 1; k >= 0; --k) {
                        Term* val = a;
                        if (k > 0) {
                            Term* q = th_.term(div_f, a, mk_pow2(static_cast<uint32_t>(k)));
                            Term* fill = th_.numeral(full - BigInt::pow2(w - static_cast<uint32_t>(k)), int_sort_);
                            val = th_.mk_ite(neg_a, th_.term(add_f, fill, q), q);
                        }
                        acc = th_.mk_ite(th_.mk_eq(b, th_.numeral(k, int_sort_)), val, acc);
                    }
                    res = acc;
                }
            }
        } else if (fn == smtlib::ROTATE_RIGHT || fn == smtlib::ROTATE_LEFT) {
            Term* a = to_uint(ps[0]);
            uint32_t k = static_cast<uint32_t>(std::stoul(std::string(app->function()->indices()[0])));
            uint32_t r = (w == 0) ? 0 : (k % w);
            if (fn == smtlib::ROTATE_LEFT && r != 0) r = w - r;
            if (r == 0) {
                res = a;
            } else {
                Term* lo = mod_pow2(a, r);
                Term* hi = th_.term(div_f, a, mk_pow2(r));
                res = th_.term(add_f, th_.term(mul_f, lo, mk_pow2(w - r)), hi);
            }
        } else if (fn == smtlib::ITE) {
            res = th_.mk_ite(lower_term(ps[0]), to_uint(ps[1]), to_uint(ps[2]));
        } else if (fn == smtlib::SELECT && ps.size() == 2 && sort_has_bv(ps[0]->sort())) {
            Term* la = lift_array(ps[0]);
            Term* li = ps[1]->sort()->is_bitvec_sort() ? to_uint(ps[1]) : lower_term(ps[1]);
            res = th_.term(th_.get_select_fun(la->sort()), la, li);
            ensure_range(res, w);
        } else if (app->function()->is_selector() && ps.size() == 1) {
            if (ps[0]->is_application() && ps[0]->as_app()->function()->is_constructor()) {
                // Reduce BV-sorted datatype selector on matching constructor directly (sel_k(c(a0..)) = a_k)
                // so BV-to-Int lowering does not turn it into an unconstrained Int variable.
                auto* capp = ps[0]->as_app();
                Sort* ds = ps[0]->sort()->real_sort();
                if (ds->is_datatype_sort()) {
                    for (const auto& dc : ds->symbol()->dt_constructors()) {
                        if (dc.name != capp->function()->name()) continue;
                        for (size_t k = 0; k < dc.selectors.size() && k < capp->num_params(); ++k) {
                            if (dc.selectors[k] == fn) {
                                res = to_uint(capp->param(k));
                                break;
                            }
                        }
                        break;
                    }
                }
            }
            if (!res) {
                // Mismatched constructor or symbolic datatype term: preserve real datatype selector
                // so DatatypeTheory resolves `sel(ctor(...))` in CC, bridged to Int via `ubv_to_int`.
                Term* ld = lower_term(ps[0]);
                Term* sel_t = (ld == ps[0]) ? bv : th_.term(app->function(), ld);
                FunctionSymbol* u2i = th_.get_function(smtlib::UBV_TO_INT, std::array<Sort*, 1>{bv->sort()});
                res = th_.term(u2i, sel_t);
                ensure_range(res, w);
            }
        } else if (app->function()->is_uninterpreted() && !app->function()->is_constructor() &&
                   !app->function()->is_tester() && app->num_params() > 0) {
            // Uninterpreted function over BV/BV-array arguments: lift to Int-domain mirror UF so
            // congruence closure sees equalities like (bvadd 1 255) == 0 inside (f ...)!
            std::vector<Sort*> int_ps;
            std::vector<Term*> int_args;
            int_ps.reserve(ps.size());
            int_args.reserve(ps.size());
            for (Term* p : ps) {
                if (p->sort()->is_bitvec_sort()) {
                    int_ps.push_back(int_sort_);
                    int_args.push_back(to_uint(p));
                } else if (sort_has_bv(p->sort())) {
                    int_ps.push_back(lift_sort(p->sort()));
                    int_args.push_back(lift_array(p));
                } else {
                    int_ps.push_back(p->sort());
                    int_args.push_back(lower_term(p));
                }
            }
            std::string mname = "@bvuf." + std::string(app->function()->name());
            FunctionSymbol* mf = th_.get_or_create_instantiated_fun(
                mname, {}, int_ps, int_sort_,
                FunctionSymbol::INTERNAL | FunctionSymbol::UNINTERPRETEDINTERNAL);
            res = th_.term(mf, int_args);
            ensure_range(res, w);
        } else {
            // Uninterpreted BV constant/select: map via ubv_to_int
            FunctionSymbol* u2i = th_.get_function(smtlib::UBV_TO_INT, std::array<Sort*, 1>{bv->sort()});
            res = th_.term(u2i, bv);
            ensure_range(res, w);
        }
    } else {
        FunctionSymbol* u2i = th_.get_function(smtlib::UBV_TO_INT, std::array<Sort*, 1>{bv->sort()});
        res = th_.term(u2i, bv);
        ensure_range(res, w);
    }

    if (uint_cache_.emplace(bv, res).second) uint_cache_undo_.push_back(bv);
    return res;
}

Term* BvToIntUtils::wrap_bv_for_dt(Term* bv) {
    ensure_int_sort();
    Sort* bvs = bv->sort()->real_sort();
    uint32_t w = bvs->bitvec_width();
    Term* u = to_uint(bv);
    Term* wrapped = nullptr;
    if (u->is_constant()) {
        BigInt mod = BigInt::pow2(w);
        BigInt m = BigInt::smt_mod(u->as_const()->rational().numerator(), mod);
        if (m.signum() < 0) m = m + mod;
        wrapped = th_.bitvec_const(m, w);
    } else {
        std::string wname = "@int2bv_dt." + std::to_string(w);
        FunctionSymbol* wf = th_.get_or_create_instantiated_fun(
            wname, {}, std::array<Sort*, 1>{int_sort_}, bvs,
            FunctionSymbol::INTERNAL | FunctionSymbol::UNINTERPRETEDINTERNAL);
        wrapped = th_.term(wf, u);
    }
    // Bridge wrapped BV term back to its exact Int value `u` via `ubv_to_int(wrapped) = u`
    // so `@int2bv_dt.<w>` is injective in CC and Datatype selectors round-trip to `u`.
    if (bounded_.insert(wrapped).second) {
        bounded_undo_.push_back(wrapped);
        FunctionSymbol* u2i = th_.get_function(smtlib::UBV_TO_INT, std::array<Sort*, 1>{bvs});
        range_axioms_.push_back(th_.mk_eq(th_.term(u2i, wrapped), u));
    }
    return wrapped;
}

Term* BvToIntUtils::lower_term(Term* t) {
    if (!int_sort_) {
        int_sort_ = th_.int_sort();
        if (!int_sort_) {
            SortSymbol* sym = th_.declare_internal_sort(smtlib::INT, 0,
                SortSymbol::FLAG_INTERNAL | SortSymbol::FLAG_NUMERIC | SortSymbol::FLAG_INFINITE);
            int_sort_ = th_.get_sort(sym, {}, {});
        }
    }
    if (!t->is_application()) {
        if (t->sort()->is_bitvec_sort()) return to_uint(t);
        return t;
    }
    auto* app = t->as_app();
    std::string_view fn = app->function()->name();
    auto ps = app->parameters();
    Sort* i2[2] = {int_sort_, int_sort_};

    if (fn == smtlib::BV2NAT || fn == smtlib::UBV_TO_INT || fn == "bv2int") return to_uint(ps[0]);
    if (fn == smtlib::SBV_TO_INT) return to_sint(ps[0]);
    if (fn == smtlib::BVULT) return th_.term(th_.get_function(smtlib::LT, i2), to_uint(ps[0]), to_uint(ps[1]));
    if (fn == smtlib::BVULE) return th_.term(th_.get_function(smtlib::LEQ, i2), to_uint(ps[0]), to_uint(ps[1]));
    if (fn == smtlib::BVUGT) return th_.term(th_.get_function(smtlib::GT, i2), to_uint(ps[0]), to_uint(ps[1]));
    if (fn == smtlib::BVUGE) return th_.term(th_.get_function(smtlib::GEQ, i2), to_uint(ps[0]), to_uint(ps[1]));
    if (fn == smtlib::BVSLT) return th_.term(th_.get_function(smtlib::LT, i2), to_sint(ps[0]), to_sint(ps[1]));
    if (fn == smtlib::BVSLE) return th_.term(th_.get_function(smtlib::LEQ, i2), to_sint(ps[0]), to_sint(ps[1]));
    if (fn == smtlib::BVSGT) return th_.term(th_.get_function(smtlib::GT, i2), to_sint(ps[0]), to_sint(ps[1]));
    if (fn == smtlib::BVSGE) return th_.term(th_.get_function(smtlib::GEQ, i2), to_sint(ps[0]), to_sint(ps[1]));
    if (fn == smtlib::BVNEGO && ps.size() == 1) {
        uint32_t w = ps[0]->sort()->bitvec_width();
        return th_.mk_eq(to_uint(ps[0]), mk_pow2(w - 1));
    }
    if (fn == smtlib::BVUADDO && ps.size() == 2) {
        uint32_t w = ps[0]->sort()->bitvec_width();
        Term* s = th_.term(th_.get_function(smtlib::PLUS, i2), to_uint(ps[0]), to_uint(ps[1]));
        return th_.term(th_.get_function(smtlib::GEQ, i2), s, mk_pow2(w));
    }
    if (fn == smtlib::BVSADDO && ps.size() == 2) {
        uint32_t w = ps[0]->sort()->bitvec_width();
        BigInt hi = BigInt::pow2(w - 1) - BigInt(1);
        BigInt lo = -BigInt::pow2(w - 1);
        Term* s = th_.term(th_.get_function(smtlib::PLUS, i2), to_sint(ps[0]), to_sint(ps[1]));
        return th_.mk_or(th_.term(th_.get_function(smtlib::GT, i2), s, th_.numeral(hi, int_sort_)),
                         th_.term(th_.get_function(smtlib::LT, i2), s, th_.numeral(lo, int_sort_)));
    }
    if (fn == smtlib::BVUSUBO && ps.size() == 2) {
        return th_.term(th_.get_function(smtlib::LT, i2), to_uint(ps[0]), to_uint(ps[1]));
    }
    if (fn == smtlib::BVSSUBO && ps.size() == 2) {
        uint32_t w = ps[0]->sort()->bitvec_width();
        BigInt hi = BigInt::pow2(w - 1) - BigInt(1);
        BigInt lo = -BigInt::pow2(w - 1);
        Term* s = th_.term(th_.get_function(smtlib::MINUS, i2), to_sint(ps[0]), to_sint(ps[1]));
        return th_.mk_or(th_.term(th_.get_function(smtlib::GT, i2), s, th_.numeral(hi, int_sort_)),
                         th_.term(th_.get_function(smtlib::LT, i2), s, th_.numeral(lo, int_sort_)));
    }
    if (fn == smtlib::BVUMULO && ps.size() == 2) {
        uint32_t w = ps[0]->sort()->bitvec_width();
        Term* p = th_.term(th_.get_function(smtlib::MUL, i2), to_uint(ps[0]), to_uint(ps[1]));
        return th_.term(th_.get_function(smtlib::GEQ, i2), p, mk_pow2(w));
    }
    if (fn == smtlib::BVSMULO && ps.size() == 2) {
        uint32_t w = ps[0]->sort()->bitvec_width();
        BigInt hi = BigInt::pow2(w - 1) - BigInt(1);
        BigInt lo = -BigInt::pow2(w - 1);
        Term* p = th_.term(th_.get_function(smtlib::MUL, i2), to_sint(ps[0]), to_sint(ps[1]));
        return th_.mk_or(th_.term(th_.get_function(smtlib::GT, i2), p, th_.numeral(hi, int_sort_)),
                         th_.term(th_.get_function(smtlib::LT, i2), p, th_.numeral(lo, int_sort_)));
    }
    if (fn == smtlib::BVSDIVO && ps.size() == 2) {
        uint32_t w = ps[0]->sort()->bitvec_width();
        return th_.mk_and(th_.mk_eq(to_uint(ps[0]), mk_pow2(w - 1)),
                          th_.mk_eq(to_uint(ps[1]), th_.numeral(BigInt::pow2(w) - BigInt(1), int_sort_)));
    }
    if (fn == smtlib::SELECT && ps.size() == 2 && sort_has_bv(ps[0]->sort())) {
        Term* la = lift_array(ps[0]);
        Term* li = ps[1]->sort()->is_bitvec_sort() ? to_uint(ps[1]) : lower_term(ps[1]);
        Term* res = th_.term(th_.get_select_fun(la->sort()), la, li);
        if (t->sort()->is_bitvec_sort()) ensure_range(res, t->sort()->bitvec_width());
        return res;
    }
    if (fn == smtlib::EQUALS && sort_has_bv(ps[0]->sort())) {
        if (ps[0]->sort()->is_bitvec_sort()) {
            std::vector<Term*> args;
            for (Term* p : ps) args.push_back(to_uint(p));
            return th_.term(th_.get_equals_fun(int_sort_), args);
        }
        std::vector<Term*> args;
        for (Term* p : ps) args.push_back(lift_array(p));
        return th_.term(th_.get_equals_fun(args[0]->sort()), args);
    }
    if (fn == smtlib::DISTINCT && sort_has_bv(ps[0]->sort())) {
        if (ps[0]->sort()->is_bitvec_sort()) {
            std::vector<Term*> args;
            for (Term* p : ps) args.push_back(to_uint(p));
            return th_.term(th_.get_distinct_fun(int_sort_), args);
        }
        std::vector<Term*> args;
        for (Term* p : ps) args.push_back(lift_array(p));
        return th_.term(th_.get_distinct_fun(args[0]->sort()), args);
    }
    if (t->sort()->is_bitvec_sort()) {
        return to_uint(t);
    }
    if (sort_has_bv(t->sort())) {
        return lift_array(t);
    }
    // Preserve real Datatype constructors and testers so DatatypeTheory enforces injectivity,
    // disjointness, acyclicity, and selector/tester axioms on datatypes with BitVec fields.
    if (app->function()->is_constructor()) {
        std::vector<Term*> nps;
        nps.reserve(ps.size());
        bool changed = false;
        for (Term* p : ps) {
            Term* np = p->sort()->is_bitvec_sort() ? wrap_bv_for_dt(p) : lower_term(p);
            if (np != p) changed = true;
            nps.push_back(np);
        }
        return changed ? th_.term(app->function(), nps) : t;
    }
    if (app->function()->is_tester() && ps.size() == 1) {
        Term* np = lower_term(ps[0]);
        return (np != ps[0]) ? th_.term(app->function(), np) : t;
    }
    if (app->function()->is_selector() && ps.size() == 1) {
        Term* np = lower_term(ps[0]);
        return (np != ps[0]) ? th_.term(app->function(), np) : t;
    }
    // Recurse into Boolean/equality/arithmetic/select/store connectives so nested BV subterms
    // inside `(store arr k (xor ... (select arr k)))` etc. are lowered consistently!
    if (app->function()->is_uninterpreted() && !app->function()->is_constructor() &&
        !app->function()->is_selector() && !app->function()->is_tester() && app->num_params() > 0) {
        bool has_bv_arg = false;
        for (Term* p : ps) {
            if (sort_has_bv(p->sort())) { has_bv_arg = true; break; }
        }
        if (has_bv_arg) {
            std::vector<Sort*> int_ps;
            std::vector<Term*> int_args;
            int_ps.reserve(ps.size());
            int_args.reserve(ps.size());
            for (Term* p : ps) {
                if (p->sort()->is_bitvec_sort()) {
                    int_ps.push_back(int_sort_);
                    int_args.push_back(to_uint(p));
                } else if (sort_has_bv(p->sort())) {
                    int_ps.push_back(lift_sort(p->sort()));
                    int_args.push_back(lift_array(p));
                } else {
                    int_ps.push_back(p->sort());
                    int_args.push_back(lower_term(p));
                }
            }
            Sort* ret_s = sort_has_bv(t->sort()) ? lift_sort(t->sort()) : t->sort();
            std::string mname = "@bvuf." + std::string(app->function()->name());
            FunctionSymbol* mf = th_.get_or_create_instantiated_fun(
                mname, {}, int_ps, ret_s,
                FunctionSymbol::INTERNAL | FunctionSymbol::UNINTERPRETEDINTERNAL);
            Term* res = th_.term(mf, int_args);
            if (t->sort()->is_bitvec_sort()) ensure_range(res, t->sort()->bitvec_width());
            return res;
        }
    }
    if (fn == smtlib::AND || fn == smtlib::OR || fn == smtlib::NOT ||
        fn == smtlib::IMPLIES || fn == smtlib::XOR || fn == smtlib::ITE ||
        fn == smtlib::EQUALS || fn == smtlib::DISTINCT ||
        fn == smtlib::LEQ || fn == smtlib::LT || fn == smtlib::GEQ || fn == smtlib::GT ||
        fn == smtlib::PLUS || fn == smtlib::MINUS || fn == smtlib::MUL ||
        fn == smtlib::DIV || fn == smtlib::MOD || fn == smtlib::DIVIDE ||
        fn == smtlib::ABS || fn == smtlib::TO_INT || fn == smtlib::TO_REAL ||
        fn == smtlib::IS_INT || fn == smtlib::DIVISIBLE ||
        fn == smtlib::SELECT || fn == smtlib::STORE || fn == smtlib::DIFF ||
        app->function()->is_uninterpreted()) {
        std::vector<Term*> nps;
        nps.reserve(ps.size());
        bool changed = false;
        for (Term* p : ps) {
            Term* np = lower_term(p);
            if (np != p) changed = true;
            nps.push_back(np);
        }
        if (changed) {
            // Re-resolve polymorphic function symbol (e.g. `=`, `distinct`, `ite`) for lowered sorts!
            std::vector<Sort*> ns;
            ns.reserve(nps.size());
            for (Term* np : nps) ns.push_back(np->sort());
            if (fn == smtlib::EQUALS) return th_.term(th_.get_equals_fun(ns[0]), nps);
            if (fn == smtlib::DISTINCT) return th_.term(th_.get_distinct_fun(ns[0]), nps);
            if (fn == smtlib::ITE && nps.size() == 3) return th_.mk_ite(nps[0], nps[1], nps[2]);
            return th_.term(app->function(), nps);
        }
    }
    return t;
}

} // namespace helix

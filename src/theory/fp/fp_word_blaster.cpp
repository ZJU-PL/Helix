#include "theory/fp/fp_word_blaster.hpp"

#include "logic/smtlib_constants.hpp"
#include "theory/fp/fp_rewriter.hpp"
#include "theory/fp/symfpu_wrapper.hpp"

#include <symfpu/core/add.h>
#include <symfpu/core/classify.h>
#include <symfpu/core/compare.h>
#include <symfpu/core/convert.h>
#include <symfpu/core/divide.h>
#include <symfpu/core/fma.h>
#include <symfpu/core/multiply.h>
#include <symfpu/core/packing.h>
#include <symfpu/core/remainder.h>
#include <symfpu/core/sign.h>
#include <symfpu/core/sqrt.h>
#include <symfpu/core/unpackedFloat.h>

#include <array>
#include <cassert>
#include <span>
#include <stdexcept>
#include <string>
#include <unordered_set>

namespace helix::fp {

namespace {

using ConcreteUnpacked = ::symfpu::unpackedFloat<SymFpuConcreteTraits>;
using SymUnpacked = ::symfpu::unpackedFloat<SymFpuSymTraits>;

inline SymUnpacked to_sym_unpacked(const FpWordBlaster::UnpackedTerms& u) {
    return SymUnpacked(
        SymFpuSymProp(u.nan),
        SymFpuSymProp(u.inf),
        SymFpuSymProp(u.zero),
        SymFpuSymProp(u.sign),
        SymFpuSymBV<true>(u.exp),
        SymFpuSymBV<false>(u.sig));
}

inline FpWordBlaster::UnpackedTerms from_sym_unpacked(const SymUnpacked& uf) {
    return FpWordBlaster::UnpackedTerms{
        uf.getNaN().term(),
        uf.getInf().term(),
        uf.getZero().term(),
        uf.getSign().term(),
        uf.getExponent().term(),
        uf.getSignificand().term()};
}

inline FpWordBlaster::UnpackedTerms from_concrete_unpacked(Theory& th,
                                                           const ConcreteUnpacked& uf) {
    auto bv1 = [&](bool v) -> Term* {
        return th.bitvec_const(v ? BigInt::one() : BigInt::zero(), 1);
    };
    return FpWordBlaster::UnpackedTerms{
        bv1(uf.getNaN()),
        bv1(uf.getInf()),
        bv1(uf.getZero()),
        bv1(uf.getSign()),
        th.bitvec_const(uf.getExponent().value(),
                        static_cast<uint32_t>(uf.getExponent().getWidth())),
        th.bitvec_const(uf.getSignificand().value(),
                        static_cast<uint32_t>(uf.getSignificand().getWidth()))};
}

inline FpWordBlaster::UnpackedTerms mk_unpacked_ite(
    Theory& th, Term* cond,
    const FpWordBlaster::UnpackedTerms& a,
    const FpWordBlaster::UnpackedTerms& b) {
    auto ite_bv = [&](Term* x, Term* y) -> Term* {
        if (x == y) return x;
        return th.mk_ite(cond, x, y);
    };
    return FpWordBlaster::UnpackedTerms{
        ite_bv(a.nan, b.nan),
        ite_bv(a.inf, b.inf),
        ite_bv(a.zero, b.zero),
        ite_bv(a.sign, b.sign),
        ite_bv(a.exp, b.exp),
        ite_bv(a.sig, b.sig)};
}

inline const Term* strip_annot(const Term* t) noexcept {
    while (t && t->is_annotated()) t = t->as_annot()->subterm();
    return t;
}

inline Term* strip_annot(Term* t) noexcept {
    while (t && t->is_annotated()) t = t->as_annot()->subterm();
    return t;
}

} // namespace

FpWordBlaster::FpWordBlaster(Theory& theory) : th_(theory) {}

bool FpWordBlaster::is_leaf(const Term* t) noexcept {
    t = strip_annot(t);
    if (!t) return false;
    const Sort* s = t->sort()->real_sort();
    if (!s->is_fp_sort() && !s->is_rm_sort()) return false;
    if (t->kind() == TermKind::Constant) return false;
    if (Theory::is_rm_const(t)) return false;
    if (t->kind() == TermKind::Application) {
        auto* fn = static_cast<const ApplicationTerm*>(t)->function();
        if (fn->is_intern()) {
            std::string_view name = fn->name();
            if (name == smtlib::ITE || is_fp_operator_name(name)) {
                return false;
            }
        }
    }
    return true;
}

uint32_t FpWordBlaster::unpacked_exp_width(uint32_t eb, uint32_t sb) noexcept {
    SymFpuTypeInfo fmt(eb, sb);
    return static_cast<uint32_t>(ConcreteUnpacked::exponentWidth(fmt));
}

uint32_t FpWordBlaster::unpacked_sig_width(uint32_t eb, uint32_t sb) noexcept {
    SymFpuTypeInfo fmt(eb, sb);
    return static_cast<uint32_t>(ConcreteUnpacked::significandWidth(fmt));
}

FpValue FpWordBlaster::pack_concrete_unpacked(uint32_t eb, uint32_t sb,
                                              bool nan, bool inf, bool zero, bool sign,
                                              const BigInt& exp, const BigInt& sig) {
    SymFpuTypeInfo fmt(eb, sb);
    uint64_t ew = ConcreteUnpacked::exponentWidth(fmt);
    uint64_t sw = ConcreteUnpacked::significandWidth(fmt);
    ConcreteUnpacked uf(nan, inf, zero, sign,
                        SymFpuBv<true>(ew, exp),
                        SymFpuBv<false>(sw, sig));
    if (!uf.valid(fmt)) {
        // Unpacked bits do not yet satisfy SymFPU's validity invariant (e.g., freshly
        // created FP leaf during refine_model() whose valid() lemma is deferred until re-solve).
        return FpValue::pos_zero(eb, sb);
    }
    SymFpuBv<false> packed = ::symfpu::pack<SymFpuConcreteTraits>(fmt, uf);
    return FpValue(eb, sb, packed.value());
}

const FpWordBlaster::UnpackedTerms* FpWordBlaster::try_get_unpacked(const Term* t) const noexcept {
    t = strip_annot(t);
    auto it = unpacked_map_.find(t);
    return (it != unpacked_map_.end()) ? &it->second : nullptr;
}

Term* FpWordBlaster::try_get_rm(const Term* t) const noexcept {
    t = strip_annot(t);
    auto it = rm_map_.find(t);
    return (it != rm_map_.end()) ? it->second : nullptr;
}

bool FpWordBlaster::is_word_blasted(const Term* t) const noexcept {
    t = strip_annot(t);
    if (!t) return false;
    const Sort* rs = t->sort()->real_sort();
    if (rs->is_fp_sort()) return unpacked_map_.count(t) != 0;
    if (rs->is_rm_sort()) return rm_map_.count(t) != 0;
    if (rs->is_bool_sort()) return bool_map_.count(t) != 0;
    if (rs->is_bitvec_sort()) return bv_map_.count(t) != 0;
    return false;
}

FunctionSymbol* FpWordBlaster::lookup_min_max_uf(bool is_min, uint32_t eb, uint32_t sb) const noexcept {
    const auto& mp = is_min ? min_uf_map_ : max_uf_map_;
    auto it = mp.find(FormatKey{eb, sb});
    return (it != mp.end()) ? it->second : nullptr;
}

FunctionSymbol* FpWordBlaster::lookup_sbv_ubv_uf(bool is_signed, uint32_t eb, uint32_t sb,
                                                 uint32_t bv_w) const noexcept {
    const auto& mp = is_signed ? sbv_uf_map_ : ubv_uf_map_;
    auto it = mp.find(ToBvKey{eb, sb, bv_w});
    return (it != mp.end()) ? it->second : nullptr;
}

FunctionSymbol* FpWordBlaster::get_or_create_min_max_uf(bool is_min, uint32_t eb, uint32_t sb) {
    auto& mp = is_min ? min_uf_map_ : max_uf_map_;
    FormatKey key{eb, sb};
    auto it = mp.find(key);
    if (it != mp.end()) return it->second;

    Sort* bv_fp = th_.get_bitvec_sort(eb + sb);
    Sort* bv1 = th_.get_bitvec_sort(1);
    Sort* params[2] = {bv_fp, bv_fp};
    std::string prefix = (is_min ? "@fp_min_uf_" : "@fp_max_uf_")
        + std::to_string(eb) + "_" + std::to_string(sb) + "_";
    FunctionSymbol* uf = th_.get_or_create_fresh_aux_fun(prefix, params, bv1);
    mp.emplace(key, uf);
    return uf;
}

FunctionSymbol* FpWordBlaster::get_or_create_sbv_ubv_uf(bool is_signed, uint32_t eb, uint32_t sb,
                                                        uint32_t bv_w) {
    auto& mp = is_signed ? sbv_uf_map_ : ubv_uf_map_;
    ToBvKey key{eb, sb, bv_w};
    auto it = mp.find(key);
    if (it != mp.end()) return it->second;

    Sort* bv_rm = th_.get_bitvec_sort(RM_BV_SIZE);
    Sort* bv_fp = th_.get_bitvec_sort(eb + sb);
    Sort* bv_ret = th_.get_bitvec_sort(bv_w);
    Sort* params[2] = {bv_rm, bv_fp};
    std::string prefix = (is_signed ? "@fp_sbv_uf_" : "@fp_ubv_uf_")
        + std::to_string(eb) + "_" + std::to_string(sb) + "_" + std::to_string(bv_w) + "_";
    FunctionSymbol* uf = th_.get_or_create_fresh_aux_fun(prefix, params, bv_ret);
    mp.emplace(key, uf);
    return uf;
}

std::vector<Term*> FpWordBlaster::drain_pending_valid_lemmas() {
    std::vector<Term*> out;
    out.swap(pending_valid_lemmas_);
    return out;
}

void FpWordBlaster::reset() {
    unpacked_map_.clear();
    packed_map_.clear();
    rm_map_.clear();
    bool_map_.clear();
    bv_map_.clear();
    min_uf_map_.clear();
    max_uf_map_.clear();
    sbv_uf_map_.clear();
    ubv_uf_map_.clear();
    pending_valid_lemmas_.clear();
}

const FpWordBlaster::UnpackedTerms& FpWordBlaster::word_blast_fp(Term* t) {
    t = strip_annot(t);
    assert(t != nullptr && t->sort()->real_sort()->is_fp_sort());
    auto it = unpacked_map_.find(t);
    if (it != unpacked_map_.end()) return it->second;
    SymFpuTheoryScope scope(th_);
    word_blast_dag(t);
    return unpacked_map_.at(t);
}

Term* FpWordBlaster::word_blast_packed(Term* t) {
    t = strip_annot(t);
    assert(t != nullptr && t->sort()->real_sort()->is_fp_sort());
    auto it = packed_map_.find(t);
    if (it != packed_map_.end()) return it->second;
    SymFpuTheoryScope scope(th_);
    const UnpackedTerms& u = word_blast_fp(t);
    if (t->kind() == TermKind::Constant) {
        auto* ct = static_cast<ConstantTerm*>(t);
        if (ct->is_fp()) {
            const Sort* s = ct->sort()->real_sort();
            Term* bv = th_.bitvec_const(ct->as_bigint(), s->fp_ieee_bv_width());
            packed_map_.emplace(t, bv);
            return bv;
        }
    }
    SymFpuTypeInfo fmt(t->sort()->real_sort());
    Term* packed = ::symfpu::pack<SymFpuSymTraits>(fmt, to_sym_unpacked(u)).term();
    packed_map_.emplace(t, packed);
    return packed;
}

Term* FpWordBlaster::word_blast_rm(Term* t) {
    t = strip_annot(t);
    assert(t != nullptr && t->sort()->real_sort()->is_rm_sort());
    auto it = rm_map_.find(t);
    if (it != rm_map_.end()) return it->second;
    SymFpuTheoryScope scope(th_);
    word_blast_dag(t);
    return rm_map_.at(t);
}

Term* FpWordBlaster::word_blast_bool(Term* t) {
    t = strip_annot(t);
    assert(t != nullptr && t->sort()->real_sort()->is_bool_sort());
    auto it = bool_map_.find(t);
    if (it != bool_map_.end()) return it->second;
    SymFpuTheoryScope scope(th_);
    word_blast_dag(t);
    return bool_map_.at(t);
}

Term* FpWordBlaster::word_blast_bv(Term* t) {
    t = strip_annot(t);
    assert(t != nullptr && t->sort()->real_sort()->is_bitvec_sort());
    auto it = bv_map_.find(t);
    if (it != bv_map_.end()) return it->second;
    SymFpuTheoryScope scope(th_);
    word_blast_dag(t);
    return bv_map_.at(t);
}

Term* FpWordBlaster::word_blast_eq(Term* a, Term* b) {
    a = strip_annot(a);
    b = strip_annot(b);
    assert(a != nullptr && b != nullptr);
    if (a == b) return th_.true_term();
    const Sort* sa = a->sort()->real_sort();
    if (sa->is_rm_sort()) {
        SymFpuTheoryScope scope(th_);
        Term* ra = word_blast_rm(a);
        Term* rb = word_blast_rm(b);
        return th_.mk_eq(ra, rb);
    }
    assert(sa->is_fp_sort());
    SymFpuTheoryScope scope(th_);
    const UnpackedTerms& ua = word_blast_fp(a);
    const UnpackedTerms& ub = word_blast_fp(b);
    SymFpuTypeInfo fmt(sa);
    return ::symfpu::smtlibEqual<SymFpuSymTraits>(
        fmt, to_sym_unpacked(ua), to_sym_unpacked(ub)).to_bool_term();
}

void FpWordBlaster::word_blast_dag(Term* root) {
    root = strip_annot(root);
    std::vector<std::pair<Term*, bool>> stack;
    std::unordered_set<const Term*> visited;
    stack.emplace_back(root, false);

    while (!stack.empty()) {
        auto [cur, post] = stack.back();
        stack.pop_back();
        cur = strip_annot(cur);

        if (is_word_blasted(cur)) continue;

        if (!post) {
            if (!visited.insert(cur).second) continue;
            stack.emplace_back(cur, true);

            if (!is_leaf(cur) && cur->kind() == TermKind::Application) {
                auto* app = static_cast<ApplicationTerm*>(cur);
                auto params = app->parameters();
                // Push FP/RM children in reverse so leftmost is processed first
                for (size_t i = params.size(); i > 0; --i) {
                    Term* child = strip_annot(params[i - 1]);
                    const Sort* cs = child->sort()->real_sort();
                    if (cs->is_fp_sort() || cs->is_rm_sort()) {
                        if (!is_word_blasted(child)) {
                            stack.emplace_back(child, false);
                        }
                    }
                }
            }
        } else {
            word_blast_node(cur);
        }
    }
}

void FpWordBlaster::word_blast_node(Term* cur) {
    cur = strip_annot(cur);
    if (is_word_blasted(cur)) return;

    const Sort* sort = cur->sort()->real_sort();

    // 1. Concrete RM constant
    RoundingMode rm_val;
    if (sort->is_rm_sort() && Theory::is_rm_const(cur, &rm_val)) {
        rm_map_.emplace(cur, SymFpuSymRM(rm_val).term());
        return;
    }

    // 2. Concrete FP constant
    if (sort->is_fp_sort() && cur->kind() == TermKind::Constant) {
        auto* ct = static_cast<ConstantTerm*>(cur);
        assert(ct->is_fp());
        SymFpuTypeInfo fmt(sort);
        ConcreteUnpacked uf = ::symfpu::unpack<SymFpuConcreteTraits>(
            fmt, SymFpuBv<false>(sort->fp_ieee_bv_width(), ct->as_bigint()));
        unpacked_map_.emplace(cur, from_concrete_unpacked(th_, uf));
        return;
    }

    // 3. Theory leaves (declared consts, selects, uninterpreted UF applies, variables)
    if (is_leaf(cur)) {
        if (sort->is_rm_sort()) {
            Sort* bv3 = th_.get_bitvec_sort(RM_BV_SIZE);
            FunctionSymbol* fn = th_.get_or_create_fresh_aux_fun("@fp_rm_", {}, bv3);
            Term* rm_bv = th_.term(fn);
            SymFpuSymRM sym_rm(rm_bv);
            rm_map_.emplace(cur, rm_bv);
            pending_valid_lemmas_.push_back(sym_rm.valid().to_bool_term());
            if (leaf_callback_) leaf_callback_(cur);
            return;
        }
        assert(sort->is_fp_sort());
        SymFpuTypeInfo fmt(sort);
        uint32_t exp_w = static_cast<uint32_t>(SymUnpacked::exponentWidth(fmt));
        uint32_t sig_w = static_cast<uint32_t>(SymUnpacked::significandWidth(fmt));
        Sort* bv1 = th_.get_bitvec_sort(1);
        Sort* bve = th_.get_bitvec_sort(exp_w);
        Sort* bvs = th_.get_bitvec_sort(sig_w);

        auto mk_aux = [&](std::string_view pfx, Sort* s) -> Term* {
            return th_.term(th_.get_or_create_fresh_aux_fun(pfx, {}, s));
        };
        UnpackedTerms u{
            mk_aux("@fp_nan_", bv1),
            mk_aux("@fp_inf_", bv1),
            mk_aux("@fp_zero_", bv1),
            mk_aux("@fp_sign_", bv1),
            mk_aux("@fp_exp_", bve),
            mk_aux("@fp_sig_", bvs)};
        SymUnpacked uf = to_sym_unpacked(u);
        unpacked_map_.emplace(cur, u);
        pending_valid_lemmas_.push_back(uf.valid(fmt).to_bool_term());
        if (leaf_callback_) leaf_callback_(cur);
        return;
    }

    assert(cur->kind() == TermKind::Application);
    auto* app = static_cast<ApplicationTerm*>(cur);
    FunctionSymbol* fn = app->function();
    std::string_view name = fn->name();
    auto raw_params = app->parameters();
    std::array<Term*, 4> small_params{};
    std::vector<Term*> big_params;
    std::span<Term* const> params;
    if (raw_params.size() <= small_params.size()) {
        for (size_t i = 0; i < raw_params.size(); ++i) {
            small_params[i] = strip_annot(raw_params[i]);
        }
        params = std::span<Term* const>(small_params.data(), raw_params.size());
    } else {
        big_params.resize(raw_params.size());
        for (size_t i = 0; i < raw_params.size(); ++i) {
            big_params[i] = strip_annot(raw_params[i]);
        }
        params = big_params;
    }

    // 4. ITE on RM / FP
    if (name == smtlib::ITE && params.size() == 3) {
        if (sort->is_rm_sort()) {
            Term* t1 = rm_map_.at(params[1]);
            Term* t2 = rm_map_.at(params[2]);
            rm_map_.emplace(cur, (t1 == t2) ? t1 : th_.mk_ite(params[0], t1, t2));
            return;
        }
        if (sort->is_fp_sort()) {
            unpacked_map_.emplace(
                cur, mk_unpacked_ite(th_, params[0],
                                     unpacked_map_.at(params[1]),
                                     unpacked_map_.at(params[2])));
            return;
        }
    }

    // 5. Equality (= a b ...) and distinct (distinct a b ...) on FP / RM
    if ((name == smtlib::EQUALS || name == smtlib::DISTINCT) && params.size() >= 2) {
        const Sort* s0 = params[0]->sort()->real_sort();
        auto pair_eq = [&](Term* a, Term* b) -> Term* {
            if (a == b) return th_.true_term();
            if (s0->is_rm_sort()) {
                return th_.mk_eq(rm_map_.at(a), rm_map_.at(b));
            }
            SymFpuTypeInfo fmt(s0);
            return ::symfpu::smtlibEqual<SymFpuSymTraits>(
                fmt, to_sym_unpacked(unpacked_map_.at(a)),
                to_sym_unpacked(unpacked_map_.at(b))).to_bool_term();
        };
        if (s0->is_rm_sort() || s0->is_fp_sort()) {
            if (name == smtlib::EQUALS) {
                if (params.size() == 2) {
                    bool_map_.emplace(cur, pair_eq(params[0], params[1]));
                } else {
                    std::vector<Term*> conj;
                    conj.reserve(params.size() - 1);
                    for (size_t i = 0; i + 1 < params.size(); ++i) {
                        conj.push_back(pair_eq(params[i], params[i + 1]));
                    }
                    bool_map_.emplace(cur, th_.mk_and(conj));
                }
            } else {
                std::vector<Term*> conj;
                for (size_t i = 0; i < params.size(); ++i) {
                    for (size_t j = i + 1; j < params.size(); ++j) {
                        conj.push_back(th_.mk_not(pair_eq(params[i], params[j])));
                    }
                }
                bool_map_.emplace(cur, th_.mk_and(conj));
            }
            return;
        }
    }

    // 6. (fp sign exp sig)
    if (name == smtlib::FP && params.size() == 3) {
        Term* em_args[2] = {params[1], params[2]};
        Term* em = th_.term(smtlib::CONCAT, em_args);
        Term* all_args[2] = {params[0], em};
        Term* packed = th_.term(smtlib::CONCAT, all_args);
        SymFpuTypeInfo fmt(sort);
        unpacked_map_.emplace(
            cur, from_sym_unpacked(::symfpu::unpack<SymFpuSymTraits>(
                     fmt, SymFpuSymBV<false>(packed))));
        return;
    }

    // 7. Unary FP arithmetic: fp.abs, fp.neg
    if (name == smtlib::FP_ABS && params.size() == 1) {
        SymFpuTypeInfo fmt(sort);
        unpacked_map_.emplace(
            cur, from_sym_unpacked(::symfpu::absolute<SymFpuSymTraits>(
                     fmt, to_sym_unpacked(unpacked_map_.at(params[0])))));
        return;
    }
    if (name == smtlib::FP_NEG && params.size() == 1) {
        SymFpuTypeInfo fmt(sort);
        unpacked_map_.emplace(
            cur, from_sym_unpacked(::symfpu::negate<SymFpuSymTraits>(
                     fmt, to_sym_unpacked(unpacked_map_.at(params[0])))));
        return;
    }

    // 8. Classification predicates
    if (params.size() == 1
        && (name == smtlib::FP_IS_NORMAL || name == smtlib::FP_IS_SUBNORMAL
            || name == smtlib::FP_IS_ZERO || name == smtlib::FP_IS_INFINITE
            || name == smtlib::FP_IS_NAN || name == smtlib::FP_IS_NEGATIVE
            || name == smtlib::FP_IS_POSITIVE)) {
        SymFpuTypeInfo fmt(params[0]->sort()->real_sort());
        SymUnpacked u0 = to_sym_unpacked(unpacked_map_.at(params[0]));
        SymFpuSymProp p(false);
        if (name == smtlib::FP_IS_NORMAL) p = ::symfpu::isNormal<SymFpuSymTraits>(fmt, u0);
        else if (name == smtlib::FP_IS_SUBNORMAL) p = ::symfpu::isSubnormal<SymFpuSymTraits>(fmt, u0);
        else if (name == smtlib::FP_IS_ZERO) p = ::symfpu::isZero<SymFpuSymTraits>(fmt, u0);
        else if (name == smtlib::FP_IS_INFINITE) p = ::symfpu::isInfinite<SymFpuSymTraits>(fmt, u0);
        else if (name == smtlib::FP_IS_NAN) p = ::symfpu::isNaN<SymFpuSymTraits>(fmt, u0);
        else if (name == smtlib::FP_IS_NEGATIVE) p = ::symfpu::isNegative<SymFpuSymTraits>(fmt, u0);
        else p = ::symfpu::isPositive<SymFpuSymTraits>(fmt, u0);
        bool_map_.emplace(cur, p.to_bool_term());
        return;
    }

    // 9. Comparisons (supporting binary & chainable n-ary): fp.leq, fp.lt, fp.geq, fp.gt, fp.eq
    if ((name == smtlib::FP_LEQ || name == smtlib::FP_LT || name == smtlib::FP_GEQ
         || name == smtlib::FP_GT || name == smtlib::FP_EQ)
        && params.size() >= 2) {
        SymFpuTypeInfo fmt(params[0]->sort()->real_sort());
        auto pair_cmp = [&](Term* a, Term* b) -> SymFpuSymProp {
            SymUnpacked ua = to_sym_unpacked(unpacked_map_.at(a));
            SymUnpacked ub = to_sym_unpacked(unpacked_map_.at(b));
            if (name == smtlib::FP_LEQ) return ::symfpu::lessThanOrEqual<SymFpuSymTraits>(fmt, ua, ub);
            if (name == smtlib::FP_LT) return ::symfpu::lessThan<SymFpuSymTraits>(fmt, ua, ub);
            if (name == smtlib::FP_GEQ) return ::symfpu::lessThanOrEqual<SymFpuSymTraits>(fmt, ub, ua);
            if (name == smtlib::FP_GT) return ::symfpu::lessThan<SymFpuSymTraits>(fmt, ub, ua);
            // fp.eq
            SymFpuSymProp not_nan = !(::symfpu::isNaN<SymFpuSymTraits>(fmt, ua))
                                 && !(::symfpu::isNaN<SymFpuSymTraits>(fmt, ub));
            SymFpuSymProp eq_or_z = ::symfpu::smtlibEqual<SymFpuSymTraits>(fmt, ua, ub)
                                 || (::symfpu::isZero<SymFpuSymTraits>(fmt, ua)
                                     && ::symfpu::isZero<SymFpuSymTraits>(fmt, ub));
            return not_nan && eq_or_z;
        };
        if (params.size() == 2) {
            bool_map_.emplace(cur, pair_cmp(params[0], params[1]).to_bool_term());
        } else {
            std::vector<Term*> conj;
            conj.reserve(params.size() - 1);
            for (size_t i = 0; i + 1 < params.size(); ++i) {
                conj.push_back(pair_cmp(params[i], params[i + 1]).to_bool_term());
            }
            bool_map_.emplace(cur, th_.mk_and(conj));
        }
        return;
    }

    // 10. Partial binary ops: fp.min, fp.max
    if ((name == smtlib::FP_MIN || name == smtlib::FP_MAX) && params.size() == 2) {
        bool is_min = (name == smtlib::FP_MIN);
        SymFpuTypeInfo fmt(sort);
        FunctionSymbol* uf = get_or_create_min_max_uf(
            is_min, sort->fp_exp_width(), sort->fp_sig_width());
        Term* p0 = word_blast_packed(params[0]);
        Term* p1 = word_blast_packed(params[1]);
        Term* uf_args[2] = {p0, p1};
        Term* zero_case = th_.term(uf, uf_args); // BitVec(1)
        SymUnpacked u0 = to_sym_unpacked(unpacked_map_.at(params[0]));
        SymUnpacked u1 = to_sym_unpacked(unpacked_map_.at(params[1]));
        SymUnpacked res = is_min
            ? ::symfpu::min<SymFpuSymTraits>(fmt, u0, u1, SymFpuSymProp(zero_case))
            : ::symfpu::max<SymFpuSymTraits>(fmt, u0, u1, SymFpuSymProp(zero_case));
        unpacked_map_.emplace(cur, from_sym_unpacked(res));
        return;
    }

    // 11. Remainder: fp.rem
    if (name == smtlib::FP_REM && params.size() == 2) {
        SymFpuTypeInfo fmt(sort);
        unpacked_map_.emplace(
            cur, from_sym_unpacked(::symfpu::remainder<SymFpuSymTraits>(
                     fmt,
                     to_sym_unpacked(unpacked_map_.at(params[0])),
                     to_sym_unpacked(unpacked_map_.at(params[1])))));
        return;
    }

    // 12. Rounded unary ops: fp.sqrt, fp.roundToIntegral
    if ((name == smtlib::FP_SQRT || name == smtlib::FP_RTI) && params.size() == 2) {
        SymFpuTypeInfo fmt(sort);
        SymFpuSymRM rm(rm_map_.at(params[0]));
        SymUnpacked u1 = to_sym_unpacked(unpacked_map_.at(params[1]));
        SymUnpacked res = (name == smtlib::FP_SQRT)
            ? ::symfpu::sqrt<SymFpuSymTraits>(fmt, rm, u1)
            : ::symfpu::roundToIntegral<SymFpuSymTraits>(fmt, rm, u1);
        unpacked_map_.emplace(cur, from_sym_unpacked(res));
        return;
    }

    // 13. Rounded binary ops: fp.add, fp.sub, fp.mul, fp.div
    if ((name == smtlib::FP_ADD || name == smtlib::FP_SUB
         || name == smtlib::FP_MUL || name == smtlib::FP_DIV)
        && params.size() == 3) {
        SymFpuTypeInfo fmt(sort);
        SymFpuSymRM rm(rm_map_.at(params[0]));
        SymUnpacked u1 = to_sym_unpacked(unpacked_map_.at(params[1]));
        SymUnpacked u2 = to_sym_unpacked(unpacked_map_.at(params[2]));
        if (name == smtlib::FP_ADD) {
            unpacked_map_.emplace(
                cur, from_sym_unpacked(::symfpu::add<SymFpuSymTraits>(
                         fmt, rm, u1, u2, SymFpuSymProp(true))));
        } else if (name == smtlib::FP_SUB) {
            SymUnpacked neg_u2 = ::symfpu::negate<SymFpuSymTraits>(fmt, u2);
            unpacked_map_.emplace(
                cur, from_sym_unpacked(::symfpu::add<SymFpuSymTraits>(
                         fmt, rm, u1, neg_u2, SymFpuSymProp(true))));
        } else if (name == smtlib::FP_MUL) {
            unpacked_map_.emplace(
                cur, from_sym_unpacked(::symfpu::multiply<SymFpuSymTraits>(fmt, rm, u1, u2)));
        } else {
            unpacked_map_.emplace(
                cur, from_sym_unpacked(::symfpu::divide<SymFpuSymTraits>(fmt, rm, u1, u2)));
        }
        return;
    }

    // 14. Fused multiply-add: fp.fma
    if (name == smtlib::FP_FMA && params.size() == 4) {
        SymFpuTypeInfo fmt(sort);
        SymFpuSymRM rm(rm_map_.at(params[0]));
        unpacked_map_.emplace(
            cur, from_sym_unpacked(::symfpu::fma<SymFpuSymTraits>(
                     fmt, rm,
                     to_sym_unpacked(unpacked_map_.at(params[1])),
                     to_sym_unpacked(unpacked_map_.at(params[2])),
                     to_sym_unpacked(unpacked_map_.at(params[3])))));
        return;
    }

    // 15. Partial conversions to BV: fp.to_sbv, fp.to_ubv
    if ((name == smtlib::FP_TO_SBV || name == smtlib::FP_TO_UBV) && params.size() == 2) {
        bool is_signed = (name == smtlib::FP_TO_SBV);
        const Sort* fp_s = params[1]->sort()->real_sort();
        uint32_t bv_w = sort->bitvec_width();
        FunctionSymbol* uf = get_or_create_sbv_ubv_uf(
            is_signed, fp_s->fp_exp_width(), fp_s->fp_sig_width(), bv_w);
        Term* rm_bv = rm_map_.at(params[0]);
        Term* fp_packed = word_blast_packed(params[1]);
        Term* uf_args[2] = {rm_bv, fp_packed};
        Term* undef_bv = th_.term(uf, uf_args);

        SymFpuTypeInfo fmt(fp_s);
        SymFpuSymRM rm(rm_bv);
        SymUnpacked u1 = to_sym_unpacked(unpacked_map_.at(params[1]));
        if (is_signed) {
            SymFpuSymBV<true> res = ::symfpu::convertFloatToSBV<SymFpuSymTraits>(
                fmt, rm, u1, bv_w, SymFpuSymBV<true>(undef_bv));
            bv_map_.emplace(cur, res.term());
        } else {
            SymFpuSymBV<false> res = ::symfpu::convertFloatToUBV<SymFpuSymTraits>(
                fmt, rm, u1, bv_w, SymFpuSymBV<false>(undef_bv));
            bv_map_.emplace(cur, res.term());
        }
        return;
    }

    // 16. Conversions into FP: to_fp, to_fp_unsigned
    if (name == smtlib::TO_FP) {
        SymFpuTypeInfo dst_fmt(sort);
        if (params.size() == 1 && params[0]->sort()->real_sort()->is_bitvec_sort()) {
            unpacked_map_.emplace(
                cur, from_sym_unpacked(::symfpu::unpack<SymFpuSymTraits>(
                         dst_fmt, SymFpuSymBV<false>(params[0]))));
            return;
        }
        if (params.size() == 2 && params[0]->sort()->real_sort()->is_rm_sort()) {
            SymFpuSymRM rm(rm_map_.at(params[0]));
            const Sort* s1 = params[1]->sort()->real_sort();
            if (s1->is_fp_sort()) {
                SymFpuTypeInfo src_fmt(s1);
                unpacked_map_.emplace(
                    cur, from_sym_unpacked(::symfpu::convertFloatToFloat<SymFpuSymTraits>(
                             src_fmt, dst_fmt, rm,
                             to_sym_unpacked(unpacked_map_.at(params[1])))));
                return;
            }
            if (s1->is_bitvec_sort()) {
                unpacked_map_.emplace(
                    cur, from_sym_unpacked(::symfpu::convertSBVToFloat<SymFpuSymTraits>(
                             dst_fmt, rm, SymFpuSymBV<true>(params[1]))));
                return;
            }
            if (s1->is_real_sort() || s1->is_int_sort()) {
                Rational rat;
                if (!eval_const_rational(params[1], rat)) {
                    throw std::runtime_error("Non-constant Real in to_fp cannot be word-blasted");
                }
                uint32_t eb = sort->fp_exp_width();
                uint32_t sb = sort->fp_sig_width();
                auto unpack_rm = [&](RoundingMode m) -> UnpackedTerms {
                    FpValue fv = FpValue::from_rational(eb, sb, m, rat);
                    ConcreteUnpacked cu = ::symfpu::unpack<SymFpuConcreteTraits>(
                        dst_fmt, SymFpuBv<false>(eb + sb, fv.as_ieee_bv()));
                    return from_concrete_unpacked(th_, cu);
                };
                RoundingMode crm;
                if (Theory::is_rm_const(params[0], &crm)) {
                    unpacked_map_.emplace(cur, unpack_rm(crm));
                    return;
                }
                Term* rm_bv = rm.term();
                UnpackedTerms res = unpack_rm(RoundingMode::RTZ);
                for (RoundingMode m : {RoundingMode::RTP, RoundingMode::RTN,
                                       RoundingMode::RNE, RoundingMode::RNA}) {
                    Term* cond = th_.mk_eq(
                        rm_bv, th_.bitvec_const(BigInt(static_cast<uint64_t>(m)), RM_BV_SIZE));
                    res = mk_unpacked_ite(th_, cond, unpack_rm(m), res);
                }
                unpacked_map_.emplace(cur, res);
                return;
            }
        }
    }

    if (name == smtlib::TO_FP_UNSIGNED && params.size() == 2) {
        SymFpuTypeInfo dst_fmt(sort);
        SymFpuSymRM rm(rm_map_.at(params[0]));
        unpacked_map_.emplace(
            cur, from_sym_unpacked(::symfpu::convertUBVToFloat<SymFpuSymTraits>(
                     dst_fmt, rm, SymFpuSymBV<false>(params[1]))));
        return;
    }

    throw std::logic_error("Unhandled FP term in FpWordBlaster: " + cur->to_string());
}

} // namespace helix::fp

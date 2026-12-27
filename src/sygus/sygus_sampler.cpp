#include "sygus/sygus_sampler.hpp"

#include "logic/smtlib_constants.hpp"
#include "theory/fp/fp_value.hpp"

#include <algorithm>
#include <cmath>
#include <limits>
#include <map>
#include <string>

namespace helix::sygus {

namespace {

constexpr uint32_t kMaxPartialWalkDepth = 256;

bool contains_val(const std::vector<ConcreteValue>& pool, const ConcreteValue& v) {
    for (const auto& x : pool) {
        if (x == v) return true;
    }
    return false;
}

void push_unique_val(std::vector<ConcreteValue>& pool, ConcreteValue v) {
    if (v.is_valid() && !contains_val(pool, v)) {
        pool.push_back(std::move(v));
    }
}

uint64_t bv_mask_u64(uint32_t w) noexcept {
    if (w == 0) return 0;
    if (w >= 64) return ~uint64_t{0};
    return (uint64_t{1} << w) - 1u;
}

} // namespace

// =========================================================================
// SygusSampler
// =========================================================================

SygusSampler::SygusSampler(Theory& th, SamplerOptions opts)
    : th_(th),
      opts_(opts),
      evaluator_(th, opts.default_on_unspecified_fp),
      rng_(opts.seed) {}

void SygusSampler::initialize(std::span<TermVariable* const> vars, size_t num_points) {
    samples_.clear();
    samples_.set_params(vars);
    seen_points_.clear();
    rng_.seed(opts_.seed);

    const size_t target = (num_points > 0) ? num_points : opts_.num_points;

    // 0-variable (ground) grammar: provide one empty point so evaluation and LazyTrie work uniformly.
    if (vars.empty()) {
        samples_.add_point(SamplePoint{});
        return;
    }

    // Pre-build boundary pools for all variable sorts.
    for (TermVariable* v : vars) {
        (void)boundary_values(v->sort());
    }

    // Seed deterministic boundary combinations first (all-same boundaries + pairwise cross edges).
    const size_t seed_budget = std::min(target, std::max<size_t>(12, target / 3));
    seed_deterministic_boundary_points(seed_budget);

    if (samples_.size() < target) {
        add_samples(target - samples_.size());
    }
}

bool SygusSampler::record_point_if_unique(SamplePoint pt) {
    if (opts_.deduplicate_points) {
        if (!seen_points_.insert(pt).second) {
            return false;
        }
    }
    samples_.add_point(std::move(pt));
    return true;
}

void SygusSampler::seed_deterministic_boundary_points(size_t target_points) {
    const auto& params = samples_.params();
    const size_t k = params.size();
    if (k == 0 || target_points == 0) return;

    std::vector<const std::vector<ConcreteValue>*> pools;
    pools.reserve(k);
    size_t max_pool = 0;
    for (TermVariable* v : params) {
        const auto& pool = boundary_values(v->sort());
        pools.push_back(&pool);
        max_pool = std::max(max_pool, pool.size());
    }
    if (max_pool == 0) return;

    // 1. Diagonal sweep: (pool_0[i % n0], pool_1[i % n1], ...) hits (0,0), (1,1), (-1,-1), (+0,+0), etc.
    for (size_t i = 0; i < max_pool && samples_.size() < target_points; ++i) {
        SamplePoint pt;
        pt.reserve(k);
        for (size_t j = 0; j < k; ++j) {
            const auto& p = *pools[j];
            pt.push_back(p.empty() ? sample_value(params[j]->sort()) : p[i % p.size()]);
        }
        record_point_if_unique(std::move(pt));
    }

    // 2. Shifted / asymmetric boundary pairs: hits (0,1), (1,0), (+0,-0), (-0,+0), ("ab","a"), etc.
    if (k >= 2 && samples_.size() < target_points) {
        const size_t small_cap = std::min<size_t>(max_pool, 6);
        for (size_t shift = 1; shift < small_cap && samples_.size() < target_points; ++shift) {
            for (size_t i = 0; i < small_cap && samples_.size() < target_points; ++i) {
                SamplePoint pt;
                pt.reserve(k);
                for (size_t j = 0; j < k; ++j) {
                    const auto& p = *pools[j];
                    size_t idx = (i + j * shift) % std::max<size_t>(1, p.size());
                    pt.push_back(p.empty() ? sample_value(params[j]->sort()) : p[idx]);
                }
                record_point_if_unique(std::move(pt));
            }
        }
    }
}

size_t SygusSampler::add_samples(size_t count) {
    const auto& params = samples_.params();
    if (params.empty() || count == 0) return 0;

    size_t added = 0;
    // Cap consecutive duplicate attempts so finite domains (e.g., single Bool) terminate cleanly.
    const size_t max_consecutive_dups = 64;
    size_t consecutive_dups = 0;

    while (added < count && consecutive_dups < max_consecutive_dups) {
        SamplePoint pt;
        pt.reserve(params.size());
        for (TermVariable* v : params) {
            pt.push_back(sample_value(v->sort()));
        }
        if (record_point_if_unique(std::move(pt))) {
            ++added;
            consecutive_dups = 0;
        } else {
            ++consecutive_dups;
        }
    }
    return added;
}

size_t SygusSampler::add_point(SamplePoint pt) {
    if (opts_.deduplicate_points && seen_points_.count(pt) > 0) {
        for (size_t i = 0; i < samples_.size(); ++i) {
            if (samples_.point(i) == pt) return i;
        }
    }
    if (opts_.deduplicate_points) {
        seen_points_.insert(pt);
    }
    return samples_.add_point(std::move(pt));
}

const std::vector<ConcreteValue>& SygusSampler::boundary_values(Sort* sort) {
    Sort* rs = sort->real_sort();
    auto it = boundary_cache_.find(rs);
    if (it != boundary_cache_.end()) return it->second;
    auto [ins, _] = boundary_cache_.emplace(rs, build_boundary_pool(rs));
    return ins->second;
}

std::vector<ConcreteValue> SygusSampler::build_boundary_pool(Sort* sort) {
    std::vector<ConcreteValue> pool;
    Sort* rs = sort->real_sort();

    if (rs->is_bool_sort()) {
        pool.push_back(ConcreteValue::from_bool(false));
        pool.push_back(ConcreteValue::from_bool(true));
        return pool;
    }

    if (rs->is_int_sort()) {
        static constexpr int64_t kIntBounds[] = {
            0, 1, -1, 2, -2, 3, -3, 4, -4, 7, 8, -8,
            15, 16, -16, 31, 32, 64, 127, 128, -128, 255, 256, 1024, -1024
        };
        pool.reserve(std::size(kIntBounds));
        for (int64_t v : kIntBounds) {
            pool.push_back(ConcreteValue::from_int(v));
        }
        return pool;
    }

    if (rs->is_real_sort()) {
        static constexpr std::pair<int64_t, int64_t> kRealBounds[] = {
            {0, 1}, {1, 1}, {-1, 1}, {2, 1}, {-2, 1},
            {1, 2}, {-1, 2}, {3, 2}, {-3, 2},
            {1, 3}, {-1, 3}, {1, 4}, {-1, 4},
            {1, 10}, {-1, 10}, {10, 1}, {-10, 1}
        };
        pool.reserve(std::size(kRealBounds));
        for (auto [n, d] : kRealBounds) {
            pool.push_back(ConcreteValue::from_real(n, d));
        }
        return pool;
    }

    if (rs->is_bitvec_sort()) {
        const uint32_t w = rs->bitvec_width();
        if (w <= 64) {
            const uint64_t mask = bv_mask_u64(w);
            const uint64_t min_s = uint64_t{1} << (w - 1u);
            const uint64_t max_s = min_s - 1u;
            push_unique_val(pool, ConcreteValue::from_bv(uint64_t{0}, w));
            push_unique_val(pool, ConcreteValue::from_bv(uint64_t{1}, w));
            push_unique_val(pool, ConcreteValue::from_bv(mask, w));
            push_unique_val(pool, ConcreteValue::from_bv(min_s, w));
            push_unique_val(pool, ConcreteValue::from_bv(max_s, w));
            push_unique_val(pool, ConcreteValue::from_bv(uint64_t{2}, w));
            push_unique_val(pool, ConcreteValue::from_bv((mask - 1u) & mask, w));
            push_unique_val(pool, ConcreteValue::from_bv((min_s + 1u) & mask, w));
            push_unique_val(pool, ConcreteValue::from_bv(0x5555555555555555ULL & mask, w));
            push_unique_val(pool, ConcreteValue::from_bv(0xAAAAAAAAAAAAAAAAULL & mask, w));
            for (uint32_t b = 0; b < w && pool.size() < 24; ++b) {
                push_unique_val(pool, ConcreteValue::from_bv(uint64_t{1} << b, w));
            }
        } else {
            BigInt mod = BigInt::pow2(w);
            BigInt all1 = mod - BigInt(1);
            BigInt min_s = BigInt::pow2(w - 1u);
            BigInt max_s = min_s - BigInt(1);
            push_unique_val(pool, ConcreteValue::from_bv(BigInt::zero(), w));
            push_unique_val(pool, ConcreteValue::from_bv(BigInt(1), w));
            push_unique_val(pool, ConcreteValue::from_bv(all1, w));
            push_unique_val(pool, ConcreteValue::from_bv(min_s, w));
            push_unique_val(pool, ConcreteValue::from_bv(max_s, w));
            push_unique_val(pool, ConcreteValue::from_bv(BigInt(2), w));
            push_unique_val(pool, ConcreteValue::from_bv(all1 - BigInt(1), w));
            for (uint32_t b : {uint32_t{4}, uint32_t{8}, uint32_t{16}, uint32_t{32}, uint32_t{64}}) {
                if (b < w) push_unique_val(pool, ConcreteValue::from_bv(BigInt::pow2(b), w));
            }
        }
        return pool;
    }

    if (rs->is_string_sort()) {
        static constexpr const char* kStrBounds[] = {
            "", "a", "b", "ab", "ba", "aa", "aba", "0", "1", "9", "01", "10", "a0", " ", "-"
        };
        pool.reserve(std::size(kStrBounds));
        for (const char* s : kStrBounds) {
            pool.push_back(ConcreteValue::from_ascii(s));
        }
        return pool;
    }

    if (rs->is_fp_sort()) {
        const uint32_t eb = rs->fp_exp_width();
        const uint32_t sb = rs->fp_sig_width();
        const uint32_t sig_bits = sb - 1u;
        auto add_fp = [&](const fp::FpValue& fv) {
            push_unique_val(pool, ConcreteValue::from_term_fallback(
                                      th_.fp_const(fv.as_ieee_bv(), eb, sb)));
        };
        add_fp(fp::FpValue::pos_zero(eb, sb));
        add_fp(fp::FpValue::neg_zero(eb, sb));
        add_fp(fp::FpValue::nan(eb, sb));
        add_fp(fp::FpValue::pos_inf(eb, sb));
        add_fp(fp::FpValue::neg_inf(eb, sb));
        add_fp(fp::FpValue::from_rational(eb, sb, fp::RoundingMode::RNE, Rational::value_of(1)));
        add_fp(fp::FpValue::from_rational(eb, sb, fp::RoundingMode::RNE, Rational::value_of(-1)));
        add_fp(fp::FpValue::from_rational(eb, sb, fp::RoundingMode::RNE, Rational::value_of(2)));
        add_fp(fp::FpValue::from_rational(eb, sb, fp::RoundingMode::RNE, Rational::value_of(-2)));
        add_fp(fp::FpValue::from_rational(eb, sb, fp::RoundingMode::RNE, Rational::value_of(1, 2)));
        add_fp(fp::FpValue::from_rational(eb, sb, fp::RoundingMode::RNE, Rational::value_of(-1, 2)));
        // Min/max subnormal and min/max normal values
        BigInt max_sig = BigInt::pow2(sig_bits) - BigInt(1);
        BigInt max_norm_exp = BigInt::pow2(eb) - BigInt(2);
        add_fp(fp::FpValue::from_components(false, eb, BigInt::zero(), sig_bits, BigInt(1)));
        add_fp(fp::FpValue::from_components(true, eb, BigInt::zero(), sig_bits, BigInt(1)));
        add_fp(fp::FpValue::from_components(false, eb, BigInt::zero(), sig_bits, max_sig));
        add_fp(fp::FpValue::from_components(true, eb, BigInt::zero(), sig_bits, max_sig));
        add_fp(fp::FpValue::from_components(false, eb, BigInt(1), sig_bits, BigInt::zero()));
        add_fp(fp::FpValue::from_components(true, eb, BigInt(1), sig_bits, BigInt::zero()));
        if (max_norm_exp >= BigInt(1)) {
            add_fp(fp::FpValue::from_components(false, eb, max_norm_exp, sig_bits, max_sig));
            add_fp(fp::FpValue::from_components(true, eb, max_norm_exp, sig_bits, max_sig));
        }
        return pool;
    }

    if (rs->is_rm_sort()) {
        pool.push_back(ConcreteValue::from_term_fallback(th_.rm_const(fp::RoundingMode::RNE)));
        pool.push_back(ConcreteValue::from_term_fallback(th_.rm_const(fp::RoundingMode::RNA)));
        pool.push_back(ConcreteValue::from_term_fallback(th_.rm_const(fp::RoundingMode::RTP)));
        pool.push_back(ConcreteValue::from_term_fallback(th_.rm_const(fp::RoundingMode::RTN)));
        pool.push_back(ConcreteValue::from_term_fallback(th_.rm_const(fp::RoundingMode::RTZ)));
        return pool;
    }

    if (rs->is_finite_field_sort()) {
        BigInt p(rs->indices()[0]);
        push_unique_val(pool, ConcreteValue::from_term_fallback(th_.ff_const(BigInt::zero(), p)));
        if (p > BigInt(1)) {
            push_unique_val(pool, ConcreteValue::from_term_fallback(th_.ff_const(BigInt(1), p)));
            push_unique_val(pool, ConcreteValue::from_term_fallback(th_.ff_const(p - BigInt(1), p)));
        }
        if (p > BigInt(2)) {
            push_unique_val(pool, ConcreteValue::from_term_fallback(th_.ff_const(BigInt(2), p)));
            push_unique_val(pool, ConcreteValue::from_term_fallback(th_.ff_const(BigInt::smt_div(p, BigInt(2)), p)));
        }
        return pool;
    }

    if (rs->is_reglan_sort()) {
        push_unique_val(pool, ConcreteValue::from_term_fallback(th_.term(smtlib::RE_NONE)));
        push_unique_val(pool, ConcreteValue::from_term_fallback(th_.term(smtlib::RE_ALL)));
        push_unique_val(pool, ConcreteValue::from_term_fallback(th_.term(smtlib::RE_ALLCHAR)));
        Term* empty_s[1] = {th_.string_lit("")};
        Term* a_s[1] = {th_.string_lit("a")};
        Term* re_a = th_.term(smtlib::STR_TO_RE, empty_s);
        push_unique_val(pool, ConcreteValue::from_term_fallback(re_a));
        Term* re_a_lit = th_.term(smtlib::STR_TO_RE, a_s);
        push_unique_val(pool, ConcreteValue::from_term_fallback(re_a_lit));
        Term* star_arg[1] = {re_a_lit};
        push_unique_val(pool, ConcreteValue::from_term_fallback(th_.term(smtlib::RE_STAR, star_arg)));
        return pool;
    }

    if (rs->is_datatype_sort()) {
        // Seed base constructors and shallow recursive values.
        const auto& ctors = rs->symbol()->dt_constructors();
        for (size_t ci = 0; ci < ctors.size(); ++ci) {
            if (ctors[ci].selectors.empty()) {
                FunctionSymbol* cfs = th_.instantiate_dt_constructor(rs->symbol(), ci, rs->args());
                push_unique_val(pool, ConcreteValue::from_term_fallback(th_.term(cfs)));
            }
        }
        for (size_t k = 0; k < 4; ++k) {
            ConcreteValue v = sample_datatype(rs, opts_.max_dt_depth);
            push_unique_val(pool, std::move(v));
        }
        return pool;
    }

    if (rs->is_array_sort()) {
        Sort* elem_sort = rs->args()[1];
        const auto& elem_bounds = boundary_values(elem_sort);
        FunctionSymbol* const_f = th_.get_const_array_fun(rs);
        for (size_t i = 0; i < std::min<size_t>(elem_bounds.size(), 3); ++i) {
            Term* et = evaluator_.to_term(elem_bounds[i], elem_sort);
            if (et) {
                Term* a1[1] = {et};
                push_unique_val(pool, ConcreteValue::from_term_fallback(th_.term(const_f, a1)));
            }
        }
        for (size_t k = 0; k < 3; ++k) {
            push_unique_val(pool, sample_array(rs, 1));
        }
        return pool;
    }

    // Uninterpreted sort: small finite model-value pool.
    std::string prefix = "@" + std::string(rs->symbol()->name()) + "_";
    for (uint32_t i = 0; i < 4; ++i) {
        FunctionSymbol* mv = th_.get_or_create_model_value(prefix + std::to_string(i), rs);
        push_unique_val(pool, ConcreteValue::from_term_fallback(th_.term(mv)));
    }
    return pool;
}

ConcreteValue SygusSampler::sample_value(Sort* sort, uint32_t depth) {
    if (!sort) return ConcreteValue::invalid();
    Sort* rs = sort->real_sort();

    // Boundary-biased sampling: with probability boundary_bias, draw from the boundary pool.
    if (depth == 0 && opts_.boundary_bias > 0.0) {
        std::uniform_real_distribution<double> u01(0.0, 1.0);
        if (u01(rng_) < opts_.boundary_bias) {
            const auto& pool = boundary_values(rs);
            if (!pool.empty()) {
                std::uniform_int_distribution<size_t> idx_dist(0, pool.size() - 1);
                return pool[idx_dist(rng_)];
            }
        }
    }

    if (rs->is_bool_sort()) return sample_bool();
    if (rs->is_int_sort()) return sample_int();
    if (rs->is_real_sort()) return sample_real();
    if (rs->is_bitvec_sort()) return sample_bv(rs->bitvec_width());
    if (rs->is_string_sort()) return sample_string();
    if (rs->is_fp_sort()) return sample_fp(rs->fp_exp_width(), rs->fp_sig_width());
    if (rs->is_rm_sort()) return sample_rm();
    if (rs->is_finite_field_sort()) return sample_ff(BigInt(rs->indices()[0]));
    if (rs->is_datatype_sort()) return sample_datatype(rs, opts_.max_dt_depth > depth ? (opts_.max_dt_depth - depth) : 0);
    if (rs->is_array_sort()) return sample_array(rs, depth);
    if (rs->is_reglan_sort()) return sample_reglan();
    return sample_uninterpreted(rs);
}

ConcreteValue SygusSampler::sample_bool() {
    return ConcreteValue::from_bool((rng_() & 1u) != 0);
}

ConcreteValue SygusSampler::sample_int() {
    uint64_t r = rng_();
    int64_t mag = 0;
    uint32_t bucket = static_cast<uint32_t>(r & 7u);
    if (bucket <= 4) {
        std::uniform_int_distribution<int64_t> d(-16, 16);
        mag = d(rng_);
    } else if (bucket <= 6) {
        std::uniform_int_distribution<int64_t> d(-512, 512);
        mag = d(rng_);
    } else {
        std::uniform_int_distribution<int64_t> d(-65536, 65536);
        mag = d(rng_);
    }
    return ConcreteValue::from_int(mag);
}

ConcreteValue SygusSampler::sample_real() {
    static constexpr int64_t kDens[] = {1, 2, 3, 4, 5, 8, 10};
    std::uniform_int_distribution<int64_t> nd(-64, 64);
    std::uniform_int_distribution<size_t> dd(0, std::size(kDens) - 1);
    return ConcreteValue::from_real(nd(rng_), kDens[dd(rng_)]);
}

ConcreteValue SygusSampler::sample_bv(uint32_t width) {
    if (width <= 64) {
        return ConcreteValue::from_bv(rng_() & bv_mask_u64(width), width);
    }
    BigInt acc = BigInt::zero();
    uint32_t rem = width;
    while (rem > 0) {
        uint32_t chunk = std::min<uint32_t>(rem, 64);
        uint64_t bits = rng_() & bv_mask_u64(chunk);
        acc = (acc << chunk) | BigInt(bits);
        rem -= chunk;
    }
    return ConcreteValue::from_bv(acc, width);
}

ConcreteValue SygusSampler::sample_string() {
    // Compact alphabet so contains/indexof/substr/replace/to_int hit non-trivially.
    static constexpr char kAlpha[] = {'a', 'b', 'c', '0', '1'};
    std::uniform_int_distribution<size_t> len_dist(0, 5);
    std::uniform_int_distribution<size_t> ch_dist(0, std::size(kAlpha) - 1);
    size_t len = len_dist(rng_);
    std::string s;
    s.reserve(len);
    for (size_t i = 0; i < len; ++i) {
        s.push_back(kAlpha[ch_dist(rng_)]);
    }
    return ConcreteValue::from_ascii(s);
}

ConcreteValue SygusSampler::sample_fp(uint32_t eb, uint32_t sb) {
    const uint32_t sig_bits = sb - 1u;
    bool sign = (rng_() & 1u) != 0;
    // Choose exponent in [0, 2^eb - 2] (normals + subnormals; NaN/Inf come from boundary pool).
    BigInt exp;
    if (eb <= 62) {
        uint64_t max_e = (uint64_t{1} << eb) - 2u;
        std::uniform_int_distribution<uint64_t> ed(0, max_e);
        exp = BigInt(ed(rng_));
    } else {
        exp = BigInt(rng_() & ((uint64_t{1} << 16) - 1u));
    }
    BigInt sig = BigInt::zero();
    uint32_t rem = sig_bits;
    while (rem > 0) {
        uint32_t chunk = std::min<uint32_t>(rem, 64);
        sig = (sig << chunk) | BigInt(rng_() & bv_mask_u64(chunk));
        rem -= chunk;
    }
    fp::FpValue fv = fp::FpValue::from_components(sign, eb, exp, sig_bits, sig);
    return ConcreteValue::from_term_fallback(th_.fp_const(fv.as_ieee_bv(), eb, sb));
}

ConcreteValue SygusSampler::sample_rm() {
    static constexpr fp::RoundingMode kRms[] = {
        fp::RoundingMode::RNE, fp::RoundingMode::RNA,
        fp::RoundingMode::RTP, fp::RoundingMode::RTN, fp::RoundingMode::RTZ
    };
    std::uniform_int_distribution<size_t> d(0, std::size(kRms) - 1);
    return ConcreteValue::from_term_fallback(th_.rm_const(kRms[d(rng_)]));
}

ConcreteValue SygusSampler::sample_ff(const BigInt& order) {
    if (order <= BigInt(1)) {
        return ConcreteValue::from_term_fallback(th_.ff_const(BigInt::zero(), order));
    }
    if (order.fits_u64()) {
        std::uniform_int_distribution<uint64_t> d(0, order.to_u64() - 1u);
        return ConcreteValue::from_term_fallback(th_.ff_const(BigInt(d(rng_)), order));
    }
    BigInt v = BigInt::smt_mod(BigInt(rng_()), order);
    return ConcreteValue::from_term_fallback(th_.ff_const(v, order));
}

ConcreteValue SygusSampler::sample_datatype(Sort* dt_sort, uint32_t max_depth) {
    Sort* rs = dt_sort->real_sort();
    SortSymbol* sym = rs->symbol();
    const auto& ctors = sym->dt_constructors();
    if (ctors.empty()) return ConcreteValue::invalid();

    std::vector<size_t> nullary_indices;
    std::vector<size_t> base_indices;
    std::vector<size_t> all_indices;
    all_indices.reserve(ctors.size());
    for (size_t ci = 0; ci < ctors.size(); ++ci) {
        all_indices.push_back(ci);
        FunctionSymbol* cfs = th_.instantiate_dt_constructor(sym, ci, rs->args());
        if (cfs->num_params() == 0) {
            nullary_indices.push_back(ci);
        }
        bool self_rec = false;
        for (Sort* ps : cfs->param_sorts()) {
            if (ps->real_sort()->equals_sort(rs)) {
                self_rec = true;
                break;
            }
        }
        if (!self_rec) base_indices.push_back(ci);
    }

    const auto& choices =
        (max_depth == 0 && !nullary_indices.empty()) ? nullary_indices :
        (max_depth == 0 && !base_indices.empty())    ? base_indices :
                                                       all_indices;
    std::uniform_int_distribution<size_t> cd(0, choices.size() - 1);
    size_t chosen = choices[cd(rng_)];
    FunctionSymbol* cfs = th_.instantiate_dt_constructor(sym, chosen, rs->args());
    if (cfs->num_params() == 0) {
        return ConcreteValue::from_term_fallback(th_.term(cfs));
    }
    const uint32_t child_depth =
        (max_depth > 0) ? (opts_.max_dt_depth - max_depth + 1u) : (opts_.max_dt_depth + 1u);
    if (child_depth > opts_.max_dt_depth + 4u) return ConcreteValue::invalid();
    std::vector<Term*> args;
    args.reserve(cfs->num_params());
    for (Sort* ps : cfs->param_sorts()) {
        ConcreteValue cv = sample_value(ps, child_depth);
        if (!cv.is_valid()) return ConcreteValue::invalid();
        Term* tv = evaluator_.to_term(cv, ps);
        if (!tv) return ConcreteValue::invalid();
        args.push_back(tv);
    }
    return ConcreteValue::from_term_fallback(th_.term(cfs, args));
}

ConcreteValue SygusSampler::sample_array(Sort* arr_sort, uint32_t depth) {
    Sort* rs = arr_sort->real_sort();
    Sort* idx_sort = rs->args()[0];
    Sort* elem_sort = rs->args()[1];

    ConcreteValue def_v = sample_value(elem_sort, depth + 1);
    if (!def_v.is_valid()) return ConcreteValue::invalid();
    Term* def_t = evaluator_.to_term(def_v, elem_sort);
    if (!def_t) return ConcreteValue::invalid();

    FunctionSymbol* const_f = th_.get_const_array_fun(rs);
    Term* c1[1] = {def_t};
    Term* base = th_.term(const_f, c1);

    std::uniform_int_distribution<uint32_t> nst_dist(0, opts_.max_array_stores);
    uint32_t nstores = (depth > 1) ? 0u : nst_dist(rng_);
    if (nstores == 0) {
        return ConcreteValue::from_term_fallback(base);
    }

    // Build canonical store map sorted by index Term::id() (matching SygusEvaluator::canonical_store_term).
    std::map<uint32_t, std::pair<Term*, Term*>> overrides;
    for (uint32_t s = 0; s < nstores; ++s) {
        ConcreteValue iv = sample_value(idx_sort, depth + 1);
        ConcreteValue ev = sample_value(elem_sort, depth + 1);
        if (!iv.is_valid() || !ev.is_valid()) continue;
        Term* it = evaluator_.to_term(iv, idx_sort);
        Term* et = evaluator_.to_term(ev, elem_sort);
        if (!it || !et || et == def_t) continue;
        overrides[it->id()] = {it, et};
    }

    FunctionSymbol* store_f = th_.get_store_fun(rs);
    Term* acc = base;
    for (const auto& [_, kv] : overrides) {
        acc = th_.term(store_f, acc, kv.first, kv.second);
    }
    return ConcreteValue::from_term_fallback(acc);
}

ConcreteValue SygusSampler::sample_reglan() {
    const auto& pool = boundary_values(th_.get_reglan_sort());
    if (pool.empty()) return ConcreteValue::invalid();
    std::uniform_int_distribution<size_t> d(0, pool.size() - 1);
    return pool[d(rng_)];
}

ConcreteValue SygusSampler::sample_uninterpreted(Sort* s) {
    const auto& pool = boundary_values(s);
    if (pool.empty()) return ConcreteValue::invalid();
    std::uniform_int_distribution<size_t> d(0, pool.size() - 1);
    return pool[d(rng_)];
}

ConcreteValue SygusSampler::evaluate(Term* t, size_t point_idx) {
    if (!t || point_idx >= samples_.size()) return ConcreteValue::invalid();
    return evaluator_.eval_point(t, samples_, point_idx);
}

EvalCheckResult SygusSampler::evaluate_checked(Term* t, size_t point_idx) {
    ConcreteValue v = evaluate(t, point_idx);
    return {v, !v.is_valid()};
}

bool SygusSampler::is_partial_at(Term* t, size_t point_idx) {
    return !evaluate(t, point_idx).is_valid();
}

bool SygusSampler::has_partial_subterm_at(Term* t, size_t point_idx) {
    if (!t || point_idx >= samples_.size()) return true;
    std::unordered_set<Term*> visited;
    std::vector<std::pair<Term*, uint32_t>> st;
    st.emplace_back(t, 0u);
    while (!st.empty()) {
        auto [cur, depth] = st.back();
        st.pop_back();
        if (!cur || depth > kMaxPartialWalkDepth) return true;
        while (cur->is_annotated()) cur = cur->as_annot()->subterm();
        if (!visited.insert(cur).second) continue;

        if (!evaluate(cur, point_idx).is_valid()) {
            return true;
        }
        if (cur->is_application()) {
            auto* app = cur->as_app();
            for (Term* p : app->parameters()) {
                st.emplace_back(p, depth + 1u);
            }
        }
    }
    return false;
}

// =========================================================================
// LazyTrie
// =========================================================================

uint32_t LazyTrie::alloc_node(Term* t, std::vector<ConcreteValue> vals) {
    uint32_t id = static_cast<uint32_t>(nodes_.size());
    nodes_.emplace_back();
    nodes_[id].term = t;
    nodes_[id].prefix_vals = std::move(vals);
    return id;
}

void LazyTrie::clear() {
    nodes_.clear();
    num_classes_ = 0;
    total_evals_ = 0;
}

LazyTrie::InsertResult LazyTrie::add(Term* candidate, SygusSampler& sampler) {
    if (!candidate) return {nullptr, false, false};

    if (nodes_.empty()) {
        nodes_.emplace_back();
    }

    const size_t total_pts = sampler.num_points();
    uint32_t cur = 0;
    size_t depth = 0;
    std::vector<ConcreteValue> cand_vals;

    auto eval_cand_at = [&](size_t idx) -> ConcreteValue {
        while (cand_vals.size() <= idx) {
            size_t p = cand_vals.size();
            ConcreteValue v = sampler.evaluate(candidate, p);
            ++total_evals_;
            if (!v.is_valid()) return ConcreteValue::invalid();
            cand_vals.push_back(std::move(v));
        }
        return cand_vals[idx];
    };

    auto eval_existing_at = [&](Term* existing, std::vector<ConcreteValue>& evals,
                                size_t idx) -> ConcreteValue {
        while (evals.size() <= idx) {
            size_t p = evals.size();
            ConcreteValue v = sampler.evaluate(existing, p);
            ++total_evals_;
            if (!v.is_valid()) return ConcreteValue::invalid();
            evals.push_back(std::move(v));
        }
        return evals[idx];
    };

    while (true) {
        // Case 1: Empty root node -> store immediately with 0 evaluations!
        if (nodes_[cur].term == nullptr && nodes_[cur].children.empty()) {
            nodes_[cur].term = candidate;
            nodes_[cur].prefix_vals = std::move(cand_vals);
            ++num_classes_;
            return {candidate, true, false};
        }

        // Case 2: Leaf holding an existing representative.
        if (nodes_[cur].term != nullptr) {
            Term* existing = nodes_[cur].term;
            if (existing == candidate) {
                return {existing, false, false};
            }
            std::vector<ConcreteValue> existing_vals = std::move(nodes_[cur].prefix_vals);

            size_t d = depth;
            while (d < total_pts) {
                ConcreteValue v_new = eval_cand_at(d);
                if (!v_new.is_valid()) {
                    // Candidate is partial at point `d`: preserve existing leaf untouched.
                    nodes_[cur].term = existing;
                    nodes_[cur].prefix_vals = std::move(existing_vals);
                    return {candidate, false, true};
                }
                ConcreteValue v_old = eval_existing_at(existing, existing_vals, d);
                if (!v_old.is_valid()) {
                    // Existing representative turned out to be partial at point `d`:
                    // evict it so the total candidate takes ownership of this class.
                    nodes_[cur].term = candidate;
                    nodes_[cur].prefix_vals = std::move(cand_vals);
                    return {candidate, true, false};
                }
                if (v_old != v_new) {
                    // Diverged at `d`: expand chain from `depth` to `d` and split into two leaves.
                    nodes_[cur].term = nullptr;
                    nodes_[cur].prefix_vals.clear();
                    for (size_t k = depth; k < d; ++k) {
                        uint32_t next_id = alloc_node(nullptr, {});
                        nodes_[cur].children.emplace(cand_vals[k], next_id);
                        cur = next_id;
                    }
                    uint32_t old_child = alloc_node(existing, std::move(existing_vals));
                    uint32_t new_child = alloc_node(candidate, std::move(cand_vals));
                    nodes_[cur].children.emplace(std::move(v_old), old_child);
                    nodes_[cur].children.emplace(std::move(v_new), new_child);
                    ++num_classes_;
                    return {candidate, true, false};
                }
                ++d;
            }

            // Agreed on every sample point in `sampler` -> candidate equivalence collision!
            nodes_[cur].term = existing;
            nodes_[cur].prefix_vals = std::move(existing_vals);
            return {existing, false, false};
        }

        // Case 3: Internal branching node.
        if (depth >= total_pts) {
            return {candidate, false, true};
        }
        ConcreteValue v_new = eval_cand_at(depth);
        if (!v_new.is_valid()) {
            return {candidate, false, true};
        }
        auto it = nodes_[cur].children.find(v_new);
        if (it == nodes_[cur].children.end()) {
            uint32_t leaf = alloc_node(candidate, std::move(cand_vals));
            nodes_[cur].children.emplace(std::move(v_new), leaf);
            ++num_classes_;
            return {candidate, true, false};
        }
        cur = it->second;
        ++depth;
    }
}

} // namespace helix::sygus

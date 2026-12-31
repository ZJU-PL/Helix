#pragma once

#include "opt/optsmt.hpp"
#include "logic/bigint.hpp"
#include "logic/smtlib_constants.hpp"
#include "logic/term_utils.hpp"

#include <algorithm>
#include <chrono>
#include <string>
#include <string_view>
#include <vector>

namespace helix::opt::detail {

inline std::string opt_reason_str(ReasonUnknown r) {
    switch (r) {
        case ReasonUnknown::NONE: return "";
        case ReasonUnknown::MEMOUT: return "memout";
        case ReasonUnknown::TIMEOUT: return "timeout";
        case ReasonUnknown::INCOMPLETE: return "incomplete";
        case ReasonUnknown::CANCELLED: return "cancelled";
        case ReasonUnknown::CRASHED: return "crashed";
        case ReasonUnknown::RESOURCE_OUT: return "resource out";
    }
    return "unknown";
}

struct ScopedPop {
    HelixSolver& s;
    explicit ScopedPop(HelixSolver& solver) : s(solver) { s.push(1); }
    ~ScopedPop() { s.pop(1); }
};

// Track speculative trial pushes (inspired by Z3's optsmt::scoped_pushes) so
// monotonically proven bounds remain asserted inside the objective scope.
class ScopedPushes {
public:
    explicit ScopedPushes(HelixSolver& solver) : s_(solver) {}
    ~ScopedPushes() { reset(); }
    ScopedPushes(const ScopedPushes&) = delete;
    ScopedPushes& operator=(const ScopedPushes&) = delete;

    void push() {
        s_.push(1);
        ++count_;
    }

    void pop() {
        if (count_ > 0) {
            s_.pop(1);
            --count_;
        }
    }

    void reset() {
        if (count_ > 0) {
            s_.pop(count_);
            count_ = 0;
        }
    }

private:
    HelixSolver& s_;
    uint32_t count_ = 0;
};

class ScopedOptBudget {
public:
    ScopedOptBudget(HelixSolver& s, int64_t budget_ms, int64_t budget_rlimit = 0)
        : s_(s),
          budget_ms_(budget_ms),
          orig_ms_(s.options().timeout_ms()),
          budget_rlimit_(budget_rlimit),
          orig_rlimit_(s.options().resource_limit()),
          start_(std::chrono::steady_clock::now()) {}

    ~ScopedOptBudget() {
        if (modified_) {
            s_.set_option(":timeout", orig_ms_);
        }
        if (rlimit_modified_) {
            s_.set_option(smtlib::REPRODUCIBLE_RESOURCE_LIMIT, orig_rlimit_);
        }
    }

    void charge(uint64_t ticks) noexcept { used_rlimit_ += ticks; }
    uint64_t used_rlimit() const noexcept { return used_rlimit_; }

    bool expired_or_clamp() {
        if (budget_ms_ > 0) {
            int64_t elapsed = std::chrono::duration_cast<std::chrono::milliseconds>(
                std::chrono::steady_clock::now() - start_).count();
            int64_t rem = budget_ms_ - elapsed;
            if (rem <= 0) return true;
            int64_t eff = (orig_ms_ > 0) ? std::min(orig_ms_, rem) : rem;
            s_.set_option(":timeout", eff);
            modified_ = true;
        }
        if (budget_rlimit_ > 0) {
            if (used_rlimit_ >= static_cast<uint64_t>(budget_rlimit_)) return true;
            int64_t rem_r = static_cast<int64_t>(static_cast<uint64_t>(budget_rlimit_) - used_rlimit_);
            int64_t eff_r = (orig_rlimit_ > 0) ? std::min(orig_rlimit_, rem_r) : rem_r;
            s_.set_option(smtlib::REPRODUCIBLE_RESOURCE_LIMIT, eff_r);
            rlimit_modified_ = true;
        }
        return false;
    }

    int64_t remaining_rlimit() const noexcept {
        if (budget_rlimit_ <= 0) return 0;
        if (used_rlimit_ >= static_cast<uint64_t>(budget_rlimit_)) return 1;
        return static_cast<int64_t>(static_cast<uint64_t>(budget_rlimit_) - used_rlimit_);
    }

private:
    HelixSolver& s_;
    int64_t budget_ms_ = 0;
    int64_t orig_ms_ = 0;
    int64_t budget_rlimit_ = 0;
    int64_t orig_rlimit_ = 0;
    uint64_t used_rlimit_ = 0;
    std::chrono::steady_clock::time_point start_;
    bool modified_ = false;
    bool rlimit_modified_ = false;
};

inline Term* mk_cmp(Theory& th, std::string_view op, Term* a, Term* b) {
    Sort* s = a->sort();
    Sort* s2[2] = {s, s};
    return th.term(th.get_function(op, s2), a, b);
}

inline Term* eval_term(HelixSolver& s, Term* t) {
    Term* arr[1] = {t};
    auto vals = s.get_value(arr);
    return vals.empty() ? nullptr : vals[0].value;
}

inline bool term_to_rational(Term* t, Rational& out) {
    if (!t || !t->is_constant()) return false;
    if (t->sort()->is_numeric_sort()) {
        out = t->as_const()->rational();
        return true;
    }
    if (t->sort()->is_bitvec_sort()) {
        out = Rational::value_of(t->as_const()->as_bigint());
        return true;
    }
    return false;
}

inline bool term_to_bigint(Term* t, BigInt& out) {
    if (!t || !t->is_constant()) return false;
    if (t->sort()->is_bitvec_sort()) {
        out = t->as_const()->as_bigint();
        return true;
    }
    if (t->sort()->is_int_sort() || (t->sort()->is_real_sort() && t->as_const()->rational().is_integral())) {
        out = t->as_const()->rational().numerator();
        return true;
    }
    return false;
}

inline Term* mk_neg_term(Theory& th, Term* t) {
    Sort* s = t->sort();
    if (s->is_bitvec_sort()) {
        Sort* s1[1] = {s};
        return th.term(th.get_function(smtlib::BVNOT, s1), t);
    }
    Sort* s1[1] = {s};
    return th.term(th.get_function(smtlib::MINUS, s1), t);
}

inline OptValue adjust_result_val(const OptValue& v, bool is_max, bool is_bv, uint32_t bv_width) {
    if (is_max) return v;
    if (is_bv) {
        if (!v.is_finite()) return v.negate();
        BigInt max_u = (BigInt(1) << bv_width) - BigInt(1);
        return OptValue::from_rational(Rational::value_of(max_u - v.finite.numerator()));
    }
    return v.negate();
}

inline void save_model(HelixSolver& s, OptSmtResult& res,
                const OptSmtConfig* cfg = nullptr,
                std::vector<Term*>* out_extra = nullptr) {
    if (cfg && !cfg->capture_models && !cfg->on_model) return;
    res.have_model = true;
    capture_solver_model(s, res.const_model, res.model_string,
                         res.func_interps, res.sort_universes, res.div_zero_interps,
                         res.fp_partial_interps, res.unmaterialized_strings);
    if (cfg && cfg->on_model) {
        OptModelSnapshot snap;
        snap.available = true;
        snap.const_interps = res.const_model;
        snap.model_string = res.model_string;
        snap.func_interps = res.func_interps;
        snap.sort_universes = res.sort_universes;
        snap.div_zero_interps = res.div_zero_interps;
        snap.fp_partial_interps = res.fp_partial_interps;
        snap.unmaterialized_strings = res.unmaterialized_strings;
        cfg->on_model(snap);
        if (out_extra && cfg->drain_extra_hard) {
            auto extra = cfg->drain_extra_hard();
            out_extra->insert(out_extra->end(), extra.begin(), extra.end());
        }
    }
}


inline Term* mk_bv_bit_eq(Theory& th, Term* obj, uint32_t bit_idx, bool bit_val) {
    std::string sb = std::to_string(bit_idx);
    std::string_view idxs[2] = {sb, sb};
    Sort* ps[1] = {obj->sort()};
    FunctionSymbol* ext = th.get_function_with_result(smtlib::EXTRACT, idxs, nullptr, ps);
    Term* bit_term = th.term(ext, obj);
    return th.mk_eq(bit_term, th.bitvec_const(BigInt(bit_val ? 1 : 0), 1));
}

// Model-guided MSB-first BitVec maximization (OBV-BS):
// Commits each decided bit into the scoped solver (`assert_term`) and probes the next
// undecided bit with a single assumption (O(w) clauses/assumptions total, full learned-clause
// preservation). Defers bit assertions while the current SAT model remains live so consecutive
// model hits cost zero solver calls and full model serialization runs only once at convergence
// (unless an `on_model` callback is registered).

} // namespace helix::opt::detail

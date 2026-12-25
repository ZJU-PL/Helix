#include "mcsat/l2o.hpp"

#include "mcsat/na_feasible_set_db.hpp"

#include <gmp.h>
#include <poly/feasibility_set.h>
#include <poly/interval.h>
#include <poly/value.h>

#include <algorithm>
#include <cmath>
#include <limits>
#include <unordered_map>
#include <unordered_set>
#include <vector>

namespace helix::mcsat {

namespace {

constexpr double kEps = 1e-7;
constexpr double kMaxCost = 1e100;
constexpr double kMaxCoord = 1e15;
constexpr uint64_t kMaxHintDenom = 1024;
constexpr uint32_t kMaxIter = 1000;
constexpr uint32_t kMaxCalls = 4000;
constexpr double kRealAccel = 1.2;
constexpr double kRealMinStep = 1e-8;
constexpr int kMaxEvalDepth = 512;

inline bool approx_eq(double x, double y) noexcept {
    return std::fabs(x - y) <= kEps * std::fmax(1.0, std::fmax(std::fabs(x), std::fabs(y)));
}

inline double safe_lp_to_double(const lp_value_t* v) noexcept {
    if (!v) return 0.0;
    if (v->type == LP_VALUE_MINUS_INFINITY) return -std::numeric_limits<double>::infinity();
    if (v->type == LP_VALUE_PLUS_INFINITY) return std::numeric_limits<double>::infinity();
    if (v->type == LP_VALUE_NONE) return 0.0;
    double d = lp_value_to_double(v);
    return std::isfinite(d) ? d : 0.0;
}

double rational_to_double(const Rational& r) {
    if (!r.is_rational()) return 0.0;
    if (r.is_small()) {
        return static_cast<double>(r.small_num()) / static_cast<double>(r.small_den());
    }
    mpq_t q;
    mpq_init(q);
    BigInt n = r.numerator();
    BigInt d = r.denominator();
    mpz_set(mpq_numref(q), n.raw());
    mpz_set(mpq_denref(q), d.raw());
    double res = mpq_get_d(q);
    mpq_clear(q);
    return res;
}

// Fast integer exponentiation for polynomial evaluation.
inline double fast_ipow(double base, uint32_t exp) noexcept {
    if (exp == 1) return base;
    if (exp == 2) return base * base;
    if (exp == 3) return base * base * base;
    double res = 1.0;
    double cur = base;
    uint32_t e = exp;
    while (e > 0) {
        if (e & 1u) res *= cur;
        e >>= 1;
        if (e > 0) cur *= cur;
    }
    return res;
}

// Converts a finite double into an exact Rational with denominator <= max_den
// via continued-fraction convergents (avoiding 52-bit denominator blowup in LibPoly).
bool double_to_capped_rational(double x, uint64_t max_den, Rational& out) {
    if (!std::isfinite(x)) return false;
    if (x == 0.0) {
        out = Rational::zero();
        return true;
    }
    const bool neg = (x < 0.0);
    const double ax = std::fabs(x);
    constexpr double kMaxExactInt = 4503599627370496.0; // 2^52
    if (ax >= kMaxExactInt) return false;

    const double fl = std::floor(ax);
    const int64_t a0 = static_cast<int64_t>(fl);
    const double frac = ax - fl;
    if (frac <= 1e-12) {
        out = Rational::value_of(neg ? -a0 : a0);
        return true;
    }
    if (1.0 - frac <= 1e-12) {
        out = Rational::value_of(neg ? -(a0 + 1) : (a0 + 1));
        return true;
    }

    // Convergents p/q for frac in (0, 1):
    //   p_{-1} = 1, q_{-1} = 0
    //   p_0    = 0, q_0    = 1
    uint64_t p_prev = 1, q_prev = 0;
    uint64_t p_cur = 0, q_cur = 1;
    double r = frac;
    for (int step = 0; step < 64; ++step) {
        if (r <= 1e-12) break;
        const double inv = 1.0 / r;
        if (!std::isfinite(inv) || inv > static_cast<double>(max_den) * 2.0) {
            break;
        }
        const uint64_t a = static_cast<uint64_t>(std::floor(inv));
        if (a == 0) break;
        const uint64_t p_next = a * p_cur + p_prev;
        const uint64_t q_next = a * q_cur + q_prev;
        if (q_next > max_den) {
            // Check best semi-convergent (mediant) with denominator <= max_den.
            if (q_cur > 0 && q_prev <= max_den) {
                const uint64_t k = (max_den - q_prev) / q_cur;
                if (k > 0) {
                    const uint64_t pm = k * p_cur + p_prev;
                    const uint64_t qm = k * q_cur + q_prev;
                    const double err_m =
                        std::fabs(static_cast<double>(pm) / static_cast<double>(qm) - frac);
                    const double err_c =
                        std::fabs(static_cast<double>(p_cur) / static_cast<double>(q_cur) - frac);
                    if (err_m < err_c) {
                        p_cur = pm;
                        q_cur = qm;
                    }
                }
            }
            break;
        }
        p_prev = p_cur;
        q_prev = q_cur;
        p_cur = p_next;
        q_cur = q_next;
        r = inv - static_cast<double>(a);
    }

    BigInt num = BigInt(a0) * BigInt(q_cur) + BigInt(p_cur);
    if (neg) num = -num;
    out = Rational::value_of(num, BigInt(q_cur));
    return true;
}

struct DoubleInterval {
    double lo = -std::numeric_limits<double>::infinity();
    double hi = std::numeric_limits<double>::infinity();
    bool lo_open = true;
    bool hi_open = true;
    bool is_point = false;

    bool contains(double x) const noexcept {
        if (is_point) return approx_eq(x, lo);
        if (lo_open ? !(x > lo) : !(x >= lo)) return false;
        if (hi_open ? !(x < hi) : !(x <= hi)) return false;
        return true;
    }
};

struct L2OVar {
    TermId pos_term = kNullTerm;
    VariableId var_id = kNullVar;
    VarType type = VarType::REAL;
    bool fixed = false;
    const lp_feasibility_set_t* fs = nullptr;
    std::vector<DoubleInterval> intervals;
    std::vector<double> fs_samples;
    std::vector<size_t> assertions;
};

struct L2OContext {
    const McsatTermTable& terms;
    const VariableDB& var_db;
    std::vector<TermId> active_assertions;
    std::vector<L2OVar> vars;
    std::vector<double> values;
    std::vector<int32_t> term_to_var; // indexed by term_index(pos_term), -1 if not a var
    std::vector<TermId> arith_ite_terms;
    std::vector<double> assertion_costs;
    double total_cost = 0.0;
    uint32_t calls = 0;

    L2OContext(const McsatTermTable& t, const VariableDB& vdb)
        : terms(t), var_db(vdb), term_to_var(t.num_terms(), -1) {}

    bool in_feasible_intervals(size_t vi, double x) const noexcept {
        const auto& ivs = vars[vi].intervals;
        if (ivs.empty()) return true;
        for (const auto& iv : ivs) {
            if (iv.contains(x)) return true;
        }
        return false;
    }

    // Clamp `x` to the nearest closed boundary if it stepped outside feasible intervals.
    bool project_to_feasible(size_t vi, double x, double& out) const noexcept {
        const auto& ivs = vars[vi].intervals;
        if (ivs.empty()) {
            out = x;
            return true;
        }
        for (const auto& iv : ivs) {
            if (iv.contains(x)) {
                out = x;
                return true;
            }
        }
        double best_dist = std::numeric_limits<double>::infinity();
        double best_val = 0.0;
        bool found = false;
        const bool is_int = (vars[vi].type == VarType::INT);
        for (const auto& iv : ivs) {
            if (iv.is_point) {
                double d = std::fabs(x - iv.lo);
                if (d < best_dist) {
                    best_dist = d;
                    best_val = iv.lo;
                    found = true;
                }
                continue;
            }
            if (std::isfinite(iv.lo)) {
                double cand = iv.lo;
                if (is_int) {
                    cand = iv.lo_open ? std::floor(iv.lo + 1.0) : std::ceil(iv.lo);
                } else if (iv.lo_open) {
                    cand = iv.lo + kEps * std::fmax(1.0, std::fabs(iv.lo));
                }
                if (iv.contains(cand)) {
                    double d = std::fabs(x - cand);
                    if (d < best_dist) {
                        best_dist = d;
                        best_val = cand;
                        found = true;
                    }
                }
            }
            if (std::isfinite(iv.hi)) {
                double cand = iv.hi;
                if (is_int) {
                    cand = iv.hi_open ? std::ceil(iv.hi - 1.0) : std::floor(iv.hi);
                } else if (iv.hi_open) {
                    cand = iv.hi - kEps * std::fmax(1.0, std::fabs(iv.hi));
                }
                if (iv.contains(cand)) {
                    double d = std::fabs(x - cand);
                    if (d < best_dist) {
                        best_dist = d;
                        best_val = cand;
                        found = true;
                    }
                }
            }
        }
        if (found) out = best_val;
        return found;
    }

    double eval_arith_term(TermId pos_t, int depth) const {
        if (depth > kMaxEvalDepth) return 0.0;
        const TermNode& n = terms.node(pos_t);
        if (n.kind == TermKind::ARITH_VAR) {
            const int32_t vi = term_to_var[term_index(pos_t)];
            return (vi >= 0) ? values[static_cast<size_t>(vi)] : 0.0;
        }
        if (n.kind == TermKind::ARITH_CONST) {
            return rational_to_double(n.const_val);
        }
        if (n.kind == TermKind::ARITH_ITE) {
            const bool c = eval_bool(n.children[0], depth + 1);
            return eval_rpoly(c ? n.ite_then : n.ite_else, depth + 1);
        }
        return 0.0;
    }

    double eval_poly(const CanonicalPoly& p, int depth) const {
        double sum = 0.0;
        for (const auto& m : p.terms) {
            double prod = mpz_get_d(m.coeff.raw());
            for (const auto& [v_term, exp] : m.vars) {
                const double base = eval_arith_term(v_term, depth + 1);
                prod *= fast_ipow(base, exp);
            }
            sum += prod;
        }
        return sum;
    }

    double eval_rpoly(const RationalPoly& rp, int depth) const {
        const double num = eval_poly(rp.num, depth + 1);
        if (rp.den.is_one()) return num;
        const double den = mpz_get_d(rp.den.raw());
        return (den != 0.0) ? (num / den) : 0.0;
    }

    bool eval_bool(TermId t, int depth) const {
        if (t == kTrueTerm) return true;
        if (t == kFalseTerm) return false;
        if (depth > kMaxEvalDepth) return false;

        const bool neg = is_neg_term(t);
        const TermId pos = unsigned_term(t);
        const TermNode& n = terms.node(pos);
        bool res = false;

        switch (n.kind) {
            case TermKind::BOOL_CONST:
                res = true;
                break;
            case TermKind::BOOL_VAR: {
                const int32_t vi = term_to_var[term_index(pos)];
                res = (vi >= 0) ? (values[static_cast<size_t>(vi)] != 0.0) : false;
                break;
            }
            case TermKind::POLY_EQ0: {
                const double v = eval_poly(n.poly, depth + 1);
                res = std::isfinite(v) && approx_eq(v, 0.0);
                break;
            }
            case TermKind::POLY_GE0: {
                const double v = eval_poly(n.poly, depth + 1);
                res = std::isfinite(v) ? (v >= 0.0) : (v > 0.0);
                break;
            }
            case TermKind::OR: {
                res = false;
                for (TermId c : n.children) {
                    if (eval_bool(c, depth + 1)) {
                        res = true;
                        break;
                    }
                }
                break;
            }
            case TermKind::XOR: {
                res = false;
                for (TermId c : n.children) {
                    if (eval_bool(c, depth + 1)) res = !res;
                }
                break;
            }
            case TermKind::BOOL_EQ: {
                const bool a = eval_bool(n.children[0], depth + 1);
                const bool b = eval_bool(n.children[1], depth + 1);
                res = (a == b);
                break;
            }
            case TermKind::BOOL_ITE: {
                const bool c = eval_bool(n.children[0], depth + 1);
                res = eval_bool(c ? n.children[1] : n.children[2], depth + 1);
                break;
            }
            default:
                res = false;
                break;
        }
        return neg ? !res : res;
    }

    double eval_bool_eq_cost(TermId a, TermId b, bool want_eq, int depth) const {
        const bool ba = eval_bool(a, depth + 1);
        const bool bb = eval_bool(b, depth + 1);
        if ((ba == bb) == want_eq) return 0.0;
        double c1 = 1.0, c2 = 1.0;
        if (want_eq) {
            // One is true, one is false: flip false->true or true->false.
            c1 = ba ? eval_cost(negate_term(a), depth + 1) : eval_cost(a, depth + 1);
            c2 = bb ? eval_cost(negate_term(b), depth + 1) : eval_cost(b, depth + 1);
        } else {
            // Both true or both false: flip either.
            c1 = ba ? eval_cost(negate_term(a), depth + 1) : eval_cost(a, depth + 1);
            c2 = bb ? eval_cost(negate_term(b), depth + 1) : eval_cost(b, depth + 1);
        }
        double res = std::fmin(c1, c2);
        return (res > 0.0) ? res : kEps;
    }

    double eval_cost(TermId t, int depth) const {
        if (t == kTrueTerm) return 0.0;
        if (t == kFalseTerm) return 1.0;
        if (depth > kMaxEvalDepth) return 1.0;

        const bool neg = is_neg_term(t);
        const TermId pos = unsigned_term(t);
        const TermNode& n = terms.node(pos);

        switch (n.kind) {
            case TermKind::BOOL_CONST:
                return neg ? 1.0 : 0.0;
            case TermKind::BOOL_VAR: {
                const int32_t vi = term_to_var[term_index(pos)];
                const double v = (vi >= 0) ? values[static_cast<size_t>(vi)] : 0.0;
                return neg ? std::fabs(v) : std::fabs(1.0 - v);
            }
            case TermKind::POLY_EQ0: {
                const double x = eval_poly(n.poly, depth + 1);
                if (!std::isfinite(x)) return neg ? 0.0 : kMaxCost;
                if (neg) {
                    return approx_eq(x, 0.0) ? 1.0 : 0.0;
                }
                return std::fmin(std::fabs(x), kMaxCost);
            }
            case TermKind::POLY_GE0: {
                const double x = eval_poly(n.poly, depth + 1);
                if (!std::isfinite(x)) {
                    if (std::isnan(x)) return kMaxCost;
                    return neg ? (x < 0.0 ? 0.0 : kMaxCost) : (x > 0.0 ? 0.0 : kMaxCost);
                }
                if (neg) {
                    return (x < 0.0) ? 0.0 : std::fmin(x + kEps, kMaxCost);
                }
                return (x >= 0.0) ? 0.0 : std::fmin(-x, kMaxCost);
            }
            case TermKind::OR: {
                if (!neg) {
                    // Disjunction: product of child costs (0 if any disjunct is satisfied).
                    double prod = 1.0;
                    for (TermId c : n.children) {
                        const double cc = eval_cost(c, depth + 1);
                        if (cc == 0.0) return 0.0;
                        prod *= cc;
                        if (!std::isfinite(prod) || prod > kMaxCost) prod = kMaxCost;
                    }
                    return prod;
                }
                // Negated OR = Conjunction: sum of negated child costs.
                double sum = 0.0;
                for (TermId c : n.children) {
                    sum += eval_cost(negate_term(c), depth + 1);
                    if (!std::isfinite(sum) || sum > kMaxCost) return kMaxCost;
                }
                return sum;
            }
            case TermKind::BOOL_EQ:
                return eval_bool_eq_cost(n.children[0], n.children[1], !neg, depth + 1);
            case TermKind::XOR: {
                if (n.children.size() == 2) {
                    return eval_bool_eq_cost(n.children[0], n.children[1], neg, depth + 1);
                }
                return eval_bool(t, depth + 1) ? 0.0 : 1.0;
            }
            case TermKind::BOOL_ITE: {
                const bool c = eval_bool(n.children[0], depth + 1);
                const TermId branch = c ? n.children[1] : n.children[2];
                return eval_cost(neg ? negate_term(branch) : branch, depth + 1);
            }
            default:
                return kMaxCost;
        }
    }

    // Evaluates total cost when variable `vi` is temporarily set to `cand_val`
    // by recomputing ONLY assertions mentioning `vi`.
    double eval_candidate_cost(size_t vi, double cand_val) {
        ++calls;
        const double saved = values[vi];
        values[vi] = cand_val;
        double delta = 0.0;
        for (size_t a_idx : vars[vi].assertions) {
            const double nc = eval_cost(active_assertions[a_idx], 0);
            delta += (nc - assertion_costs[a_idx]);
        }
        values[vi] = saved;
        const double cand_total = total_cost + delta;
        if (!std::isfinite(cand_total)) return kMaxCost;
        return std::fmax(0.0, cand_total);
    }

    void commit_var(size_t vi, double new_val) {
        values[vi] = new_val;
        for (size_t a_idx : vars[vi].assertions) {
            assertion_costs[a_idx] = eval_cost(active_assertions[a_idx], 0);
        }
        double sum = 0.0;
        for (double c : assertion_costs) {
            sum += c;
            if (!std::isfinite(sum) || sum > kMaxCost) {
                sum = kMaxCost;
                break;
            }
        }
        total_cost = sum;
    }

    bool optimize_bool(size_t vi) {
        if (calls >= kMaxCalls || total_cost == 0.0) return false;
        const double alt = (values[vi] == 0.0) ? 1.0 : 0.0;
        const double alt_cost = eval_candidate_cost(vi, alt);
        if (alt_cost < total_cost) {
            commit_var(vi, alt);
            return true;
        }
        return false;
    }

    bool optimize_fs(size_t vi) {
        if (calls >= kMaxCalls || total_cost == 0.0) return false;
        const auto& samples = vars[vi].fs_samples;
        if (samples.empty()) return false;

        double best_cost = total_cost;
        double best_val = values[vi];
        bool improved = false;
        for (double s : samples) {
            if (calls >= kMaxCalls) break;
            if (s == values[vi]) continue;
            const double c = eval_candidate_cost(vi, s);
            if (c < best_cost) {
                best_cost = c;
                best_val = s;
                improved = true;
                if (c == 0.0) break;
            }
        }
        if (improved) {
            commit_var(vi, best_val);
        }
        return improved;
    }

    bool optimize_int_step(size_t vi, double& step) {
        if (calls >= kMaxCalls || total_cost == 0.0) return false;
        static constexpr double kIntMults[4] = {-2.0, -1.0, 1.0, 2.0};
        const double cur = values[vi];
        double best_cost = total_cost;
        double best_val = cur;
        int best_idx = -1;

        for (int i = 0; i < 4 && calls < kMaxCalls; ++i) {
            double cand = std::round(cur + step * kIntMults[i]);
            if (!std::isfinite(cand) || std::fabs(cand) > kMaxCoord || cand == cur) continue;
            if (!in_feasible_intervals(vi, cand)) {
                double proj = 0.0;
                if (!project_to_feasible(vi, cand, proj)) continue;
                cand = std::round(proj);
                if (cand == cur || !in_feasible_intervals(vi, cand)) continue;
            }
            const double c = eval_candidate_cost(vi, cand);
            if (c < best_cost) {
                best_cost = c;
                best_val = cand;
                best_idx = i;
                if (c == 0.0) break;
            }
        }

        if (best_idx >= 0) {
            commit_var(vi, best_val);
            if (best_idx == 0 || best_idx == 3) {
                step = std::fmin(step * 2.0, 1e9);
            }
            return true;
        }
        step *= 0.5;
        return false;
    }

    bool optimize_real_step(size_t vi, double& step) {
        if (calls >= kMaxCalls || total_cost == 0.0) return false;
        static constexpr double kRealMults[4] = {
            -kRealAccel, -1.0 / kRealAccel, 1.0 / kRealAccel, kRealAccel};
        const double cur = values[vi];
        double best_cost = total_cost;
        double best_val = cur;
        int best_idx = -1;

        for (int i = 0; i < 4 && calls < kMaxCalls; ++i) {
            double cand = cur + step * kRealMults[i];
            if (!std::isfinite(cand) || std::fabs(cand) > kMaxCoord || cand == cur) continue;
            if (!in_feasible_intervals(vi, cand)) {
                double proj = 0.0;
                if (!project_to_feasible(vi, cand, proj)) continue;
                cand = proj;
                if (cand == cur) continue;
            }
            const double c = eval_candidate_cost(vi, cand);
            if (c < best_cost) {
                best_cost = c;
                best_val = cand;
                best_idx = i;
                if (c == 0.0) break;
            }
        }

        if (best_idx >= 0) {
            commit_var(vi, best_val);
            step *= std::fabs(kRealMults[best_idx]);
            if (step > 1e9) step = 1e9;
            return true;
        }
        step *= 0.5;
        return false;
    }

    bool optimize_number(size_t vi) {
        bool any_improved = false;
        const bool is_int = (vars[vi].type == VarType::INT);
        double step = 1.0;

        if (is_int) {
            while (calls < kMaxCalls && total_cost > 0.0 && step >= 1.0) {
                if (optimize_int_step(vi, step)) {
                    any_improved = true;
                }
            }
        } else {
            while (calls < kMaxCalls && total_cost > 0.0 && step >= kRealMinStep) {
                if (optimize_real_step(vi, step)) {
                    any_improved = true;
                }
            }
        }
        return any_improved;
    }
};

bool is_supported_kind(TermKind k) noexcept {
    switch (k) {
        case TermKind::BOOL_CONST:
        case TermKind::BOOL_VAR:
        case TermKind::ARITH_VAR:
        case TermKind::ARITH_CONST:
        case TermKind::OR:
        case TermKind::XOR:
        case TermKind::BOOL_EQ:
        case TermKind::BOOL_ITE:
        case TermKind::ARITH_ITE:
        case TermKind::POLY_EQ0:
        case TermKind::POLY_GE0:
            return true;
        default:
            return false;
    }
}

} // namespace

void L2O::add_assertion(TermId f) {
    if (f == kNullTerm || f == kTrueTerm) return;
    assertions_.push_back(f);
}

void L2O::push() {
    scopes_.push_back(assertions_.size());
}

void L2O::pop() {
    if (scopes_.empty()) return;
    const size_t sz = scopes_.back();
    scopes_.pop_back();
    if (sz < assertions_.size()) {
        assertions_.resize(sz);
    }
}

void L2O::clear() {
    assertions_.clear();
    scopes_.clear();
}

L2OResult L2O::run(Trail& trail,
                   const NaPlugin& na,
                   bool use_cached_values,
                   const std::vector<TermId>& extra_assertions) {
    if (assertions_.empty() && extra_assertions.empty()) {
        return L2OResult::SKIPPED;
    }

    L2OContext ctx(terms_, var_db_);
    ctx.active_assertions.reserve(assertions_.size() + extra_assertions.size());
    for (TermId f : assertions_) {
        if (f != kNullTerm && f != kTrueTerm) {
            ctx.active_assertions.push_back(f);
        }
    }
    for (TermId f : extra_assertions) {
        if (f != kNullTerm && f != kTrueTerm) {
            ctx.active_assertions.push_back(f);
        }
    }
    if (ctx.active_assertions.empty()) {
        return L2OResult::SKIPPED;
    }

    // 1. Walk assertions iteratively: verify all terms are supported, collect free
    //    variables, ARITH_ITE terms, and per-variable assertion adjacency lists.
    std::vector<uint32_t> visit_stamp(terms_.num_terms(), 0);
    std::vector<uint32_t> var_last_assertion;
    std::vector<uint8_t> ite_recorded(terms_.num_terms(), 0);
    std::vector<TermId> stk;

    for (size_t a_idx = 0; a_idx < ctx.active_assertions.size(); ++a_idx) {
        const uint32_t stamp = static_cast<uint32_t>(a_idx + 1);
        stk.clear();
        stk.push_back(unsigned_term(ctx.active_assertions[a_idx]));

        while (!stk.empty()) {
            const TermId pos = stk.back();
            stk.pop_back();
            const uint32_t tidx = term_index(pos);
            if (visit_stamp[tidx] == stamp) continue;
            visit_stamp[tidx] = stamp;

            const TermNode& n = terms_.node(pos);
            if (!is_supported_kind(n.kind)) {
                return L2OResult::SKIPPED;
            }

            if (n.kind == TermKind::BOOL_VAR || n.kind == TermKind::ARITH_VAR) {
                int32_t vi = ctx.term_to_var[tidx];
                if (vi < 0) {
                    vi = static_cast<int32_t>(ctx.vars.size());
                    ctx.term_to_var[tidx] = vi;
                    L2OVar lv;
                    lv.pos_term = pos;
                    lv.var_id = var_db_.find_var(pos);
                    lv.type = n.type;
                    lv.fixed = (lv.var_id != kNullVar && trail.has_value(lv.var_id));
                    ctx.vars.push_back(std::move(lv));
                    var_last_assertion.push_back(0);
                }
                if (var_last_assertion[static_cast<size_t>(vi)] != stamp) {
                    var_last_assertion[static_cast<size_t>(vi)] = stamp;
                    ctx.vars[static_cast<size_t>(vi)].assertions.push_back(a_idx);
                }
                continue;
            }

            if (n.kind == TermKind::ARITH_ITE) {
                if (!ite_recorded[tidx]) {
                    ite_recorded[tidx] = 1;
                    ctx.arith_ite_terms.push_back(pos);
                }
                stk.push_back(unsigned_term(n.children[0]));
                for (const auto& m : n.ite_then.num.terms) {
                    for (const auto& [vt, _] : m.vars) stk.push_back(unsigned_term(vt));
                }
                for (const auto& m : n.ite_else.num.terms) {
                    for (const auto& [vt, _] : m.vars) stk.push_back(unsigned_term(vt));
                }
                continue;
            }

            if (n.kind == TermKind::POLY_EQ0 || n.kind == TermKind::POLY_GE0) {
                for (const auto& m : n.poly.terms) {
                    for (const auto& [vt, _] : m.vars) stk.push_back(unsigned_term(vt));
                }
                continue;
            }

            for (TermId c : n.children) {
                stk.push_back(unsigned_term(c));
            }
        }
    }

    if (ctx.vars.empty()) {
        return L2OResult::SKIPPED;
    }

    // 2. Initialize values (fixed from trail; flexible from cache or feasible set)
    //    and pre-extract feasible-set intervals & sample points.
    ctx.values.assign(ctx.vars.size(), 0.0);
    std::vector<size_t> flexible_vars;
    flexible_vars.reserve(ctx.vars.size());

    lp_value_t tmp_val;
    lp_value_construct_none(&tmp_val);

    for (size_t vi = 0; vi < ctx.vars.size(); ++vi) {
        L2OVar& lv = ctx.vars[vi];
        if (lv.fixed) {
            const McsatValue& tv = trail.get_value(lv.var_id);
            if (lv.type == VarType::BOOL) {
                ctx.values[vi] = (tv.is_bool() && tv.bool_value()) ? 1.0 : 0.0;
            } else if (tv.is_lp()) {
                ctx.values[vi] = safe_lp_to_double(&tv.lp_value());
            }
            continue;
        }

        if (lv.type == VarType::BOOL) {
            if (use_cached_values && lv.var_id != kNullVar &&
                trail.has_cached_value(lv.var_id) &&
                trail.get_cached_value(lv.var_id).is_bool()) {
                ctx.values[vi] = trail.get_cached_value(lv.var_id).bool_value() ? 1.0 : 0.0;
            } else {
                ctx.values[vi] = 1.0;
            }
        } else {
            const bool is_int = (lv.type == VarType::INT);
            const lp_feasibility_set_t* fs = na.get_feasible_set_for_term(lv.pos_term);
            lv.fs = fs;

            if (fs != nullptr) {
                if (lp_feasibility_set_is_empty(fs) ||
                    (is_int && !feasibility_set_contains_int(fs))) {
                    lp_value_destruct(&tmp_val);
                    return L2OResult::SKIPPED;
                }

                // Extract double intervals & per-interval sample points once.
                lv.intervals.reserve(fs->size);
                lv.fs_samples.reserve(fs->size);
                for (size_t k = 0; k < fs->size; ++k) {
                    const lp_interval_t* I = &fs->intervals[k];
                    DoubleInterval di;
                    di.is_point = (I->is_point != 0);
                    di.lo = safe_lp_to_double(&I->a);
                    di.hi = di.is_point ? di.lo : safe_lp_to_double(&I->b);
                    di.lo_open = (I->a_open != 0);
                    di.hi_open = (I->b_open != 0);
                    lv.intervals.push_back(di);

                    if (is_int) {
                        lp_feasibility_set_t* sub = lp_feasibility_set_new_from_interval(I);
                        if (feasibility_set_contains_int(sub)) {
                            feasibility_set_pick_int_value(sub, &tmp_val);
                            double s = std::round(safe_lp_to_double(&tmp_val));
                            if (std::isfinite(s) && std::fabs(s) <= kMaxCoord) {
                                lv.fs_samples.push_back(s);
                            }
                        }
                        lp_feasibility_set_delete(sub);
                    } else {
                        lp_interval_pick_value(I, &tmp_val);
                        double s = safe_lp_to_double(&tmp_val);
                        if (std::isfinite(s) && std::fabs(s) <= kMaxCoord) {
                            lv.fs_samples.push_back(s);
                        }
                    }
                }
            }

            bool seeded = false;
            if (use_cached_values && lv.var_id != kNullVar &&
                trail.has_cached_value(lv.var_id) &&
                trail.get_cached_value(lv.var_id).is_lp()) {
                const lp_value_t& cv = trail.get_cached_value(lv.var_id).lp_value();
                if ((!is_int || lp_value_is_integer(&cv)) &&
                    (fs == nullptr || lp_feasibility_set_contains(fs, &cv))) {
                    double d = safe_lp_to_double(&cv);
                    if (is_int) d = std::round(d);
                    if (std::isfinite(d) && std::fabs(d) <= kMaxCoord) {
                        ctx.values[vi] = d;
                        seeded = true;
                    }
                }
            }

            if (!seeded) {
                if (fs != nullptr) {
                    if (is_int) {
                        feasibility_set_pick_int_value(fs, &tmp_val);
                        ctx.values[vi] = std::round(safe_lp_to_double(&tmp_val));
                    } else {
                        lp_feasibility_set_pick_value(fs, &tmp_val);
                        ctx.values[vi] = safe_lp_to_double(&tmp_val);
                    }
                } else {
                    ctx.values[vi] = 0.0;
                }
            }
        }

        if (!lv.assertions.empty()) {
            flexible_vars.push_back(vi);
        }
    }

    lp_value_destruct(&tmp_val);

    if (flexible_vars.empty()) {
        return L2OResult::SKIPPED;
    }

    // 3. Initial full cost evaluation.
    ctx.assertion_costs.resize(ctx.active_assertions.size(), 0.0);
    double init_sum = 0.0;
    for (size_t a_idx = 0; a_idx < ctx.active_assertions.size(); ++a_idx) {
        const double c = ctx.eval_cost(ctx.active_assertions[a_idx], 0);
        ctx.assertion_costs[a_idx] = c;
        init_sum += c;
        if (!std::isfinite(init_sum) || init_sum > kMaxCost) {
            init_sum = kMaxCost;
        }
    }
    ctx.total_cost = init_sum;

    // 4. Coordinate hill-climbing with cyclic improvement priority queue.
    ++stat_runs_;
    if (ctx.total_cost > 0.0) {
        std::vector<size_t> prio = flexible_vars;
        std::vector<size_t> prio_next;
        std::vector<uint8_t> skip(ctx.vars.size(), 0);
        size_t prio_pos = 0;

        for (uint32_t iter = 0; iter < kMaxIter && ctx.calls < kMaxCalls && ctx.total_cost > 0.0;
             ++iter) {
            if (prio_pos >= prio.size()) {
                if (!prio_next.empty()) {
                    prio.swap(prio_next);
                    prio_next.clear();
                    prio_pos = 0;
                } else {
                    prio.clear();
                    for (size_t vi : flexible_vars) {
                        if (!skip[vi]) prio.push_back(vi);
                    }
                    if (prio.empty()) break;
                    prio_pos = 0;
                }
            }

            const size_t vi = prio[prio_pos++];
            if (skip[vi]) continue;

            bool improved = false;
            if (ctx.vars[vi].type == VarType::BOOL) {
                improved = ctx.optimize_bool(vi);
            } else {
                const bool fs_imp = ctx.optimize_fs(vi);
                const bool num_imp = ctx.optimize_number(vi);
                improved = fs_imp || num_imp;
            }

            if (improved) {
                prio_next.push_back(vi);
                // Re-enable all other variables once any coordinate moved.
                std::fill(skip.begin(), skip.end(), 0);
            } else {
                skip[vi] = 1;
            }
        }
    }

    const bool solved = (ctx.total_cost == 0.0);
    if (solved) {
        ++stat_solutions_;
    } else if (use_cached_values && ctx.total_cost >= init_sum) {
        // Warm-started from cached values and failed to reduce cost at all:
        // avoid clobbering Trail's cache with the same stuck local minimum.
        return L2OResult::SKIPPED;
    }

    // 5. Write capped-denominator rational / integer / Boolean hints into Trail's cache.
    bool wrote_any = false;
    double max_abs_arith_hint = 0.0;
    bool any_arith_hint = false;

    for (size_t vi : flexible_vars) {
        const L2OVar& lv = ctx.vars[vi];
        if (lv.var_id == kNullVar || trail.has_value(lv.var_id)) continue;

        if (lv.type == VarType::BOOL) {
            trail.set_cached_value(lv.var_id, McsatValue::from_bool(ctx.values[vi] != 0.0));
            wrote_any = true;
            continue;
        }

        const double v = ctx.values[vi];
        if (!std::isfinite(v) || std::fabs(v) >= 4503599627370496.0) continue;

        if (lv.type == VarType::INT) {
            const int64_t zi = static_cast<int64_t>(std::llround(v));
            McsatValue mv = McsatValue::from_int(zi);
            if (lv.fs == nullptr || lp_feasibility_set_contains(lv.fs, &mv.lp_value())) {
                trail.set_cached_value(lv.var_id, mv);
                wrote_any = true;
                max_abs_arith_hint =
                    std::fmax(max_abs_arith_hint, std::fabs(static_cast<double>(zi)));
                any_arith_hint = true;
            }
        } else {
            Rational r;
            if (double_to_capped_rational(v, kMaxHintDenom, r)) {
                McsatValue mv = McsatValue::from_rational(r);
                if (lv.fs == nullptr || lp_feasibility_set_contains(lv.fs, &mv.lp_value())) {
                    trail.set_cached_value(lv.var_id, mv);
                    wrote_any = true;
                    max_abs_arith_hint = std::fmax(max_abs_arith_hint, std::fabs(v));
                    any_arith_hint = true;
                }
            }
        }
    }

    // Also hint derived ARITH_ITE variables consistently with the optimized assignment.
    for (TermId ite_t : ctx.arith_ite_terms) {
        const VariableId vid = var_db_.find_var(ite_t);
        if (vid == kNullVar || trail.has_value(vid)) continue;
        const double v = ctx.eval_arith_term(ite_t, 0);
        if (!std::isfinite(v) || std::fabs(v) >= 4503599627370496.0) continue;
        const lp_feasibility_set_t* fs = na.get_feasible_set_for_term(ite_t);
        if (terms_.is_int(ite_t)) {
            const int64_t zi = static_cast<int64_t>(std::llround(v));
            McsatValue mv = McsatValue::from_int(zi);
            if (fs == nullptr || lp_feasibility_set_contains(fs, &mv.lp_value())) {
                trail.set_cached_value(vid, mv);
                max_abs_arith_hint =
                    std::fmax(max_abs_arith_hint, std::fabs(static_cast<double>(zi)));
                any_arith_hint = true;
            }
        } else {
            Rational r;
            if (double_to_capped_rational(v, kMaxHintDenom, r)) {
                McsatValue mv = McsatValue::from_rational(r);
                if (fs == nullptr || lp_feasibility_set_contains(fs, &mv.lp_value())) {
                    trail.set_cached_value(vid, mv);
                    max_abs_arith_hint = std::fmax(max_abs_arith_hint, std::fabs(v));
                    any_arith_hint = true;
                }
            }
        }
    }

    // If na_bound (__mcsat_B) is active and unassigned, hint B = ceil(max |x_i|) so
    // MCSAT's top-level bound decision immediately allows the L2O point.
    if (any_arith_hint && na.global_bound_term() != kNullTerm) {
        const VariableId b_var = var_db_.find_var(na.global_bound_term());
        if (b_var != kNullVar && !trail.has_value(b_var)) {
            const int64_t b_val = static_cast<int64_t>(std::ceil(max_abs_arith_hint));
            McsatValue b_mv = McsatValue::from_int(b_val);
            const lp_feasibility_set_t* b_fs = na.get_feasible_set_for_term(na.global_bound_term());
            if (b_fs == nullptr || lp_feasibility_set_contains(b_fs, &b_mv.lp_value())) {
                trail.set_cached_value(b_var, b_mv);
            }
        }
    }

    if (!wrote_any) return L2OResult::SKIPPED;
    return solved ? L2OResult::SOLUTION_FOUND : L2OResult::HINTS_WRITTEN;
}

} // namespace helix::mcsat

#include "theory/nl/nl_icp.hpp"

#include <gmp.h>

#include <algorithm>
#include <cassert>
#include <string>
#include <unordered_map>

#ifdef HELIX_HAS_LIBPOLY
#include "mcsat/lp_raii.hpp"
#endif

namespace helix::nl_icp {

namespace {

constexpr uint32_t kNoOrigin = 0;

IcpRel flip_rel(IcpRel r) noexcept {
    switch (r) {
        case IcpRel::LT: return IcpRel::GT;
        case IcpRel::LE: return IcpRel::GE;
        case IcpRel::EQ: return IcpRel::EQ;
        case IcpRel::GE: return IcpRel::LE;
        case IcpRel::GT: return IcpRel::LT;
    }
    return r;
}

bool eval_const_rel(int sgn, IcpRel r) noexcept {
    switch (r) {
        case IcpRel::LT: return sgn < 0;
        case IcpRel::LE: return sgn <= 0;
        case IcpRel::EQ: return sgn == 0;
        case IcpRel::GE: return sgn >= 0;
        case IcpRel::GT: return sgn > 0;
    }
    return false;
}

size_t rational_max_bits(const Rational& r) noexcept {
    if (!r.is_rational()) return 0;
    const size_t nb = mpz_sizeinbase(r.numerator().abs().raw(), 2);
    const size_t db = mpz_sizeinbase(r.denominator().raw(), 2);
    return nb > db ? nb : db;
}

void tighten_int_lower(Rational& val, bool& open) {
    if (open) {
        val = val.floor().add(Rational::one());
        open = false;
    } else if (!val.is_integral()) {
        val = val.ceil();
    }
}

void tighten_int_upper(Rational& val, bool& open) {
    if (open) {
        val = val.ceil().sub(Rational::one());
        open = false;
    } else if (!val.is_integral()) {
        val = val.floor();
    }
}

bool is_exact_bigint_sqrt(const BigInt& n, BigInt& out_root) {
    if (n.signum() < 0) return false;
    BigInt rem;
    mpz_sqrtrem(out_root.raw(), rem.raw(), n.raw());
    return rem.is_zero();
}

// Sound rational upper bound on sqrt(u) for u >= 0: returned r satisfies r >= 0 and r^2 >= u.
Rational ceil_sqrt_rat(const Rational& u) {
    assert(u.is_rational() && u.signum() >= 0);
    if (u.is_zero()) return Rational::zero();
    BigInt sn, sd;
    if (is_exact_bigint_sqrt(u.numerator(), sn) && is_exact_bigint_sqrt(u.denominator(), sd)) {
        return Rational::value_of(sn, sd);
    }
    // Scale by 2^(2*8) = 2^16 for compact denominators (1/256 precision).
    static constexpr uint32_t kShift = 8;
    BigInt scaled = u.numerator() * u.denominator();
    mpz_mul_2exp(scaled.raw(), scaled.raw(), 2u * kShift);
    BigInt q, rem;
    mpz_sqrtrem(q.raw(), rem.raw(), scaled.raw());
    if (!rem.is_zero()) q += BigInt::one();
    BigInt denom = u.denominator();
    mpz_mul_2exp(denom.raw(), denom.raw(), kShift);
    return Rational::value_of(q, denom);
}

// Sound rational lower bound on sqrt(u) for u >= 0: returned r satisfies r >= 0 and r^2 <= u.
Rational floor_sqrt_rat(const Rational& u) {
    assert(u.is_rational() && u.signum() >= 0);
    if (u.is_zero()) return Rational::zero();
    BigInt sn, sd;
    if (is_exact_bigint_sqrt(u.numerator(), sn) && is_exact_bigint_sqrt(u.denominator(), sd)) {
        return Rational::value_of(sn, sd);
    }
    static constexpr uint32_t kShift = 8;
    BigInt scaled = u.numerator() * u.denominator();
    mpz_mul_2exp(scaled.raw(), scaled.raw(), 2u * kShift);
    BigInt q;
    mpz_sqrt(q.raw(), scaled.raw());
    BigInt denom = u.denominator();
    mpz_mul_2exp(denom.raw(), denom.raw(), kShift);
    return Rational::value_of(q, denom);
}

IcpPoly canonicalize_poly(const IcpPoly& in) {
    IcpPoly out;
    out.terms.reserve(in.terms.size());
    for (const auto& m : in.terms) {
        if (m.coeff.is_zero()) continue;
        IcpMono nm;
        nm.coeff = m.coeff;
        nm.vars.reserve(m.vars.size());
        for (const auto& [v, e] : m.vars) {
            if (e > 0) nm.vars.emplace_back(v, e);
        }
        std::sort(nm.vars.begin(), nm.vars.end(),
                  [](const auto& a, const auto& b) { return a.first < b.first; });
        size_t w = 0;
        for (size_t i = 0; i < nm.vars.size(); ++i) {
            if (w > 0 && nm.vars[w - 1].first == nm.vars[i].first) {
                nm.vars[w - 1].second += nm.vars[i].second;
            } else {
                nm.vars[w++] = nm.vars[i];
            }
        }
        nm.vars.resize(w);
        out.terms.push_back(std::move(nm));
    }
    std::sort(out.terms.begin(), out.terms.end(),
              [](const IcpMono& a, const IcpMono& b) { return a.vars < b.vars; });
    size_t w = 0;
    for (size_t i = 0; i < out.terms.size(); ++i) {
        if (w > 0 && out.terms[w - 1].vars == out.terms[i].vars) {
            out.terms[w - 1].coeff += out.terms[i].coeff;
            if (out.terms[w - 1].coeff.is_zero()) --w;
        } else {
            if (w != i) out.terms[w] = std::move(out.terms[i]);
            ++w;
        }
    }
    out.terms.resize(w);
    return out;
}

#ifdef HELIX_HAS_LIBPOLY

void set_lp_value_from_rational(lp_value_t* out, const Rational& r) {
    lp_rational_t q;
    BigInt n = r.numerator();
    BigInt d = r.denominator();
    lp_rational_construct_from_div(&q, n.raw(), d.raw());
    lp_value_assign_raw(out, LP_VALUE_RATIONAL, &q);
    lp_rational_destruct(&q);
}

bool lp_value_to_rational(const lp_value_t* v, Rational& out) {
    if (!v || !lp_value_is_rational(v)) return false;
    lp_rational_t q;
    lp_rational_construct(&q);
    lp_value_get_rational(v, &q);
    BigInt n(mpq_numref(&q));
    BigInt d(mpq_denref(&q));
    lp_rational_destruct(&q);
    out = Rational::value_of(n, d);
    return true;
}

bool lp_interval_to_icp(const lp_interval_t& src, IcpInterval& out) {
    out = IcpInterval{};
    if (src.is_point) {
        Rational pt;
        if (!lp_value_to_rational(&src.a, pt)) return false;
        out.has_lo = out.has_hi = true;
        out.lo_open = out.hi_open = false;
        out.lo = pt;
        out.hi = std::move(pt);
        return true;
    }
    if (src.a.type != LP_VALUE_MINUS_INFINITY) {
        if (!lp_value_to_rational(&src.a, out.lo)) return false;
        out.has_lo = true;
        out.lo_open = (src.a_open != 0);
    }
    if (src.b.type != LP_VALUE_PLUS_INFINITY) {
        if (!lp_value_to_rational(&src.b, out.hi)) return false;
        out.has_hi = true;
        out.hi_open = (src.b_open != 0);
    }
    return true;
}

IcpInterval scale_interval(const IcpInterval& iv, const Rational& s) {
    assert(s.is_rational() && !s.is_zero());
    IcpInterval res;
    if (s.signum() > 0) {
        if (iv.has_lo) {
            res.has_lo = true;
            res.lo = iv.lo.mul(s);
            res.lo_open = iv.lo_open;
        }
        if (iv.has_hi) {
            res.has_hi = true;
            res.hi = iv.hi.mul(s);
            res.hi_open = iv.hi_open;
        }
    } else {
        if (iv.has_hi) {
            res.has_lo = true;
            res.lo = iv.hi.mul(s);
            res.lo_open = iv.hi_open;
        }
        if (iv.has_lo) {
            res.has_hi = true;
            res.hi = iv.lo.mul(s);
            res.hi_open = iv.lo_open;
        }
    }
    return res;
}

bool interval_refutes_rel(const IcpInterval& iv, IcpRel rel) noexcept {
    auto refutes_le = [&]() {
        return iv.has_lo && (iv.lo.signum() > 0 || (iv.lo.is_zero() && iv.lo_open));
    };
    auto refutes_lt = [&]() { return iv.has_lo && iv.lo.signum() >= 0; };
    auto refutes_ge = [&]() {
        return iv.has_hi && (iv.hi.signum() < 0 || (iv.hi.is_zero() && iv.hi_open));
    };
    auto refutes_gt = [&]() { return iv.has_hi && iv.hi.signum() <= 0; };
    switch (rel) {
        case IcpRel::LT: return refutes_lt();
        case IcpRel::LE: return refutes_le();
        case IcpRel::GT: return refutes_gt();
        case IcpRel::GE: return refutes_ge();
        case IcpRel::EQ: return refutes_le() || refutes_ge();
    }
    return false;
}

#endif // HELIX_HAS_LIBPOLY

} // namespace

struct CandidateIcp::Impl {
    struct OriginNode {
        int32_t direct_origin = -1;
        std::vector<uint32_t> parents;
    };

    struct VarState {
        bool is_int = false;
        IcpInterval iv;
        uint32_t lo_origin = kNoOrigin;
        uint32_t hi_origin = kNoOrigin;
        bool lo_improved = false;
        bool hi_improved = false;
        bool lp_dirty = true;
        uint32_t gen = 0;
#ifdef HELIX_HAS_LIBPOLY
        lp_variable_t lp_var = lp_variable_null;
#endif
    };

    enum class CandKind : uint8_t { LINEAR = 0, QUADRATIC = 1, EVAL_CHECK = 2 };

    struct Candidate {
        CandKind kind = CandKind::LINEAR;
        uint32_t lhs = 0;
        IcpRel rel = IcpRel::EQ;
        Rational scale; // multiplier applied to rhs_poly (e.g. -1/c)
        int32_t origin_id = -1;
        std::vector<uint32_t> rhs_vars;
        uint32_t last_eval_gen = 0;
#ifdef HELIX_HAS_LIBPOLY
        mcsat::LpPolyPtr rhs_poly;
#endif
    };

    explicit Impl(IcpConfig c) : cfg(c) {
        origin_dag.push_back(OriginNode{-1, {}}); // index 0 = kNoOrigin sentinel
#ifdef HELIX_HAS_LIBPOLY
        lp_vdb.reset(lp_variable_db_new());
        lp_vorder.reset(lp_variable_order_new());
        lp_ctx.reset(lp_polynomial_context_new(lp_Z, lp_vdb.get(), lp_vorder.get()));
        lp_ia.reset(lp_interval_assignment_new(lp_vdb.get()));
#endif
    }

    uint32_t add_origin_node(int32_t direct_origin, std::vector<uint32_t> parents) {
        if (direct_origin < 0 && parents.empty()) return kNoOrigin;
        if (direct_origin < 0 && parents.size() == 1) return parents[0];
        const uint32_t id = static_cast<uint32_t>(origin_dag.size());
        origin_dag.push_back(OriginNode{direct_origin, std::move(parents)});
        return id;
    }

    bool collect_origins_from(std::initializer_list<uint32_t> roots,
                              int32_t extra_origin,
                              std::vector<int32_t>& out,
                              size_t max_origins) const {
        out.clear();
        if (extra_origin >= 0) out.push_back(extra_origin);
        std::vector<uint8_t> visited(origin_dag.size(), 0);
        std::vector<uint32_t> stk;
        for (uint32_t r : roots) {
            if (r != kNoOrigin && r < origin_dag.size() && !visited[r]) {
                visited[r] = 1;
                stk.push_back(r);
            }
        }
        while (!stk.empty()) {
            const uint32_t nid = stk.back();
            stk.pop_back();
            const OriginNode& nd = origin_dag[nid];
            if (nd.direct_origin >= 0) {
                if (std::find(out.begin(), out.end(), nd.direct_origin) == out.end()) {
                    out.push_back(nd.direct_origin);
                    if (out.size() > max_origins) return false;
                }
            }
            for (uint32_t p : nd.parents) {
                if (p != kNoOrigin && p < origin_dag.size() && !visited[p]) {
                    visited[p] = 1;
                    stk.push_back(p);
                }
            }
        }
        return true;
    }

    void record_conflict(uint32_t node_a, uint32_t node_b, int32_t extra_origin = -1) {
        if (conflict) return;
        conflict = true;
        if (!collect_origins_from({node_a, node_b}, extra_origin, conflict_origins, cfg.max_conflict_origins)) {
            conflict_origins.clear();
        }
    }

    void sync_lp_var_interval(uint32_t vid) {
#ifdef HELIX_HAS_LIBPOLY
        VarState& vs = vars[vid];
        if (!vs.lp_dirty || vs.lp_var == lp_variable_null) return;
        vs.lp_dirty = false;

        lp_value_t va, vb;
        lp_value_construct_none(&va);
        lp_value_construct_none(&vb);
        if (vs.iv.has_lo) {
            set_lp_value_from_rational(&va, vs.iv.lo);
        } else {
            lp_value_assign_raw(&va, LP_VALUE_MINUS_INFINITY, nullptr);
        }
        if (vs.iv.has_hi) {
            set_lp_value_from_rational(&vb, vs.iv.hi);
        } else {
            lp_value_assign_raw(&vb, LP_VALUE_PLUS_INFINITY, nullptr);
        }

        lp_interval_t lp_iv;
        if (vs.iv.is_point()) {
            lp_interval_construct_point(&lp_iv, &va);
        } else {
            const int lo_op = (!vs.iv.has_lo || vs.iv.lo_open) ? 1 : 0;
            const int hi_op = (!vs.iv.has_hi || vs.iv.hi_open) ? 1 : 0;
            lp_interval_construct(&lp_iv, &va, lo_op, &vb, hi_op);
        }
        lp_interval_assignment_set_interval(lp_ia.get(), vs.lp_var, &lp_iv);
        lp_interval_destruct(&lp_iv);
        lp_value_destruct(&va);
        lp_value_destruct(&vb);
#else
        (void)vid;
#endif
    }

    // Attempt to tighten `vid`'s lower bound. Returns:
    //   -1 on conflict, 0 if unchanged / rejected by threshold, +1 if tightened.
    int update_lower(uint32_t vid, Rational val, bool open, uint32_t orig_node, bool is_initial) {
        if (conflict) return -1;
        VarState& vs = vars[vid];
        if (vs.is_int) tighten_int_lower(val, open);

        const bool strictly_better =
            !vs.iv.has_lo || val > vs.iv.lo || (val == vs.iv.lo && open && !vs.iv.lo_open);
        if (!strictly_better) return 0;

        // Check emptiness BEFORE bit-size / progress gating so every contradiction is caught!
        if (vs.iv.has_hi) {
            const int cmp = val.compare_to(vs.iv.hi);
            if (cmp > 0 || (cmp == 0 && (open || vs.iv.hi_open))) {
                record_conflict(orig_node, vs.hi_origin);
                return -1;
            }
        }

        if (!is_initial) {
            if (num_contractions >= cfg.max_contractions) return 0;
            if (rational_max_bits(val) > cfg.max_endpoint_bits) return 0;
            if (vs.iv.has_lo && vs.iv.has_hi) {
                const Rational old_w = vs.iv.hi.sub(vs.iv.lo);
                const Rational new_w = vs.iv.hi.sub(val);
                // Allow exact unit-step tightening on small integer domains (width <= 16),
                // otherwise require >= 25% width reduction (or point collapse) to prevent Zeno cycling.
                const bool small_int_domain = vs.is_int && old_w <= Rational::value_of(16, 1);
                if (!small_int_domain && !new_w.is_zero() &&
                    new_w.mul(Rational::value_of(4, 1)) > old_w.mul(Rational::value_of(3, 1))) {
                    return 0;
                }
            }
            ++num_contractions;
            vs.lo_improved = true;
        }

        vs.iv.has_lo = true;
        vs.iv.lo = std::move(val);
        vs.iv.lo_open = open;
        vs.lo_origin = orig_node;
        vs.lp_dirty = true;
        vs.gen = ++cur_gen;
        return 1;
    }

    int update_upper(uint32_t vid, Rational val, bool open, uint32_t orig_node, bool is_initial) {
        if (conflict) return -1;
        VarState& vs = vars[vid];
        if (vs.is_int) tighten_int_upper(val, open);

        const bool strictly_better =
            !vs.iv.has_hi || val < vs.iv.hi || (val == vs.iv.hi && open && !vs.iv.hi_open);
        if (!strictly_better) return 0;

        if (vs.iv.has_lo) {
            const int cmp = vs.iv.lo.compare_to(val);
            if (cmp > 0 || (cmp == 0 && (vs.iv.lo_open || open))) {
                record_conflict(vs.lo_origin, orig_node);
                return -1;
            }
        }

        if (!is_initial) {
            if (num_contractions >= cfg.max_contractions) return 0;
            if (rational_max_bits(val) > cfg.max_endpoint_bits) return 0;
            if (vs.iv.has_lo && vs.iv.has_hi) {
                const Rational old_w = vs.iv.hi.sub(vs.iv.lo);
                const Rational new_w = val.sub(vs.iv.lo);
                const bool small_int_domain = vs.is_int && old_w <= Rational::value_of(16, 1);
                if (!small_int_domain && !new_w.is_zero() &&
                    new_w.mul(Rational::value_of(4, 1)) > old_w.mul(Rational::value_of(3, 1))) {
                    return 0;
                }
            }
            ++num_contractions;
            vs.hi_improved = true;
        }

        vs.iv.has_hi = true;
        vs.iv.hi = std::move(val);
        vs.iv.hi_open = open;
        vs.hi_origin = orig_node;
        vs.lp_dirty = true;
        vs.gen = ++cur_gen;
        return 1;
    }

    int apply_direct_bound(uint32_t vid, IcpRel rel, const Rational& rhs_val,
                           uint32_t orig_node, bool is_initial) {
        int r = 0;
        switch (rel) {
            case IcpRel::LT:
                return update_upper(vid, rhs_val, true, orig_node, is_initial);
            case IcpRel::LE:
                return update_upper(vid, rhs_val, false, orig_node, is_initial);
            case IcpRel::GT:
                return update_lower(vid, rhs_val, true, orig_node, is_initial);
            case IcpRel::GE:
                return update_lower(vid, rhs_val, false, orig_node, is_initial);
            case IcpRel::EQ:
                r = update_lower(vid, rhs_val, false, orig_node, is_initial);
                if (r < 0) return -1;
                const int r2 = update_upper(vid, rhs_val, false, orig_node, is_initial);
                if (r2 < 0) return -1;
                return (r > 0 || r2 > 0) ? 1 : 0;
        }
        return 0;
    }

    int apply_square_bounds(uint32_t vid, IcpRel rel, const IcpInterval& rhs_iv,
                            uint32_t orig_node, bool is_initial) {
        if (conflict) return -1;
        const bool is_int = vars[vid].is_int;
        int progressed = 0;

        // Upper bound on v^2: v^2 <= U (or < U)
        if ((rel == IcpRel::LE || rel == IcpRel::LT || rel == IcpRel::EQ) && rhs_iv.has_hi) {
            const bool hi_open = (rel == IcpRel::LT) || rhs_iv.hi_open;
            if (rhs_iv.hi.signum() < 0 || (rhs_iv.hi.is_zero() && hi_open)) {
                record_conflict(orig_node, kNoOrigin);
                return -1;
            }
            Rational r;
            if (is_int) {
                BigInt m = hi_open ? (rhs_iv.hi.ceil().numerator() - BigInt::one())
                                   : rhs_iv.hi.floor().numerator();
                if (m.signum() < 0) {
                    record_conflict(orig_node, kNoOrigin);
                    return -1;
                }
                BigInt sq;
                mpz_sqrt(sq.raw(), m.raw());
                r = Rational::value_of(sq);
            } else {
                r = ceil_sqrt_rat(rhs_iv.hi);
            }
            const int r1 = update_upper(vid, r, false, orig_node, is_initial);
            if (r1 < 0) return -1;
            const int r2 = update_lower(vid, r.negate(), false, orig_node, is_initial);
            if (r2 < 0) return -1;
            if (r1 > 0 || r2 > 0) progressed = 1;
        }

        // Lower bound on v^2: v^2 >= L (or > L) with L > 0 => |v| >= sqrt(L)
        if ((rel == IcpRel::GE || rel == IcpRel::GT || rel == IcpRel::EQ) && rhs_iv.has_lo) {
            const bool lo_open = (rel == IcpRel::GT) || rhs_iv.lo_open;
            if (rhs_iv.lo.signum() > 0 || (rhs_iv.lo.is_zero() && lo_open)) {
                Rational r;
                if (is_int) {
                    BigInt m = lo_open ? (rhs_iv.lo.floor().numerator() + BigInt::one())
                                       : rhs_iv.lo.ceil().numerator();
                    if (m.signum() <= 0) m = BigInt::one();
                    BigInt sq;
                    const bool exact = is_exact_bigint_sqrt(m, sq);
                    r = Rational::value_of(exact ? sq : (sq + BigInt::one()));
                } else {
                    r = rhs_iv.lo.signum() > 0 ? floor_sqrt_rat(rhs_iv.lo) : Rational::zero();
                }
                if (r.signum() > 0) {
                    const VarState& vs = vars[vid];
                    const bool left_ruled_out =
                        vs.iv.has_lo &&
                        (vs.iv.lo > r.negate() || (vs.iv.lo == r.negate() && vs.iv.lo_open));
                    const bool right_ruled_out =
                        vs.iv.has_hi &&
                        (vs.iv.hi < r || (vs.iv.hi == r && vs.iv.hi_open));
                    if (left_ruled_out) {
                        const uint32_t comb = add_origin_node(-1, {orig_node, vs.lo_origin});
                        const int rc = update_lower(vid, r, false, comb, is_initial);
                        if (rc < 0) return -1;
                        if (rc > 0) progressed = 1;
                    } else if (right_ruled_out) {
                        const uint32_t comb = add_origin_node(-1, {orig_node, vs.hi_origin});
                        const int rc = update_upper(vid, r.negate(), false, comb, is_initial);
                        if (rc < 0) return -1;
                        if (rc > 0) progressed = 1;
                    }
                }
            }
        }
        return progressed;
    }

#ifdef HELIX_HAS_LIBPOLY
    mcsat::LpPolyPtr build_lp_poly(const IcpPoly& p) {
        mcsat::LpPolyPtr res(lp_polynomial_new(lp_ctx.get()));
        mcsat::LpMonomial mono(lp_ctx.get());
        for (const auto& m : p.terms) {
            if (m.coeff.is_zero()) continue;
            lp_monomial_clear(lp_ctx.get(), mono.ptr());
            lp_monomial_set_coefficient(lp_ctx.get(), mono.ptr(), m.coeff.raw());
            for (const auto& [vid, e] : m.vars) {
                assert(vid < vars.size() && vars[vid].lp_var != lp_variable_null);
                lp_monomial_push(mono.ptr(), vars[vid].lp_var, e);
            }
            lp_polynomial_add_monomial(res.get(), mono.ptr());
        }
        return res;
    }

    std::vector<uint32_t> collect_rhs_parent_origins(const std::vector<uint32_t>& rhs_vars) const {
        std::vector<uint32_t> parents;
        parents.reserve(rhs_vars.size() * 2);
        for (uint32_t v : rhs_vars) {
            const VarState& vs = vars[v];
            if (vs.iv.has_lo && vs.lo_origin != kNoOrigin) parents.push_back(vs.lo_origin);
            if (vs.iv.has_hi && vs.hi_origin != kNoOrigin) parents.push_back(vs.hi_origin);
        }
        return parents;
    }

    int propagate_candidate(Candidate& cand, bool force_eval) {
        if (conflict || !cand.rhs_poly) return 0;

        uint32_t max_var_gen = 0;
        for (uint32_t v : cand.rhs_vars) {
            sync_lp_var_interval(v);
            if (vars[v].gen > max_var_gen) max_var_gen = vars[v].gen;
        }
        // On round > 0, skip candidates whose RHS variables did not tighten since last evaluation.
        if (!force_eval && max_var_gen <= cand.last_eval_gen) {
            return 0;
        }
        cand.last_eval_gen = cur_gen;

        lp_interval_t raw_iv;
        lp_interval_construct_full(&raw_iv);
        lp_polynomial_interval_value(cand.rhs_poly.get(), lp_ia.get(), &raw_iv);
        IcpInterval eval_iv;
        const bool ok = lp_interval_to_icp(raw_iv, eval_iv);
        lp_interval_destruct(&raw_iv);
        if (!ok || eval_iv.is_full()) return 0;

        if (cand.kind == CandKind::EVAL_CHECK) {
            if (interval_refutes_rel(eval_iv, cand.rel)) {
                auto parents = collect_rhs_parent_origins(cand.rhs_vars);
                const uint32_t onode = add_origin_node(cand.origin_id, std::move(parents));
                record_conflict(onode, kNoOrigin);
                return -1;
            }
            return 0;
        }

        const IcpInterval rhs_iv = scale_interval(eval_iv, cand.scale);
        if (rhs_iv.is_full()) return 0;

        auto parents = collect_rhs_parent_origins(cand.rhs_vars);
        const uint32_t onode = add_origin_node(cand.origin_id, std::move(parents));

        if (cand.kind == CandKind::QUADRATIC) {
            return apply_square_bounds(cand.lhs, cand.rel, rhs_iv, onode, false);
        }

        // CandKind::LINEAR: lhs `rel` rhs_iv
        int progressed = 0;
        if ((cand.rel == IcpRel::GE || cand.rel == IcpRel::GT || cand.rel == IcpRel::EQ) && rhs_iv.has_lo) {
            const bool open = (cand.rel == IcpRel::GT) || rhs_iv.lo_open;
            const int rc = update_lower(cand.lhs, rhs_iv.lo, open, onode, false);
            if (rc < 0) return -1;
            if (rc > 0) progressed = 1;
        }
        if ((cand.rel == IcpRel::LE || cand.rel == IcpRel::LT || cand.rel == IcpRel::EQ) && rhs_iv.has_hi) {
            const bool open = (cand.rel == IcpRel::LT) || rhs_iv.hi_open;
            const int rc = update_upper(cand.lhs, rhs_iv.hi, open, onode, false);
            if (rc < 0) return -1;
            if (rc > 0) progressed = 1;
        }
        return progressed;
    }
#endif // HELIX_HAS_LIBPOLY

    IcpConfig cfg;
    std::vector<VarState> vars;
    std::vector<OriginNode> origin_dag;
    std::vector<Candidate> candidates;
    bool conflict = false;
    std::vector<int32_t> conflict_origins;
    uint32_t num_contractions = 0;
    uint32_t cur_gen = 0;

#ifdef HELIX_HAS_LIBPOLY
    mcsat::LpVarDbPtr lp_vdb;
    mcsat::LpVarOrderPtr lp_vorder;
    mcsat::LpPolyCtxPtr lp_ctx;
    mcsat::LpIntervalAssignPtr lp_ia;
#endif
};

CandidateIcp::CandidateIcp(IcpConfig cfg) : impl_(std::make_unique<Impl>(cfg)) {}
CandidateIcp::~CandidateIcp() = default;

uint32_t CandidateIcp::add_var(bool is_int) {
    const uint32_t id = static_cast<uint32_t>(impl_->vars.size());
    Impl::VarState vs;
    vs.is_int = is_int;
#ifdef HELIX_HAS_LIBPOLY
    std::string name = "icp_" + std::to_string(id);
    vs.lp_var = lp_variable_db_new_variable(impl_->lp_vdb.get(), name.c_str());
    lp_variable_order_push(impl_->lp_vorder.get(), vs.lp_var);
#endif
    impl_->vars.push_back(std::move(vs));
    return id;
}

uint32_t CandidateIcp::num_vars() const noexcept {
    return static_cast<uint32_t>(impl_->vars.size());
}

bool CandidateIcp::set_initial_lower(uint32_t var_id, const Rational& val, bool open, int32_t origin_id) {
    if (impl_->conflict || var_id >= impl_->vars.size() || !val.is_rational()) return !impl_->conflict;
    const uint32_t onode = impl_->add_origin_node(origin_id, {});
    return impl_->update_lower(var_id, val, open, onode, true) >= 0;
}

bool CandidateIcp::set_initial_upper(uint32_t var_id, const Rational& val, bool open, int32_t origin_id) {
    if (impl_->conflict || var_id >= impl_->vars.size() || !val.is_rational()) return !impl_->conflict;
    const uint32_t onode = impl_->add_origin_node(origin_id, {});
    return impl_->update_upper(var_id, val, open, onode, true) >= 0;
}

bool CandidateIcp::add_constraint(const IcpPoly& raw_poly, IcpRel rel, int32_t origin_id) {
    if (impl_->conflict) return false;
    IcpPoly poly = canonicalize_poly(raw_poly);
    if (poly.terms.empty()) {
        if (!eval_const_rel(0, rel)) {
            impl_->record_conflict(kNoOrigin, kNoOrigin, origin_id);
            return false;
        }
        return true;
    }
    if (poly.terms.size() == 1 && poly.terms[0].vars.empty()) {
        if (!eval_const_rel(poly.terms[0].coeff.signum(), rel)) {
            impl_->record_conflict(kNoOrigin, kNoOrigin, origin_id);
            return false;
        }
        return true;
    }

    struct VarOcc {
        uint32_t min_exp = UINT32_MAX;
        uint32_t max_exp = 0;
        bool in_multivar = false;
        BigInt pure_coeff = BigInt::zero();
    };
    std::unordered_map<uint32_t, VarOcc> occs;
    std::vector<uint32_t> all_vars;
    for (const auto& m : poly.terms) {
        for (const auto& [vid, e] : m.vars) {
            assert(vid < impl_->vars.size());
            auto [it, ins] = occs.emplace(vid, VarOcc{});
            if (ins) all_vars.push_back(vid);
            VarOcc& o = it->second;
            if (e < o.min_exp) o.min_exp = e;
            if (e > o.max_exp) o.max_exp = e;
            if (m.vars.size() > 1) {
                o.in_multivar = true;
            } else {
                o.pure_coeff += m.coeff;
            }
        }
    }

    size_t isolated_count = 0;
    for (uint32_t vid : all_vars) {
        const VarOcc& o = occs.at(vid);
        if (o.in_multivar || o.pure_coeff.is_zero()) continue;
        const bool is_linear = (o.min_exp == 1 && o.max_exp == 1);
        const bool is_quad = (o.min_exp == 2 && o.max_exp == 2);
        if (!is_linear && !is_quad) continue;

        // Build R(others) = poly - pure_coeff * vid^deg.
        IcpPoly rhs_poly;
        rhs_poly.terms.reserve(poly.terms.size());
        std::vector<uint32_t> rhs_vars;
        for (const auto& m : poly.terms) {
            if (m.vars.size() == 1 && m.vars[0].first == vid) continue;
            rhs_poly.terms.push_back(m);
            for (const auto& [rv, _] : m.vars) rhs_vars.push_back(rv);
        }
        std::sort(rhs_vars.begin(), rhs_vars.end());
        rhs_vars.erase(std::unique(rhs_vars.begin(), rhs_vars.end()), rhs_vars.end());

        const IcpRel eff_rel = (o.pure_coeff.signum() < 0) ? flip_rel(rel) : rel;
        const Rational scale = Rational::value_of(BigInt(-1), o.pure_coeff);

        if (rhs_vars.empty()) {
            // Pure univariate `c * v + b rel 0` or `c * v^2 + b rel 0`: apply immediately!
            BigInt b = rhs_poly.terms.empty() ? BigInt::zero() : rhs_poly.terms[0].coeff;
            Rational rhs_val = Rational::value_of(-b, o.pure_coeff);
            const uint32_t onode = impl_->add_origin_node(origin_id, {});
            if (is_linear) {
                if (impl_->apply_direct_bound(vid, eff_rel, rhs_val, onode, true) < 0) return false;
            } else {
                IcpInterval pt;
                pt.has_lo = pt.has_hi = true;
                pt.lo = pt.hi = rhs_val;
                if (impl_->apply_square_bounds(vid, eff_rel, pt, onode, true) < 0) return false;
            }
            ++isolated_count;
            continue;
        }

#ifdef HELIX_HAS_LIBPOLY
        Impl::Candidate cand;
        cand.kind = is_linear ? Impl::CandKind::LINEAR : Impl::CandKind::QUADRATIC;
        cand.lhs = vid;
        cand.rel = eff_rel;
        cand.scale = scale;
        cand.origin_id = origin_id;
        cand.rhs_vars = std::move(rhs_vars);
        cand.rhs_poly = impl_->build_lp_poly(rhs_poly);
        impl_->candidates.push_back(std::move(cand));
        ++isolated_count;
#endif
    }

#ifdef HELIX_HAS_LIBPOLY
    // Also add full-polynomial sign-check candidate when no variable was isolated
    // (or for nonlinear multi-var constraints where interval sign alone can refute!).
    if (isolated_count == 0 && !all_vars.empty()) {
        std::sort(all_vars.begin(), all_vars.end());
        Impl::Candidate cand;
        cand.kind = Impl::CandKind::EVAL_CHECK;
        cand.rel = rel;
        cand.scale = Rational::one();
        cand.origin_id = origin_id;
        cand.rhs_vars = std::move(all_vars);
        cand.rhs_poly = impl_->build_lp_poly(poly);
        impl_->candidates.push_back(std::move(cand));
    }
#else
    (void)isolated_count;
#endif
    return !impl_->conflict;
}

bool CandidateIcp::propagate() {
    if (impl_->conflict) return true;
#ifdef HELIX_HAS_LIBPOLY
    if (impl_->candidates.empty()) return false;
    bool any_progress = false;
    for (uint32_t round = 0; round < impl_->cfg.max_rounds && !impl_->conflict; ++round) {
        bool round_progress = false;
        for (auto& cand : impl_->candidates) {
            const int rc = impl_->propagate_candidate(cand, round == 0);
            if (rc < 0) return true;
            if (rc > 0) {
                round_progress = true;
                any_progress = true;
            }
            if (impl_->num_contractions >= impl_->cfg.max_contractions) break;
        }
        if (!round_progress || impl_->num_contractions >= impl_->cfg.max_contractions) break;
    }
    return any_progress || impl_->conflict;
#else
    return false;
#endif
}

bool CandidateIcp::has_conflict() const noexcept { return impl_->conflict; }

const std::vector<int32_t>& CandidateIcp::conflict_origins() const noexcept {
    return impl_->conflict_origins;
}

const IcpInterval& CandidateIcp::interval(uint32_t var_id) const noexcept {
    return impl_->vars[var_id].iv;
}

bool CandidateIcp::lo_improved(uint32_t var_id) const noexcept {
    return impl_->vars[var_id].lo_improved;
}

bool CandidateIcp::hi_improved(uint32_t var_id) const noexcept {
    return impl_->vars[var_id].hi_improved;
}

bool CandidateIcp::collect_lo_origins(uint32_t var_id, std::vector<int32_t>& out, size_t max_origins) const {
    return impl_->collect_origins_from({impl_->vars[var_id].lo_origin}, -1, out, max_origins);
}

bool CandidateIcp::collect_hi_origins(uint32_t var_id, std::vector<int32_t>& out, size_t max_origins) const {
    return impl_->collect_origins_from({impl_->vars[var_id].hi_origin}, -1, out, max_origins);
}

uint32_t CandidateIcp::num_contractions() const noexcept { return impl_->num_contractions; }

} // namespace helix::nl_icp

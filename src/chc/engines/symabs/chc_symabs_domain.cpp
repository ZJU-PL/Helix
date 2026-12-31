#include "chc/engines/symabs/chc_symabs_domain.hpp"

#include "logic/smtlib_constants.hpp"
#include "logic/term_utils.hpp"

#include <algorithm>
#include <array>

namespace helix::chc {

namespace {

constexpr uint32_t kMaxBoundBits = 192;

bool bound_rational_too_large(const Rational& r) noexcept {
    if (!r.is_rational()) return true;
    if (r.is_small()) return false;
    return r.numerator().bit_length() > kMaxBoundBits ||
           r.denominator().bit_length() > kMaxBoundBits;
}

Term* ensure_sort(Theory& th, Term* t, Sort* target_sort) {
    if (!t || !target_sort) return t;
    Sort* s = t->sort()->real_sort();
    if (s->equals_sort(target_sort)) return t;
    if (s->is_int_sort() && target_sort->is_real_sort()) {
        Sort* ps[1] = {th.int_sort()};
        return th.term(th.get_function(smtlib::TO_REAL, ps), t);
    }
    return t;
}

Term* mk_arith_cmp(Theory& th, std::string_view op, Term* lhs, Term* rhs) {
    Sort* s = lhs->sort()->real_sort();
    Sort* ps[2] = {s, s};
    return th.term(th.get_function(op, ps), lhs, rhs);
}

Term* mk_arith_const(Theory& th, const Rational& r, Sort* s) {
    if (s->is_int_sort()) {
        if (r.is_integral()) return th.constant(r, th.int_sort());
        return th.constant(r.floor(), th.int_sort());
    }
    return th.constant(r, th.real_sort());
}

Term* mk_scaled_term(Theory& th, Term* var_t, const Rational& c, Sort* target_sort) {
    Term* v = ensure_sort(th, var_t, target_sort);
    if (c.is_one()) return v;
    if (c.is_mone()) {
        Sort* ps[1] = {target_sort};
        return th.term(th.get_function(smtlib::MINUS, ps), v);
    }
    Sort* ps[2] = {target_sort, target_sort};
    return th.term(th.get_function(smtlib::MUL, ps), mk_arith_const(th, c, target_sort), v);
}

Term* mk_upper_constraint(Theory& th, Term* expr, const opt::OptValue& bound) {
    if (!bound.is_finite()) return th.true_term();
    Sort* s = expr->sort()->real_sort();
    Term* rhs = mk_arith_const(th, bound.finite, s);
    std::string_view op = (bound.eps_coeff < 0) ? smtlib::LT : smtlib::LEQ;
    return mk_arith_cmp(th, op, expr, rhs);
}

Term* mk_lower_constraint(Theory& th, Term* expr, const opt::OptValue& neg_upper) {
    // -expr <= neg_upper  <=>  expr >= -neg_upper (or > if neg_upper.eps < 0)
    if (!neg_upper.is_finite()) return th.true_term();
    Sort* s = expr->sort()->real_sort();
    Term* rhs = mk_arith_const(th, neg_upper.finite.negate(), s);
    std::string_view op = (neg_upper.eps_coeff < 0) ? smtlib::GT : smtlib::GEQ;
    return mk_arith_cmp(th, op, expr, rhs);
}

opt::OptValue widen_scalar(const opt::OptValue& old_v,
                           const opt::OptValue& new_v,
                           const std::vector<Rational>* primary_th,
                           const std::vector<Rational>* secondary_th,
                           bool use_thresholds,
                           bool is_int_only) {
    if (new_v <= old_v) return old_v;
    if (old_v.is_pos_inf() || new_v.is_pos_inf()) return opt::OptValue::pos_inf();
    if (!use_thresholds || (!primary_th && !secondary_th)) return opt::OptValue::pos_inf();

    // Find smallest threshold t >= new_v (strictly > old_v).
    static const std::vector<Rational> kEmpty;
    const auto& p = primary_th ? *primary_th : kEmpty;
    const auto& s = secondary_th ? *secondary_th : kEmpty;
    // For strict real bound (r, eps=-1), threshold r itself is >= (r, -1) since (r, 0) > (r, -1).
    auto next_t = SymAbsThresholds::next_threshold_geq(p, s, new_v.finite);
    while (next_t.has_value()) {
        opt::OptValue cand = opt::OptValue::from_rational(*next_t, 0);
        if (is_int_only) cand = opt_tighten_int(cand);
        if (cand >= new_v && cand > old_v) {
            return cand;
        }
        // Advance strictly past *next_t in both vectors.
        Rational probe = next_t->add(Rational::value_of(1, 1000000));
        auto it1 = std::upper_bound(p.begin(), p.end(), *next_t);
        auto it2 = std::upper_bound(s.begin(), s.end(), *next_t);
        next_t.reset();
        if (it1 != p.end()) next_t = *it1;
        if (it2 != s.end() && (!next_t.has_value() || *it2 < *next_t)) next_t = *it2;
        (void)probe;
    }
    return opt::OptValue::pos_inf();
}

} // namespace

// =========================================================================
// OptValue Extended DBM Arithmetic Helpers
// =========================================================================

opt::OptValue opt_bound_add(const opt::OptValue& a, const opt::OptValue& b) {
    if (a.is_pos_inf() || b.is_pos_inf()) return opt::OptValue::pos_inf();
    if (a.is_neg_inf() || b.is_neg_inf()) return opt::OptValue::neg_inf();
    Rational sum = a.finite.add(b.finite);
    if (bound_rational_too_large(sum)) return opt::OptValue::pos_inf();
    int8_t eps = (a.eps_coeff < 0 || b.eps_coeff < 0) ? static_cast<int8_t>(-1) : static_cast<int8_t>(0);
    return opt::OptValue::from_rational(std::move(sum), eps);
}

opt::OptValue opt_bound_half(const opt::OptValue& a) {
    if (!a.is_finite()) return a;
    Rational h = a.finite.div(Rational::two());
    if (bound_rational_too_large(h)) return opt::OptValue::pos_inf();
    return opt::OptValue::from_rational(std::move(h), a.eps_coeff);
}

opt::OptValue opt_bound_twice(const opt::OptValue& a) {
    if (!a.is_finite()) return a;
    Rational d = a.finite.mul(Rational::two());
    if (bound_rational_too_large(d)) return opt::OptValue::pos_inf();
    return opt::OptValue::from_rational(std::move(d), a.eps_coeff);
}

opt::OptValue opt_tighten_int(const opt::OptValue& a) {
    if (!a.is_finite()) return a;
    if (a.eps_coeff < 0) {
        // Strict upper bound e < r on Int e  <=>  e <= ceil(r) - 1
        return opt::OptValue::from_rational(a.finite.ceil().sub(Rational::one()), 0);
    }
    if (!a.finite.is_integral()) {
        return opt::OptValue::from_rational(a.finite.floor(), 0);
    }
    return opt::OptValue::from_rational(a.finite, 0);
}

// =========================================================================
// RelDomainLayout
// =========================================================================

Term* RelDomainLayout::build_partition_bit_term(Theory& th,
                                                const RelSym& rs,
                                                size_t bit_idx,
                                                std::span<Term* const> arg_terms) const {
    if (bit_idx < bool_params.size()) {
        const uint32_t pidx = bool_params[bit_idx];
        if (!arg_terms.empty() && pidx < arg_terms.size()) return arg_terms[pidx];
        return rs.canonical_params[pidx];
    }
    const size_t gidx = bit_idx - bool_params.size();
    Term* g = partition_guards[gidx];
    if (arg_terms.empty()) return g;
    std::unordered_map<TermVariable*, Term*> subst;
    subst.reserve(rs.canonical_params.size());
    for (size_t i = 0; i < rs.canonical_params.size() && i < arg_terms.size(); ++i) {
        if (rs.canonical_params[i] && arg_terms[i]) {
            subst.emplace(rs.canonical_params[i], arg_terms[i]);
        }
    }
    return simplify_chc_term(th, substitute_term(th, g, subst));
}

RelDomainLayout RelDomainLayout::build(const RelSym& rs,
                                       const RelVarPacking& packing,
                                       SymAbsDomainKind concrete_domain,
                                       uint32_t max_partition_bits,
                                       std::span<Term* const> extra_guards) {
    RelDomainLayout layout;
    layout.rel_id = rs.id;
    layout.domain = (concrete_domain == SymAbsDomainKind::Auto)
                        ? SymAbsDomainKind::Interval
                        : concrete_domain;
    layout.num_params = packing.num_params;
    layout.bool_params = packing.bool_params;
    const uint32_t cap_bits = std::min<uint32_t>(max_partition_bits, 6u);
    const bool bools_fit = (cap_bits > 0) && (packing.bool_params.size() <= cap_bits);
    if (bools_fit && !extra_guards.empty()) {
        for (Term* g : extra_guards) {
            if (!g) continue;
            if (layout.bool_params.size() + layout.partition_guards.size() >= cap_bits) break;
            layout.partition_guards.push_back(g);
        }
    }
    layout.use_bool_partition =
        bools_fit && (!layout.bool_params.empty() || !layout.partition_guards.empty());

    for (const auto& cl : packing.clusters) {
        ClusterInfo ci;
        ci.param_idxs = cl;
        ci.is_int.reserve(cl.size());
        for (uint32_t pidx : cl) {
            ci.is_int.push_back(rs.arg_sorts[pidx]->real_sort()->is_int_sort());
        }
        layout.clusters.push_back(std::move(ci));
    }

    if (layout.domain == SymAbsDomainKind::Interval) {
        layout.templates.reserve(layout.num_params.size() * 2);
        for (size_t i = 0; i < layout.num_params.size(); ++i) {
            uint32_t p = layout.num_params[i];
            bool is_int = rs.arg_sorts[p]->real_sort()->is_int_sort();

            LinearTemplate tpos;
            tpos.var_idxs = {p};
            tpos.coeffs = {Rational::one()};
            tpos.is_int_only = is_int;
            tpos.slot_kind = TemplateSlotKind::IntervalEntry;
            tpos.row = static_cast<uint32_t>(2 * i);
            tpos.unary_param_idx = p;
            tpos.unary_is_neg = false;
            layout.templates.push_back(std::move(tpos));

            LinearTemplate tneg;
            tneg.var_idxs = {p};
            tneg.coeffs = {Rational::mone()};
            tneg.is_int_only = is_int;
            tneg.slot_kind = TemplateSlotKind::IntervalEntry;
            tneg.row = static_cast<uint32_t>(2 * i + 1);
            tneg.unary_param_idx = p;
            tneg.unary_is_neg = true;
            layout.templates.push_back(std::move(tneg));
        }
    } else if (layout.domain == SymAbsDomainKind::Zone) {
        for (uint32_t ci = 0; ci < layout.clusters.size(); ++ci) {
            const auto& cl = layout.clusters[ci];
            const uint32_t k = static_cast<uint32_t>(cl.param_idxs.size());
            // Unary bounds: m[i+1][0] encodes x_i <= u; m[0][i+1] encodes -x_i <= -l.
            for (uint32_t i = 0; i < k; ++i) {
                LinearTemplate tpos;
                tpos.var_idxs = {cl.param_idxs[i]};
                tpos.coeffs = {Rational::one()};
                tpos.is_int_only = cl.is_int[i];
                tpos.slot_kind = TemplateSlotKind::ZoneCell;
                tpos.cluster_idx = ci;
                tpos.row = i + 1;
                tpos.col = 0;
                tpos.unary_param_idx = cl.param_idxs[i];
                tpos.unary_is_neg = false;
                layout.templates.push_back(std::move(tpos));

                LinearTemplate tneg;
                tneg.var_idxs = {cl.param_idxs[i]};
                tneg.coeffs = {Rational::mone()};
                tneg.is_int_only = cl.is_int[i];
                tneg.slot_kind = TemplateSlotKind::ZoneCell;
                tneg.cluster_idx = ci;
                tneg.row = 0;
                tneg.col = i + 1;
                tneg.unary_param_idx = cl.param_idxs[i];
                tneg.unary_is_neg = true;
                layout.templates.push_back(std::move(tneg));
            }
            // Difference bounds: m[i+1][j+1] encodes x_i - x_j <= c.
            for (uint32_t i = 0; i < k; ++i) {
                for (uint32_t j = 0; j < k; ++j) {
                    if (i == j) continue;
                    LinearTemplate td;
                    td.var_idxs = {cl.param_idxs[i], cl.param_idxs[j]};
                    td.coeffs = {Rational::one(), Rational::mone()};
                    td.is_int_only = cl.is_int[i] && cl.is_int[j];
                    td.slot_kind = TemplateSlotKind::ZoneCell;
                    td.cluster_idx = ci;
                    td.row = i + 1;
                    td.col = j + 1;
                    layout.templates.push_back(std::move(td));
                }
            }
        }
    } else {
        // Octagon or PolyTemplate: 2k x 2k Octagon DBMs per cluster
        for (uint32_t ci = 0; ci < layout.clusters.size(); ++ci) {
            const auto& cl = layout.clusters[ci];
            const uint32_t k = static_cast<uint32_t>(cl.param_idxs.size());
            // Unary bounds: m[2i][2i+1] stores 2*u for x_i <= u; m[2i+1][2i] stores -2*l for -x_i <= -l
            for (uint32_t i = 0; i < k; ++i) {
                LinearTemplate tpos;
                tpos.var_idxs = {cl.param_idxs[i]};
                tpos.coeffs = {Rational::one()};
                tpos.is_int_only = cl.is_int[i];
                tpos.slot_kind = TemplateSlotKind::OctagonUnary;
                tpos.cluster_idx = ci;
                tpos.row = 2 * i;
                tpos.col = 2 * i + 1;
                tpos.unary_param_idx = cl.param_idxs[i];
                tpos.unary_is_neg = false;
                layout.templates.push_back(std::move(tpos));

                LinearTemplate tneg;
                tneg.var_idxs = {cl.param_idxs[i]};
                tneg.coeffs = {Rational::mone()};
                tneg.is_int_only = cl.is_int[i];
                tneg.slot_kind = TemplateSlotKind::OctagonUnary;
                tneg.cluster_idx = ci;
                tneg.row = 2 * i + 1;
                tneg.col = 2 * i;
                tneg.unary_param_idx = cl.param_idxs[i];
                tneg.unary_is_neg = true;
                layout.templates.push_back(std::move(tneg));
            }
            // Binary octagonal templates for i < j (canonical half; twin set automatically):
            //   x_i - x_j  -> (2i, 2j)     [twin (2j+1, 2i+1)]
            //   x_j - x_i  -> (2j, 2i)     [twin (2i+1, 2j+1)]
            //   x_i + x_j  -> (2i, 2j+1)   [twin (2j, 2i+1)]
            //  -x_i - x_j  -> (2i+1, 2j)   [twin (2j+1, 2i)]
            for (uint32_t i = 0; i < k; ++i) {
                for (uint32_t j = i + 1; j < k; ++j) {
                    const bool both_int = cl.is_int[i] && cl.is_int[j];
                    auto add_bin = [&](Rational c0, Rational c1, uint32_t r, uint32_t c) {
                        LinearTemplate tb;
                        tb.var_idxs = {cl.param_idxs[i], cl.param_idxs[j]};
                        tb.coeffs = {c0, c1};
                        tb.is_int_only = both_int;
                        tb.slot_kind = TemplateSlotKind::OctagonBinary;
                        tb.cluster_idx = ci;
                        tb.row = r;
                        tb.col = c;
                        layout.templates.push_back(std::move(tb));
                    };
                    add_bin(Rational::one(), Rational::mone(), 2 * i, 2 * j);
                    add_bin(Rational::mone(), Rational::one(), 2 * j, 2 * i);
                    add_bin(Rational::one(), Rational::one(), 2 * i, 2 * j + 1);
                    add_bin(Rational::mone(), Rational::mone(), 2 * i + 1, 2 * j);
                }
            }
        }
        if (layout.domain == SymAbsDomainKind::PolyTemplate) {
            layout.extra_specs = packing.extra_templates;
            for (uint32_t ei = 0; ei < layout.extra_specs.size(); ++ei) {
                const auto& es = layout.extra_specs[ei];
                LinearTemplate te;
                te.var_idxs = es.var_idxs;
                te.coeffs = es.coeffs;
                te.is_int_only = es.is_int_only;
                te.slot_kind = TemplateSlotKind::ExtraPoly;
                te.extra_idx = ei;
                layout.templates.push_back(std::move(te));
            }
        }
    }

    return layout;
}

Term* RelDomainLayout::build_template_expr(Theory& th,
                                           const RelSym& rs,
                                           const LinearTemplate& tmpl,
                                           std::span<Term* const> arg_terms) {
    Sort* target = tmpl.is_int_only ? th.int_sort() : th.real_sort();
    auto get_arg = [&](uint32_t idx) -> Term* {
        if (!arg_terms.empty() && idx < arg_terms.size()) return arg_terms[idx];
        return rs.canonical_params[idx];
    };

    if (tmpl.var_idxs.empty()) return mk_arith_const(th, Rational::zero(), target);
    if (tmpl.var_idxs.size() == 1) {
        return mk_scaled_term(th, get_arg(tmpl.var_idxs[0]), tmpl.coeffs[0], target);
    }
    // Clean binary `x - y` form when coeffs are (+1, -1) or (-1, +1)
    if (tmpl.var_idxs.size() == 2) {
        Term* a0 = ensure_sort(th, get_arg(tmpl.var_idxs[0]), target);
        Term* a1 = ensure_sort(th, get_arg(tmpl.var_idxs[1]), target);
        Sort* ps2[2] = {target, target};
        if (tmpl.coeffs[0].is_one() && tmpl.coeffs[1].is_mone()) {
            return th.term(th.get_function(smtlib::MINUS, ps2), a0, a1);
        }
        if (tmpl.coeffs[0].is_mone() && tmpl.coeffs[1].is_one()) {
            return th.term(th.get_function(smtlib::MINUS, ps2), a1, a0);
        }
        if (tmpl.coeffs[0].is_one() && tmpl.coeffs[1].is_one()) {
            return th.term(th.get_function(smtlib::PLUS, ps2), a0, a1);
        }
    }
    std::vector<Term*> summands;
    summands.reserve(tmpl.var_idxs.size());
    for (size_t k = 0; k < tmpl.var_idxs.size(); ++k) {
        summands.push_back(mk_scaled_term(th, get_arg(tmpl.var_idxs[k]), tmpl.coeffs[k], target));
    }
    if (summands.size() == 1) return summands[0];
    std::vector<Sort*> ps(summands.size(), target);
    return th.term(th.get_function(smtlib::PLUS, ps), summands);
}

// =========================================================================
// NumericState Implementation
// =========================================================================

NumericState NumericState::bottom(const RelDomainLayout& layout) {
    NumericState st;
    st.is_bottom_ = true;
    (void)layout;
    return st;
}

NumericState NumericState::top(const RelDomainLayout& layout) {
    NumericState st;
    st.is_bottom_ = false;
    if (layout.domain == SymAbsDomainKind::Interval) {
        st.interval_bounds_.assign(layout.num_params.size() * 2, opt::OptValue::pos_inf());
    } else if (layout.domain == SymAbsDomainKind::Zone) {
        st.dbm_dims_.reserve(layout.clusters.size());
        st.dbms_.reserve(layout.clusters.size());
        for (const auto& cl : layout.clusters) {
            uint32_t dim = static_cast<uint32_t>(cl.param_idxs.size()) + 1u;
            st.dbm_dims_.push_back(dim);
            std::vector<opt::OptValue> m(static_cast<size_t>(dim) * dim, opt::OptValue::pos_inf());
            for (uint32_t i = 0; i < dim; ++i) m[static_cast<size_t>(i) * dim + i] = opt::OptValue::zero();
            st.dbms_.push_back(std::move(m));
        }
    } else {
        st.dbm_dims_.reserve(layout.clusters.size());
        st.dbms_.reserve(layout.clusters.size());
        for (const auto& cl : layout.clusters) {
            uint32_t dim = static_cast<uint32_t>(cl.param_idxs.size()) * 2u;
            st.dbm_dims_.push_back(dim);
            std::vector<opt::OptValue> m(static_cast<size_t>(dim) * dim, opt::OptValue::pos_inf());
            for (uint32_t i = 0; i < dim; ++i) m[static_cast<size_t>(i) * dim + i] = opt::OptValue::zero();
            st.dbms_.push_back(std::move(m));
        }
        if (layout.domain == SymAbsDomainKind::PolyTemplate) {
            st.extra_bounds_.assign(layout.extra_specs.size(), opt::OptValue::pos_inf());
        }
    }
    return st;
}

bool NumericState::is_top(const RelDomainLayout& layout) const noexcept {
    if (is_bottom_) return false;
    if (layout.domain == SymAbsDomainKind::Interval) {
        for (const auto& b : interval_bounds_) {
            if (!b.is_pos_inf()) return false;
        }
        return true;
    }
    for (size_t c = 0; c < dbms_.size(); ++c) {
        const uint32_t d = dbm_dims_[c];
        const auto& m = dbms_[c];
        for (uint32_t i = 0; i < d; ++i) {
            for (uint32_t j = 0; j < d; ++j) {
                if (i == j) continue;
                if (!m[static_cast<size_t>(i) * d + j].is_pos_inf()) return false;
            }
        }
    }
    for (const auto& b : extra_bounds_) {
        if (!b.is_pos_inf()) return false;
    }
    return true;
}

opt::OptValue NumericState::get_template_bound(const RelDomainLayout& layout, size_t tid) const {
    if (is_bottom_) return opt::OptValue::neg_inf();
    const LinearTemplate& t = layout.templates[tid];
    switch (t.slot_kind) {
        case TemplateSlotKind::IntervalEntry:
            return interval_bounds_[t.row];
        case TemplateSlotKind::ZoneCell: {
            const uint32_t d = dbm_dims_[t.cluster_idx];
            return dbms_[t.cluster_idx][static_cast<size_t>(t.row) * d + t.col];
        }
        case TemplateSlotKind::OctagonUnary: {
            const uint32_t d = dbm_dims_[t.cluster_idx];
            return opt_bound_half(dbms_[t.cluster_idx][static_cast<size_t>(t.row) * d + t.col]);
        }
        case TemplateSlotKind::OctagonBinary: {
            const uint32_t d = dbm_dims_[t.cluster_idx];
            return dbms_[t.cluster_idx][static_cast<size_t>(t.row) * d + t.col];
        }
        case TemplateSlotKind::ExtraPoly:
            return extra_bounds_[t.extra_idx];
    }
    return opt::OptValue::pos_inf();
}

void NumericState::set_template_bound(const RelDomainLayout& layout, size_t tid, const opt::OptValue& val) {
    if (is_bottom_) return;
    const LinearTemplate& t = layout.templates[tid];
    opt::OptValue eff = t.is_int_only ? opt_tighten_int(val) : val;
    if (eff.is_finite() && bound_rational_too_large(eff.finite)) {
        eff = opt::OptValue::pos_inf();
    }
    switch (t.slot_kind) {
        case TemplateSlotKind::IntervalEntry:
            interval_bounds_[t.row] = std::move(eff);
            break;
        case TemplateSlotKind::ZoneCell: {
            const uint32_t d = dbm_dims_[t.cluster_idx];
            dbms_[t.cluster_idx][static_cast<size_t>(t.row) * d + t.col] = std::move(eff);
            break;
        }
        case TemplateSlotKind::OctagonUnary: {
            const uint32_t d = dbm_dims_[t.cluster_idx];
            dbms_[t.cluster_idx][static_cast<size_t>(t.row) * d + t.col] = opt_bound_twice(eff);
            break;
        }
        case TemplateSlotKind::OctagonBinary: {
            const uint32_t d = dbm_dims_[t.cluster_idx];
            auto& m = dbms_[t.cluster_idx];
            m[static_cast<size_t>(t.row) * d + t.col] = eff;
            // Maintain coherence: m[a][b] == m[b^1][a^1]
            m[static_cast<size_t>(t.col ^ 1u) * d + (t.row ^ 1u)] = std::move(eff);
            break;
        }
        case TemplateSlotKind::ExtraPoly:
            extra_bounds_[t.extra_idx] = std::move(eff);
            break;
    }
}

bool NumericState::close(const RelDomainLayout& layout) {
    if (is_bottom_) return false;
    if (layout.domain == SymAbsDomainKind::Interval) {
        const size_t n = layout.num_params.size();
        for (size_t i = 0; i < n; ++i) {
            const bool is_int = (i < layout.num_params.size())
                                    ? false
                                    : false; // Already tightened on set_template_bound
            (void)is_int;
            // Feasibility: (+x_i <= u) /\ (-x_i <= -l) => 0 <= u + (-l)
            opt::OptValue sum = opt_bound_add(interval_bounds_[2 * i], interval_bounds_[2 * i + 1]);
            if (sum < opt::OptValue::zero()) {
                is_bottom_ = true;
                interval_bounds_.clear();
                return false;
            }
        }
        return true;
    }

    if (layout.domain == SymAbsDomainKind::Zone) {
        for (size_t ci = 0; ci < dbms_.size(); ++ci) {
            const auto& cl = layout.clusters[ci];
            const uint32_t d = dbm_dims_[ci];
            auto& m = dbms_[ci];
            auto cell_is_int = [&](uint32_t a, uint32_t b) -> bool {
                bool ai = (a == 0) ? true : cl.is_int[a - 1];
                bool bi = (b == 0) ? true : cl.is_int[b - 1];
                return ai && bi;
            };
            for (uint32_t i = 0; i < d; ++i) {
                if (m[static_cast<size_t>(i) * d + i] > opt::OptValue::zero()) {
                    m[static_cast<size_t>(i) * d + i] = opt::OptValue::zero();
                }
            }
            // Floyd-Warshall shortest-path closure
            for (uint32_t k = 0; k < d; ++k) {
                for (uint32_t i = 0; i < d; ++i) {
                    const auto& mik = m[static_cast<size_t>(i) * d + k];
                    if (mik.is_pos_inf()) continue;
                    for (uint32_t j = 0; j < d; ++j) {
                        const auto& mkj = m[static_cast<size_t>(k) * d + j];
                        if (mkj.is_pos_inf()) continue;
                        opt::OptValue cand = opt_bound_add(mik, mkj);
                        if (cell_is_int(i, j)) cand = opt_tighten_int(cand);
                        auto& cur = m[static_cast<size_t>(i) * d + j];
                        if (cand < cur) cur = std::move(cand);
                    }
                }
                if (m[static_cast<size_t>(k) * d + k] < opt::OptValue::zero()) {
                    is_bottom_ = true;
                    dbms_.clear();
                    dbm_dims_.clear();
                    return false;
                }
            }
            for (uint32_t i = 0; i < d; ++i) {
                if (m[static_cast<size_t>(i) * d + i] < opt::OptValue::zero()) {
                    is_bottom_ = true;
                    dbms_.clear();
                    dbm_dims_.clear();
                    return false;
                }
            }
        }
        return true;
    }

    // Octagon / PolyTemplate: Strong closure (Mine 2006) + Tight Int closure (Bagnara-Hill-Zaffanella 2008)
    for (size_t ci = 0; ci < dbms_.size(); ++ci) {
        const auto& cl = layout.clusters[ci];
        const uint32_t d = dbm_dims_[ci];
        if (d == 0) continue;
        auto& m = dbms_[ci];

        auto cell_is_int = [&](uint32_t a, uint32_t b) -> bool {
            return cl.is_int[a >> 1] && cl.is_int[b >> 1];
        };

        // 0. Ensure coherence and zero diagonals
        for (uint32_t i = 0; i < d; ++i) {
            if (m[static_cast<size_t>(i) * d + i] > opt::OptValue::zero()) {
                m[static_cast<size_t>(i) * d + i] = opt::OptValue::zero();
            }
            for (uint32_t j = 0; j < d; ++j) {
                uint32_t ti = j ^ 1u, tj = i ^ 1u;
                auto& a = m[static_cast<size_t>(i) * d + j];
                auto& b = m[static_cast<size_t>(ti) * d + tj];
                if (b < a) a = b;
                else if (a < b) b = a;
            }
        }

        // 1. Floyd-Warshall shortest paths
        for (uint32_t k = 0; k < d; ++k) {
            for (uint32_t i = 0; i < d; ++i) {
                const auto& mik = m[static_cast<size_t>(i) * d + k];
                if (mik.is_pos_inf()) continue;
                for (uint32_t j = 0; j < d; ++j) {
                    const auto& mkj = m[static_cast<size_t>(k) * d + j];
                    if (mkj.is_pos_inf()) continue;
                    opt::OptValue cand = opt_bound_add(mik, mkj);
                    if (cell_is_int(i, j)) cand = opt_tighten_int(cand);
                    auto& cur = m[static_cast<size_t>(i) * d + j];
                    if (cand < cur) cur = std::move(cand);
                }
            }
            if (m[static_cast<size_t>(k) * d + k] < opt::OptValue::zero()) {
                is_bottom_ = true;
                dbms_.clear();
                dbm_dims_.clear();
                extra_bounds_.clear();
                return false;
            }
        }

        // 2. Tightening unary diagonals for Int variables: m[i][i^1] = 2 * tight(m[i][i^1] / 2)
        for (uint32_t i = 0; i < d; ++i) {
            if (!cl.is_int[i >> 1]) continue;
            auto& diag = m[static_cast<size_t>(i) * d + (i ^ 1u)];
            if (diag.is_finite()) {
                diag = opt_bound_twice(opt_tighten_int(opt_bound_half(diag)));
            }
        }

        // Check odd-parity Int infeasibility: m[2v][2v+1] + m[2v+1][2v] < 0 => BOTTOM!
        for (uint32_t i = 0; i < d; i += 2) {
            opt::OptValue s = opt_bound_add(
                m[static_cast<size_t>(i) * d + (i + 1)],
                m[static_cast<size_t>(i + 1) * d + i]);
            if (s < opt::OptValue::zero()) {
                is_bottom_ = true;
                dbms_.clear();
                dbm_dims_.clear();
                extra_bounds_.clear();
                return false;
            }
        }

        // 3. Strengthening step: m[i][j] = min(m[i][j], (m[i][i^1] + m[j^1][j]) / 2)
        for (uint32_t i = 0; i < d; ++i) {
            const auto& mi = m[static_cast<size_t>(i) * d + (i ^ 1u)];
            if (mi.is_pos_inf()) continue;
            for (uint32_t j = 0; j < d; ++j) {
                const auto& mj = m[static_cast<size_t>(j ^ 1u) * d + j];
                if (mj.is_pos_inf()) continue;
                opt::OptValue cand = opt_bound_half(opt_bound_add(mi, mj));
                if (cell_is_int(i, j)) cand = opt_tighten_int(cand);
                auto& cur = m[static_cast<size_t>(i) * d + j];
                if (cand < cur) cur = std::move(cand);
            }
        }

        // 4. Final coherence & negative diagonal check
        for (uint32_t i = 0; i < d; ++i) {
            if (m[static_cast<size_t>(i) * d + i] < opt::OptValue::zero()) {
                is_bottom_ = true;
                dbms_.clear();
                dbm_dims_.clear();
                extra_bounds_.clear();
                return false;
            }
            for (uint32_t j = 0; j < d; ++j) {
                uint32_t ti = j ^ 1u, tj = i ^ 1u;
                auto& a = m[static_cast<size_t>(i) * d + j];
                auto& b = m[static_cast<size_t>(ti) * d + tj];
                if (b < a) a = b;
                else if (a < b) b = a;
            }
        }
    }
    return true;
}

bool NumericState::is_leq(const NumericState& other) const noexcept {
    if (is_bottom_) return true;
    if (other.is_bottom_) return false;
    if (interval_bounds_.size() != other.interval_bounds_.size() ||
        dbms_.size() != other.dbms_.size() ||
        extra_bounds_.size() != other.extra_bounds_.size()) {
        return false;
    }
    for (size_t i = 0; i < interval_bounds_.size(); ++i) {
        if (interval_bounds_[i] > other.interval_bounds_[i]) return false;
    }
    for (size_t c = 0; c < dbms_.size(); ++c) {
        if (dbms_[c].size() != other.dbms_[c].size()) return false;
        for (size_t i = 0; i < dbms_[c].size(); ++i) {
            if (dbms_[c][i] > other.dbms_[c][i]) return false;
        }
    }
    for (size_t i = 0; i < extra_bounds_.size(); ++i) {
        if (extra_bounds_[i] > other.extra_bounds_[i]) return false;
    }
    return true;
}

bool NumericState::equals(const NumericState& other) const noexcept {
    if (is_bottom_ != other.is_bottom_) return false;
    if (is_bottom_) return true;
    return interval_bounds_ == other.interval_bounds_ &&
           dbm_dims_ == other.dbm_dims_ &&
           dbms_ == other.dbms_ &&
           extra_bounds_ == other.extra_bounds_;
}

NumericState NumericState::join(const RelDomainLayout& layout,
                                const NumericState& a,
                                const NumericState& b) {
    if (a.is_bottom_) return b;
    if (b.is_bottom_) return a;
    NumericState out = NumericState::top(layout);
    for (size_t i = 0; i < out.interval_bounds_.size(); ++i) {
        out.interval_bounds_[i] = std::max(a.interval_bounds_[i], b.interval_bounds_[i]);
    }
    for (size_t c = 0; c < out.dbms_.size(); ++c) {
        for (size_t i = 0; i < out.dbms_[c].size(); ++i) {
            out.dbms_[c][i] = std::max(a.dbms_[c][i], b.dbms_[c][i]);
        }
    }
    for (size_t i = 0; i < out.extra_bounds_.size(); ++i) {
        out.extra_bounds_[i] = std::max(a.extra_bounds_[i], b.extra_bounds_[i]);
    }
    return out;
}

NumericState NumericState::widen(const RelDomainLayout& layout,
                                 const NumericState& a,
                                 const NumericState& b,
                                 const SymAbsThresholds* thresholds,
                                 bool use_thresholds) {
    if (a.is_bottom_) return b;
    if (b.is_bottom_) return a;

    // IMPORTANT (Mine 2006, Sec 6.2): Do NOT close `a` or `out`!
    NumericState out = a;
    const std::vector<Rational>* rel_th =
        (thresholds && layout.rel_id < thresholds->relational.size())
            ? &thresholds->relational[layout.rel_id]
            : nullptr;
    const std::vector<Rational>* glob_th = thresholds ? &thresholds->global : nullptr;

    for (size_t tid = 0; tid < layout.templates.size(); ++tid) {
        const LinearTemplate& t = layout.templates[tid];
        opt::OptValue old_v = a.get_template_bound(layout, tid);
        opt::OptValue new_v = b.get_template_bound(layout, tid);
        if (new_v <= old_v) continue;

        const std::vector<Rational>* prim = rel_th;
        const std::vector<Rational>* sec = glob_th;
        if (t.unary_param_idx != UINT32_MAX && thresholds &&
            layout.rel_id < thresholds->unary.size() &&
            t.unary_param_idx < thresholds->unary[layout.rel_id].size()) {
            prim = &thresholds->unary[layout.rel_id][t.unary_param_idx];
            sec = rel_th ? rel_th : glob_th;
        }
        opt::OptValue widened =
            widen_scalar(old_v, new_v, prim, sec, use_thresholds, t.is_int_only);
        out.set_template_bound(layout, tid, widened);
    }
    return out;
}

NumericState NumericState::narrow(const RelDomainLayout& layout,
                                  const NumericState& a,
                                  const NumericState& b) {
    if (a.is_bottom_ || b.is_bottom_) return NumericState::bottom(layout);
    NumericState out = a;
    for (size_t i = 0; i < out.interval_bounds_.size(); ++i) {
        if (a.interval_bounds_[i].is_pos_inf() || b.interval_bounds_[i] < a.interval_bounds_[i]) {
            out.interval_bounds_[i] = b.interval_bounds_[i];
        }
    }
    for (size_t c = 0; c < out.dbms_.size(); ++c) {
        for (size_t i = 0; i < out.dbms_[c].size(); ++i) {
            if (a.dbms_[c][i].is_pos_inf() || b.dbms_[c][i] < a.dbms_[c][i]) {
                out.dbms_[c][i] = b.dbms_[c][i];
            }
        }
    }
    for (size_t i = 0; i < out.extra_bounds_.size(); ++i) {
        if (a.extra_bounds_[i].is_pos_inf() || b.extra_bounds_[i] < a.extra_bounds_[i]) {
            out.extra_bounds_[i] = b.extra_bounds_[i];
        }
    }
    out.close(layout);
    return out;
}

void NumericState::collect_atoms(Theory& th,
                                 const RelSym& rs,
                                 const RelDomainLayout& layout,
                                 std::vector<Term*>& out_atoms) const {
    if (is_bottom_) {
        out_atoms.push_back(th.false_term());
        return;
    }

    auto emit_pair = [&](Term* expr, const opt::OptValue& ub, const opt::OptValue& neg_ub) {
        if (ub.is_finite() && neg_ub.is_finite() &&
            ub.eps_coeff == 0 && neg_ub.eps_coeff == 0 &&
            ub.finite == neg_ub.finite.negate()) {
            Sort* s = expr->sort()->real_sort();
            out_atoms.push_back(th.mk_eq(expr, mk_arith_const(th, ub.finite, s)));
            return;
        }
        if (ub.is_finite()) out_atoms.push_back(mk_upper_constraint(th, expr, ub));
        if (neg_ub.is_finite()) out_atoms.push_back(mk_lower_constraint(th, expr, neg_ub));
    };

    if (layout.domain == SymAbsDomainKind::Interval) {
        for (size_t i = 0; i < layout.num_params.size(); ++i) {
            Term* v = rs.canonical_params[layout.num_params[i]];
            emit_pair(v, interval_bounds_[2 * i], interval_bounds_[2 * i + 1]);
        }
        return;
    }

    if (layout.domain == SymAbsDomainKind::Zone) {
        for (size_t ci = 0; ci < layout.clusters.size(); ++ci) {
            const auto& cl = layout.clusters[ci];
            const uint32_t k = static_cast<uint32_t>(cl.param_idxs.size());
            const uint32_t d = dbm_dims_[ci];
            const auto& m = dbms_[ci];
            for (uint32_t i = 0; i < k; ++i) {
                Term* v = rs.canonical_params[cl.param_idxs[i]];
                emit_pair(v,
                          m[static_cast<size_t>(i + 1) * d + 0],
                          m[static_cast<size_t>(0) * d + (i + 1)]);
            }
            for (uint32_t i = 0; i < k; ++i) {
                for (uint32_t j = i + 1; j < k; ++j) {
                    const auto& ub = m[static_cast<size_t>(i + 1) * d + (j + 1)]; // x_i - x_j <= ub
                    const auto& lb = m[static_cast<size_t>(j + 1) * d + (i + 1)]; // x_j - x_i <= lb
                    if (!ub.is_finite() && !lb.is_finite()) continue;
                    Sort* target = (cl.is_int[i] && cl.is_int[j]) ? th.int_sort() : th.real_sort();
                    Term* vi = ensure_sort(th, rs.canonical_params[cl.param_idxs[i]], target);
                    Term* vj = ensure_sort(th, rs.canonical_params[cl.param_idxs[j]], target);
                    if (ub.is_finite() && lb.is_finite() && ub.eps_coeff == 0 && lb.eps_coeff == 0 &&
                        ub.finite.is_zero() && lb.finite.is_zero()) {
                        out_atoms.push_back(th.mk_eq(vi, vj));
                    } else if (ub.is_finite() && ub.finite.is_zero() && !lb.is_finite()) {
                        out_atoms.push_back(mk_arith_cmp(th, ub.eps_coeff < 0 ? smtlib::LT : smtlib::LEQ, vi, vj));
                    } else if (lb.is_finite() && lb.finite.is_zero() && !ub.is_finite()) {
                        out_atoms.push_back(mk_arith_cmp(th, lb.eps_coeff < 0 ? smtlib::LT : smtlib::LEQ, vj, vi));
                    } else {
                        Sort* ps2[2] = {target, target};
                        Term* diff = th.term(th.get_function(smtlib::MINUS, ps2), vi, vj);
                        emit_pair(diff, ub, lb);
                    }
                }
            }
        }
        return;
    }

    // Octagon / PolyTemplate
    for (size_t ci = 0; ci < layout.clusters.size(); ++ci) {
        const auto& cl = layout.clusters[ci];
        const uint32_t k = static_cast<uint32_t>(cl.param_idxs.size());
        const uint32_t d = dbm_dims_[ci];
        const auto& m = dbms_[ci];
        for (uint32_t i = 0; i < k; ++i) {
            Term* v = rs.canonical_params[cl.param_idxs[i]];
            emit_pair(v,
                      opt_bound_half(m[static_cast<size_t>(2 * i) * d + (2 * i + 1)]),
                      opt_bound_half(m[static_cast<size_t>(2 * i + 1) * d + (2 * i)]));
        }
        for (uint32_t i = 0; i < k; ++i) {
            for (uint32_t j = i + 1; j < k; ++j) {
                Sort* target = (cl.is_int[i] && cl.is_int[j]) ? th.int_sort() : th.real_sort();
                Term* vi = ensure_sort(th, rs.canonical_params[cl.param_idxs[i]], target);
                Term* vj = ensure_sort(th, rs.canonical_params[cl.param_idxs[j]], target);
                Sort* ps2[2] = {target, target};

                // Difference pair: x_i - x_j <= m[2i][2j], x_j - x_i <= m[2j][2i]
                const auto& dub = m[static_cast<size_t>(2 * i) * d + (2 * j)];
                const auto& dlb = m[static_cast<size_t>(2 * j) * d + (2 * i)];
                if (dub.is_finite() || dlb.is_finite()) {
                    if (dub.is_finite() && dlb.is_finite() && dub.eps_coeff == 0 && dlb.eps_coeff == 0 &&
                        dub.finite.is_zero() && dlb.finite.is_zero()) {
                        out_atoms.push_back(th.mk_eq(vi, vj));
                    } else if (dub.is_finite() && dub.finite.is_zero() && !dlb.is_finite()) {
                        out_atoms.push_back(mk_arith_cmp(th, dub.eps_coeff < 0 ? smtlib::LT : smtlib::LEQ, vi, vj));
                    } else if (dlb.is_finite() && dlb.finite.is_zero() && !dub.is_finite()) {
                        out_atoms.push_back(mk_arith_cmp(th, dlb.eps_coeff < 0 ? smtlib::LT : smtlib::LEQ, vj, vi));
                    } else {
                        Term* diff = th.term(th.get_function(smtlib::MINUS, ps2), vi, vj);
                        emit_pair(diff, dub, dlb);
                    }
                }

                // Sum pair: x_i + x_j <= m[2i][2j+1], -x_i - x_j <= m[2i+1][2j]
                const auto& sub = m[static_cast<size_t>(2 * i) * d + (2 * j + 1)];
                const auto& slb = m[static_cast<size_t>(2 * i + 1) * d + (2 * j)];
                if (sub.is_finite() || slb.is_finite()) {
                    Term* sum = th.term(th.get_function(smtlib::PLUS, ps2), vi, vj);
                    emit_pair(sum, sub, slb);
                }
            }
        }
    }

    // Extra PolyTemplate bounds (fold matching +/- pairs when adjacent)
    if (layout.domain == SymAbsDomainKind::PolyTemplate && !extra_bounds_.empty()) {
        std::vector<bool> emitted(extra_bounds_.size(), false);
        for (size_t tid = 0; tid < layout.templates.size(); ++tid) {
            const LinearTemplate& t = layout.templates[tid];
            if (t.slot_kind != TemplateSlotKind::ExtraPoly) continue;
            const uint32_t ei = t.extra_idx;
            if (emitted[ei]) continue;
            emitted[ei] = true;
            const auto& ub = extra_bounds_[ei];
            // Check if next extra template is exact negation of this one
            bool paired = false;
            if (ei + 1 < extra_bounds_.size() && !emitted[ei + 1] &&
                layout.extra_specs[ei].var_idxs == layout.extra_specs[ei + 1].var_idxs &&
                layout.extra_specs[ei].coeffs.size() == layout.extra_specs[ei + 1].coeffs.size()) {
                bool is_neg = true;
                for (size_t k = 0; k < layout.extra_specs[ei].coeffs.size(); ++k) {
                    if (layout.extra_specs[ei].coeffs[k] != layout.extra_specs[ei + 1].coeffs[k].negate()) {
                        is_neg = false;
                        break;
                    }
                }
                if (is_neg) {
                    emitted[ei + 1] = true;
                    const auto& neg_ub = extra_bounds_[ei + 1];
                    if (ub.is_finite() || neg_ub.is_finite()) {
                        Term* expr = RelDomainLayout::build_template_expr(th, rs, t, {});
                        emit_pair(expr, ub, neg_ub);
                    }
                    paired = true;
                }
            }
            if (!paired && ub.is_finite()) {
                Term* expr = RelDomainLayout::build_template_expr(th, rs, t, {});
                out_atoms.push_back(mk_upper_constraint(th, expr, ub));
            }
        }
    }
}

Term* NumericState::concretize(Theory& th,
                               const RelSym& rs,
                               const RelDomainLayout& layout,
                               std::span<Term* const> arg_terms) const {
    if (is_bottom_) return th.false_term();
    std::vector<Term*> atoms;
    collect_atoms(th, rs, layout, atoms);
    Term* canon = atoms.empty() ? th.true_term() : simplify_chc_term(th, mk_conj(th, atoms));
    if (arg_terms.empty()) return canon;
    std::unordered_map<TermVariable*, Term*> subst;
    for (size_t i = 0; i < rs.canonical_params.size() && i < arg_terms.size(); ++i) {
        subst[rs.canonical_params[i]] = arg_terms[i];
    }
    return simplify_chc_term(th, substitute_term(th, canon, subst));
}

// =========================================================================
// PartitionedRelState Implementation
// =========================================================================

PartitionedRelState PartitionedRelState::bottom(const RelDomainLayout& layout) {
    PartitionedRelState st;
    st.use_bool_partition_ = layout.use_bool_partition;
    if (!st.use_bool_partition_) {
        st.single_num_ = NumericState::bottom(layout);
        st.bool_vals_.assign(layout.bool_params.size(), BoolVal3::Bottom);
    }
    return st;
}

PartitionedRelState PartitionedRelState::top(const RelDomainLayout& layout) {
    PartitionedRelState st;
    st.use_bool_partition_ = layout.use_bool_partition;
    if (st.use_bool_partition_) {
        const uint32_t nmasks = 1u << layout.partition_bit_count();
        for (uint32_t m = 0; m < nmasks; ++m) {
            st.partitions_.emplace(static_cast<uint8_t>(m), NumericState::top(layout));
        }
    } else {
        st.single_num_ = NumericState::top(layout);
        st.bool_vals_.assign(layout.bool_params.size(), BoolVal3::Top);
    }
    return st;
}

bool PartitionedRelState::is_bottom() const noexcept {
    if (use_bool_partition_) {
        for (const auto& [m, ns] : partitions_) {
            (void)m;
            if (!ns.is_bottom()) return false;
        }
        return true;
    }
    if (single_num_.is_bottom()) return true;
    for (BoolVal3 bv : bool_vals_) {
        if (bv == BoolVal3::Bottom) return true;
    }
    return false;
}

bool PartitionedRelState::is_top(const RelDomainLayout& layout) const noexcept {
    if (is_bottom()) return false;
    if (use_bool_partition_) {
        const uint32_t nmasks = 1u << layout.partition_bit_count();
        if (partitions_.size() != nmasks) return false;
        for (const auto& [m, ns] : partitions_) {
            (void)m;
            if (!ns.is_top(layout)) return false;
        }
        return true;
    }
    if (!single_num_.is_top(layout)) return false;
    for (BoolVal3 bv : bool_vals_) {
        if (bv != BoolVal3::Top) return false;
    }
    return true;
}

bool PartitionedRelState::is_leq(const PartitionedRelState& other) const noexcept {
    if (is_bottom()) return true;
    if (other.is_bottom()) return false;
    if (use_bool_partition_) {
        for (const auto& [m, ns] : partitions_) {
            if (ns.is_bottom()) continue;
            auto it = other.partitions_.find(m);
            if (it == other.partitions_.end()) return false;
            if (!ns.is_leq(it->second)) return false;
        }
        return true;
    }
    if (!single_num_.is_leq(other.single_num_)) return false;
    if (bool_vals_.size() != other.bool_vals_.size()) return false;
    for (size_t i = 0; i < bool_vals_.size(); ++i) {
        if (!bool3_leq(bool_vals_[i], other.bool_vals_[i])) return false;
    }
    return true;
}

bool PartitionedRelState::equals(const PartitionedRelState& other) const noexcept {
    if (is_bottom() && other.is_bottom()) return true;
    if (is_bottom() != other.is_bottom()) return false;
    if (use_bool_partition_) {
        if (partitions_.size() != other.partitions_.size()) return false;
        for (const auto& [m, ns] : partitions_) {
            auto it = other.partitions_.find(m);
            if (it == other.partitions_.end() || !ns.equals(it->second)) return false;
        }
        return true;
    }
    return single_num_.equals(other.single_num_) && bool_vals_ == other.bool_vals_;
}

void PartitionedRelState::close_all(const RelDomainLayout& layout) {
    if (use_bool_partition_) {
        for (auto it = partitions_.begin(); it != partitions_.end();) {
            if (!it->second.close(layout)) it = partitions_.erase(it);
            else ++it;
        }
    } else {
        if (!single_num_.close(layout)) {
            std::fill(bool_vals_.begin(), bool_vals_.end(), BoolVal3::Bottom);
        }
    }
}

PartitionedRelState PartitionedRelState::join(const RelDomainLayout& layout,
                                              const PartitionedRelState& a,
                                              const PartitionedRelState& b) {
    if (a.is_bottom()) return b;
    if (b.is_bottom()) return a;
    PartitionedRelState out = a;
    if (layout.use_bool_partition) {
        for (const auto& [m, sb] : b.partitions_) {
            if (sb.is_bottom()) continue;
            auto it = out.partitions_.find(m);
            if (it == out.partitions_.end()) {
                out.partitions_.emplace(m, sb);
            } else {
                it->second = NumericState::join(layout, it->second, sb);
            }
        }
    } else {
        out.single_num_ = NumericState::join(layout, a.single_num_, b.single_num_);
        for (size_t i = 0; i < out.bool_vals_.size() && i < b.bool_vals_.size(); ++i) {
            out.bool_vals_[i] = bool3_join(out.bool_vals_[i], b.bool_vals_[i]);
        }
    }
    return out;
}

PartitionedRelState PartitionedRelState::widen(const RelDomainLayout& layout,
                                               const PartitionedRelState& a,
                                               const PartitionedRelState& b,
                                               const SymAbsThresholds* thresholds,
                                               bool use_thresholds) {
    if (a.is_bottom()) return b;
    if (b.is_bottom()) return a;
    // IMPORTANT: Never close `a` or `out`!
    PartitionedRelState out = a;
    if (layout.use_bool_partition) {
        for (const auto& [m, sb] : b.partitions_) {
            if (sb.is_bottom()) continue;
            auto it = out.partitions_.find(m);
            if (it == out.partitions_.end()) {
                out.partitions_.emplace(m, sb);
            } else {
                it->second = NumericState::widen(layout, it->second, sb, thresholds, use_thresholds);
            }
        }
    } else {
        out.single_num_ =
            NumericState::widen(layout, a.single_num_, b.single_num_, thresholds, use_thresholds);
        for (size_t i = 0; i < out.bool_vals_.size() && i < b.bool_vals_.size(); ++i) {
            out.bool_vals_[i] = bool3_join(out.bool_vals_[i], b.bool_vals_[i]);
        }
    }
    return out;
}

PartitionedRelState PartitionedRelState::widen_with_counters(
    const RelDomainLayout& layout,
    const PartitionedRelState& a,
    const PartitionedRelState& b,
    const SymAbsThresholds* thresholds,
    uint32_t widening_delay,
    uint32_t max_threshold_steps,
    uint32_t& single_counter,
    std::map<uint8_t, uint32_t>& part_counters) {
    if (a.is_bottom()) {
        // Initial transition from BOTTOM never consumes widening_delay!
        PartitionedRelState init = b;
        if (!init.is_bottom()) init.close_all(layout);
        if (layout.use_bool_partition) {
            for (const auto& [m, ns] : init.partitions_) {
                if (!ns.is_bottom()) part_counters.try_emplace(m, 0u);
            }
        }
        return init;
    }
    if (b.is_bottom() || b.is_leq(a)) return a;

    if (layout.use_bool_partition) {
        PartitionedRelState out = a;
        for (const auto& [m, sb] : b.partitions_) {
            if (sb.is_bottom()) continue;
            auto it = out.partitions_.find(m);
            if (it == out.partitions_.end() || it->second.is_bottom()) {
                // Newly reached Bool phase starts with its own fresh widening_delay budget!
                NumericState fresh = sb;
                fresh.close(layout);
                out.partitions_[m] = std::move(fresh);
                part_counters[m] = 0u;
                continue;
            }
            if (sb.is_leq(it->second)) continue;
            uint32_t& cnt = part_counters[m];
            if (cnt < widening_delay) {
                it->second = NumericState::join(layout, it->second, sb);
                it->second.close(layout);
            } else if (cnt < widening_delay + max_threshold_steps) {
                // Mine (2006): NEVER close widened left operand!
                it->second = NumericState::widen(layout, it->second, sb, thresholds, true);
            } else {
                it->second = NumericState::widen(layout, it->second, sb, thresholds, false);
            }
            ++cnt;
        }
        return out;
    }

    PartitionedRelState out;
    if (single_counter < widening_delay) {
        out = PartitionedRelState::join(layout, a, b);
        out.close_all(layout);
    } else if (single_counter < widening_delay + max_threshold_steps) {
        out = PartitionedRelState::widen(layout, a, b, thresholds, true);
    } else {
        out = PartitionedRelState::widen(layout, a, b, thresholds, false);
    }
    ++single_counter;
    return out;
}

void PartitionedRelState::collect_finite_landmarks(
    const RelDomainLayout& layout,
    std::vector<std::pair<uint32_t, Rational>>& out_unary,
    std::vector<Rational>& out_rel) const {
    auto harvest_num = [&](const NumericState& ns) {
        if (ns.is_bottom()) return;
        for (size_t tid = 0; tid < layout.templates.size(); ++tid) {
            opt::OptValue b = ns.get_template_bound(layout, tid);
            if (!b.is_finite()) continue;
            const LinearTemplate& t = layout.templates[tid];
            if (t.unary_param_idx != UINT32_MAX) {
                out_unary.emplace_back(t.unary_param_idx, b.finite);
            } else {
                out_rel.push_back(b.finite);
            }
        }
    };
    if (use_bool_partition_) {
        for (const auto& [m, ns] : partitions_) {
            (void)m;
            harvest_num(ns);
        }
    } else {
        harvest_num(single_num_);
    }
}

PartitionedRelState PartitionedRelState::narrow(const RelDomainLayout& layout,
                                                const PartitionedRelState& a,
                                                const PartitionedRelState& b) {
    if (a.is_bottom() || b.is_bottom()) return PartitionedRelState::bottom(layout);
    PartitionedRelState out;
    out.use_bool_partition_ = layout.use_bool_partition;
    if (layout.use_bool_partition) {
        for (const auto& [m, sa] : a.partitions_) {
            auto it = b.partitions_.find(m);
            if (it == b.partitions_.end() || it->second.is_bottom()) {
                // Partition became unreachable under narrowed post-fixpoint!
                continue;
            }
            NumericState ns = NumericState::narrow(layout, sa, it->second);
            if (!ns.is_bottom()) out.partitions_.emplace(m, std::move(ns));
        }
    } else {
        out.single_num_ = NumericState::narrow(layout, a.single_num_, b.single_num_);
        out.bool_vals_.resize(layout.bool_params.size(), BoolVal3::Bottom);
        if (!out.single_num_.is_bottom()) {
            for (size_t i = 0; i < out.bool_vals_.size(); ++i) {
                BoolVal3 ba = (i < a.bool_vals_.size()) ? a.bool_vals_[i] : BoolVal3::Top;
                BoolVal3 bb = (i < b.bool_vals_.size()) ? b.bool_vals_[i] : BoolVal3::Top;
                out.bool_vals_[i] = (ba == BoolVal3::Top) ? bb : (bb == BoolVal3::Bottom ? BoolVal3::Bottom : ba);
            }
        }
    }
    return out;
}

Term* PartitionedRelState::concretize(Theory& th,
                                      const RelSym& rs,
                                      const RelDomainLayout& layout,
                                      std::span<Term* const> arg_terms) const {
    if (is_bottom()) return th.false_term();

    auto get_arg = [&](uint32_t idx) -> Term* {
        if (!arg_terms.empty() && idx < arg_terms.size()) return arg_terms[idx];
        return rs.canonical_params[idx];
    };

    if (use_bool_partition_) {
        // Optimization: if all 2^b masks are present with identical NumericState, drop partition guards!
        const size_t nbits = layout.partition_bit_count();
        const uint32_t nmasks = 1u << nbits;
        if (partitions_.size() == nmasks && nmasks > 1) {
            const NumericState& first = partitions_.begin()->second;
            bool all_eq = true;
            for (const auto& [m, ns] : partitions_) {
                (void)m;
                if (!ns.equals(first)) {
                    all_eq = false;
                    break;
                }
            }
            if (all_eq) {
                return first.concretize(th, rs, layout, arg_terms);
            }
        }

        std::vector<Term*> disj;
        disj.reserve(partitions_.size());
        for (const auto& [mask, ns] : partitions_) {
            if (ns.is_bottom()) continue;
            std::vector<Term*> conj;
            for (size_t k = 0; k < nbits; ++k) {
                Term* bt = layout.build_partition_bit_term(th, rs, k, arg_terms);
                bool bit = ((mask >> k) & 1u) != 0u;
                conj.push_back(bit ? bt : th.mk_not(bt));
            }
            Term* nterm = ns.concretize(th, rs, layout, arg_terms);
            if (nterm != th.true_term()) conj.push_back(nterm);
            disj.push_back(simplify_chc_term(th, mk_conj(th, conj)));
        }
        if (disj.empty()) return th.false_term();
        return simplify_chc_term(th, mk_disj(th, disj));
    }

    std::vector<Term*> conj;
    for (size_t k = 0; k < layout.bool_params.size() && k < bool_vals_.size(); ++k) {
        Term* bp = get_arg(layout.bool_params[k]);
        if (bool_vals_[k] == BoolVal3::True) conj.push_back(bp);
        else if (bool_vals_[k] == BoolVal3::False) conj.push_back(th.mk_not(bp));
        else if (bool_vals_[k] == BoolVal3::Bottom) return th.false_term();
    }
    Term* nterm = single_num_.concretize(th, rs, layout, arg_terms);
    if (nterm == th.false_term()) return th.false_term();
    if (nterm != th.true_term()) conj.push_back(nterm);
    if (conj.empty()) return th.true_term();
    return simplify_chc_term(th, mk_conj(th, conj));
}

void PartitionedRelState::collect_inductive_atoms(Theory& th,
                                                  const RelSym& rs,
                                                  const RelDomainLayout& layout,
                                                  std::vector<Term*>& out_atoms) const {
    if (is_bottom()) {
        out_atoms.push_back(th.false_term());
        return;
    }
    if (use_bool_partition_) {
        // Export:
        //  (1) Global numeric join across all reachable partitions (always a clean conjunctive lemma!),
        //  (2) Constant partition bits (Bool params & guards) across all reachable masks,
        //  (3) Compact disjunction when partitions differ and total formula is small.
        const size_t nbits = layout.partition_bit_count();
        NumericState joined = NumericState::bottom(layout);
        std::vector<BoolVal3> bvals(nbits, BoolVal3::Bottom);
        for (const auto& [mask, ns] : partitions_) {
            if (ns.is_bottom()) continue;
            joined = NumericState::join(layout, joined, ns);
            for (size_t k = 0; k < nbits; ++k) {
                BoolVal3 v = (((mask >> k) & 1u) != 0u) ? BoolVal3::True : BoolVal3::False;
                bvals[k] = bool3_join(bvals[k], v);
            }
        }
        joined.collect_atoms(th, rs, layout, out_atoms);
        for (size_t k = 0; k < nbits; ++k) {
            Term* bt = layout.build_partition_bit_term(th, rs, k);
            if (bvals[k] == BoolVal3::True) out_atoms.push_back(bt);
            else if (bvals[k] == BoolVal3::False) out_atoms.push_back(th.mk_not(bt));
        }
        if (partitions_.size() > 1 && partitions_.size() <= 4) {
            Term* full = concretize(th, rs, layout);
            if (full && full != th.true_term() && dag_size(full) <= 48) {
                out_atoms.push_back(full);
            }
        }
        return;
    }

    single_num_.collect_atoms(th, rs, layout, out_atoms);
    for (size_t k = 0; k < layout.bool_params.size() && k < bool_vals_.size(); ++k) {
        Term* bp = rs.canonical_params[layout.bool_params[k]];
        if (bool_vals_[k] == BoolVal3::True) out_atoms.push_back(bp);
        else if (bool_vals_[k] == BoolVal3::False) out_atoms.push_back(th.mk_not(bp));
    }
}

} // namespace helix::chc

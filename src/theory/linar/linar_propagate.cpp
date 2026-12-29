#include "theory/linar/linar_internal.hpp"
#include "logic/smtlib_constants.hpp"
#include "proof/resolute_rules.hpp"
#include "theory/cclosure/cclosure.hpp"

#include <algorithm>
#include <cassert>
#include <cmath>
#include <limits>

namespace helix {

namespace {

inline uint64_t unordered_pair_key(uint32_t a, uint32_t b) noexcept {
    if (a > b) std::swap(a, b);
    return (static_cast<uint64_t>(a) << 32) | static_cast<uint64_t>(b);
}

} // namespace

Clause* LinArSolve::make_row_conflict(const TableauRow& row, bool violated_lower) {
    // If basic variable b violated its lower bound: b < lower_b, so b >= lower_b is infeasible.
    // Since b - sum(a_j * x_j) = 0, negate for upper:
    //   violated_lower: b >= L, each a_j > 0 has x_j <= U_j, each a_j < 0 has x_j >= L_j.
    //   violated_upper: b <= U, each a_j > 0 has x_j >= L_j, each a_j < 0 has x_j <= U_j.
    LinVar* b = vars_[row.basic_var];
    auto* ann = make_conflict_la_annot("Farkas");
    std::vector<Literal> lits;
    lits.reserve(row.idx.size() + 1);
    const uint32_t gen = next_lit_stamp();
    auto add_reason = [&](Literal r, const Rational& coeff, bool is_lower) {
        if (r.is_null()) return;
        if (ann) ann->add(r, la_signed_coeff(r, coeff, is_lower));
        Literal neg = r.negate();
        if (mark_seen_lit(neg, gen)) lits.push_back(neg);
    };

    if (violated_lower) {
        add_reason(b->lower_reason, Rational::one(), true);
        for (size_t k = 0; k < row.idx.size(); ++k) {
            LinVar* x = vars_[row.idx[k]];
            const Rational& c = row.coeff[k];
            if (c.is_negative()) add_reason(x->lower_reason, c.abs(), true);
            else add_reason(x->upper_reason, c, false);
        }
    } else {
        add_reason(b->upper_reason, Rational::one(), false);
        for (size_t k = 0; k < row.idx.size(); ++k) {
            LinVar* x = vars_[row.idx[k]];
            const Rational& c = row.coeff[k];
            if (c.is_negative()) add_reason(x->upper_reason, c.abs(), false);
            else add_reason(x->lower_reason, c, true);
        }
    }
    const bool keep_annot = engine_.is_proof_generation_enabled() || engine_.is_record_la_annots();
    return engine_.make_theory_clause(std::move(lits), keep_annot ? ann : nullptr);
}

Clause* LinArSolve::assert_lower(LinVar* v, const InfinitesimalNumber& bound, Literal reason, bool strict) {
    InfinitesimalNumber nb = v->is_int ? bound.ceil() : bound;
    if (v->upper.is_finite() && nb > v->upper) {
        auto* ann = make_conflict_la_annot("Bounds");
        std::vector<Literal> lits;
        if (!reason.is_null()) {
            if (ann) ann->add(reason, la_signed_coeff(reason, Rational::one(), true));
            lits.push_back(reason.negate());
        }
        if (!v->upper_reason.is_null() && v->upper_reason != reason) {
            if (ann) ann->add(v->upper_reason, la_signed_coeff(v->upper_reason, Rational::one(), false));
            lits.push_back(v->upper_reason.negate());
        }
        const bool keep_annot = engine_.is_proof_generation_enabled() || engine_.is_record_la_annots();
        return engine_.make_theory_clause(std::move(lits), keep_annot ? ann : nullptr);
    }
    if (!v->lower.is_finite() || nb > v->lower) {
        InfinitesimalNumber old_lower = v->lower;
        bound_undo_.push_back({v->id, true, old_lower, v->lower_reason, v->lower_is_strict,
                               v->lower_bounds_dirty, v->lower_eqs_dirty});
        v->lower = nb;
        v->lower_reason = reason;
        v->lower_is_strict = strict;
        if (!v->is_basic && v->value.compare_to(nb) < 0) {
            ExactInfinitesimalNumber nv(nb.real(), Rational::value_of(nb.eps(), 1));
            update_nonbasic_value(v, nv);
        } else if (v->is_basic) {
            sync_row_oob(static_cast<uint32_t>(v->basic_row));
        }
        simplex_dirty_ = true;
        propagate_bounds_for_var(v, true, old_lower);
        if (v->upper.is_finite() && nb == v->upper && nb.eps() == 0) {
            if (Clause* c = notify_offset_eq_tight(v, nb.real(), reason)) return c;
        }
    }
    return nullptr;
}

Clause* LinArSolve::assert_upper(LinVar* v, const InfinitesimalNumber& bound, Literal reason, bool strict) {
    InfinitesimalNumber nb = v->is_int ? bound.floor() : bound;
    if (v->lower.is_finite() && nb < v->lower) {
        auto* ann = make_conflict_la_annot("Bounds");
        std::vector<Literal> lits;
        if (!reason.is_null()) {
            if (ann) ann->add(reason, la_signed_coeff(reason, Rational::one(), false));
            lits.push_back(reason.negate());
        }
        if (!v->lower_reason.is_null() && v->lower_reason != reason) {
            if (ann) ann->add(v->lower_reason, la_signed_coeff(v->lower_reason, Rational::one(), true));
            lits.push_back(v->lower_reason.negate());
        }
        const bool keep_annot = engine_.is_proof_generation_enabled() || engine_.is_record_la_annots();
        return engine_.make_theory_clause(std::move(lits), keep_annot ? ann : nullptr);
    }
    if (!v->upper.is_finite() || nb < v->upper) {
        InfinitesimalNumber old_upper = v->upper;
        bound_undo_.push_back({v->id, false, old_upper, v->upper_reason, v->upper_is_strict,
                               v->upper_bounds_dirty, v->upper_eqs_dirty});
        v->upper = nb;
        v->upper_reason = reason;
        v->upper_is_strict = strict;
        if (!v->is_basic && v->value.compare_to(nb) > 0) {
            ExactInfinitesimalNumber nv(nb.real(), Rational::value_of(nb.eps(), 1));
            update_nonbasic_value(v, nv);
        } else if (v->is_basic) {
            sync_row_oob(static_cast<uint32_t>(v->basic_row));
        }
        simplex_dirty_ = true;
        propagate_bounds_for_var(v, false, old_upper);
        if (v->lower.is_finite() && nb == v->lower && nb.eps() == 0) {
            if (Clause* c = notify_offset_eq_tight(v, nb.real(), reason)) return c;
        }
    }
    return nullptr;
}

void LinArSolve::propagate_bounds_for_var(LinVar* v, bool is_lower, const InfinitesimalNumber& old_bound) {
    // v->bounds is sorted ascending by bound():
    //   lower tightened old_bound -> v->lower: bc.bound < v->lower => bc is FALSE
    //   upper tightened old_bound -> v->upper: bc.bound >= v->upper => bc is TRUE
    const bool gen_proof = engine_.is_proof_generation_enabled() || engine_.is_record_la_annots();
    if (!v->bounds.empty()) {
        auto cmp_bc = [](const BoundConstraint* bc, const InfinitesimalNumber& b) {
            return bc->bound() < b;
        };
        if (is_lower) {
            auto begin = (!old_bound.is_finite() || v->lower_bounds_dirty)
                ? v->bounds.begin()
                : std::lower_bound(v->bounds.begin(), v->bounds.end(), old_bound, cmp_bc);
            v->lower_bounds_dirty = false;
            auto end = std::lower_bound(begin, v->bounds.end(), v->lower, cmp_bc);
            for (auto it = begin; it != end; ++it) {
                BoundConstraint* bc = *it;
                if (!bc->is_undecided()) continue;
                std::vector<Literal> rs;
                LAAnnotation* ann = gen_proof ? engine_.own_annotation<LAAnnotation>("BoundProp") : nullptr;
                if (!v->lower_reason.is_null()) {
                    rs.push_back(v->lower_reason);
                    if (ann) {
                        ann->add(bc->get_pos_lit(), Rational::one());
                        ann->add(v->lower_reason, la_signed_coeff(v->lower_reason, Rational::one(), true));
                    }
                }
                prop_queue_.push_back({bc->get_neg_lit(), std::move(rs), ann});
            }
        } else {
            auto begin = std::lower_bound(v->bounds.begin(), v->bounds.end(), v->upper, cmp_bc);
            auto end = (!old_bound.is_finite() || v->upper_bounds_dirty)
                ? v->bounds.end()
                : std::lower_bound(begin, v->bounds.end(), old_bound, cmp_bc);
            v->upper_bounds_dirty = false;
            for (auto it = begin; it != end; ++it) {
                BoundConstraint* bc = *it;
                if (!bc->is_undecided()) continue;
                std::vector<Literal> rs;
                LAAnnotation* ann = gen_proof ? engine_.own_annotation<LAAnnotation>("BoundProp") : nullptr;
                if (!v->upper_reason.is_null()) {
                    rs.push_back(v->upper_reason);
                    if (ann) {
                        ann->add(bc->get_neg_lit(), Rational::one());
                        ann->add(v->upper_reason, la_signed_coeff(v->upper_reason, Rational::one(), false));
                    }
                }
                prop_queue_.push_back({bc->get_pos_lit(), std::move(rs), ann});
            }
        }
    }
    // v->equalities is sorted ascending by value():
    //   if lower == upper == val (exact) => eq is TRUE
    //   if val < lower or val > upper   => eq is FALSE
    if (!v->equalities.empty()) {
        auto cmp_eq_inf = [](const LAEquality* eq, const InfinitesimalNumber& b) {
            return InfinitesimalNumber(eq->value(), 0) < b;
        };
        if (is_lower) {
            auto begin = (!old_bound.is_finite() || v->lower_eqs_dirty)
                ? v->equalities.begin()
                : std::lower_bound(v->equalities.begin(), v->equalities.end(), old_bound, cmp_eq_inf);
            v->lower_eqs_dirty = false;
            auto end = std::lower_bound(begin, v->equalities.end(), v->lower, cmp_eq_inf);
            for (auto it = begin; it != end; ++it) {
                LAEquality* eq = *it;
                if (!eq->is_undecided()) continue;
                std::vector<Literal> rs;
                LAAnnotation* ann = gen_proof ? engine_.own_annotation<LAAnnotation>("EqProp") : nullptr;
                if (!v->lower_reason.is_null()) {
                    rs.push_back(v->lower_reason);
                    if (ann) {
                        ann->add(eq->get_pos_lit(), Rational::one());
                        ann->add(v->lower_reason, la_signed_coeff(v->lower_reason, Rational::one(), true));
                    }
                }
                prop_queue_.push_back({eq->get_neg_lit(), std::move(rs), ann});
            }
        } else {
            auto cmp_inf_eq = [](const InfinitesimalNumber& b, const LAEquality* eq) {
                return b < InfinitesimalNumber(eq->value(), 0);
            };
            auto begin = std::upper_bound(v->equalities.begin(), v->equalities.end(), v->upper, cmp_inf_eq);
            auto end = (!old_bound.is_finite() || v->upper_eqs_dirty)
                ? v->equalities.end()
                : std::upper_bound(begin, v->equalities.end(), old_bound, cmp_inf_eq);
            v->upper_eqs_dirty = false;
            for (auto it = begin; it != end; ++it) {
                LAEquality* eq = *it;
                if (!eq->is_undecided()) continue;
                std::vector<Literal> rs;
                LAAnnotation* ann = gen_proof ? engine_.own_annotation<LAAnnotation>("EqProp") : nullptr;
                if (!v->upper_reason.is_null()) {
                    rs.push_back(v->upper_reason);
                    if (ann) {
                        ann->add(eq->get_pos_lit(), Rational::mone());
                        ann->add(v->upper_reason, la_signed_coeff(v->upper_reason, Rational::one(), false));
                    }
                }
                prop_queue_.push_back({eq->get_neg_lit(), std::move(rs), ann});
            }
        }
        if (v->lower.is_finite() && v->upper.is_finite() && v->lower == v->upper && v->lower.eps() == 0) {
            auto it = std::lower_bound(v->equalities.begin(), v->equalities.end(), v->lower.real(),
                [](const LAEquality* eq, const Rational& val) { return eq->value() < val; });
            if (it != v->equalities.end() && (*it)->value() == v->lower.real() && (*it)->is_undecided()) {
                std::vector<Literal> rs;
                if (!v->lower_reason.is_null()) rs.push_back(v->lower_reason);
                if (!v->upper_reason.is_null() && v->upper_reason != v->lower_reason) rs.push_back(v->upper_reason);
                bool is_tri = !v->lower_reason.is_null() && !v->upper_reason.is_null() &&
                    v->lower_reason != v->upper_reason &&
                    v->lower_reason.get_atom()->kind() == AtomKind::BoundConstraint &&
                    v->upper_reason.get_atom()->kind() == AtomKind::BoundConstraint;
                prop_queue_.push_back({(*it)->get_pos_lit(), std::move(rs),
                    gen_proof ? engine_.own_annotation<LAAnnotation>(is_tri ? "Trichotomy" : "DiseqConflict") : nullptr});
            }
        }
    }
    propagate_row_bounds_for_var(v);
}

void LinArSolve::propagate_row_bounds_for_var(LinVar* v) {
    // Cheap row-level implied bound propagation with exact positive Farkas annotations.
    // Only fires on small rows whose contributing reasons are BoundConstraints so proofs
    // and Craig interpolants remain strictly valid without extra overhead.
    if (v->col_rows.size() > 32 || prop_queue_.size() >= 256) return;
    int emitted = 0;
    for (const auto& ce : v->col_rows) {
        uint32_t ridx = ce.row_idx;
        if (emitted >= 8 || prop_queue_.size() >= 256) return;
        const TableauRow& row = rows_[ridx];
        LinVar* b = vars_[row.basic_var];
        if (b->bounds.empty() || row.idx.size() > 8 || row.idx.empty()) continue;

        bool can_lo = true, can_hi = true;
        Rational imp_lo_r = Rational::zero();
        int64_t imp_lo_e = 0;
        Rational imp_hi_r = Rational::zero();
        int64_t imp_hi_e = 0;
        for (size_t k = 0; k < row.idx.size(); ++k) {
            LinVar* x = vars_[row.idx[k]];
            const Rational& c = row.coeff[k];
            bool neg = c.is_negative();
            if (can_lo) {
                const InfinitesimalNumber& xb = neg ? x->upper : x->lower;
                Literal xr = neg ? x->upper_reason : x->lower_reason;
                if (!xb.is_finite() || xr.is_null() || xr.get_atom()->kind() != AtomKind::BoundConstraint) {
                    can_lo = false;
                } else {
                    imp_lo_r.add_mul_inplace(c, xb.real());
                    if (xb.eps() != 0) imp_lo_e += (neg ? -xb.eps() : xb.eps());
                }
            }
            if (can_hi) {
                const InfinitesimalNumber& xb = neg ? x->lower : x->upper;
                Literal xr = neg ? x->lower_reason : x->upper_reason;
                if (!xb.is_finite() || xr.is_null() || xr.get_atom()->kind() != AtomKind::BoundConstraint) {
                    can_hi = false;
                } else {
                    imp_hi_r.add_mul_inplace(c, xb.real());
                    if (xb.eps() != 0) imp_hi_e += (neg ? -xb.eps() : xb.eps());
                }
            }
            if (!can_lo && !can_hi) break;
        }
        auto cmp_bc = [](const BoundConstraint* bc, const InfinitesimalNumber& bnd) {
            return bc->bound() < bnd;
        };
        if (can_lo) {
            InfinitesimalNumber imp_lo(imp_lo_r, imp_lo_e > 0 ? 1 : (imp_lo_e < 0 ? -1 : 0));
            if (b->is_int) imp_lo = imp_lo.ceil();
            auto end = std::lower_bound(b->bounds.begin(), b->bounds.end(), imp_lo, cmp_bc);
            for (auto it = b->bounds.begin(); it != end && emitted < 8; ++it) {
                BoundConstraint* bc = *it;
                if (!bc->is_undecided()) continue;
                LAAnnotation* ann = make_la_annot("RowProp");
                std::vector<Literal> rs;
                rs.reserve(row.idx.size());
                if (ann) ann->add(bc->get_pos_lit(), Rational::one());
                for (size_t k = 0; k < row.idx.size(); ++k) {
                    LinVar* x = vars_[row.idx[k]];
                    const Rational& c = row.coeff[k];
                    Literal xr = c.is_negative() ? x->upper_reason : x->lower_reason;
                    rs.push_back(xr);
                    if (ann) ann->add(xr, la_signed_coeff(xr, c.abs(), !c.is_negative()));
                }
                prop_queue_.push_back({bc->get_neg_lit(), std::move(rs), ann});
                ++emitted;
            }
        }
        if (can_hi && emitted < 8) {
            InfinitesimalNumber imp_hi(imp_hi_r, imp_hi_e > 0 ? 1 : (imp_hi_e < 0 ? -1 : 0));
            if (b->is_int) imp_hi = imp_hi.floor();
            auto begin = std::lower_bound(b->bounds.begin(), b->bounds.end(), imp_hi, cmp_bc);
            for (auto it = begin; it != b->bounds.end() && emitted < 8; ++it) {
                BoundConstraint* bc = *it;
                if (!bc->is_undecided()) continue;
                LAAnnotation* ann = make_la_annot("RowProp");
                std::vector<Literal> rs;
                rs.reserve(row.idx.size());
                if (ann) ann->add(bc->get_neg_lit(), Rational::one());
                for (size_t k = 0; k < row.idx.size(); ++k) {
                    LinVar* x = vars_[row.idx[k]];
                    const Rational& c = row.coeff[k];
                    Literal xr = c.is_negative() ? x->lower_reason : x->upper_reason;
                    rs.push_back(xr);
                    if (ann) ann->add(xr, la_signed_coeff(xr, c.abs(), c.is_negative()));
                }
                prop_queue_.push_back({bc->get_pos_lit(), std::move(rs), ann});
                ++emitted;
            }
        }
    }

    // Optional 1-hop transitive row propagation
    // (propagates derived bounds through rows sharing variables with queued BoundConstraints).
    if (transitive_prop_ && !engine_.is_proof_generation_enabled() && emitted > 0 && prop_queue_.size() < 256) {
        size_t q_snap = prop_queue_.size();
        for (size_t qi = prop_head_; qi < q_snap && prop_queue_.size() < 256; ++qi) {
            const PendingProp& pp = prop_queue_[qi];
            if (pp.lit.is_null() || pp.lit.get_atom()->kind() != AtomKind::BoundConstraint) continue;
            auto* bc0 = static_cast<BoundConstraint*>(pp.lit.get_atom());
            LinVar* dv = bc0->var();
            bool d_is_upper = pp.lit.is_positive();
            InfinitesimalNumber d_bnd = d_is_upper ? bc0->bound() : bc0->neg_lower_bound();
            if (dv->col_rows.size() > 16) continue;
            for (const auto& ce2 : dv->col_rows) {
                uint32_t ridx2 = ce2.row_idx;
                if (prop_queue_.size() >= 256) break;
                const TableauRow& r2 = rows_[ridx2];
                LinVar* b2 = vars_[r2.basic_var];
                if (b2->bounds.empty() || r2.idx.size() > 6) continue;
                bool ok_lo = true, ok_hi = true;
                Rational lo_r = Rational::zero(), hi_r = Rational::zero();
                int64_t lo_e = 0, hi_e = 0;
                std::vector<Literal> lo_rs, hi_rs;
                for (size_t k = 0; k < r2.idx.size(); ++k) {
                    LinVar* x = vars_[r2.idx[k]];
                    const Rational& c = r2.coeff[k];
                    bool neg = c.is_negative();
                    auto pick = [&](bool want_ub, InfinitesimalNumber& out_b, bool& ok,
                                    Rational& acc_r, int64_t& acc_e, std::vector<Literal>& acc_rs) {
                        if (!ok) return;
                        if (x == dv && want_ub == d_is_upper) {
                            const InfinitesimalNumber& cur_b = want_ub ? x->upper : x->lower;
                            bool strictly_better = !cur_b.is_finite() || (want_ub ? d_bnd < cur_b : d_bnd > cur_b);
                            if (strictly_better) {
                                acc_r.add_mul_inplace(c, d_bnd.real());
                                if (d_bnd.eps() != 0) acc_e += (neg ? -d_bnd.eps() : d_bnd.eps());
                                for (Literal rl : pp.reasons) acc_rs.push_back(rl);
                                return;
                            }
                        }
                        const InfinitesimalNumber& xb = want_ub ? x->upper : x->lower;
                        Literal xr = want_ub ? x->upper_reason : x->lower_reason;
                        if (!xb.is_finite() || xr.is_null()) { ok = false; return; }
                        acc_r.add_mul_inplace(c, xb.real());
                        if (xb.eps() != 0) acc_e += (neg ? -xb.eps() : xb.eps());
                        acc_rs.push_back(xr);
                    };
                    pick(neg, const_cast<InfinitesimalNumber&>(x->lower), ok_lo, lo_r, lo_e, lo_rs);
                    pick(!neg, const_cast<InfinitesimalNumber&>(x->upper), ok_hi, hi_r, hi_e, hi_rs);
                }
                auto cmp_bc = [](const BoundConstraint* bc, const InfinitesimalNumber& bnd) {
                    return bc->bound() < bnd;
                };
                if (ok_lo) {
                    InfinitesimalNumber ilo(lo_r, lo_e > 0 ? 1 : (lo_e < 0 ? -1 : 0));
                    if (b2->is_int) ilo = ilo.ceil();
                    auto end = std::lower_bound(b2->bounds.begin(), b2->bounds.end(), ilo, cmp_bc);
                    for (auto it = b2->bounds.begin(); it != end && prop_queue_.size() < 256; ++it) {
                        if (!(*it)->is_undecided()) continue;
                        prop_queue_.push_back({(*it)->get_neg_lit(), lo_rs, nullptr});
                    }
                }
                if (ok_hi) {
                    InfinitesimalNumber ihi(hi_r, hi_e > 0 ? 1 : (hi_e < 0 ? -1 : 0));
                    if (b2->is_int) ihi = ihi.floor();
                    auto begin = std::lower_bound(b2->bounds.begin(), b2->bounds.end(), ihi, cmp_bc);
                    for (auto it = begin; it != b2->bounds.end() && prop_queue_.size() < 256; ++it) {
                        if (!(*it)->is_undecided()) continue;
                        prop_queue_.push_back({(*it)->get_pos_lit(), hi_rs, nullptr});
                    }
                }
            }
        }
    }
}

Clause* LinArSolve::check_disequalities() {
    for (Literal dlit : active_diseqs_) {
        LAEquality* eq = static_cast<LAEquality*>(dlit.get_atom());
        LinVar* v = eq->var();
        ExactInfinitesimalNumber target(eq->value(), Rational::zero());
        if (v->value == target) {
            // Check if forced equal by bounds: conflict!
            InfinitesimalNumber tb(eq->value(), 0);
            if (v->lower.is_finite() && v->upper.is_finite() && v->lower == tb && v->upper == tb) {
                bool is_tri = !v->lower_reason.is_null() && !v->upper_reason.is_null() &&
                    v->lower_reason != v->upper_reason &&
                    v->lower_reason.get_atom()->kind() == AtomKind::BoundConstraint &&
                    v->upper_reason.get_atom()->kind() == AtomKind::BoundConstraint;
                auto* ann = make_la_annot(is_tri ? "Trichotomy" : "DiseqConflict");
                std::vector<Literal> lits{dlit.negate()};
                if (ann) ann->add(dlit, Rational::one());
                if (!v->lower_reason.is_null() && v->lower_reason != dlit.negate()) {
                    if (ann) ann->add(v->lower_reason, la_signed_coeff(v->lower_reason, Rational::one(), true));
                    lits.push_back(v->lower_reason.negate());
                }
                if (!v->upper_reason.is_null() && v->upper_reason != v->lower_reason && v->upper_reason != dlit.negate()) {
                    if (ann) ann->add(v->upper_reason, la_signed_coeff(v->upper_reason, Rational::one(), false));
                    lits.push_back(v->upper_reason.negate());
                }
                return engine_.make_theory_clause(std::move(lits), ann);
            }
            // For an Int variable and a non-integral target (e.g. 4*x = 1 normalized to x = 1/4),
            // emitting (v <= floor(val-1)) | (v > floor(val)) leaves an unsound gap at floor(val)!
            if (v->is_int && !eq->value().is_integral()) {
                continue;
            }
            // Otherwise emit trichotomy split once: (v = val) | (v < val) | (v > val)
            if (diseq_split_seen_.find(eq->index_in_engine) == diseq_split_seen_.end()) {
                InfinitesimalNumber lt_bound = v->is_int
                    ? InfinitesimalNumber(eq->value().sub(Rational::one()), 0)
                    : InfinitesimalNumber(eq->value(), -1);
                InfinitesimalNumber le_bound(eq->value(), 0);
                BoundConstraint* lt_bc = get_or_create_var_bound(v, lt_bound);
                BoundConstraint* le_bc = get_or_create_var_bound(v, le_bound);
                // (v = val) | (v < val) | (v > val)
                if (engine_.is_undecided(lt_bc->get_pos_lit()) || engine_.is_undecided(le_bc->get_neg_lit())) {
                    diseq_split_seen_.insert(eq->index_in_engine);
                    auto* ann = make_la_annot("Trichotomy");
                    Clause* cls = engine_.add_formula_clause(
                        {eq->get_pos_lit(), lt_bc->get_pos_lit(), le_bc->get_neg_lit()}, ann);
                    return cls && cls->empty() ? cls : nullptr;
                }
            }
        }
    }
    return nullptr;
}

void LinArSolve::mutate_shared_collisions(const std::vector<size_t>& active) {
    // Model-value mutation:
    // Perturb non-basic variables involved in shared-term value collisions so unrelated
    // unconstrained terms do not all sit at 0 and flood Pass 2b with spurious MBTC splits.
    if (active.size() < 2) return;
    struct SortRatKey {
        uint8_t is_int;
        Rational val;
        bool operator==(const SortRatKey& o) const noexcept {
            return is_int == o.is_int && val == o.val;
        }
    };
    struct SortRatHash {
        size_t operator()(const SortRatKey& k) const noexcept {
            return k.val.hash_code() ^ (static_cast<size_t>(k.is_int) * 0x9e3779b97f4a7c15ULL);
        }
    };
    struct SortRatRepKey {
        uint8_t is_int;
        Rational val;
        uint32_t rep;
        bool operator==(const SortRatRepKey& o) const noexcept {
            return is_int == o.is_int && rep == o.rep && val == o.val;
        }
    };
    struct SortRatRepHash {
        size_t operator()(const SortRatRepKey& k) const noexcept {
            size_t h = k.val.hash_code();
            h ^= (static_cast<size_t>(k.rep) + 0x9e3779b97f4a7c15ULL + (h << 6) + (h >> 2));
            h ^= static_cast<size_t>(k.is_int) * 0x517cc1b727220a95ULL;
            return h;
        }
    };
    // Group active entries by (is_int_sort, value) and distinct CC representative ID so
    // cross-sort pairs (e.g. @to_int.0 vs (to_real @to_int.0)) and same-CC-rep aliases
    // never trigger spurious collisions.
    std::unordered_map<SortRatKey, uint32_t, SortRatHash> distinct_reps;
    std::unordered_map<SortRatRepKey, uint32_t, SortRatRepHash> rep_counts;
    distinct_reps.reserve(active.size());
    rep_counts.reserve(active.size());
    std::vector<Rational> active_vals;
    active_vals.reserve(active.size());
    bool any_collision = false;
    for (size_t idx : active) {
        const auto& e = shared_entries_[idx];
        uint8_t is_int = e.cc_term->sort()->is_int_sort() ? 1 : 0;
        Rational val = e.var ? get_var_value(e.var) : e.offset;
        uint32_t rep = e.cc_term->rep()->id();
        uint32_t& rc = rep_counts[{is_int, val, rep}];
        if (rc++ == 0) {
            uint32_t& dr = distinct_reps[{is_int, val}];
            if (++dr >= 2) any_collision = true;
        }
        active_vals.push_back(std::move(val));
    }
    if (!any_collision) return;

    std::vector<uint8_t> is_colliding(vars_.size(), 0);
    std::vector<std::vector<size_t>> var_to_active(vars_.size());
    for (size_t pos = 0; pos < active.size(); ++pos) {
        size_t idx = active[pos];
        const auto& e = shared_entries_[idx];
        if (!e.var) continue;
        var_to_active[e.var->id].push_back(idx);
        uint8_t is_int = e.cc_term->sort()->is_int_sort() ? 1 : 0;
        auto it = distinct_reps.find({is_int, active_vals[pos]});
        if (it != distinct_reps.end() && it->second >= 2) is_colliding[e.var->id] = 1;
    }

    struct DeltaRep {
        uint8_t is_int;
        Rational val;
        uint32_t rep;
        int32_t delta;
    };
    std::vector<DeltaRep> deltas;
    std::vector<DeltaRep> best_deltas;
    struct Aff { LinVar* w; Rational coeff; };
    std::vector<Aff> aff;
    std::vector<Rational> forbid;

    size_t tried = 0;
    size_t scan_iter = 0;
    constexpr size_t kMaxVars = 1024;
    // Monotonic free-shift cursors for unconstrained unit-step clusters (is_int -> k).
    int64_t free_k_cursor[2] = {1, 1};
    struct OldAct {
        uint8_t is_int;
        uint32_t rep;
        Rational coeff;
        Rational old_v;
    };
    std::vector<OldAct> old_acts;
    for (LinVar* v : vars_) {
        if (tried >= kMaxVars) break;
        if ((scan_iter++ & 1023u) == 0 && engine_.is_termination_requested()) break;
        if (v->is_basic || !v->value.eps().is_zero()) continue;
        bool touches_colliding = is_colliding[v->id] != 0;
        if (!touches_colliding) {
            for (const auto& ce : v->col_rows) {
                if (is_colliding[rows_[ce.row_idx].basic_var]) { touches_colliding = true; break; }
            }
        }
        if (!touches_colliding) continue;
        // Skip if v or any affected basic row carries an infinitesimal component or strict bound.
        if ((v->lower.is_finite() && v->lower.eps() != 0) ||
            (v->upper.is_finite() && v->upper.eps() != 0)) {
            continue;
        }
        aff.clear();
        aff.push_back({v, Rational::one()});
        bool skip = false;
        bool any_int = v->is_int;
        BigInt step_den = BigInt::one();
        for (const auto& ce : v->col_rows) {
            const Rational& c = rows_[ce.row_idx].coeff[ce.pos];
            if (c.is_zero()) continue;
            LinVar* b = vars_[rows_[ce.row_idx].basic_var];
            if (!b->value.eps().is_zero() ||
                (b->lower.is_finite() && b->lower.eps() != 0) ||
                (b->upper.is_finite() && b->upper.eps() != 0)) {
                skip = true;
                break;
            }
            if (b->is_int) {
                any_int = true;
                step_den = BigInt::lcm(step_den, c.denominator());
                if (step_den.bit_length() > 32) { skip = true; break; }
            }
            aff.push_back({b, c});
        }
        if (skip) continue;
        // Ensure delta keeps all affected vars within [lower, upper]
        bool has_lo = false, has_hi = false;
        Rational lo_d, hi_d;
        for (const auto& [w, c] : aff) {
            if (w->lower.is_finite()) {
                Rational bnd = w->lower.real().sub(w->value.real()).div(c);
                if (c.signum() > 0) {
                    if (!has_lo || bnd > lo_d) { lo_d = bnd; has_lo = true; }
                } else {
                    if (!has_hi || bnd < hi_d) { hi_d = bnd; has_hi = true; }
                }
            }
            if (w->upper.is_finite()) {
                Rational bnd = w->upper.real().sub(w->value.real()).div(c);
                if (c.signum() > 0) {
                    if (!has_hi || bnd < hi_d) { hi_d = bnd; has_hi = true; }
                } else {
                    if (!has_lo || bnd > lo_d) { lo_d = bnd; has_lo = true; }
                }
            }
        }
        if (has_lo && has_hi && lo_d >= hi_d) continue;
        ++tried;

        // Collect forbidden deltas from active disequalities on affected vars
        forbid.clear();
        for (const auto& [w, c] : aff) {
            for (LAEquality* eq : w->equalities) {
                if (engine_.is_false(eq->get_pos_lit())) {
                    forbid.push_back(eq->value().sub(w->value.real()).div(c));
                }
            }
        }
        if (forbid.size() > 8) std::sort(forbid.begin(), forbid.end());
        auto is_forbidden = [&](const Rational& d) -> bool {
            if (forbid.empty()) return false;
            if (forbid.size() <= 8) {
                for (const Rational& f : forbid) if (d == f) return true;
                return false;
            }
            return std::binary_search(forbid.begin(), forbid.end(), d);
        };

        // Precompute affected active entries ONCE outside the shift-candidate loop!
        old_acts.clear();
        for (const auto& [w, c] : aff) {
            const auto& acts = var_to_active[w->id];
            if (acts.empty()) continue;
            Rational w_old = w->value.real();
            for (size_t idx : acts) {
                const auto& e = shared_entries_[idx];
                uint8_t is_int = e.cc_term->sort()->is_int_sort() ? 1 : 0;
                uint32_t rep = e.cc_term->rep()->id();
                old_acts.push_back({is_int, rep, c, w_old.add(e.offset)});
            }
        }
        if (old_acts.empty()) continue;

        // Precompute score drop from vacating old buckets (if all old_acts have distinct keys, exact!).
        bool old_single_colliding = (old_acts.size() == 1);
        int single_old_drop = 0;
        if (old_single_colliding) {
            const auto& oa = old_acts[0];
            auto dit = distinct_reps.find({oa.is_int, oa.old_v});
            auto rit = rep_counts.find({oa.is_int, oa.old_v, oa.rep});
            if (dit != distinct_reps.end() && dit->second >= 2 &&
                rit != rep_counts.end() && rit->second == 1) {
                single_old_drop = -1;
            }
        }

        auto is_valid_delta = [&](const Rational& d, int& out_delta_score) -> bool {
            if (d.is_zero()) return false;
            if (has_lo && d < lo_d) return false;
            if (has_hi && d > hi_d) return false;
            if (is_forbidden(d)) return false;

            // Zero-sort, zero-rep_counts fast path for the dominant single-entry case:
            // if the destination bucket is completely unoccupied, score == single_old_drop!
            if (old_single_colliding) {
                const auto& oa = old_acts[0];
                if (single_old_drop < 0) {
                    Rational nv = oa.old_v.add(oa.coeff.is_one() ? d : oa.coeff.mul(d));
                    if (distinct_reps.find({oa.is_int, nv}) == distinct_reps.end()) {
                        deltas.clear();
                        deltas.push_back({oa.is_int, oa.old_v, oa.rep, -1});
                        deltas.push_back({oa.is_int, std::move(nv), oa.rep, 1});
                        out_delta_score = -1;
                        return true;
                    }
                }
            }

            deltas.clear();
            deltas.reserve(old_acts.size() * 2);
            for (const auto& oa : old_acts) {
                Rational new_v = oa.old_v.add(oa.coeff.is_one() ? d : oa.coeff.mul(d));
                deltas.push_back({oa.is_int, oa.old_v, oa.rep, -1});
                deltas.push_back({oa.is_int, std::move(new_v), oa.rep, 1});
            }
            std::sort(deltas.begin(), deltas.end(), [](const DeltaRep& a, const DeltaRep& b) {
                if (a.is_int != b.is_int) return a.is_int < b.is_int;
                int cmp = a.val.compare_to(b.val);
                if (cmp != 0) return cmp < 0;
                return a.rep < b.rep;
            });
            // Merge duplicate (is_int, val, rep) entries in-place
            size_t m = 0;
            for (size_t i = 0; i < deltas.size(); ++i) {
                if (m > 0 && deltas[m - 1].is_int == deltas[i].is_int &&
                    deltas[m - 1].rep == deltas[i].rep && deltas[m - 1].val == deltas[i].val) {
                    deltas[m - 1].delta += deltas[i].delta;
                } else {
                    if (m != i) deltas[m] = std::move(deltas[i]);
                    ++m;
                }
            }
            deltas.resize(m);
            // Compute exact change in sum max(0, distinct_reps(is_int, val) - 1)
            int score = 0;
            for (size_t i = 0; i < m; ) {
                size_t j = i + 1;
                while (j < m && deltas[j].is_int == deltas[i].is_int && deltas[j].val == deltas[i].val) ++j;
                SortRatKey bk{deltas[i].is_int, deltas[i].val};
                auto dit = distinct_reps.find(bk);
                int old_dist = (dit != distinct_reps.end()) ? static_cast<int>(dit->second) : 0;
                int new_dist = old_dist;
                for (size_t k = i; k < j; ++k) {
                    if (deltas[k].delta == 0) continue;
                    SortRatRepKey rk{deltas[k].is_int, deltas[k].val, deltas[k].rep};
                    auto rit = rep_counts.find(rk);
                    int old_c = (rit != rep_counts.end()) ? static_cast<int>(rit->second) : 0;
                    int new_c = old_c + deltas[k].delta;
                    if (old_c == 0 && new_c > 0) ++new_dist;
                    else if (old_c > 0 && new_c == 0) --new_dist;
                }
                int old_ex = (old_dist > 1) ? (old_dist - 1) : 0;
                int new_ex = (new_dist > 1) ? (new_dist - 1) : 0;
                score += (new_ex - old_ex);
                i = j;
            }
            out_delta_score = score;
            return score < 0;
        };

        Rational step = Rational::value_of(step_den, BigInt::one());
        Rational chosen;
        bool found = false;
        int best_score = 0;
        const bool step_is_one = step.is_one();
        // Use monotonic O(1)-amortized cursor for unit-step unconstrained entries sitting at 0!
        const bool use_zero_cursor = old_single_colliding && single_old_drop < 0 && step_is_one &&
                                     old_acts[0].old_v.is_zero() && old_acts[0].coeff.is_one() &&
                                     !has_lo && !has_hi && forbid.empty();
        int start_k = use_zero_cursor ? static_cast<int>(free_k_cursor[old_acts[0].is_int]) : 1;
        for (int k = start_k; k <= 256; ++k) {
            for (int sgn : {1, -1}) {
                Rational d = step_is_one
                    ? Rational::value_of(k * sgn, 1)
                    : step.mul(Rational::value_of(k * sgn, 1));
                int sc = 0;
                if (is_valid_delta(d, sc) && sc < best_score) {
                    best_score = sc;
                    chosen = d;
                    best_deltas = deltas;
                    found = true;
                    break;
                }
            }
            if (found) {
                if (use_zero_cursor) free_k_cursor[old_acts[0].is_int] = k;
                break;
            }
        }
        if (!found && use_zero_cursor) free_k_cursor[old_acts[0].is_int] = 257;
        if (!found && !any_int && has_lo && has_hi) {
            Rational mid = lo_d.add(hi_d).div(Rational::two());
            int sc = 0;
            if (is_valid_delta(mid, sc)) {
                chosen = mid;
                best_deltas = deltas;
                found = true;
            }
        }
        if (!found) continue;

        update_nonbasic_value(v, ExactInfinitesimalNumber(v->value.real().add(chosen), Rational::zero()));
        for (const DeltaRep& dr : best_deltas) {
            if (dr.delta == 0) continue;
            SortRatRepKey rk{dr.is_int, dr.val, dr.rep};
            uint32_t& rc = rep_counts[rk];
            bool was_zero = (rc == 0);
            rc = static_cast<uint32_t>(static_cast<int32_t>(rc) + dr.delta);
            bool is_zero = (rc == 0);
            if (is_zero) rep_counts.erase(rk);
            SortRatKey bk{dr.is_int, dr.val};
            if (was_zero && !is_zero) {
                ++distinct_reps[bk];
            } else if (!was_zero && is_zero) {
                auto dit = distinct_reps.find(bk);
                if (dit != distinct_reps.end()) {
                    if (dit->second <= 1) {
                        distinct_reps.erase(dit);
                        if (dr.val.is_small() && dr.val.small_den() == 1) {
                            int64_t av = dr.val.small_num() < 0 ? -dr.val.small_num() : dr.val.small_num();
                            if (av >= 1 && av < free_k_cursor[dr.is_int]) free_k_cursor[dr.is_int] = av;
                        }
                    } else {
                        --dit->second;
                    }
                }
            }
        }
        for (const auto& [w, c] : aff) {
            const auto& acts = var_to_active[w->id];
            if (acts.empty()) continue;
            bool coll = false;
            Rational w_val = w->value.real();
            for (size_t idx : acts) {
                const auto& e = shared_entries_[idx];
                uint8_t is_int = e.cc_term->sort()->is_int_sort() ? 1 : 0;
                auto dit = distinct_reps.find({is_int, w_val.add(e.offset)});
                if (dit != distinct_reps.end() && dit->second >= 2) { coll = true; break; }
            }
            is_colliding[w->id] = coll ? 1 : 0;
        }
    }
}

Clause* LinArSolve::check_nelson_oppen() {
    if (!cc_ || shared_entries_.size() < 2) return nullptr;
    auto get_shared_aff = [](const SharedEntry& e) -> const SMTAffineTerm& {
        if (!e.aff_ready) {
            if (e.var) e.cached_aff = SMTAffineTerm::from_term(e.cc_term->flat_term());
            else e.cached_aff = SMTAffineTerm(e.offset);
            e.aff_ready = true;
        }
        return e.cached_aff;
    };
    auto affine_const_diff = [&](const SharedEntry& a, const SharedEntry& b, Rational& out_diff) -> bool {
        const SMTAffineTerm& aa = get_shared_aff(a);
        const SMTAffineTerm& bb = get_shared_aff(b);
        if (aa.num_summands() != bb.num_summands()) return false;
        for (const auto& se : aa.summands()) {
            auto it = bb.summands().find(se.key);
            if (it == bb.summands().end() || it->value != se.value) return false;
        }
        out_diff = aa.constant().sub(bb.constant());
        return true;
    };
    auto compute_diff = [&](const SharedEntry& a, const SharedEntry& b) {
        SMTAffineTerm diff = get_shared_aff(a);
        diff.add(Rational::mone(), get_shared_aff(b));
        return diff;
    };

    // Pass 1a: constant nonzero conflicts within the same CC class across ALL shared entries
    // in O(k log k) / O(k) (no O(k^2) pairwise scan).
    {
        auto& all_by_rep = no_by_rep_buf_;
        all_by_rep.clear();
        all_by_rep.reserve(shared_entries_.size());
        for (size_t i = 0; i < shared_entries_.size(); ++i) {
            all_by_rep.emplace_back(shared_entries_[i].cc_term->rep()->id(), i);
        }
        std::sort(all_by_rep.begin(), all_by_rep.end());
        struct SortVarKey {
            uint64_t sort_ptr;
            uint32_t var_id;
            bool operator==(const SortVarKey& o) const noexcept {
                return sort_ptr == o.sort_ptr && var_id == o.var_id;
            }
        };
        struct SortVarHash {
            size_t operator()(const SortVarKey& k) const noexcept {
                return hash_utils::hash_jenkins(static_cast<uint32_t>(k.sort_ptr >> 3), k.var_id);
            }
        };
        struct AffSigKey {
            uint64_t sort_ptr;
            size_t n_sum;
            uint64_t h_sum;
            bool operator==(const AffSigKey& o) const noexcept {
                return sort_ptr == o.sort_ptr && n_sum == o.n_sum && h_sum == o.h_sum;
            }
        };
        struct AffSigHash {
            size_t operator()(const AffSigKey& k) const noexcept {
                return hash_utils::hash_jenkins(static_cast<uint32_t>(k.sort_ptr >> 3),
                                                static_cast<uint32_t>(k.h_sum ^ (k.n_sum * 0x9e3779b9u)));
            }
        };
        std::unordered_map<SortVarKey, size_t, SortVarHash> first_by_var;
        std::unordered_map<SortVarKey, size_t, SortVarHash> first_by_abase;
        std::unordered_map<AffSigKey, std::vector<size_t>, AffSigHash> by_aff_sig;
        auto hash_aff_summands = [](const SMTAffineTerm& aff) -> uint64_t {
            // Order-independent hash over (term_id, coeff_hash)
            uint64_t acc = 0;
            for (const auto& se : aff.summands()) {
                uint64_t th = hash_utils::hash_jenkins(se.key->id(), se.value.hash_code());
                acc ^= th + 0x9e3779b97f4a7c15ULL + (th << 16);
                acc += th * 0x517cc1b727220a95ULL;
            }
            return acc;
        };
        for (size_t s = 0; s < all_by_rep.size(); ) {
            if ((s & 1023u) == 0 && engine_.is_termination_requested()) return nullptr;
            uint32_t rep = all_by_rep[s].first;
            size_t e = s + 1;
            while (e < all_by_rep.size() && all_by_rep[e].first == rep) ++e;
            if (e - s >= 2) {
                first_by_var.clear();
                first_by_abase.clear();
                bool any_complex = false;
                for (size_t gi = s; gi < e; ++gi) {
                    if ((gi & 1023u) == 0 && engine_.is_termination_requested()) return nullptr;
                    size_t idx = all_by_rep[gi].second;
                    const auto& a = shared_entries_[idx];
                    uint64_t sp = reinterpret_cast<uintptr_t>(a.cc_term->sort());
                    uint32_t vid = a.var ? a.var->id : UINT32_MAX;
                    // 1) Same LinVar (or both constant numeric terms) with differing offsets
                    auto [vit, vins] = first_by_var.emplace(SortVarKey{sp, vid}, idx);
                    if (!vins) {
                        const auto& prev = shared_entries_[vit->second];
                        if (prev.offset != a.offset && prev.cc_term->sort()->equals_sort(a.cc_term->sort())) {
                            std::vector<Literal> reasons;
                            cc_->explain_eq(prev.cc_term, a.cc_term, reasons);
                            return cc_->make_conflict_from_reasons(reasons, taut_eq());
                        }
                    }
                    // 2) Same CClosure affine_base with differing affine offsets
                    CCTerm* ab = a.cc_term->affine_base ? a.cc_term->affine_base : a.cc_term;
                    auto [ait, ains] = first_by_abase.emplace(SortVarKey{sp, ab->id()}, idx);
                    if (!ains) {
                        const auto& prev = shared_entries_[ait->second];
                        Rational aff_diff;
                        if (!(prev.cc_term->affine_base == prev.cc_term && a.cc_term->affine_base == a.cc_term) &&
                            prev.cc_term->sort()->equals_sort(a.cc_term->sort()) &&
                            cc_->are_affine_equal(prev.cc_term, a.cc_term, aff_diff) &&
                            !aff_diff.is_zero()) {
                            std::vector<Literal> reasons;
                            cc_->explain_eq(prev.cc_term, a.cc_term, reasons);
                            CCTerm* ba = prev.cc_term->affine_base ? prev.cc_term->affine_base : prev.cc_term;
                            if (ba != ab && ba->rep() == ab->rep()) cc_->explain_eq(ba, ab, reasons);
                            return cc_->make_conflict_from_reasons(reasons, taut_eq());
                        }
                    }
                    if (a.var && (a.var->is_slack || a.is_def_affine)) any_complex = true;
                }
                // 3) Only when the class contains slack/def_affine entries, check SMTAffineTerm
                //    constant-diff conflicts using order-independent summand signature bucketing.
                if (any_complex) {
                    by_aff_sig.clear();
                    for (size_t gi = s; gi < e; ++gi) {
                        if ((gi & 1023u) == 0 && engine_.is_termination_requested()) return nullptr;
                        size_t idx = all_by_rep[gi].second;
                        const auto& a = shared_entries_[idx];
                        const SMTAffineTerm& aa = get_shared_aff(a);
                        AffSigKey key{reinterpret_cast<uintptr_t>(a.cc_term->sort()),
                                      aa.num_summands(), hash_aff_summands(aa)};
                        auto& bucket = by_aff_sig[key];
                        for (size_t pidx : bucket) {
                            const auto& prev = shared_entries_[pidx];
                            if (!prev.cc_term->sort()->equals_sort(a.cc_term->sort())) continue;
                            Rational cdiff;
                            if (affine_const_diff(prev, a, cdiff) && !cdiff.is_zero()) {
                                std::vector<Literal> reasons;
                                cc_->explain_eq(prev.cc_term, a.cc_term, reasons);
                                return cc_->make_conflict_from_reasons(reasons, taut_eq());
                            }
                        }
                        bucket.push_back(idx);
                    }
                }
            }
            s = e;
        }
    }

    // Only shared entries actually referenced by LinAr constraints/rows/offsets, nonlinear
    // constraints, or shared aliases (e.g. r1 and (- (- r1)) / (+ r1 0.0) sharing the same
    // LinVar) need value-sharing/merge propagation! Unconstrained singleton EUF-only terms
    // (e.g. f^10000(x) in QF_UFLIA) can inherit any value from their CC class.
    const auto* nl_terms = nl_.has_constraints() ? &nl_.cached_nl_terms() : nullptr;
    auto& shared_mult = no_shared_mult_buf_;
    shared_mult.assign(vars_.size(), 0);
    for (const auto& e : shared_entries_) {
        if (e.var && e.var->id < shared_mult.size() && shared_mult[e.var->id] < 2) {
            ++shared_mult[e.var->id];
        }
    }
    auto is_la_active = [&](const SharedEntry& e) -> bool {
        if (!e.var) return true; // numeric constant
        const LinVar* v = e.var;
        return !v->bounds.empty() || !v->equalities.empty() || v->is_basic || !v->col_rows.empty() ||
               v->lower.is_finite() || v->upper.is_finite() ||
               (v->id < shared_mult.size() && shared_mult[v->id] >= 2) ||
               (nl_terms && !nl_terms->empty() &&
                (nl_terms->count(e.cc_term->flat_term()) > 0 ||
                 (v->term && nl_terms->count(v->term) > 0)));
    };
    auto& active = no_active_buf_;
    active.clear();
    active.reserve(shared_entries_.size());
    for (size_t i = 0; i < shared_entries_.size(); ++i) {
        if (is_la_active(shared_entries_[i])) active.push_back(i);
    }
    if (active.size() < 2) return nullptr;

    // Group active entries by CC representative ID in deterministic order (flat vector + sort)
    auto& by_rep = no_by_rep_buf_;
    by_rep.clear();
    by_rep.reserve(active.size());
    for (size_t idx : active) {
        by_rep.emplace_back(shared_entries_[idx].cc_term->rep()->id(), idx);
    }
    std::sort(by_rep.begin(), by_rep.end());

    // Relevant Model-Based Theory Combination (de Moura & Bjorner) for quantifier-free
    // string problems: when strings are present and no quantifiers exist, skip parentless
    // numeric shared terms not involved in a numeric CC disequality (preventing O(N^2)
    // str.len/arithmetic collision & atom explosion in QF_S/QF_SLIA while keeping all
    // non-string logics 100% identical to standard Nelson-Oppen).
    const bool string_rel_mbtc = engine_.has_strings() && !engine_.has_quantifiers();
    std::unordered_set<uint32_t> numeric_diseq_reps;
    if (string_rel_mbtc) {
        for (const auto& d : cc_->diseq_stack()) {
            if (d.a && d.b && d.a->sort()->is_numeric_sort()) {
                numeric_diseq_reps.insert(d.a->rep()->id());
                numeric_diseq_reps.insert(d.b->rep()->id());
            }
        }
    }
    if (!string_rel_mbtc) {
        mutate_shared_collisions(active);
    } else {
        std::vector<size_t> no_rel_active;
        no_rel_active.reserve(active.size());
        for (size_t idx : active) {
            CCTerm* r = shared_entries_[idx].cc_term->rep();
            if (!r->parents.empty() || numeric_diseq_reps.count(r->id()) > 0) {
                no_rel_active.push_back(idx);
            }
        }
        if (no_rel_active.size() >= 2) {
            mutate_shared_collisions(no_rel_active);
        }
    }

    // Pass 1b: group active entries by current LA value using a flat sorted buffer (zero per-bucket allocs).
    auto& by_val = no_by_val_buf_;
    by_val.clear();
    by_val.reserve(active.size());
    for (size_t idx : active) {
        const auto& e = shared_entries_[idx];
        by_val.emplace_back(e.var ? get_var_value(e.var) : e.offset, idx);
    }
    std::sort(by_val.begin(), by_val.end(), [](const auto& a, const auto& b) {
        int c = a.first.compare_to(b.first);
        return c != 0 ? c < 0 : a.second < b.second;
    });
    // Preserve first-seen active order across equal-value groups (matching pre-optimization val_order)
    // while keeping the flat sorted buffer with zero per-bucket allocations.
    std::vector<std::pair<size_t, size_t>> val_groups;
    for (size_t s = 0; s < by_val.size(); ) {
        size_t e = s + 1;
        while (e < by_val.size() && by_val[e].first == by_val[s].first) ++e;
        if (e - s >= 2) val_groups.emplace_back(s, e);
        s = e;
    }
    if (val_groups.size() > 1) {
        std::sort(val_groups.begin(), val_groups.end(), [&](const auto& a, const auto& b) {
            return by_val[a.first].second < by_val[b.first].second;
        });
    }
    // Check constant-zero conflicts/merges across pairs sharing the same LA value
    // (also check explicit disequalities in case values drifted).
    // Avoid O(K^2) scans over distinct simple base variables (e.g. hundreds of str.len terms
    // sharing value 0) which can never cancel to constant zero.
    auto check_pass1b_pair = [&](size_t idx_a, size_t idx_b) -> Clause* {
        const auto& a = shared_entries_[idx_a];
        const auto& b = shared_entries_[idx_b];
        if (!a.cc_term->sort()->equals_sort(b.cc_term->sort())) return nullptr;
        if (a.cc_term->rep() == b.cc_term->rep()) return nullptr;
        bool const_zero = false;
        if (a.var == b.var) {
            const_zero = (a.offset == b.offset);
        } else if (a.var && b.var && !a.var->is_slack && !b.var->is_slack &&
                   !a.is_def_affine && !b.is_def_affine) {
            return nullptr;
        } else {
            Rational cdiff;
            const_zero = affine_const_diff(a, b, cdiff) && cdiff.is_zero();
        }
        if (!const_zero) return nullptr;
        std::vector<Literal> reasons;
        if (cc_->explain_diseq(a.cc_term, b.cc_term, reasons)) {
            return cc_->make_conflict_from_reasons(reasons, taut_eq());
        }
        CCEquality* ceq = cc_->create_equality(a.cc_term, b.cc_term);
        if (ceq) {
            engine_.add_formula_clause({ceq->get_pos_lit()}, taut_eq());
            return reinterpret_cast<Clause*>(1);
        }
        return nullptr;
    };
    std::vector<std::pair<uint32_t, size_t>> p1b_simple;
    std::vector<size_t> p1b_complex;
    for (const auto& [s, e] : val_groups) {
        if (e - s <= 16) {
            for (size_t gi = s; gi < e; ++gi) {
                for (size_t gj = gi + 1; gj < e; ++gj) {
                    Clause* r = check_pass1b_pair(by_val[gi].second, by_val[gj].second);
                    if (r == reinterpret_cast<Clause*>(1)) return nullptr;
                    if (r) return r;
                }
            }
            continue;
        }
        p1b_simple.clear();
        p1b_complex.clear();
        for (size_t gi = s; gi < e; ++gi) {
            size_t idx = by_val[gi].second;
            const auto& ent = shared_entries_[idx];
            if (ent.var && !ent.var->is_slack && !ent.is_def_affine) {
                p1b_simple.emplace_back(ent.var->id, idx);
            } else {
                p1b_complex.push_back(idx);
            }
        }
        if (p1b_simple.size() >= 2) {
            std::sort(p1b_simple.begin(), p1b_simple.end());
            for (size_t i = 0; i < p1b_simple.size(); ) {
                size_t j = i + 1;
                while (j < p1b_simple.size() && p1b_simple[j].first == p1b_simple[i].first) ++j;
                for (size_t a = i; a < j; ++a) {
                    for (size_t b = a + 1; b < j; ++b) {
                        Clause* r = check_pass1b_pair(p1b_simple[a].second, p1b_simple[b].second);
                        if (r == reinterpret_cast<Clause*>(1)) return nullptr;
                        if (r) return r;
                    }
                }
                i = j;
            }
        }
        for (size_t i = 0; i < p1b_complex.size(); ++i) {
            for (size_t j = i + 1; j < p1b_complex.size(); ++j) {
                Clause* r = check_pass1b_pair(p1b_complex[i], p1b_complex[j]);
                if (r == reinterpret_cast<Clause*>(1)) return nullptr;
                if (r) return r;
            }
            for (const auto& [vid, sidx] : p1b_simple) {
                Clause* r = check_pass1b_pair(p1b_complex[i], sidx);
                if (r == reinterpret_cast<Clause*>(1)) return nullptr;
                if (r) return r;
            }
        }
    }

    // Pass 2a: CC-equal pairs with differing LA values.
    // For non-string logics, keep exact pairwise linking (kMaxBatchedForced = 32);
    // for string problems, use O(K) direct bound-separation conflicts and per-sort
    // single-anchor linking without creating spurious CCEquality atoms when proofs are off.
    size_t batched_forced = 0;
    const size_t kMaxBatchedForced = engine_.has_strings() ? 16 : 32;
    const bool proofs_on = engine_.is_proof_generation_enabled();
    for (size_t s = 0; s < by_rep.size(); ) {
        uint32_t rep = by_rep[s].first;
        size_t e = s + 1;
        while (e < by_rep.size() && by_rep[e].first == rep) ++e;
        if (e - s >= 2 && !engine_.has_strings()) {
            for (size_t gi = s; gi < e; ++gi) {
                for (size_t gj = gi + 1; gj < e; ++gj) {
                    const auto& a = shared_entries_[by_rep[gi].second];
                    const auto& b = shared_entries_[by_rep[gj].second];
                    if (!a.cc_term->sort()->equals_sort(b.cc_term->sort())) continue;
                    Rational va = a.var ? get_var_value(a.var) : a.offset;
                    Rational vb = b.var ? get_var_value(b.var) : b.offset;
                    if (va == vb) continue;
                    SMTAffineTerm diff = compute_diff(a, b);
                    if (diff.is_constant()) continue;
                    CCEquality* ceq = cc_->create_equality(a.cc_term, b.cc_term);
                    bool is_int = a.cc_term->sort()->is_int_sort();
                    LAEquality* leq = create_equality(diff, is_int,
                        engine_.smt_theory().mk_eq(a.cc_term->flat_term(), b.cc_term->flat_term()));
                    if (ceq && leq) {
                        const auto* ann = taut_eq();
                        Clause* c1 = engine_.add_formula_clause({ceq->get_neg_lit(), leq->get_pos_lit()}, ann);
                        if (c1 && (c1->empty() || engine_.has_conflict())) return c1;
                        Clause* c2 = engine_.add_formula_clause({ceq->get_pos_lit(), leq->get_neg_lit()}, ann);
                        if (c2 && (c2->empty() || engine_.has_conflict())) return c2;
                        if (++batched_forced >= kMaxBatchedForced) return nullptr;
                    }
                }
            }
        } else if (e - s >= 2) {
            // 2a-i: Direct zero-atom bound-separation conflict within this CC class.
            if (!proofs_on) {
                for (int sort_pass = 0; sort_pass < 2; ++sort_pass) {
                    const bool want_int = (sort_pass == 0);
                    size_t best_lb_idx = SIZE_MAX;
                    size_t best_ub_idx = SIZE_MAX;
                    InfinitesimalNumber best_lb;
                    InfinitesimalNumber best_ub;
                    for (size_t gi = s; gi < e; ++gi) {
                        size_t idx = by_rep[gi].second;
                        const auto& entry = shared_entries_[idx];
                        if (entry.cc_term->sort()->is_int_sort() != want_int) continue;
                        if (!entry.var) {
                            InfinitesimalNumber c(entry.offset, 0);
                            if (best_lb_idx == SIZE_MAX || c > best_lb) {
                                best_lb = c;
                                best_lb_idx = idx;
                            }
                            if (best_ub_idx == SIZE_MAX || c < best_ub) {
                                best_ub = c;
                                best_ub_idx = idx;
                            }
                        } else if (entry.offset.is_zero()) {
                            if (entry.var->lower.is_finite() &&
                                !entry.var->lower_reason.is_null() &&
                                engine_.is_true(entry.var->lower_reason)) {
                                if (best_lb_idx == SIZE_MAX || entry.var->lower > best_lb) {
                                    best_lb = entry.var->lower;
                                    best_lb_idx = idx;
                                }
                            }
                            if (entry.var->upper.is_finite() &&
                                !entry.var->upper_reason.is_null() &&
                                engine_.is_true(entry.var->upper_reason)) {
                                if (best_ub_idx == SIZE_MAX || entry.var->upper < best_ub) {
                                    best_ub = entry.var->upper;
                                    best_ub_idx = idx;
                                }
                            }
                        }
                    }
                    if (best_lb_idx != SIZE_MAX && best_ub_idx != SIZE_MAX && best_ub < best_lb) {
                        const auto& ea = shared_entries_[best_lb_idx];
                        const auto& eb = shared_entries_[best_ub_idx];
                        if (ea.cc_term->sort()->equals_sort(eb.cc_term->sort())) {
                            std::vector<Literal> reasons;
                            cc_->explain_eq(ea.cc_term, eb.cc_term, reasons);
                            if (ea.var && !ea.var->lower_reason.is_null()) {
                                reasons.push_back(ea.var->lower_reason);
                            }
                            if (eb.var && !eb.var->upper_reason.is_null()) {
                                reasons.push_back(eb.var->upper_reason);
                            }
                            return cc_->make_conflict_from_reasons(reasons, taut_eq());
                        }
                    }
                }
            }

            // 2a-ii: Per-sort single anchor (prefer constant, then fixed var) to link differing LA values.
            for (int sort_pass = 0; sort_pass < 2; ++sort_pass) {
                const bool want_int = (sort_pass == 0);
                size_t anchor_pos = e;
                bool anchor_fixed = false;
                for (size_t gi = s; gi < e; ++gi) {
                    const auto& cand = shared_entries_[by_rep[gi].second];
                    if (cand.cc_term->sort()->is_int_sort() != want_int) continue;
                    if (!cand.var) {
                        anchor_pos = gi;
                        break;
                    }
                    bool is_fixed = cand.var->lower.is_finite() && cand.var->lower == cand.var->upper;
                    if (anchor_pos == e || (!anchor_fixed && is_fixed)) {
                        anchor_pos = gi;
                        anchor_fixed = is_fixed;
                    }
                }
                if (anchor_pos == e) continue;
                const auto& anchor = shared_entries_[by_rep[anchor_pos].second];
                Rational va = anchor.var ? get_var_value(anchor.var) : anchor.offset;
                for (size_t gi = s; gi < e; ++gi) {
                    if (gi == anchor_pos) continue;
                    const auto& b = shared_entries_[by_rep[gi].second];
                    if (!anchor.cc_term->sort()->equals_sort(b.cc_term->sort())) continue;
                    Rational vb = b.var ? get_var_value(b.var) : b.offset;
                    if (va == vb) continue;
                    SMTAffineTerm diff = compute_diff(anchor, b);
                    if (diff.is_constant()) {
                        std::vector<Literal> reasons;
                        cc_->explain_eq(anchor.cc_term, b.cc_term, reasons);
                        return cc_->make_conflict_from_reasons(reasons, taut_eq());
                    }
                    bool is_int = anchor.cc_term->sort()->is_int_sort();
                    LAEquality* leq = create_equality(diff, is_int,
                        engine_.smt_theory().mk_eq(anchor.cc_term->flat_term(), b.cc_term->flat_term()));
                    if (!leq) continue;
                    const auto* ann = taut_eq();
                    CCEquality* existing_ceq = cc_->find_equality(anchor.cc_term, b.cc_term);
                    if (!proofs_on && !existing_ceq) {
                        std::vector<Literal> reasons;
                        cc_->explain_eq(anchor.cc_term, b.cc_term, reasons);
                        std::vector<Literal> cl;
                        cl.reserve(reasons.size() + 1);
                        for (Literal r : reasons) {
                            if (!r.is_null()) cl.push_back(r.negate());
                        }
                        cl.push_back(leq->get_pos_lit());
                        Clause* c = engine_.add_formula_clause(std::move(cl), ann);
                        if (c && (c->empty() || engine_.has_conflict())) return c;
                        if (++batched_forced >= kMaxBatchedForced) return nullptr;
                    } else {
                        CCEquality* ceq = existing_ceq ? existing_ceq
                                                       : cc_->create_equality(anchor.cc_term, b.cc_term);
                        if (ceq) {
                            Clause* c1 = engine_.add_formula_clause({ceq->get_neg_lit(), leq->get_pos_lit()}, ann);
                            if (c1 && (c1->empty() || engine_.has_conflict())) return c1;
                            Clause* c2 = engine_.add_formula_clause({ceq->get_pos_lit(), leq->get_neg_lit()}, ann);
                            if (c2 && (c2->empty() || engine_.has_conflict())) return c2;
                            if (++batched_forced >= kMaxBatchedForced) return nullptr;
                        }
                    }
                }
            }
        }
        s = e;
    }
    if (batched_forced > 0) return nullptr;

    // Pass 2b: LA-equal pairs with differing CC reps (including explicitly disequal pairs!)
    std::vector<size_t> p2b_rel;
    for (const auto& [s, e] : val_groups) {
        if (string_rel_mbtc) {
            p2b_rel.clear();
            for (size_t gi = s; gi < e; ++gi) {
                size_t idx = by_val[gi].second;
                CCTerm* r = shared_entries_[idx].cc_term->rep();
                if (!r->parents.empty() || numeric_diseq_reps.count(r->id()) > 0) {
                    p2b_rel.push_back(idx);
                }
            }
            if (p2b_rel.size() < 2) continue;
            for (size_t i = 0; i < p2b_rel.size(); ++i) {
                const auto& a = shared_entries_[p2b_rel[i]];
                CCTerm* ra = a.cc_term->rep();
                for (size_t j = i + 1; j < p2b_rel.size(); ++j) {
                    const auto& b = shared_entries_[p2b_rel[j]];
                    if (!a.cc_term->sort()->equals_sort(b.cc_term->sort())) continue;
                    CCTerm* rb = b.cc_term->rep();
                    if (ra == rb) continue;
                    const bool is_cc_diseq = cc_->are_disequal(ra, rb);
                    CCEquality* existing_ceq = cc_->find_equality(a.cc_term, b.cc_term);
                    if ((ra->parents.empty() || rb->parents.empty()) &&
                        !is_cc_diseq && !existing_ceq) {
                        continue;
                    }
                    uint64_t key = unordered_pair_key(a.cc_term->id(), b.cc_term->id());
                    if (!no_split_seen_.insert(key).second) continue;
                    SMTAffineTerm diff = compute_diff(a, b);
                    if (diff.is_constant()) continue;
                    bool is_int = a.cc_term->sort()->is_int_sort();
                    LAEquality* leq = create_equality(diff, is_int,
                        engine_.smt_theory().mk_eq(a.cc_term->flat_term(), b.cc_term->flat_term()));
                    if (!leq) continue;
                    const auto* ann = taut_eq();
                    if (!proofs_on && is_cc_diseq && !existing_ceq) {
                        std::vector<Literal> reasons;
                        if (cc_->explain_diseq(a.cc_term, b.cc_term, reasons)) {
                            std::vector<Literal> cl;
                            cl.reserve(reasons.size() + 1);
                            for (Literal r : reasons) {
                                if (!r.is_null()) cl.push_back(r.negate());
                            }
                            cl.push_back(leq->get_neg_lit());
                            Clause* c = engine_.add_formula_clause(std::move(cl), ann);
                            if (c && (c->empty() || engine_.has_conflict())) return c;
                            return nullptr;
                        }
                    }
                    CCEquality* ceq = existing_ceq ? existing_ceq : cc_->create_equality(a.cc_term, b.cc_term);
                    if (ceq) {
                        engine_.add_formula_clause({ceq->get_neg_lit(), leq->get_pos_lit()}, ann);
                        engine_.add_formula_clause({ceq->get_pos_lit(), leq->get_neg_lit()}, ann);
                        return nullptr;
                    }
                }
            }
            continue;
        }
        for (size_t gi = s; gi < e; ++gi) {
            for (size_t gj = gi + 1; gj < e; ++gj) {
                const auto& a = shared_entries_[by_val[gi].second];
                const auto& b = shared_entries_[by_val[gj].second];
                if (!a.cc_term->sort()->equals_sort(b.cc_term->sort())) continue;
                if (a.cc_term->rep() == b.cc_term->rep()) continue;
                uint64_t key = unordered_pair_key(a.cc_term->id(), b.cc_term->id());
                if (!no_split_seen_.insert(key).second) continue;
                SMTAffineTerm diff = compute_diff(a, b);
                if (diff.is_constant()) continue;
                CCEquality* ceq = cc_->create_equality(a.cc_term, b.cc_term);
                bool is_int = a.cc_term->sort()->is_int_sort();
                LAEquality* leq = create_equality(diff, is_int,
                    engine_.smt_theory().mk_eq(a.cc_term->flat_term(), b.cc_term->flat_term()));
                if (ceq && leq) {
                    const auto* ann = taut_eq();
                    engine_.add_formula_clause({ceq->get_neg_lit(), leq->get_pos_lit()}, ann);
                    engine_.add_formula_clause({ceq->get_pos_lit(), leq->get_neg_lit()}, ann);
                    return nullptr;
                }
            }
        }
    }
    return nullptr;
}

} // namespace helix

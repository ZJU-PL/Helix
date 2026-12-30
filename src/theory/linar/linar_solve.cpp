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

inline void insert_sorted_bound(LinVar* v, BoundConstraint* bc) {
    auto it = std::lower_bound(v->bounds.begin(), v->bounds.end(), bc->bound(),
        [](const BoundConstraint* a, const InfinitesimalNumber& b) { return a->bound() < b; });
    v->bounds.insert(it, bc);
    if (v->lower.is_finite() && bc->bound() < v->lower) v->lower_bounds_dirty = true;
    if (v->upper.is_finite() && !(bc->bound() < v->upper)) v->upper_bounds_dirty = true;
}

inline void insert_sorted_eq(LinVar* v, LAEquality* eq) {
    auto it = std::lower_bound(v->equalities.begin(), v->equalities.end(), eq->value(),
        [](const LAEquality* a, const Rational& val) { return a->value() < val; });
    v->equalities.insert(it, eq);
    InfinitesimalNumber ev(eq->value(), 0);
    if (v->lower.is_finite() && ev < v->lower) v->lower_eqs_dirty = true;
    if (v->upper.is_finite() && v->upper < ev) v->upper_eqs_dirty = true;
}

} // namespace

uint32_t LinArSolve::next_work_gen() {
    const size_t n = vars_.size();
    if (work_vals_.size() < n) {
        work_vals_.resize(n);
        work_gen_.resize(n, 0);
    }
    if (++work_cur_gen_ == 0) {
        std::fill(work_gen_.begin(), work_gen_.end(), 0);
        work_cur_gen_ = 1;
    }
    work_ids_.clear();
    return work_cur_gen_;
}

uint32_t LinArSolve::next_soi_gen() {
    const size_t n = vars_.size();
    if (soi_grad_vals_.size() < n) {
        soi_grad_vals_.resize(n);
        soi_grad_gen_.resize(n, 0);
    }
    if (++soi_cur_gen_ == 0) {
        std::fill(soi_grad_gen_.begin(), soi_grad_gen_.end(), 0);
        soi_cur_gen_ = 1;
    }
    soi_oobs_.clear();
    soi_grad_ids_.clear();
    return soi_cur_gen_;
}

LAAnnotation* LinArSolve::make_la_annot(std::string_view rule) {
    return (engine_.is_proof_generation_enabled() || engine_.is_record_la_annots())
        ? engine_.own_annotation<LAAnnotation>(rule)
        : nullptr;
}

LAAnnotation* LinArSolve::make_conflict_la_annot(std::string_view rule) {
    LAAnnotation* ann = nullptr;
    if (engine_.is_proof_generation_enabled() || engine_.is_record_la_annots()) {
        ann = engine_.own_annotation<LAAnnotation>(rule);
    } else if (record_farkas_ && recent_farkas_.size() < 48u) {
        recent_farkas_.push_back(std::make_unique<LAAnnotation>(rule));
        ann = recent_farkas_.back().get();
    }
    if (ann && record_farkas_ && recent_farkas_ptrs_.size() < 48u) {
        recent_farkas_ptrs_.push_back(ann);
    }
    return ann;
}

const TautologyAnnotation* LinArSolve::taut_eq() const noexcept {
    static const TautologyAnnotation a("EQ");
    return &a;
}

const TautologyAnnotation* LinArSolve::taut_em() const noexcept {
    static const TautologyAnnotation a("excludedMiddle");
    return &a;
}

const TautologyAnnotation* LinArSolve::taut_share() const noexcept {
    static const TautologyAnnotation a("linarShare");
    return &a;
}

void LinArSolve::sync_row_oob(uint32_t ridx) {
    LinVar* b = vars_[rows_[ridx].basic_var];
    int8_t dir = 0;
    if (b->lower.is_finite() && b->value.compare_to(b->lower) < 0) dir = -1;
    else if (b->upper.is_finite() && b->value.compare_to(b->upper) > 0) dir = 1;
    row_oob_dir_[ridx] = dir;
    uint32_t pos = row_oob_pos_[ridx];
    if (dir != 0) {
        if (pos == UINT32_MAX) {
            row_oob_pos_[ridx] = static_cast<uint32_t>(oob_rows_.size());
            oob_rows_.push_back(ridx);
        }
    } else if (pos != UINT32_MAX) {
        uint32_t last = oob_rows_.back();
        oob_rows_.pop_back();
        if (pos < oob_rows_.size()) {
            oob_rows_[pos] = last;
            row_oob_pos_[last] = pos;
        }
        row_oob_pos_[ridx] = UINT32_MAX;
    }
}

uint32_t LinArSolve::next_lit_stamp() {
    if (++seen_lit_gen_ == 0 || seen_lit_gen_ >= (1u << 30)) {
        std::fill(seen_lit_stamp_.begin(), seen_lit_stamp_.end(), 0);
        seen_lit_gen_ = 1;
    }
    return seen_lit_gen_;
}

bool LinArSolve::mark_seen_lit(Literal lit, uint32_t gen) {
    int32_t aidx = lit.get_atom()->index_in_engine;
    assert(aidx >= 0);
    size_t idx = static_cast<size_t>(aidx);
    if (idx >= seen_lit_stamp_.size()) seen_lit_stamp_.resize(idx + 1, 0);
    uint32_t bit = lit.is_negated() ? 2u : 1u;
    uint32_t base = gen << 2;
    uint32_t cur = seen_lit_stamp_[idx];
    if ((cur & ~3u) != base) {
        seen_lit_stamp_[idx] = base | bit;
        return true;
    }
    if ((cur & bit) != 0) return false;
    seen_lit_stamp_[idx] = cur | bit;
    return true;
}

std::string BoundConstraint::to_string() const {
    return "(v" + std::to_string(var_->id) + " <= " + bound_.to_string() + ")";
}

std::string LAEquality::to_string() const {
    return "(v" + std::to_string(var_->id) + " = " + value_.to_string() + ")";
}

LinArSolve::LinArSolve(DPLLEngine& engine, CClosure* cc)
    : engine_(engine), cc_(cc), nl_(engine, *this) {
    if (cc_) cc_->set_linar(this);
}

LinArSolve::~LinArSolve() = default;

uint32_t LinArSolve::add_col_entry(uint32_t var_id, uint32_t row_idx, uint32_t pos) {
    auto& col = vars_[var_id]->col_rows;
#ifndef NDEBUG
    for (const auto& ce : col) assert(ce.row_idx != row_idx);
#endif
    uint32_t cp = static_cast<uint32_t>(col.size());
    col.push_back({row_idx, pos});
    return cp;
}

void LinArSolve::remove_col_entry(uint32_t var_id, uint32_t row_idx, uint32_t cp) {
    auto& col = vars_[var_id]->col_rows;
    assert(cp < col.size() && col[cp].row_idx == row_idx);
    (void)row_idx;
    if (cp + 1 < col.size()) {
        LinVar::ColEntry moved = col.back();
        col[cp] = moved;
        rows_[moved.row_idx].col_pos[moved.pos] = cp;
    }
    col.pop_back();
}

LinVar* LinArSolve::create_var_internal(bool is_int, bool is_slack, Term* term) {
    auto v = std::make_unique<LinVar>();
    v->id = static_cast<uint32_t>(vars_.size());
    v->is_int = is_int;
    v->is_slack = is_slack;
    v->term = term;
    LinVar* raw = v.get();
    owned_vars_.push_back(std::move(v));
    vars_.push_back(raw);
    return raw;
}

bool LinArSolve::has_var(Term* t) const {
    return base_var_map_.find(t) != base_var_map_.end();
}

bool LinArSolve::has_non_integral_int_var() {
    compute_model_delta();
    for (LinVar* v : vars_) {
        if (v->is_int && !get_var_value(v).is_integral()) {
            return true;
        }
    }
    return false;
}

LinVar* LinArSolve::get_or_create_base_var(Term* t) {
    if (auto it = base_var_map_.find(t); it != base_var_map_.end()) {
        return it->second;
    }
    bool is_int = t->sort()->is_int_sort();
    LinVar* v = create_var_internal(is_int, false, t);
    base_var_map_[t] = v;
    return v;
}

LinVar* LinArSolve::find_or_create_slack(const std::vector<std::pair<uint32_t, Rational>>& norm_def, bool is_int) {
    if (norm_def.size() == 1 && norm_def[0].second.is_one()) {
        return vars_[norm_def[0].first];
    }
    SlackKey key{norm_def};
    if (auto it = slack_map_.find(key); it != slack_map_.end()) {
        return it->second;
    }
    LinVar* s = create_var_internal(is_int, true, nullptr);
    s->def = norm_def;
    s->is_basic = true;
    uint32_t row_idx = static_cast<uint32_t>(rows_.size());
    s->basic_row = static_cast<int32_t>(row_idx);

    TableauRow row;
    row.basic_var = s->id;
    const uint32_t gen = next_work_gen();
    auto accum = [&](uint32_t vid, const Rational& c) {
        if (work_gen_[vid] != gen) {
            work_gen_[vid] = gen;
            work_ids_.push_back(vid);
            work_vals_[vid] = c;
        } else {
            work_vals_[vid] = work_vals_[vid].add(c);
        }
    };
    for (const auto& [vid, coeff] : norm_def) {
        LinVar* x = vars_[vid];
        if (!x->is_basic) {
            accum(vid, coeff);
        } else {
            // Substitute basic variable's row so invariant holds!
            const TableauRow& xrow = rows_[x->basic_row];
            for (size_t k = 0; k < xrow.idx.size(); ++k) {
                uint32_t xvid = xrow.idx[k];
                if (work_gen_[xvid] != gen) {
                    work_gen_[xvid] = gen;
                    work_ids_.push_back(xvid);
                    work_vals_[xvid] = coeff.mul(xrow.coeff[k]);
                } else {
                    work_vals_[xvid].add_mul_inplace(coeff, xrow.coeff[k]);
                }
            }
        }
    }
    std::sort(work_ids_.begin(), work_ids_.end());
    row.idx.reserve(work_ids_.size());
    row.col_pos.reserve(work_ids_.size());
    row.coeff.reserve(work_ids_.size());
    ExactInfinitesimalNumber val(Rational::zero(), Rational::zero());
    for (uint32_t vid : work_ids_) {
        if (!work_vals_[vid].is_zero()) {
            val.add_mul(work_vals_[vid], vars_[vid]->value);
            uint32_t p = static_cast<uint32_t>(row.idx.size());
            row.idx.push_back(vid);
            row.col_pos.push_back(add_col_entry(vid, row_idx, p));
            row.coeff.push_back(std::move(work_vals_[vid]));
        }
        work_vals_[vid] = Rational::zero();
    }
    s->value = val;
    rows_.push_back(std::move(row));
    row_oob_dir_.push_back(0);
    row_oob_pos_.push_back(UINT32_MAX);
    sync_row_oob(row_idx);
    slack_map_.emplace(std::move(key), s);
    return s;
}

LinVar* LinArSolve::get_or_create_affine_var(const SMTAffineTerm& aff, bool is_int,
                                             Rational& out_offset, Rational& out_scale) {
    out_offset = aff.constant();
    if (aff.is_constant()) {
        out_scale = Rational::one();
        return nullptr;
    }
    if (aff.num_summands() == 1) {
        const auto& e = *aff.summands().begin();
        LinVar* v = get_or_create_base_var(e.key);
        out_scale = e.value;
        return v;
    }
    auto& def = aff_def_buf_;
    def.clear();
    def.reserve(aff.num_summands());
    bool all_vars_int = true;
    for (const auto& e : aff.summands()) {
        LinVar* v = get_or_create_base_var(e.key);
        if (!v->is_int) all_vars_int = false;
        def.emplace_back(v->id, e.value);
    }
    std::sort(def.begin(), def.end(), [](const auto& a, const auto& b) { return a.first < b.first; });
    // Normalize by GCD of coefficients and make leading coefficient positive
    Rational g = Rational::zero();
    for (const auto& [vid, c] : def) g = g.gcd(c);
    if (def[0].second.is_negative()) g = g.negate();
    Rational inv = g.inverse();
    if (!inv.is_one()) {
        for (auto& [vid, c] : def) c = c.mul(inv);
    }
    out_scale = g;
    // A linear combination of all-int variables with integer normalized coeffs is integral,
    // even when extracted from a Real-sorted comparison (e.g., QF_LIRA to_real(i) < to_real(j) + 1.0).
    bool slack_is_int = all_vars_int;
    if (slack_is_int) {
        for (const auto& [vid, c] : def) {
            if (!c.is_integral()) { slack_is_int = false; break; }
        }
    }
    return find_or_create_slack(def, slack_is_int);
}

LinVar* LinArSolve::find_existing_affine_var(const SMTAffineTerm& aff,
                                             Rational& out_offset, Rational& out_scale) const {
    out_offset = aff.constant();
    if (aff.is_constant()) {
        out_scale = Rational::one();
        return nullptr;
    }
    if (aff.num_summands() == 1) {
        const auto& e = *aff.summands().begin();
        auto it = base_var_map_.find(e.key);
        if (it == base_var_map_.end()) return nullptr;
        out_scale = e.value;
        return it->second;
    }
    auto& def = aff_def_buf_;
    def.clear();
    def.reserve(aff.num_summands());
    for (const auto& e : aff.summands()) {
        auto it = base_var_map_.find(e.key);
        if (it == base_var_map_.end()) return nullptr;
        def.emplace_back(it->second->id, e.value);
    }
    std::sort(def.begin(), def.end(), [](const auto& a, const auto& b) { return a.first < b.first; });
    Rational g = Rational::zero();
    for (const auto& [vid, c] : def) g = g.gcd(c);
    if (def[0].second.is_negative()) g = g.negate();
    Rational inv = g.inverse();
    if (!inv.is_one()) {
        for (auto& [vid, c] : def) c = c.mul(inv);
    }
    out_scale = g;
    auto sit = slack_map_.find(def);
    return (sit != slack_map_.end()) ? sit->second : nullptr;
}

BoundConstraint* LinArSolve::get_or_create_var_bound(LinVar* v, const InfinitesimalNumber& b) {
    InfinitesimalNumber nb = v->is_int ? b.floor() : b;
    BoundKey key{v->id, nb};
    if (auto it = bound_map_.find(key); it != bound_map_.end()) {
        return it->second;
    }
    // Build SMT formula representing (v <= nb)
    Theory& th = engine_.smt_theory();
    Sort* s = v->is_int ? th.int_sort() : th.real_sort();
    Term* lhs = nullptr;
    if (v->term) {
        lhs = v->term;
    } else {
        SMTAffineTerm aff;
        for (const auto& [vid, coeff] : v->def) {
            aff.add(coeff, vars_[vid]->term);
        }
        lhs = aff.to_term(th, s);
    }
    Term* rhs = th.constant(nb.real(), s);
    Sort* a2[2] = {s, s};
    bool strict = (nb.eps() < 0);
    FunctionSymbol* cmp = th.get_function(strict ? smtlib::LT : smtlib::LEQ, a2);
    Term* f = th.term(cmp, lhs, rhs);

    auto bc = std::make_unique<BoundConstraint>(v, nb, engine_.stack_level(), f);
    BoundConstraint* raw = bc.get();
    owned_bounds_.push_back(std::move(bc));
    all_bounds_.push_back(raw);
    bound_map_.emplace(key, raw);
    insert_sorted_bound(v, raw);
    engine_.add_atom(raw);
    return raw;
}

Literal LinArSolve::create_bound_lit(const SMTAffineTerm& lhs_minus_rhs, bool is_strict,
                                     bool is_int, Term* smt_term) {
    Rational offset, scale;
    LinVar* v = get_or_create_affine_var(lhs_minus_rhs, is_int, offset, scale);
    if (!v) return Literal();
    Rational rhs = offset.negate().div(scale);
    bool negated = false;
    InfinitesimalNumber bound;
    if (scale.signum() > 0) {
        if (v->is_int) {
            if (is_strict) {
                bound = rhs.is_integral() ? InfinitesimalNumber(rhs.sub(Rational::one()), 0)
                                          : InfinitesimalNumber(rhs.floor(), 0);
            } else {
                bound = InfinitesimalNumber(rhs.floor(), 0);
            }
        } else {
            bound = InfinitesimalNumber(rhs, is_strict ? -1 : 0);
        }
    } else {
        negated = true;
        if (v->is_int) {
            if (is_strict) {
                // v > rhs  <=>  NOT (v <= floor(rhs))
                bound = InfinitesimalNumber(rhs.floor(), 0);
            } else {
                // v >= rhs <=>  NOT (v <= ceil(rhs) - 1)
                bound = InfinitesimalNumber(rhs.ceil().sub(Rational::one()), 0);
            }
        } else {
            // v > rhs  <=>  NOT (v <= rhs)
            // v >= rhs <=>  NOT (v <= rhs - eps)
            bound = InfinitesimalNumber(rhs, is_strict ? 0 : -1);
        }
    }
    BoundConstraint* bc = get_or_create_var_bound(v, bound);
    (void)smt_term;
    return negated ? bc->get_neg_lit() : bc->get_pos_lit();
}

BoundConstraint* LinArSolve::create_bound(const SMTAffineTerm& lhs_minus_rhs, bool is_strict,
                                          bool is_int, Term* smt_term) {
    Literal l = create_bound_lit(lhs_minus_rhs, is_strict, is_int, smt_term);
    return l.is_null() ? nullptr : static_cast<BoundConstraint*>(l.get_atom());
}

LAEquality* LinArSolve::get_or_create_var_eq(LinVar* v, const Rational& val) {
    EqKey key{v->id, val};
    if (auto it = eq_map_.find(key); it != eq_map_.end()) {
        return it->second;
    }
    Theory& th = engine_.smt_theory();
    Sort* s = v->is_int ? th.int_sort() : th.real_sort();
    Term* lhs = nullptr;
    if (v->term) {
        lhs = v->term;
    } else {
        SMTAffineTerm aff;
        for (const auto& [vid, coeff] : v->def) aff.add(coeff, vars_[vid]->term);
        lhs = aff.to_term(th, s);
    }
    Term* f = nullptr;
    if (v->is_int && !val.is_integral()) {
        f = th.false_term();
    } else {
        Term* rhs = th.constant(val, s);
        f = th.mk_eq(lhs, rhs);
    }
    auto eq = std::make_unique<LAEquality>(v, val, engine_.stack_level(), f);
    if (f && f->is_application() && f->as_app()->function()->name() == smtlib::EQUALS &&
        f->as_app()->num_params() == 2) {
        Term* a0 = f->as_app()->param(0);
        Term* a1 = f->as_app()->param(1);
        eq->set_smt_scale(a1->id() < a0->id() ? Rational::mone() : Rational::one());
    }
    LAEquality* raw = eq.get();
    owned_eqs_.push_back(std::move(eq));
    all_eqs_.push_back(raw);
    eq_map_.emplace(key, raw);
    insert_sorted_eq(v, raw);
    engine_.add_atom(raw);
    return raw;
}

LAEquality* LinArSolve::create_equality(const SMTAffineTerm& lhs_minus_rhs, bool is_int, Term* smt_term) {
    Rational offset, scale;
    LinVar* v = get_or_create_affine_var(lhs_minus_rhs, is_int, offset, scale);
    if (!v) return nullptr;
    Rational val = offset.negate().div(scale);
    EqKey key{v->id, val};
    if (auto it = eq_map_.find(key); it != eq_map_.end()) {
        return it->second;
    }
    auto eq = std::make_unique<LAEquality>(v, val, engine_.stack_level(), smt_term);
    // Compute exact `smt_scale` such that canonical `norm_lhs - norm_rhs = smt_scale * (v - val)`.
    if (smt_term && smt_term->is_application() && smt_term->as_app()->function()->name() == smtlib::EQUALS &&
        smt_term->as_app()->num_params() == 2 && !scale.is_zero() && !lhs_minus_rhs.summands().empty()) {
        Term* a0 = smt_term->as_app()->param(0);
        Term* a1 = smt_term->as_app()->param(1);
        Term* n0 = (a1->id() < a0->id()) ? a1 : a0;
        Term* n1 = (a1->id() < a0->id()) ? a0 : a1;
        SMTAffineTerm smt_d = SMTAffineTerm::from_term(n0);
        smt_d.add(Rational::mone(), SMTAffineTerm::from_term(n1));
        auto e0 = *lhs_minus_rhs.summands().begin();
        if (auto* sv = smt_d.summands().find_ptr(e0.key);
            sv && !sv->is_zero() && !e0.value.is_zero() &&
            smt_d.summands().size() == lhs_minus_rhs.summands().size()) {
            Rational rel = sv->div(e0.value);
            bool proportional = (smt_d.constant() == rel.mul(lhs_minus_rhs.constant()));
            if (proportional) {
                for (const auto& se : lhs_minus_rhs.summands()) {
                    auto* tv = smt_d.summands().find_ptr(se.key);
                    if (!tv || *tv != rel.mul(se.value)) {
                        proportional = false;
                        break;
                    }
                }
            }
            if (proportional) {
                eq->set_smt_scale(rel.mul(scale));
            }
        }
    }
    LAEquality* raw = eq.get();
    owned_eqs_.push_back(std::move(eq));
    all_eqs_.push_back(raw);
    eq_map_.emplace(key, raw);
    insert_sorted_eq(v, raw);
    engine_.add_atom(raw);
    return raw;
}

void LinArSolve::add_shared_term(CCTerm* cc_term, const SMTAffineTerm& aff) {
    if (!shared_cc_ids_.insert(cc_term->id()).second) return;
    Rational offset, scale;
    bool is_int = cc_term->sort()->is_int_sort();
    LinVar* v = get_or_create_affine_var(aff, is_int, offset, scale);
    if (v && scale.is_one() && offset.is_zero()) {
        cc_term->shared_la = reinterpret_cast<LASharedTerm*>(v);
        v->cc_term = cc_term;
        uint32_t stag = static_cast<uint32_t>(shared_entries_.size());
        shared_entries_.push_back({cc_term, v, Rational::zero(), false, false, {}});
        if (!v->is_slack) {
            offset_eq_.register_poly(stag, {{v->id + 1, Rational::one()}}, Rational::zero());
        } else {
            std::vector<std::pair<uint32_t, Rational>> pts;
            pts.reserve(v->def.size());
            for (const auto& [vid, c] : v->def) pts.emplace_back(vid + 1, c);
            offset_eq_.register_poly(stag, pts, Rational::zero());
        }
    } else if (v) {
        // Introduce direct base var representing cc_term and equate it to aff
        LinVar* direct = get_or_create_base_var(cc_term->flat_term());
        cc_term->shared_la = reinterpret_cast<LASharedTerm*>(direct);
        direct->cc_term = cc_term;
        shared_entries_.push_back({cc_term, direct, Rational::zero(), true, false, {}});
        // Add defining equality direct = aff
        SMTAffineTerm diff = aff;
        diff.add(Rational::mone(), cc_term->flat_term());
        if (!diff.is_zero()) {
            LAEquality* eq = create_equality(diff, is_int,
                engine_.smt_theory().mk_eq(cc_term->flat_term(), aff.to_term(engine_.smt_theory(), cc_term->sort())));
            if (eq) {
                engine_.add_formula_clause({eq->get_pos_lit()}, taut_share());
            }
        }
    } else {
        // Constant numeric term!
        shared_entries_.push_back({cc_term, nullptr, offset, false, false, {}});
    }
    if (cc_) cc_->add_shared_term(cc_term);
}

void LinArSolve::update_nonbasic_value(LinVar* v, const ExactInfinitesimalNumber& new_val) {
    ExactInfinitesimalNumber diff = new_val.sub(v->value);
    if (diff.real().is_zero() && diff.eps().is_zero()) return;
    v->value = new_val;
    for (const auto& ce : v->col_rows) {
        TableauRow& row = rows_[ce.row_idx];
        assert(row.idx[ce.pos] == v->id);
        vars_[row.basic_var]->value.add_mul(row.coeff[ce.pos], diff);
        sync_row_oob(ce.row_idx);
    }
    model_delta_valid_ = false;
}

bool LinArSolve::try_patch_var_value(LinVar* target, const Rational& desired_val,
                                     const std::unordered_set<uint32_t>& protected_vars) {
    if (!target || !target->value.eps().is_zero()) return false;
    if (target->is_int && !desired_val.is_integral()) return false;

    Rational diff = desired_val.sub(target->value.real());
    if (diff.is_zero()) return true;

    const Logics& lg = engine_.smt_theory().logic();
    const bool need_strict_no =
        lg.is_uf() || lg.is_array() || lg.is_datatype() || lg.is_string() ||
        lg.is_bit_vector() || lg.is_quantified() || lg.is_floating_point() || lg.is_finite_field();

    auto try_shift_nonbasic = [&](LinVar* nb, const Rational& delta) -> bool {
        if (!nb || nb->is_basic || delta.is_zero()) return false;
        if (nb != target && protected_vars.count(nb->id)) return false;

        ExactInfinitesimalNumber d_inf(delta);
        ExactInfinitesimalNumber nb_new = nb->value.add(d_inf);
        if (nb->is_int && (!nb_new.eps().is_zero() || !nb_new.real().is_integral())) return false;
        if (nb->lower.is_finite() && nb_new.compare_to(nb->lower) < 0) return false;
        if (nb->upper.is_finite() && nb_new.compare_to(nb->upper) > 0) return false;

        for (const auto& ce : nb->col_rows) {
            const TableauRow& row = rows_[ce.row_idx];
            const LinVar* bv = vars_[row.basic_var];
            if (bv != target && protected_vars.count(bv->id)) return false;

            ExactInfinitesimalNumber bv_new = bv->value;
            bv_new.add_mul(row.coeff[ce.pos], d_inf);
            if (bv->is_int && (!bv_new.eps().is_zero() || !bv_new.real().is_integral())) return false;
            if (bv->lower.is_finite() && bv_new.compare_to(bv->lower) < 0) return false;
            if (bv->upper.is_finite() && bv_new.compare_to(bv->upper) > 0) return false;
        }

        // Verify no active disequality is violated by shifting `nb` and its dependent basic rows.
        for (Literal dlit : active_diseqs_) {
            const auto* eq = static_cast<const LAEquality*>(dlit.get_atom());
            const LinVar* dv = eq->var();
            if (dv == nb) {
                if (nb_new.eps().is_zero() && nb_new.real() == eq->value()) return false;
            } else if (dv->is_basic && dv->basic_row >= 0) {
                const TableauRow& drow = rows_[static_cast<size_t>(dv->basic_row)];
                if (const Rational* cp = drow.find_ptr(nb->id)) {
                    ExactInfinitesimalNumber dv_new = dv->value;
                    dv_new.add_mul(*cp, d_inf);
                    if (dv_new.eps().is_zero() && dv_new.real() == eq->value()) return false;
                }
            }
        }

        // Verify CClosure / Nelson-Oppen agreement and disequalities on shared entries.
        if (cc_ && !shared_entries_.empty()) {
            if (shared_entries_.size() > 512) {
                if (nb->cc_term != nullptr) return false;
                for (const auto& ce : nb->col_rows) {
                    if (vars_[rows_[ce.row_idx].basic_var]->cc_term != nullptr) return false;
                }
            } else {
                const size_t ns = shared_entries_.size();
                std::vector<ExactInfinitesimalNumber> new_vals(ns);
                std::vector<uint8_t> changed(ns, 0);
                bool any_changed = false;
                for (size_t i = 0; i < ns; ++i) {
                    const SharedEntry& se = shared_entries_[i];
                    ExactInfinitesimalNumber v(se.offset, Rational::zero());
                    if (se.var == nullptr) {
                        new_vals[i] = v;
                        continue;
                    }
                    if (se.var == nb) {
                        new_vals[i] = nb_new.add(v);
                        changed[i] = 1;
                        any_changed = true;
                    } else if (se.var->is_basic && se.var->basic_row >= 0) {
                        const TableauRow& srow = rows_[static_cast<size_t>(se.var->basic_row)];
                        if (const Rational* cp = srow.find_ptr(nb->id)) {
                            ExactInfinitesimalNumber sv = se.var->value;
                            sv.add_mul(*cp, d_inf);
                            new_vals[i] = sv.add(v);
                            changed[i] = 1;
                            any_changed = true;
                        } else {
                            new_vals[i] = se.var->value.add(v);
                        }
                    } else {
                        new_vals[i] = se.var->value.add(v);
                    }
                    if (changed[i] && !new_vals[i].eps().is_zero()) return false;
                }
                if (any_changed) {
                    for (size_t i = 0; i < ns; ++i) {
                        if (!changed[i]) continue;
                        const SharedEntry& se = shared_entries_[i];
                        const bool se_int = se.cc_term->sort()->is_int_sort();
                        CCTerm* se_rep = se.cc_term->rep();
                        for (size_t j = 0; j < ns; ++j) {
                            if (i == j) continue;
                            const SharedEntry& oe = shared_entries_[j];
                            if (oe.cc_term->sort()->is_int_sort() != se_int) continue;
                            const bool same_rep = (se_rep == oe.cc_term->rep());
                            const bool exact_eq = (new_vals[i].compare_to(new_vals[j]) == 0);
                            const bool real_coll = !oe.var ? exact_eq
                                                           : (new_vals[i].real() == new_vals[j].real());
                            if (same_rep) {
                                if (!exact_eq) return false;
                            } else if (exact_eq || (!new_vals[j].eps().is_zero() && real_coll)) {
                                if (need_strict_no || cc_->are_disequal(se.cc_term, oe.cc_term)) {
                                    return false;
                                }
                            }
                        }
                    }
                }
            }
        }

        update_nonbasic_value(nb, nb_new);
        return true;
    };

    if (!target->is_basic) {
        return try_shift_nonbasic(target, diff);
    }

    if (target->basic_row < 0) return false;
    const TableauRow& row = rows_[static_cast<size_t>(target->basic_row)];
    if (row.size() > 32) return false;
    for (size_t k = 0; k < row.size(); ++k) {
        LinVar* nb = vars_[row.idx[k]];
        const Rational& a = row.coeff[k];
        if (a.is_zero()) continue;
        Rational delta = diff.div(a);
        if (try_shift_nonbasic(nb, delta)) {
            return true;
        }
    }
    return false;
}

void LinArSolve::pivot(uint32_t row_idx, uint32_t entering_id, size_t epos) {
    ++num_pivots_;
    TableauRow& row = rows_[row_idx];
    uint32_t leaving_id = row.basic_var;
    assert(epos < row.idx.size() && row.idx[epos] == entering_id);
    assert(!row.coeff[epos].is_zero());
    const uint32_t enter_cp = row.col_pos[epos];

    // Remove entering_id from row_idx FIRST so entering_id->col_rows holds strictly other rows.
    remove_col_entry(entering_id, row_idx, enter_cp);

    Rational inv_a_e = row.coeff[epos].inverse();
    Rational neg_inv = inv_a_e.negate();
    const bool neg_inv_one = neg_inv.is_one();
    const bool neg_inv_mone = neg_inv.is_mone();

    const size_t orig_len = row.idx.size();
    pivot_idx_buf_.clear();
    pivot_colpos_buf_.clear();
    pivot_coeff_buf_.clear();
    pivot_idx_buf_.reserve(orig_len);
    pivot_colpos_buf_.reserve(orig_len);
    pivot_coeff_buf_.reserve(orig_len);

    // Step 1: rewrite entering = inv_a_e * leaving + sum_{j != entering} (-a_j / a_e) * j
    bool inserted_leaving = false;
    for (size_t i = 0; i < orig_len; ++i) {
        uint32_t vid = row.idx[i];
        if (!inserted_leaving && vid > leaving_id) {
            uint32_t np = static_cast<uint32_t>(pivot_idx_buf_.size());
            pivot_idx_buf_.push_back(leaving_id);
            pivot_colpos_buf_.push_back(add_col_entry(leaving_id, row_idx, np));
            pivot_coeff_buf_.push_back(inv_a_e);
            inserted_leaving = true;
        }
        if (i == epos) continue;
        uint32_t cp = row.col_pos[i];
        uint32_t np = static_cast<uint32_t>(pivot_idx_buf_.size());
        vars_[vid]->col_rows[cp].pos = np;
        pivot_idx_buf_.push_back(vid);
        pivot_colpos_buf_.push_back(cp);
        if (neg_inv_one) pivot_coeff_buf_.push_back(std::move(row.coeff[i]));
        else if (neg_inv_mone) pivot_coeff_buf_.push_back(row.coeff[i].negate());
        else pivot_coeff_buf_.push_back(row.coeff[i].mul(neg_inv));
    }
    if (!inserted_leaving) {
        uint32_t np = static_cast<uint32_t>(pivot_idx_buf_.size());
        pivot_idx_buf_.push_back(leaving_id);
        pivot_colpos_buf_.push_back(add_col_entry(leaving_id, row_idx, np));
        pivot_coeff_buf_.push_back(std::move(inv_a_e));
    }
    row.idx.swap(pivot_idx_buf_);
    row.col_pos.swap(pivot_colpos_buf_);
    row.coeff.swap(pivot_coeff_buf_);
    row.basic_var = entering_id;

    // Update basic/non-basic flags
    vars_[leaving_id]->is_basic = false;
    vars_[leaving_id]->basic_row = -1;
    vars_[entering_id]->is_basic = true;
    vars_[entering_id]->basic_row = static_cast<int32_t>(row_idx);

    // Swap out entering_id's remaining column occurrences (leaves col_rows empty; exact positions!).
    pivot_other_rows_.clear();
    pivot_other_rows_.swap(vars_[entering_id]->col_rows);
    const auto& r_idx = row.idx;
    const auto& r_coeff = row.coeff;
    const size_t r_len = r_idx.size();

    for (const auto& ce : pivot_other_rows_) {
        const uint32_t oridx = ce.row_idx;
        const size_t opos = ce.pos;
        TableauRow& orow = rows_[oridx];
        assert(oridx != row_idx && opos < orow.idx.size() && orow.idx[opos] == entering_id);
        const size_t o_len = orow.idx.size();

        Rational factor = orow.coeff[opos];
        const bool fac_one = factor.is_one();
        const bool fac_mone = factor.is_mone();

        pivot_idx_buf_.clear();
        pivot_colpos_buf_.clear();
        pivot_coeff_buf_.clear();
        size_t i = 0, j = 0;
        while (i < o_len && j < r_len) {
            if (i == opos) { ++i; continue; }
            uint32_t ov = orow.idx[i];
            uint32_t rv = r_idx[j];
            if (ov == rv) {
                orow.coeff[i].add_mul_inplace(factor, r_coeff[j]);
                if (!orow.coeff[i].is_zero()) {
                    uint32_t cp = orow.col_pos[i];
                    uint32_t np = static_cast<uint32_t>(pivot_idx_buf_.size());
                    vars_[ov]->col_rows[cp].pos = np;
                    pivot_idx_buf_.push_back(ov);
                    pivot_colpos_buf_.push_back(cp);
                    pivot_coeff_buf_.push_back(std::move(orow.coeff[i]));
                } else {
                    remove_col_entry(ov, oridx, orow.col_pos[i]);
                }
                ++i; ++j;
            } else if (ov < rv) {
                uint32_t cp = orow.col_pos[i];
                uint32_t np = static_cast<uint32_t>(pivot_idx_buf_.size());
                vars_[ov]->col_rows[cp].pos = np;
                pivot_idx_buf_.push_back(ov);
                pivot_colpos_buf_.push_back(cp);
                pivot_coeff_buf_.push_back(std::move(orow.coeff[i]));
                ++i;
            } else {
                uint32_t np = static_cast<uint32_t>(pivot_idx_buf_.size());
                pivot_idx_buf_.push_back(rv);
                pivot_colpos_buf_.push_back(add_col_entry(rv, oridx, np));
                if (fac_one) pivot_coeff_buf_.push_back(r_coeff[j]);
                else if (fac_mone) pivot_coeff_buf_.push_back(r_coeff[j].negate());
                else pivot_coeff_buf_.push_back(factor.mul(r_coeff[j]));
                ++j;
            }
        }
        while (i < o_len) {
            if (i != opos) {
                uint32_t ov = orow.idx[i];
                uint32_t cp = orow.col_pos[i];
                uint32_t np = static_cast<uint32_t>(pivot_idx_buf_.size());
                vars_[ov]->col_rows[cp].pos = np;
                pivot_idx_buf_.push_back(ov);
                pivot_colpos_buf_.push_back(cp);
                pivot_coeff_buf_.push_back(std::move(orow.coeff[i]));
            }
            ++i;
        }
        while (j < r_len) {
            uint32_t rv = r_idx[j];
            uint32_t np = static_cast<uint32_t>(pivot_idx_buf_.size());
            pivot_idx_buf_.push_back(rv);
            pivot_colpos_buf_.push_back(add_col_entry(rv, oridx, np));
            if (fac_one) pivot_coeff_buf_.push_back(r_coeff[j]);
            else if (fac_mone) pivot_coeff_buf_.push_back(r_coeff[j].negate());
            else pivot_coeff_buf_.push_back(factor.mul(r_coeff[j]));
            ++j;
        }
        orow.idx.swap(pivot_idx_buf_);
        orow.col_pos.swap(pivot_colpos_buf_);
        orow.coeff.swap(pivot_coeff_buf_);
    }
    assert(vars_[entering_id]->col_rows.empty());
    sync_row_oob(row_idx);
}

Clause* LinArSolve::try_soi_step(bool& out_pivoted) {
    out_pivoted = false;
    if (oob_rows_.size() < 2) return nullptr;
    // Sum-of-Infeasibilities (SOI, King-Barrett-Dutertre 2013) pivot step:
    // Scan only OOB rows and accumulate exact Rational gradients for SOI pricing.
    const uint32_t gen = next_soi_gen();
    soi_oobs_.clear();
    for (uint32_t ri : oob_rows_) {
        if (row_oob_dir_[ri] != 0) soi_oobs_.push_back({ri, row_oob_dir_[ri] < 0});
    }
    std::sort(soi_oobs_.begin(), soi_oobs_.end(),
              [](const OobRow& a, const OobRow& b) { return a.ridx < b.ridx; });
    for (const auto& ob : soi_oobs_) {
        const uint32_t ri = ob.ridx;
        const TableauRow& r = rows_[ri];
        const bool is_lo = ob.lower;
        bool row_conflict = true;
        for (size_t k = 0; k < r.idx.size(); ++k) {
            uint32_t vid = r.idx[k];
            const Rational& c = r.coeff[k];
            LinVar* x = vars_[vid];
            bool can_enter = false;
            if (is_lo) {
                can_enter = c.is_negative()
                    ? (!x->lower.is_finite() || x->value.compare_to(x->lower) > 0)
                    : (!x->upper.is_finite() || x->value.compare_to(x->upper) < 0);
            } else {
                can_enter = c.is_negative()
                    ? (!x->upper.is_finite() || x->value.compare_to(x->upper) < 0)
                    : (!x->lower.is_finite() || x->value.compare_to(x->lower) > 0);
            }
            if (can_enter) row_conflict = false;
            if (soi_grad_gen_[vid] != gen) {
                soi_grad_gen_[vid] = gen;
                soi_grad_ids_.push_back(vid);
                soi_grad_vals_[vid] = is_lo ? c.negate() : c;
            } else {
                soi_grad_vals_[vid] = is_lo ? soi_grad_vals_[vid].sub(c) : soi_grad_vals_[vid].add(c);
            }
        }
        if (row_conflict) {
            return make_row_conflict(r, is_lo);
        }
    }
    std::sort(soi_grad_ids_.begin(), soi_grad_ids_.end());

    uint32_t best_col = UINT32_MAX;
    bool best_inc = false;
    Rational best_abs = Rational::zero();
    for (uint32_t vid : soi_grad_ids_) {
        const Rational& grad = soi_grad_vals_[vid];
        if (grad.is_zero()) continue;
        LinVar* x = vars_[vid];
        bool inc = grad.is_negative(); // gradient < 0 => increasing x reduces SOI
        bool can_move = inc ? (!x->upper.is_finite() || x->value.compare_to(x->upper) < 0)
                            : (!x->lower.is_finite() || x->value.compare_to(x->lower) > 0);
        if (!can_move) continue;
        Rational gabs = grad.abs();
        if (best_col == UINT32_MAX || gabs > best_abs ||
            (gabs == best_abs && x->col_rows.size() < vars_[best_col]->col_rows.size())) {
            best_col = vid;
            best_inc = inc;
            best_abs = gabs;
        }
    }
    if (best_col == UINT32_MAX) return nullptr;

    // Pick the OOB row fixed soonest by moving best_col in direction best_inc.
    ExactInfinitesimalNumber zero_ex;
    uint32_t best_ridx = UINT32_MAX;
    size_t best_epos = 0;
    ExactInfinitesimalNumber best_step;
    ExactInfinitesimalNumber best_target;
    for (const auto& ce : vars_[best_col]->col_rows) {
        const uint32_t ridx = ce.row_idx;
        int8_t dir = row_oob_dir_[ridx];
        if (dir == 0) continue;
        bool is_lo = (dir < 0);
        if (rows_[ridx].coeff[ce.pos].is_zero()) continue;
        const Rational& c = rows_[ridx].coeff[ce.pos];
        bool moves_right = (c.signum() > 0) == best_inc;
        if (moves_right != is_lo) continue;
        LinVar* bv = vars_[rows_[ridx].basic_var];
        InfinitesimalNumber tb = is_lo ? bv->lower : bv->upper;
        ExactInfinitesimalNumber tex(tb.real(), Rational::value_of(tb.eps(), 1));
        ExactInfinitesimalNumber delta = tex.sub(bv->value).mul(c.inverse());
        ExactInfinitesimalNumber mag = best_inc ? delta : delta.mul(Rational::mone());
        if (mag.compare_to(zero_ex) <= 0) continue;
        if (best_ridx == UINT32_MAX || mag.compare_to(best_step) < 0 ||
            (mag.compare_to(best_step) == 0 && rows_[ridx].basic_var < rows_[best_ridx].basic_var)) {
            best_ridx = ridx;
            best_epos = ce.pos;
            best_step = mag;
            best_target = tex;
        }
    }
    if (best_ridx == UINT32_MAX) return nullptr;

    // If best_col hits its own opposite bound strictly before best_target, slide it directly.
    LinVar* col_v = vars_[best_col];
    InfinitesimalNumber col_b = best_inc ? col_v->upper : col_v->lower;
    if (col_b.is_finite()) {
        ExactInfinitesimalNumber cb(col_b.real(), Rational::value_of(col_b.eps(), 1));
        ExactInfinitesimalNumber c_mag = best_inc ? cb.sub(col_v->value) : col_v->value.sub(cb);
        if (c_mag.compare_to(zero_ex) > 0 && c_mag.compare_to(best_step) < 0) {
            update_nonbasic_value(col_v, cb);
            out_pivoted = true;
            return nullptr;
        }
    }

    LinVar* old_basic = vars_[rows_[best_ridx].basic_var];
    pivot(best_ridx, best_col, best_epos);
    update_nonbasic_value(old_basic, best_target);
    out_pivoted = true;
    return nullptr;
}

Clause* LinArSolve::solve_simplex() {
    if (!simplex_dirty_) return nullptr;
    uint64_t iter = 0;
    uint64_t soi_threshold = std::max<uint64_t>(8, std::max<size_t>(1, vars_.size()) / 2);
    uint64_t bland_threshold = static_cast<uint64_t>(6) * std::max<size_t>(1, vars_.size());
    while (true) {
        ++iter;
        if ((iter & 255u) == 0 && engine_.is_termination_requested()) {
            return nullptr;
        }
        bool use_bland = (iter > bland_threshold);
        if (!use_bland && iter >= soi_threshold) {
            bool pivoted = false;
            if (Clause* c = try_soi_step(pivoted)) return c;
            if (pivoted) continue;
        }

        // Pick violated basic variable in O(1) (normal) or exact min basic_var id (Bland)
        if (oob_rows_.empty()) {
            simplex_dirty_ = false;
            return nullptr;
        }
        uint32_t viol_ridx = oob_rows_[0];
        if (use_bland) {
            uint32_t best_bv = rows_[viol_ridx].basic_var;
            for (size_t i = 1; i < oob_rows_.size(); ++i) {
                uint32_t ri = oob_rows_[i];
                uint32_t bv = rows_[ri].basic_var;
                if (bv < best_bv) {
                    best_bv = bv;
                    viol_ridx = ri;
                }
            }
        } else {
            for (size_t i = 1; i < oob_rows_.size(); ++i) {
                if (oob_rows_[i] < viol_ridx) viol_ridx = oob_rows_[i];
            }
        }
        LinVar* viol = vars_[rows_[viol_ridx].basic_var];
        bool viol_lower = (row_oob_dir_[viol_ridx] < 0);

        TableauRow& row = rows_[viol_ridx];
        // Find suitable non-basic entering variable
        uint32_t entering = UINT32_MAX;
        size_t entering_pos = row.idx.size();
        for (size_t k = 0; k < row.idx.size(); ++k) {
            uint32_t vid = row.idx[k];
            const bool c_neg = row.coeff[k].is_negative();
            LinVar* x = vars_[vid];
            bool can_enter = false;
            if (viol_lower) {
                // Need to increase viol: if coeff > 0, can increase x; if coeff < 0, can decrease x
                if (c_neg) {
                    can_enter = !x->lower.is_finite() || x->value.compare_to(x->lower) > 0;
                } else {
                    can_enter = !x->upper.is_finite() || x->value.compare_to(x->upper) < 0;
                }
            } else {
                // Need to decrease viol: if coeff > 0, can decrease x; if coeff < 0, can increase x
                if (c_neg) {
                    can_enter = !x->upper.is_finite() || x->value.compare_to(x->upper) < 0;
                } else {
                    can_enter = !x->lower.is_finite() || x->value.compare_to(x->lower) > 0;
                }
            }
            if (can_enter) {
                if (use_bland) {
                    if (entering == UINT32_MAX || vid < entering) {
                        entering = vid;
                        entering_pos = k;
                    }
                } else {
                    // Minimum fill-in heuristic: prefer non-basic variable appearing in fewest rows.
                    if (entering == UINT32_MAX ||
                        x->col_rows.size() < vars_[entering]->col_rows.size()) {
                        entering = vid;
                        entering_pos = k;
                        if (x->col_rows.size() <= 1) break;
                    }
                }
            }
        }

        if (entering == UINT32_MAX) {
            return make_row_conflict(row, viol_lower);
        }

        // Compute target value for viol (exact bound)
        InfinitesimalNumber target_b = viol_lower ? viol->lower : viol->upper;
        ExactInfinitesimalNumber target_exact(target_b.real(), Rational::value_of(target_b.eps(), 1));

        pivot(viol_ridx, entering, entering_pos);
        // After pivot, old basic (viol) is now non-basic; update it to target_exact
        update_nonbasic_value(viol, target_exact);
    }
}

Clause* LinArSolve::start_check() {
    nl_.clear_round_state();
    if (simplex_dirty_) return solve_simplex();
    return nullptr;
}

void LinArSolve::end_check() {}

Clause* LinArSolve::set_literal(Literal lit) {
    literal_marks_.push_back({bound_undo_.size(), offset_eq_.mark()});
    offset_reason_marks_.push_back(offset_reason_lits_.size());
    literal_diseq_marks_.push_back(active_diseqs_.size());

    DPLLAtom* atom = lit.get_atom();
    if (atom->kind() == AtomKind::BoundConstraint) {
        BoundConstraint* bc = static_cast<BoundConstraint*>(atom);
        if (lit.is_positive()) {
            return assert_upper(bc->var(), bc->bound(), lit, bc->bound().eps() < 0);
        } else {
            InfinitesimalNumber lb = bc->neg_lower_bound();
            return assert_lower(bc->var(), lb, lit, lb.eps() > 0);
        }
    }
    if (atom->kind() == AtomKind::LAEquality) {
        LAEquality* eq = static_cast<LAEquality*>(atom);
        if (lit.is_positive()) {
            InfinitesimalNumber b(eq->value(), 0);
            if (Clause* c = assert_lower(eq->var(), b, lit, false)) return c;
            if (Clause* c = assert_upper(eq->var(), b, lit, false)) return c;
        } else {
            active_diseqs_.push_back(lit);
            model_delta_valid_ = false;
        }
    }
    return nullptr;
}

void LinArSolve::backtrack_literal(Literal) {
    if (literal_marks_.empty()) return;
    size_t mark = literal_marks_.back().bound_undo_pos;
    size_t omark = literal_marks_.back().offset_mark;
    literal_marks_.pop_back();
    offset_eq_.backtrack_to(omark);
    if (!offset_reason_marks_.empty()) {
        offset_reason_lits_.resize(offset_reason_marks_.back());
        offset_reason_marks_.pop_back();
    }
    if (!literal_diseq_marks_.empty()) {
        active_diseqs_.resize(literal_diseq_marks_.back());
        literal_diseq_marks_.pop_back();
    }
    while (bound_undo_.size() > mark) {
        BoundUndo u = bound_undo_.back();
        bound_undo_.pop_back();
        LinVar* v = vars_[u.var_id];
        if (u.is_lower) {
            v->lower = u.old_bound;
            v->lower_reason = u.old_reason;
            v->lower_is_strict = u.old_strict;
            if (!v->lower.is_finite()) {
                v->lower_bounds_dirty = false;
                v->lower_eqs_dirty = false;
            } else {
                v->lower_bounds_dirty |= u.old_bounds_dirty;
                v->lower_eqs_dirty |= u.old_eqs_dirty;
            }
        } else {
            v->upper = u.old_bound;
            v->upper_reason = u.old_reason;
            v->upper_is_strict = u.old_strict;
            if (!v->upper.is_finite()) {
                v->upper_bounds_dirty = false;
                v->upper_eqs_dirty = false;
            } else {
                v->upper_bounds_dirty |= u.old_bounds_dirty;
                v->upper_eqs_dirty |= u.old_eqs_dirty;
            }
        }
        if (v->is_basic) sync_row_oob(static_cast<uint32_t>(v->basic_row));
    }
    simplex_dirty_ = true;
    model_delta_valid_ = false;
}

void LinArSolve::backtrack_start() {
    prop_queue_.clear();
    prop_head_ = 0;
    prop_reasons_.clear();
    suggested_lit_ = Literal();
}

Clause* LinArSolve::backtrack_complete() {
    return nullptr;
}

void LinArSolve::backtrack_all() {
    prop_queue_.clear();
    prop_head_ = 0;
    prop_reasons_.clear();
    while (!bound_undo_.empty()) {
        BoundUndo u = bound_undo_.back();
        bound_undo_.pop_back();
        LinVar* v = vars_[u.var_id];
        if (u.is_lower) {
            v->lower = u.old_bound;
            v->lower_reason = u.old_reason;
            v->lower_is_strict = u.old_strict;
            if (!v->lower.is_finite()) {
                v->lower_bounds_dirty = false;
                v->lower_eqs_dirty = false;
            } else {
                v->lower_bounds_dirty |= u.old_bounds_dirty;
                v->lower_eqs_dirty |= u.old_eqs_dirty;
            }
        } else {
            v->upper = u.old_bound;
            v->upper_reason = u.old_reason;
            v->upper_is_strict = u.old_strict;
            if (!v->upper.is_finite()) {
                v->upper_bounds_dirty = false;
                v->upper_eqs_dirty = false;
            } else {
                v->upper_bounds_dirty |= u.old_bounds_dirty;
                v->upper_eqs_dirty |= u.old_eqs_dirty;
            }
        }
        if (v->is_basic) sync_row_oob(static_cast<uint32_t>(v->basic_row));
    }
    literal_marks_.clear();
    offset_eq_.backtrack_to(0);
    offset_reason_lits_.clear();
    offset_reason_marks_.clear();
    active_diseqs_.clear();
    literal_diseq_marks_.clear();
    // Reset all values and dirty flags safely
    for (LinVar* v : vars_) {
        v->value = ExactInfinitesimalNumber(Rational::zero(), Rational::zero());
        v->lower_bounds_dirty = false;
        v->upper_bounds_dirty = false;
        v->lower_eqs_dirty = false;
        v->upper_eqs_dirty = false;
    }
    std::fill(row_oob_dir_.begin(), row_oob_dir_.end(), 0);
    std::fill(row_oob_pos_.begin(), row_oob_pos_.end(), UINT32_MAX);
    oob_rows_.clear();
    simplex_dirty_ = false;
    model_delta_valid_ = false;
    suggested_lit_ = Literal();
}

Literal LinArSolve::get_propagated_literal() {
    while (prop_head_ < prop_queue_.size()) {
        PendingProp pp = std::move(prop_queue_[prop_head_++]);
        if (engine_.is_true(pp.lit)) continue;
        prop_reasons_[pp.lit] = {std::move(pp.reasons), pp.annot};
        return pp.lit;
    }
    prop_queue_.clear();
    prop_head_ = 0;
    return Literal();
}

Clause* LinArSolve::get_unit_clause(Literal lit) {
    auto it = prop_reasons_.find(lit);
    if (it == prop_reasons_.end()) return nullptr;
    auto [reasons, annot] = std::move(it->second);
    prop_reasons_.erase(it);
    std::vector<Literal> lits;
    lits.reserve(reasons.size() + 1);
    lits.push_back(lit);
    const uint32_t gen = next_lit_stamp();
    mark_seen_lit(lit, gen);
    for (Literal r : reasons) {
        if (!r.is_null()) {
            Literal neg = r.negate();
            if (mark_seen_lit(neg, gen)) lits.push_back(neg);
        }
    }
    return engine_.make_theory_clause(std::move(lits), annot);
}

Clause* LinArSolve::checkpoint() {
    return solve_simplex();
}

Clause* LinArSolve::final_check() {
    model_delta_valid_ = false;
    if (Clause* c = solve_simplex()) return c;
    if (Clause* c = check_disequalities()) return c;
    size_t prev_cuts = num_cuts_;
    if (Clause* c = check_integer_feasibility()) return c;
    if (num_cuts_ != prev_cuts || !suggested_lit_.is_null()) return nullptr;
    if (Clause* c = check_nelson_oppen()) return c;
    if (Clause* c = nl_.check_and_refine()) return c;
    return nullptr;
}

Literal LinArSolve::get_suggestion() {
    if (!suggested_lit_.is_null()) {
        Literal s = suggested_lit_;
        suggested_lit_ = Literal();
        if (engine_.is_undecided(s)) return s;
    }
    return Literal();
}

Literal LinArSolve::select_polarity(Literal lit) {
    if (simplex_dirty_ || !oob_rows_.empty()) return lit;
    DPLLAtom* base = lit.get_atom();
    if (base->kind() == AtomKind::BoundConstraint) {
        auto* bc = static_cast<BoundConstraint*>(base);
        const LinVar* v = bc->var();
        return (v->value.compare_to(bc->bound()) <= 0) ? bc->get_pos_lit() : bc->get_neg_lit();
    }
    if (base->kind() == AtomKind::LAEquality) {
        auto* eq = static_cast<LAEquality*>(base);
        const LinVar* v = eq->var();
        return (v->value.eps().is_zero() && v->value.real() == eq->value())
            ? eq->get_pos_lit()
            : eq->get_neg_lit();
    }
    return lit;
}

void LinArSolve::increased_decide_level(int) {}
void LinArSolve::decreased_decide_level(int) {}

void LinArSolve::remove_atom(DPLLAtom* atom) {
    if (atom->kind() == AtomKind::BoundConstraint) {
        BoundConstraint* bc = static_cast<BoundConstraint*>(atom);
        bound_map_.erase(BoundKey{bc->var()->id, bc->bound()});
        auto& vb = bc->var()->bounds;
        vb.erase(std::remove(vb.begin(), vb.end(), bc), vb.end());
    } else if (atom->kind() == AtomKind::LAEquality) {
        LAEquality* eq = static_cast<LAEquality*>(atom);
        eq_map_.erase(EqKey{eq->var()->id, eq->value()});
        auto& ve = eq->var()->equalities;
        ve.erase(std::remove(ve.begin(), ve.end(), eq), ve.end());
    }
}

void LinArSolve::push() {
    model_delta_valid_ = false;
    var_marks_.push_back(vars_.size());
    row_marks_.push_back(rows_.size());
    bound_marks_.push_back(all_bounds_.size());
    eq_marks_.push_back(all_eqs_.size());
    shared_marks_.push_back(shared_entries_.size());
    offset_eq_.push();
    nl_.push();
}

void LinArSolve::pop() {
    model_delta_valid_ = false;
    backtrack_all();
    offset_eq_.pop();
    size_t sm = shared_marks_.back(); shared_marks_.pop_back();
    while (shared_entries_.size() > sm) {
        shared_cc_ids_.erase(shared_entries_.back().cc_term->id());
        shared_entries_.pop_back();
    }
    size_t em = eq_marks_.back(); eq_marks_.pop_back();
    while (all_eqs_.size() > em) {
        LAEquality* eq = all_eqs_.back();
        all_eqs_.pop_back();
        eq_map_.erase(EqKey{eq->var()->id, eq->value()});
        auto& ve = eq->var()->equalities;
        ve.erase(std::remove(ve.begin(), ve.end(), eq), ve.end());
    }
    size_t bm = bound_marks_.back(); bound_marks_.pop_back();
    while (all_bounds_.size() > bm) {
        BoundConstraint* bc = all_bounds_.back();
        all_bounds_.pop_back();
        bound_map_.erase(BoundKey{bc->var()->id, bc->bound()});
        auto& vb = bc->var()->bounds;
        vb.erase(std::remove(vb.begin(), vb.end(), bc), vb.end());
    }
    size_t vm = var_marks_.back(); var_marks_.pop_back();
    row_marks_.pop_back();
    while (vars_.size() > vm) {
        LinVar* v = vars_.back();
        vars_.pop_back();
        if (v->term) base_var_map_.erase(v->term);
        if (v->is_slack) slack_map_.erase(SlackKey{v->def});
    }
    // Safely rebuild tableau rows from canonical slack definitions so no popped var remains referenced!
    rows_.clear();
    for (LinVar* v : vars_) {
        v->is_basic = false;
        v->basic_row = -1;
        v->col_rows.clear();
        v->value = ExactInfinitesimalNumber(Rational::zero(), Rational::zero());
    }
    for (LinVar* v : vars_) {
        if (!v->is_slack) continue;
        v->is_basic = true;
        uint32_t ridx = static_cast<uint32_t>(rows_.size());
        v->basic_row = static_cast<int32_t>(ridx);
        TableauRow row;
        row.basic_var = v->id;
        row.idx.reserve(v->def.size());
        row.col_pos.reserve(v->def.size());
        row.coeff.reserve(v->def.size());
        for (const auto& [vid, coeff] : v->def) {
            row.idx.push_back(vid);
            row.coeff.push_back(coeff);
        }
        // Keep strictly sorted invariant
        for (size_t i = 1; i < row.idx.size(); ++i) {
            if (row.idx[i] < row.idx[i - 1]) {
                std::vector<size_t> ord(row.idx.size());
                for (size_t k = 0; k < ord.size(); ++k) ord[k] = k;
                std::sort(ord.begin(), ord.end(), [&](size_t a, size_t b) { return row.idx[a] < row.idx[b]; });
                std::vector<uint32_t> si(row.idx.size());
                std::vector<Rational> sc(row.coeff.size());
                for (size_t k = 0; k < ord.size(); ++k) { si[k] = row.idx[ord[k]]; sc[k] = std::move(row.coeff[ord[k]]); }
                row.idx.swap(si);
                row.coeff.swap(sc);
                break;
            }
        }
        for (uint32_t k = 0; k < static_cast<uint32_t>(row.idx.size()); ++k) {
            row.col_pos.push_back(add_col_entry(row.idx[k], ridx, k));
        }
        rows_.push_back(std::move(row));
    }
    row_oob_dir_.assign(rows_.size(), 0);
    row_oob_pos_.assign(rows_.size(), UINT32_MAX);
    oob_rows_.clear();
    no_split_seen_.clear();
    diseq_split_seen_.clear();
    nl_.pop();
}

LinArSolve::OptResult LinArSolve::optimize_var_max(LinVar* obj_var) {
    OptResult res;
    if (!obj_var) return res;
    if (Clause* c = solve_simplex()) {
        (void)c;
        return res;
    }
    if (!oob_rows_.empty()) return res;

    const ExactInfinitesimalNumber zero_ex;
    auto to_exact = [](const InfinitesimalNumber& b) -> ExactInfinitesimalNumber {
        return ExactInfinitesimalNumber(b.real(), Rational::value_of(b.eps(), 1));
    };

    uint64_t iter = 0;
    const uint64_t bland_threshold = static_cast<uint64_t>(8) * std::max<size_t>(1, vars_.size());
    const uint64_t max_iters = static_cast<uint64_t>(20000) + static_cast<uint64_t>(200) * vars_.size();

    while (iter < max_iters) {
        ++iter;
        if ((iter & 127u) == 0 && engine_.is_termination_requested()) {
            return res;
        }
        if (obj_var->upper.is_finite() && obj_var->value.compare_to(obj_var->upper) >= 0) {
            res.status = OptResult::OPTIMAL;
            res.value = obj_var->value;
            model_delta_valid_ = false;
            return res;
        }

        // Case 1: obj_var is non-basic -> try to increase obj_var directly.
        if (!obj_var->is_basic) {
            bool has_limit = false;
            bool limit_is_self = false;
            uint32_t limit_ridx = UINT32_MAX;
            size_t limit_pos = 0;
            ExactInfinitesimalNumber best_step;
            ExactInfinitesimalNumber limit_target;

            if (obj_var->upper.is_finite()) {
                ExactInfinitesimalNumber ub = to_exact(obj_var->upper);
                ExactInfinitesimalNumber step = ub.sub(obj_var->value);
                has_limit = true;
                limit_is_self = true;
                best_step = step;
                limit_target = ub;
            }
            for (const auto& ce : obj_var->col_rows) {
                const uint32_t ridx = ce.row_idx;
                const TableauRow& row = rows_[ridx];
                const Rational& c = row.coeff[ce.pos];
                if (c.is_zero()) continue;
                LinVar* bv = vars_[row.basic_var];
                bool check_upper = (c.signum() > 0);
                InfinitesimalNumber b = check_upper ? bv->upper : bv->lower;
                if (!b.is_finite()) continue;
                ExactInfinitesimalNumber tb = to_exact(b);
                ExactInfinitesimalNumber step = tb.sub(bv->value).mul(c.inverse());
                if (step.compare_to(zero_ex) < 0) step = zero_ex;
                if (!has_limit || step.compare_to(best_step) < 0 ||
                    (step.compare_to(best_step) == 0 && !limit_is_self &&
                     row.basic_var < rows_[limit_ridx].basic_var)) {
                    has_limit = true;
                    limit_is_self = false;
                    limit_ridx = ridx;
                    limit_pos = ce.pos;
                    best_step = step;
                    limit_target = tb;
                }
            }
            if (!has_limit) {
                res.status = OptResult::UNBOUNDED;
                return res;
            }
            if (limit_is_self) {
                update_nonbasic_value(obj_var, limit_target);
                res.status = OptResult::OPTIMAL;
                res.value = obj_var->value;
                model_delta_valid_ = false;
                return res;
            }
            LinVar* old_basic = vars_[rows_[limit_ridx].basic_var];
            pivot(limit_ridx, obj_var->id, limit_pos);
            update_nonbasic_value(old_basic, limit_target);
            continue;
        }

        // Case 2: obj_var is basic in rows_[obj_var->basic_row].
        const uint32_t obj_ridx = static_cast<uint32_t>(obj_var->basic_row);
        const TableauRow& obj_row = rows_[obj_ridx];
        const bool use_bland = (iter > bland_threshold);

        uint32_t enter_id = UINT32_MAX;
        bool enter_inc = false;
        Rational enter_coeff = Rational::zero();
        Rational best_abs = Rational::zero();

        for (size_t k = 0; k < obj_row.idx.size(); ++k) {
            uint32_t vid = obj_row.idx[k];
            const Rational& c = obj_row.coeff[k];
            if (c.is_zero()) continue;
            LinVar* x = vars_[vid];
            bool inc = (c.signum() > 0);
            bool can_move = inc
                ? (!x->upper.is_finite() || x->value.compare_to(x->upper) < 0)
                : (!x->lower.is_finite() || x->value.compare_to(x->lower) > 0);
            if (!can_move) continue;
            if (use_bland) {
                if (enter_id == UINT32_MAX || vid < enter_id) {
                    enter_id = vid;
                    enter_inc = inc;
                    enter_coeff = c;
                }
            } else {
                Rational cabs = c.abs();
                if (enter_id == UINT32_MAX || cabs > best_abs ||
                    (cabs == best_abs && vid < enter_id)) {
                    enter_id = vid;
                    enter_inc = inc;
                    enter_coeff = c;
                    best_abs = cabs;
                }
            }
        }

        if (enter_id == UINT32_MAX) {
            res.status = OptResult::OPTIMAL;
            res.value = obj_var->value;
            model_delta_valid_ = false;
            return res;
        }

        LinVar* enter_v = vars_[enter_id];
        bool has_limit = false;
        bool limit_is_enter = false;
        uint32_t limit_ridx = UINT32_MAX;
        size_t limit_pos = 0;
        ExactInfinitesimalNumber best_step;
        ExactInfinitesimalNumber limit_target;

        // Bound on entering variable itself.
        InfinitesimalNumber eb = enter_inc ? enter_v->upper : enter_v->lower;
        if (eb.is_finite()) {
            ExactInfinitesimalNumber teb = to_exact(eb);
            ExactInfinitesimalNumber mag = enter_inc ? teb.sub(enter_v->value) : enter_v->value.sub(teb);
            if (mag.compare_to(zero_ex) < 0) mag = zero_ex;
            has_limit = true;
            limit_is_enter = true;
            best_step = mag;
            limit_target = teb;
        }

        // Bounds on all basic rows containing enter_v (including obj_row itself via obj_var->upper!).
        for (const auto& ce : enter_v->col_rows) {
            const uint32_t ridx = ce.row_idx;
            const TableauRow& row = rows_[ridx];
            const Rational& c = row.coeff[ce.pos];
            if (c.is_zero()) continue;
            LinVar* bv = vars_[row.basic_var];
            bool check_upper = ((c.signum() > 0) == enter_inc);
            InfinitesimalNumber b = check_upper ? bv->upper : bv->lower;
            if (!b.is_finite()) continue;
            ExactInfinitesimalNumber tb = to_exact(b);
            ExactInfinitesimalNumber delta = tb.sub(bv->value).mul(c.inverse());
            ExactInfinitesimalNumber mag = enter_inc ? delta : delta.mul(Rational::mone());
            if (mag.compare_to(zero_ex) < 0) mag = zero_ex;
            if (!has_limit || mag.compare_to(best_step) < 0 ||
                (mag.compare_to(best_step) == 0 && !limit_is_enter &&
                 row.basic_var < rows_[limit_ridx].basic_var)) {
                has_limit = true;
                limit_is_enter = false;
                limit_ridx = ridx;
                limit_pos = ce.pos;
                best_step = mag;
                limit_target = tb;
            }
        }

        if (!has_limit) {
            res.status = OptResult::UNBOUNDED;
            return res;
        }
        if (limit_is_enter) {
            update_nonbasic_value(enter_v, limit_target);
            continue;
        }
        LinVar* old_basic = vars_[rows_[limit_ridx].basic_var];
        pivot(limit_ridx, enter_id, limit_pos);
        update_nonbasic_value(old_basic, limit_target);
        if (old_basic == obj_var) {
            res.status = OptResult::OPTIMAL;
            res.value = obj_var->value;
            model_delta_valid_ = false;
            return res;
        }
    }
    return res;
}

std::vector<std::pair<Term*, Term*>> LinArSolve::active_shared_equalities() const {
    std::vector<std::pair<Term*, Term*>> out;
    if (!cc_ || shared_entries_.size() < 2) return out;
    std::unordered_map<CCTerm*, Term*> first_by_rep;
    first_by_rep.reserve(shared_entries_.size() * 2 + 1);
    for (const SharedEntry& se : shared_entries_) {
        if (!se.cc_term) continue;
        Term* ft = se.cc_term->flat_term();
        if (!ft || !ft->sort() || !ft->sort()->real_sort()->is_numeric_sort()) continue;
        CCTerm* rep = se.cc_term->rep();
        if (!rep) continue;
        auto [it, ins] = first_by_rep.emplace(rep, ft);
        if (!ins && it->second != ft &&
            it->second->sort()->real_sort()->equals_sort(ft->sort()->real_sort())) {
            out.emplace_back(it->second, ft);
        }
    }
    return out;
}

} // namespace helix

#include "theory/linar/linar_solve.hpp"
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

static inline Rational la_signed_coeff(Literal r, const Rational& mag, bool is_lower) noexcept {
    if (is_lower && !r.is_null() && r.get_atom() && r.get_atom()->kind() == AtomKind::LAEquality) {
        return mag.negate();
    }
    return mag;
}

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

Clause* LinArSolve::check_integer_gcd(LinVar* v) {
    if (!v->is_basic || !v->is_int) return nullptr;
    TableauRow& row = rows_[v->basic_row];
    // Generalized integrality GCD test:
    // supports both fixed and non-fixed integer rows and mixed fixed Real/Int variables!
    IntegralityConstraint ic;
    bool v_fixed = v->lower.is_finite() && v->lower == v->upper && v->lower.eps() == 0;
    if (v_fixed) {
        ic.add_constant(v->lower.real().negate());
    } else {
        // Basic variable must be integral with coefficient -1 (already integral, absorbed by Z).
        // Non-fixed row: sum c_j * x_j in Z.
    }
    for (size_t k = 0; k < row.idx.size(); ++k) {
        LinVar* x = vars_[row.idx[k]];
        const Rational& c = row.coeff[k];
        bool x_fixed = x->lower.is_finite() && x->lower == x->upper && x->lower.eps() == 0;
        if (x_fixed) {
            ic.add_fixed(x->id, c, x->lower.real(), x->is_int);
        } else {
            if (!x->is_int) return nullptr;
            ic.add_nonfixed(x->id, c);
        }
    }
    std::vector<uint32_t> expl_vars;
    if (!ic.is_feasible(expl_vars)) {
        std::vector<Literal> lits;
        const uint32_t gen = next_lit_stamp();
        auto push_r = [&](Literal r) {
            if (!r.is_null() && mark_seen_lit(r, gen)) lits.push_back(r.negate());
        };
        if (v_fixed) {
            push_r(v->lower_reason);
            push_r(v->upper_reason);
        }
        for (uint32_t ev : expl_vars) {
            LinVar* fv = vars_[ev];
            push_r(fv->lower_reason);
            push_r(fv->upper_reason);
        }
        // Build root-level Resolute proof decomposing the GCD infeasibility into
        // :total-int (E <= q \/ q+1 <= E) + two exact rational :farkas proofs.
        const IAnnotation* ann = nullptr;
        if (engine_.is_proof_generation_enabled() && !lits.empty()) {
            auto rat_gcd = [](const Rational& x, const Rational& y) -> Rational {
                if (x.is_zero()) return y.abs();
                if (y.is_zero()) return x.abs();
                return Rational::value_of(BigInt::gcd(x.numerator().abs(), y.numerator().abs()),
                                          BigInt::lcm(x.denominator(), y.denominator()));
            };
            auto add_var_to_aff = [&](SMTAffineTerm& aff, LinVar* lv, const Rational& coeff) -> bool {
                if (coeff.is_zero()) return true;
                if (lv->term) {
                    if (!lv->is_int) return false;
                    aff.add(coeff, lv->term);
                    return true;
                }
                if (lv->def.empty()) return false;
                for (const auto& [vid, dc] : lv->def) {
                    LinVar* dv = vars_[vid];
                    if (!dv->term || !dv->is_int) return false;
                    aff.add(coeff.mul(dc), dv->term);
                }
                return true;
            };
            // Gather row equation: sum (coeff_i * var_i) = 0 (with +1 for v and -c_k for x_k).
            struct RowTerm { LinVar* lv; Rational coeff; bool fixed; };
            std::vector<RowTerm> rterms;
            rterms.reserve(row.idx.size() + 1);
            rterms.push_back({v, Rational::one(), v_fixed});
            for (size_t k = 0; k < row.idx.size(); ++k) {
                LinVar* x = vars_[row.idx[k]];
                const Rational& c = row.coeff[k];
                if (c.is_zero()) continue;
                bool xf = x->lower.is_finite() && x->lower == x->upper && x->lower.eps() == 0;
                rterms.push_back({x, c.negate(), xf});
            }
            // Compute exact rational GCD over all non-fixed terms in row.
            Rational g = Rational::zero();
            for (const auto& rt : rterms) {
                if (!rt.fixed) g = rat_gcd(g, rt.coeff);
            }
            if (g.signum() > 0) {
                SMTAffineTerm e_aff;
                std::vector<RowTerm> fixed_part;
                bool ok = true;
                for (const auto& rt : rterms) {
                    Rational q_coeff = rt.coeff.div(g);
                    if (!rt.fixed) {
                        if (!rt.lv->is_int || !q_coeff.is_integral()) { ok = false; break; }
                        if (!add_var_to_aff(e_aff, rt.lv, q_coeff)) { ok = false; break; }
                    } else if (rt.lv->is_int && q_coeff.is_integral() && add_var_to_aff(e_aff, rt.lv, q_coeff)) {
                        // Absorbed into integer lattice expression E.
                    } else {
                        fixed_part.push_back(rt);
                    }
                }
                if (ok && !e_aff.is_constant()) {
                    for (const auto& se : e_aff.summands()) {
                        if (!se.value.is_integral() || !se.key->sort()->is_int_sort()) { ok = false; break; }
                    }
                } else {
                    ok = false;
                }
                // Check RHS: G * E_aff + sum(coeff_F * x_F) = 0  =>  E_aff = -sum(coeff_F * val_F) / G.
                Rational rhs = e_aff.constant().negate();
                if (ok) {
                    for (const auto& fx : fixed_part) {
                        if (fx.lv->lower_reason.is_null() && fx.lv->upper_reason.is_null()) { ok = false; break; }
                        rhs = rhs.sub(fx.coeff.mul(fx.lv->lower.real()).div(g));
                    }
                    // Shift E_aff so constant term is 0.
                    e_aff.add(e_aff.constant().negate());
                    if (rhs.is_integral()) ok = false;
                }
                if (ok) {
                    // Build complete literal set (all reasons in fixed_part must appear in clause).
                    std::unordered_set<Literal, LiteralHash> lset(lits.begin(), lits.end());
                    for (const auto& fx : fixed_part) {
                        if (!fx.lv->lower_reason.is_null()) {
                            Literal nr = fx.lv->lower_reason.negate();
                            if (lset.insert(nr).second) lits.push_back(nr);
                        }
                        if (!fx.lv->upper_reason.is_null()) {
                            Literal nr = fx.lv->upper_reason.negate();
                            if (lset.insert(nr).second) lits.push_back(nr);
                        }
                    }
                    Theory& th = engine_.smt_theory();
                    Sort* int_s = th.int_sort();
                    Sort* bs = th.bool_sort();
                    Sort* s2[2] = {int_s, int_s};
                    FunctionSymbol* le_fn = th.get_function(smtlib::LEQ, s2);
                    if (le_fn) {
                        Rational q = rhs.floor();
                        Rational q1 = q.add(Rational::one());
                        Term* e_term = e_aff.to_term(th, int_s);
                        Term* t_lo = th.term(le_fn, e_term, th.constant(q, int_s));
                        Term* t_hi = th.term(le_fn, th.constant(q1, int_s), e_term);
                        Sort* p1[1] = {bs};
                        Sort* p3[3] = {bs, bs, bs};
                        FunctionSymbol* b_ax = th.get_or_create_instantiated_fun("axiom", {}, p1, bs, FunctionSymbol::INTERNAL);
                        FunctionSymbol* b_res = th.get_or_create_instantiated_fun("res", {}, p3, bs, FunctionSymbol::INTERNAL);
                        auto mk_ax = [&](ResoluteRule rule, const std::vector<Term*>& alits, std::string_view param = {}) -> Term* {
                            Term* ct = (alits.size() == 1) ? alits[0] : th.term(th.or_fun(), alits);
                            std::vector<Annotation> anns;
                            Annotation a;
                            a.key = th.intern_string(resolute_rule_name(rule));
                            if (!param.empty()) a.value = th.intern_string(param);
                            else a.value = std::monostate{};
                            anns.push_back(a);
                            return th.term(b_ax, th.annotated_term(anns, ct));
                        };
                        auto mk_farkas_leaf = [&](Term* bound_t, bool upper_e) -> Term* {
                            std::unordered_map<Literal, Rational, LiteralHash> cmap;
                            std::vector<Literal> order_lits;
                            for (const auto& fx : fixed_part) {
                                bool pos_c = fx.coeff.signum() > 0;
                                // upper_e (E <= q): need coeff_F * (x_F - val_F) <= 0 => pos uses upper, neg uses lower.
                                // lower_e (E >= q+1): need coeff_F * (val_F - x_F) <= 0 => pos uses lower, neg uses upper.
                                bool use_lo = upper_e ? !pos_c : pos_c;
                                Literal r = use_lo ? fx.lv->lower_reason : fx.lv->upper_reason;
                                if (r.is_null()) return nullptr;
                                Rational sc = la_signed_coeff(r, fx.coeff.abs(), use_lo);
                                // Align LAEquality multiplier sign and magnitude with ResoluteChecker's canonical `lhs - rhs`.
                                if (r.get_atom() && r.get_atom()->kind() == AtomKind::LAEquality) {
                                    auto* eq = static_cast<LAEquality*>(r.get_atom());
                                    if (eq->smt_scale().is_zero()) return nullptr;
                                    sc = sc.div(eq->smt_scale());
                                }
                                auto [it, ins] = cmap.emplace(r, sc);
                                if (ins) order_lits.push_back(r);
                                else it->second = it->second.add(sc);
                            }
                            std::vector<Term*> flits;
                            flits.reserve(order_lits.size() + 1);
                            std::string param = g.to_string();
                            flits.push_back(th.term(th.not_fun(), bound_t));
                            for (Literal r : order_lits) {
                                const Rational& sc = cmap[r];
                                if (sc.is_zero()) continue;
                                flits.push_back(r.negate().get_smt_formula(th));
                                param.push_back(',');
                                param += sc.to_string();
                            }
                            return mk_ax(ResoluteRule::FARKAS, flits, param);
                        };
                        Term* f1 = mk_farkas_leaf(t_lo, true);
                        Term* f2 = mk_farkas_leaf(t_hi, false);
                        if (f1 && f2) {
                            Term* tot = mk_ax(ResoluteRule::TOTAL_INT, {t_lo, t_hi});
                            Term* r1 = th.term(b_res, t_lo, tot, f1);
                            Term* r2 = th.term(b_res, t_hi, r1, f2);
                            ann = engine_.own_annotation<ResoluteProofAnnotation>(r2);
                        }
                    }
                }
            }
        }
        if (!ann) {
            if (engine_.is_proof_generation_enabled()) return nullptr;
        }
        return engine_.make_theory_clause(std::move(lits), ann);
    }
    return nullptr;
}

bool LinArSolve::try_period_phase_tighten() {
    if (engine_.is_proof_generation_enabled()) return false;
    bool tightened = false;
    for (LinVar* v : vars_) {
        if (!v->is_basic || !v->is_int) continue;
        Rational val = get_var_value(v);
        if (val.is_integral()) continue;
        const TableauRow& row = rows_[v->basic_row];
        IntegralityConstraint ic;
        bool all_ok = true;
        for (size_t k = 0; k < row.idx.size(); ++k) {
            LinVar* x = vars_[row.idx[k]];
            const Rational& c = row.coeff[k];
            bool x_fixed = x->lower.is_finite() && x->lower == x->upper && x->lower.eps() == 0;
            if (x_fixed) {
                ic.add_fixed(x->id, c, x->lower.real(), x->is_int);
            } else {
                if (!x->is_int) { all_ok = false; break; }
                ic.add_nonfixed(x->id, c);
            }
        }
        if (!all_ok || ic.num_nonfixed() == 0) continue;
        std::vector<uint32_t> feas_expl;
        if (!ic.is_feasible(feas_expl)) continue;
        for (size_t i = 0; i < ic.num_nonfixed(); ++i) {
            Rational period, phase;
            std::vector<uint32_t> expl_vars;
            if (!ic.period_and_phase(i, period, phase, expl_vars)) continue;
            LinVar* x = vars_[ic.nonfixed(i).var_id];
            if (!x->lower.is_finite() && !x->upper.is_finite()) continue;
            // Tighten x's lower/upper bounds to the nearest integer congruent to phase (mod period).
            if (x->lower.is_finite() && x->lower.eps() == 0 && !expl_vars.empty()) {
                Rational lo = x->lower.real();
                Rational rem = lo.sub(phase).div(period);
                Rational k = rem.ceil();
                Rational next_lo = k.mul(period).add(phase);
                if (next_lo > lo) {
                    BoundConstraint* bc = get_or_create_var_bound(x, InfinitesimalNumber(next_lo.sub(Rational::one()), 0));
                    if (bc && engine_.is_undecided(bc->get_neg_lit())) {
                        std::vector<Literal> lits{bc->get_neg_lit()};
                        if (!x->lower_reason.is_null()) lits.push_back(x->lower_reason.negate());
                        for (uint32_t ev : expl_vars) {
                            LinVar* fv = vars_[ev];
                            if (!fv->lower_reason.is_null()) lits.push_back(fv->lower_reason.negate());
                            if (!fv->upper_reason.is_null() && fv->upper_reason != fv->lower_reason) {
                                lits.push_back(fv->upper_reason.negate());
                            }
                        }
                        engine_.add_formula_clause(std::move(lits), static_cast<const IAnnotation*>(nullptr));
                        tightened = true;
                        if (engine_.has_conflict()) return true;
                    }
                }
            }
            if (x->upper.is_finite() && x->upper.eps() == 0 && !expl_vars.empty()) {
                Rational hi = x->upper.real();
                Rational rem = hi.sub(phase).div(period);
                Rational k = rem.floor();
                Rational next_hi = k.mul(period).add(phase);
                if (next_hi < hi) {
                    BoundConstraint* bc = get_or_create_var_bound(x, InfinitesimalNumber(next_hi, 0));
                    if (bc && engine_.is_undecided(bc->get_pos_lit())) {
                        std::vector<Literal> lits{bc->get_pos_lit()};
                        if (!x->upper_reason.is_null()) lits.push_back(x->upper_reason.negate());
                        for (uint32_t ev : expl_vars) {
                            LinVar* fv = vars_[ev];
                            if (!fv->lower_reason.is_null()) lits.push_back(fv->lower_reason.negate());
                            if (!fv->upper_reason.is_null() && fv->upper_reason != fv->lower_reason) {
                                lits.push_back(fv->upper_reason.negate());
                            }
                        }
                        engine_.add_formula_clause(std::move(lits), static_cast<const IAnnotation*>(nullptr));
                        tightened = true;
                        if (engine_.has_conflict()) return true;
                    }
                }
            }
        }
    }
    return tightened;
}

Clause* LinArSolve::check_diophantine_system() {
    if (!diophantine_enabled_ || engine_.is_proof_generation_enabled()) return nullptr;
    DiophantineSolver ds;
    std::vector<std::vector<uint32_t>> eq_reason_vars;
    for (LinVar* v : vars_) {
        if (!v->is_slack || !v->is_int || v->def.empty()) continue;
        if (!v->lower.is_finite() || v->lower != v->upper || v->lower.eps() != 0 || !v->lower.is_integral()) continue;
        bool all_int = true;
        BigInt lcm_den(1);
        for (const auto& [vid, coeff] : v->def) {
            if (!vars_[vid]->is_int) { all_int = false; break; }
            lcm_den = BigInt::lcm(lcm_den, coeff.denominator());
        }
        if (!all_int) continue;
        lcm_den = BigInt::lcm(lcm_den, v->lower.real().denominator());
        std::vector<std::pair<uint32_t, BigInt>> terms;
        std::vector<uint32_t> rvars;
        rvars.push_back(v->id);
        BigInt const_t = -(v->lower.real().numerator() * (lcm_den / v->lower.real().denominator()));
        for (const auto& [vid, coeff] : v->def) {
            LinVar* x = vars_[vid];
            BigInt scale = lcm_den / coeff.denominator();
            BigInt c = coeff.numerator() * scale;
            bool x_fixed = x->lower.is_finite() && x->lower == x->upper && x->lower.eps() == 0 && x->lower.is_integral();
            if (x_fixed) {
                const_t += c * x->lower.real().numerator();
                rvars.push_back(x->id);
            } else {
                terms.emplace_back(x->id, std::move(c));
            }
        }
        uint32_t eid = static_cast<uint32_t>(eq_reason_vars.size());
        ds.add_equation(eid, terms, const_t);
        eq_reason_vars.push_back(std::move(rvars));
    }
    if (eq_reason_vars.size() < 2) return nullptr;
    if (ds.solve() != DiophantineSolver::Status::UNSAT) return nullptr;

    // Collect exact negated fixed-variable reasons from every contributing equation.
    std::vector<Literal> lits;
    const uint32_t gen = next_lit_stamp();
    auto push_r = [&](Literal r) {
        if (!r.is_null() && mark_seen_lit(r, gen)) lits.push_back(r.negate());
    };
    for (uint32_t eid : ds.unsat_rows()) {
        for (uint32_t vid : eq_reason_vars[eid]) {
            LinVar* fv = vars_[vid];
            push_r(fv->lower_reason);
            push_r(fv->upper_reason);
        }
    }
    return engine_.make_theory_clause(std::move(lits), nullptr);
}

Clause* LinArSolve::notify_offset_eq_tight(LinVar* v, const Rational& val, Literal reason) {
    if (!cc_ || engine_.is_proof_generation_enabled()) return nullptr;
    bool is_diff_slack = false;
    uint32_t diff_lhs = 0, diff_rhs = 0;
    if (v->is_slack) {
        if (v->def.size() != 2) return nullptr;
        const auto& [v0, c0] = v->def[0];
        const auto& [v1, c1] = v->def[1];
        if (c0.is_one() && c1 == Rational::mone()) {
            is_diff_slack = true;
            diff_lhs = v0 + 1;
            diff_rhs = v1 + 1;
        } else if (c0 == Rational::mone() && c1.is_one()) {
            is_diff_slack = true;
            diff_lhs = v1 + 1;
            diff_rhs = v0 + 1;
        } else {
            return nullptr;
        }
    }
    std::vector<OffsetEqualityTable::ImpliedEq> implied;
    uint32_t tag = static_cast<uint32_t>(offset_reason_lits_.size() / 2);
    Literal r1 = v->lower_reason.is_null() ? reason : v->lower_reason;
    Literal r2 = v->upper_reason.is_null() ? reason : v->upper_reason;
    offset_reason_lits_.push_back(r1);
    offset_reason_lits_.push_back(r2);

    bool merged = is_diff_slack
        ? offset_eq_.assert_offset_eq(diff_lhs, diff_rhs, val, tag, implied)
        : offset_eq_.assert_offset_eq(v->id + 1, OffsetEqualityTable::kZeroVar, val, tag, implied);
    if (!merged) {
        offset_reason_lits_.pop_back();
        offset_reason_lits_.pop_back();
        return nullptr;
    }
    for (const auto& eq : implied) {
        if (eq.term1_tag >= shared_entries_.size() || eq.term2_tag >= shared_entries_.size()) continue;
        CCTerm* t1 = shared_entries_[eq.term1_tag].cc_term;
        CCTerm* t2 = shared_entries_[eq.term2_tag].cc_term;
        if (!t1 || !t2 || t1->rep() == t2->rep() || !t1->sort()->equals_sort(t2->sort())) continue;
        CCTerm* r1 = t1->rep();
        CCTerm* r2 = t2->rep();
        CCEquality* existing_ceq = cc_->find_equality(t1, t2);
        const bool is_cc_diseq = cc_->are_disequal(r1, r2);
        // Zero-atom direct conflict when offset equality contradicts an existing CC disequality
        // without creating a permanent spurious CCEquality atom (critical in QF_SLIA where
        // hundreds of str.len Skolems would otherwise pollute DPLLEngine with dead length eqs!).
        if (is_cc_diseq && (!existing_ceq || engine_.is_false(existing_ceq->get_pos_lit()))) {
            std::vector<Literal> reasons;
            const uint32_t gen = next_lit_stamp();
            for (uint32_t eidx : eq.edge_indices) {
                uint32_t rtag = offset_eq_.edge(eidx).reason_tag;
                if (static_cast<size_t>(rtag) * 2 + 1 < offset_reason_lits_.size()) {
                    Literal la = offset_reason_lits_[static_cast<size_t>(rtag) * 2];
                    Literal lb = offset_reason_lits_[static_cast<size_t>(rtag) * 2 + 1];
                    if (!la.is_null() && mark_seen_lit(la, gen)) reasons.push_back(la);
                    if (!lb.is_null() && mark_seen_lit(lb, gen)) reasons.push_back(lb);
                }
            }
            if (cc_->explain_diseq(t1, t2, reasons)) {
                return cc_->make_conflict_from_reasons(reasons, taut_eq());
            }
        }
        // In quantifier-free string problems, propagate variable-to-constant implied equalities
        // (e.g. str.len(x) = 0) unconditionally, while avoiding creating brand-new
        // variable-variable CCEquality atoms between parentless numeric terms (O(N^2) str.len
        // atom explosion in QF_S/QF_SLIA). Non-string logics stay 100% untouched.
        const bool any_const = (shared_entries_[eq.term1_tag].var == nullptr) ||
                               (shared_entries_[eq.term2_tag].var == nullptr);
        if (engine_.has_strings() && !engine_.has_quantifiers() && !any_const &&
            (r1->parents.empty() || r2->parents.empty()) &&
            !is_cc_diseq && !existing_ceq) {
            continue;
        }
        CCEquality* ceq = existing_ceq ? existing_ceq : cc_->create_equality(t1, t2);
        if (!ceq || !ceq->is_undecided()) continue;
        std::vector<Literal> reasons;
        const uint32_t gen = next_lit_stamp();
        for (uint32_t eidx : eq.edge_indices) {
            uint32_t rtag = offset_eq_.edge(eidx).reason_tag;
            if (static_cast<size_t>(rtag) * 2 + 1 < offset_reason_lits_.size()) {
                Literal la = offset_reason_lits_[static_cast<size_t>(rtag) * 2];
                Literal lb = offset_reason_lits_[static_cast<size_t>(rtag) * 2 + 1];
                if (!la.is_null() && mark_seen_lit(la, gen)) reasons.push_back(la);
                if (!lb.is_null() && mark_seen_lit(lb, gen)) reasons.push_back(lb);
            }
        }
        cc_->enqueue_propagation(ceq->get_pos_lit(), std::move(reasons), taut_eq());
    }
    return nullptr;
}

Clause* LinArSolve::make_gomory_or_branch_cut(LinVar* basic_v, const TableauRow& row) {
    // Textbook Gomory Mixed-Integer (GMI) cut from a basic integer variable b with non-integral value v:
    //   b = sum_{j} a_j * x_j, where every non-basic x_j is at its lower or upper bound (or fixed).
    // Note: if any non-basic x_j is strictly between bounds, fall back to branch-and-bound.
    Rational v = basic_v->value.real();
    if (v.is_integral()) return nullptr;
    Rational f0 = v.frac();
    Rational one_minus_f0 = Rational::one().sub(f0);
    if (f0.signum() <= 0 || one_minus_f0.signum() <= 0) return nullptr;

    SMTAffineTerm cut_lhs;
    std::vector<Literal> reasons;
    reasons.reserve(row.idx.size());
    const uint32_t gen = next_lit_stamp();
    auto add_r = [&](Literal r) {
        if (!r.is_null() && mark_seen_lit(r, gen)) reasons.push_back(r);
    };

    for (size_t k = 0; k < row.idx.size(); ++k) {
        LinVar* x = vars_[row.idx[k]];
        const Rational& rc = row.coeff[k];
        ExactInfinitesimalNumber xl = x->lower.is_finite()
            ? ExactInfinitesimalNumber(x->lower.real(), Rational::value_of(x->lower.eps(), 1))
            : ExactInfinitesimalNumber();
        ExactInfinitesimalNumber xu = x->upper.is_finite()
            ? ExactInfinitesimalNumber(x->upper.real(), Rational::value_of(x->upper.eps(), 1))
            : ExactInfinitesimalNumber();
        bool at_lower = x->lower.is_finite() && x->value == xl;
        bool at_upper = x->upper.is_finite() && x->value == xu;
        if (!at_lower && !at_upper) return nullptr;
        // Strict bound on an integer var should already have been tightened to integral bound
        if (x->is_int && ((at_lower && x->lower.eps() != 0) || (at_upper && x->upper.eps() != 0))) return nullptr;

        // s_j = (x_j - l_j) >= 0 (d_j = +a_j), or s_j = (u_j - x_j) >= 0 (d_j = -a_j)
        Rational bnd = at_lower ? x->lower.real() : x->upper.real();
        Rational d = at_lower ? rc : rc.negate();
        Rational neg_d = d.negate();
        Rational coeff;
        if (x->is_int) {
            Rational fj = neg_d.frac();
            if (fj.is_zero()) {
                add_r(at_lower ? x->lower_reason : x->upper_reason);
                continue;
            }
            if (fj <= f0) {
                coeff = fj;
            } else {
                coeff = f0.mul(Rational::one().sub(fj)).div(one_minus_f0);
            }
        } else {
            if (neg_d.signum() >= 0) {
                coeff = neg_d;
            } else {
                coeff = f0.mul(d).div(one_minus_f0);
            }
        }
        if (coeff.is_zero()) continue;
        add_r(at_lower ? x->lower_reason : x->upper_reason);
        // Add coeff * s_j to cut_lhs (works for BOTH base vars AND slack vars!):
        Rational sign = at_lower ? coeff : coeff.negate();
        if (x->term) {
            cut_lhs.add(sign, x->term);
        } else {
            for (const auto& [vid, c] : x->def) {
                if (vars_[vid]->term) cut_lhs.add(sign.mul(c), vars_[vid]->term);
                else return nullptr;
            }
        }
        cut_lhs.add(sign.mul(bnd).negate());
    }
    if (cut_lhs.is_constant()) return nullptr;
    // Cut says: cut_lhs >= f0  <=>  f0 - cut_lhs <= 0
    cut_lhs.negate();
    cut_lhs.add(f0);
    // Normalize to integer coefficients only if all terms are Int; otherwise keep exact rational
    SMTAffineTerm unnorm_cut = cut_lhs;
    bool all_int = true;
    for (const auto& e : cut_lhs.summands()) {
        if (!e.key->sort()->is_int_sort()) { all_int = false; break; }
    }
    if (all_int) {
        cut_lhs.normalize_to_int();
        // Strengthen & guarantee integral constant: (sum a_j x_j + c <= 0) <=> (sum a_j x_j + ceil(c) <= 0)
        if (!cut_lhs.constant().is_integral()) {
            Rational ce = cut_lhs.constant().ceil();
            cut_lhs.add(ce.sub(cut_lhs.constant()));
        }
        // Guard against extreme GMP coefficient explosion in deep cut chains
        if (!cut_lhs.constant().is_small()) return nullptr;
        for (const auto& e : cut_lhs.summands()) {
            if (!e.value.is_small()) return nullptr;
        }
    } else {
        // Also guard Real cut coefficient sizes
        for (const auto& e : cut_lhs.summands()) {
            if (!e.value.is_small()) return nullptr;
        }
    }
    Theory& th = engine_.smt_theory();
    Sort* s = all_int ? th.int_sort() : th.real_sort();
    Sort* s2[2] = {s, s};
    Term* cut_term = th.term(th.get_function(smtlib::LEQ, s2),
                             cut_lhs.to_term(th, s), th.constant(Rational::zero(), s));
    Literal cut_lit = create_bound_lit(cut_lhs, false, all_int, cut_term);
    if (cut_lit.is_null()) return nullptr;
    if (engine_.is_true(cut_lit)) return nullptr;

    // Build native Resolute proof (:total-int + 2x :farkas) for a Gomory cut.
    const IAnnotation* ann = nullptr;
    if (engine_.is_proof_generation_enabled()) {
        auto add_var_aff = [&](SMTAffineTerm& aff, LinVar* lv, const Rational& c) -> bool {
            if (c.is_zero()) return true;
            if (lv->term) {
                if (!lv->is_int) return false;
                aff.add(c, lv->term);
                return true;
            }
            if (lv->def.empty()) return false;
            for (const auto& [vid, dc] : lv->def) {
                LinVar* dv = vars_[vid];
                if (!dv->term || !dv->is_int) return false;
                aff.add(c.mul(dc), dv->term);
            }
            return true;
        };
        SMTAffineTerm i_aff;
        bool ok = add_var_aff(i_aff, basic_v, Rational::one());
        i_aff.add(v.floor().negate());
        struct GmiTerm { Literal r; bool at_lower; Rational coeff; };
        std::vector<GmiTerm> p_terms, n_terms;
        for (size_t k = 0; ok && k < row.idx.size(); ++k) {
            LinVar* x = vars_[row.idx[k]];
            const Rational& rc = row.coeff[k];
            ExactInfinitesimalNumber xl = x->lower.is_finite()
                ? ExactInfinitesimalNumber(x->lower.real(), Rational::value_of(x->lower.eps(), 1))
                : ExactInfinitesimalNumber();
            bool at_lower = x->lower.is_finite() && x->value == xl;
            Rational bnd = at_lower ? x->lower.real() : x->upper.real();
            Rational d = at_lower ? rc : rc.negate();
            Rational neg_d = d.negate();
            Literal rk = at_lower ? x->lower_reason : x->upper_reason;
            if (x->is_int) {
                Rational mk = neg_d.floor();
                Rational fj = neg_d.frac();
                Rational alpha = (fj <= f0) ? mk : mk.add(Rational::one());
                Rational sgn = at_lower ? alpha : alpha.negate();
                if (!add_var_aff(i_aff, x, sgn)) { ok = false; break; }
                i_aff.add(sgn.mul(bnd).negate());
                if (!fj.is_zero()) {
                    if (rk.is_null()) { ok = false; break; }
                    if (fj <= f0) p_terms.push_back({rk, at_lower, fj});
                    else n_terms.push_back({rk, at_lower, Rational::one().sub(fj)});
                }
            } else {
                if (neg_d.signum() > 0) {
                    if (rk.is_null()) { ok = false; break; }
                    p_terms.push_back({rk, at_lower, neg_d});
                } else if (neg_d.signum() < 0) {
                    if (rk.is_null()) { ok = false; break; }
                    n_terms.push_back({rk, at_lower, d});
                }
            }
        }
        if (ok && !i_aff.is_constant()) {
            for (const auto& se : i_aff.summands()) {
                if (!se.value.is_integral() || !se.key->sort()->is_int_sort()) { ok = false; break; }
            }
        } else {
            ok = false;
        }
        Rational scale = Rational::one();
        if (ok && all_int) {
            if (!unnorm_cut.summands().empty() && !cut_lhs.summands().empty()) {
                const auto& fe = *unnorm_cut.summands().begin();
                if (const Rational* cv = cut_lhs.summands().find_ptr(fe.key); cv && !fe.value.is_zero()) {
                    scale = cv->div(fe.value);
                    if (scale.signum() <= 0) ok = false;
                } else {
                    ok = false;
                }
            } else {
                ok = false;
            }
        }
        if (ok) {
            Sort* int_s = th.int_sort();
            Sort* bs = th.bool_sort();
            Sort* i2[2] = {int_s, int_s};
            FunctionSymbol* le_fn = th.get_function(smtlib::LEQ, i2);
            if (le_fn) {
                Rational q = i_aff.constant().negate();
                i_aff.add(q);
                Term* i_term = i_aff.to_term(th, int_s);
                Term* t_lo = th.term(le_fn, i_term, th.constant(q, int_s));
                Term* t_hi = th.term(le_fn, th.constant(q.add(Rational::one()), int_s), i_term);
                Sort* p1[1] = {bs};
                Sort* p3[3] = {bs, bs, bs};
                FunctionSymbol* b_ax = th.get_or_create_instantiated_fun("axiom", {}, p1, bs, FunctionSymbol::INTERNAL);
                FunctionSymbol* b_res = th.get_or_create_instantiated_fun("res", {}, p3, bs, FunctionSymbol::INTERNAL);
                auto mk_ax = [&](ResoluteRule rule, const std::vector<Term*>& alits, std::string_view param = {}) -> Term* {
                    Term* ct = (alits.size() == 1) ? alits[0] : th.term(th.or_fun(), alits);
                    std::vector<Annotation> anns;
                    Annotation a;
                    a.key = th.intern_string(resolute_rule_name(rule));
                    if (!param.empty()) a.value = th.intern_string(param);
                    else a.value = std::monostate{};
                    anns.push_back(a);
                    return th.term(b_ax, th.annotated_term(anns, ct));
                };
                Term* neg_cut_t = cut_lit.negate().get_smt_formula(th);
                auto mk_branch = [&](Term* bound_t, const Rational& i_mult,
                                     const std::vector<GmiTerm>& side_terms) -> Term* {
                    std::unordered_map<Literal, Rational, LiteralHash> cmap;
                    std::vector<Literal> order;
                    for (const auto& gt : side_terms) {
                        Rational mag = scale.mul(gt.coeff).div(one_minus_f0);
                        Rational sc = la_signed_coeff(gt.r, mag, gt.at_lower);
                        if (gt.r.get_atom() && gt.r.get_atom()->kind() == AtomKind::LAEquality) {
                            auto* eq = static_cast<LAEquality*>(gt.r.get_atom());
                            if (eq->smt_scale().is_zero()) return nullptr;
                            sc = sc.div(eq->smt_scale());
                        }
                        auto [it, ins] = cmap.emplace(gt.r, sc);
                        if (ins) order.push_back(gt.r);
                        else it->second = it->second.add(sc);
                    }
                    std::vector<Term*> flits{th.term(th.not_fun(), bound_t), neg_cut_t};
                    std::string param = i_mult.to_string() + ",1";
                    for (Literal r : order) {
                        const Rational& sc = cmap[r];
                        if (sc.is_zero()) continue;
                        flits.push_back(r.negate().get_smt_formula(th));
                        param.push_back(',');
                        param += sc.to_string();
                    }
                    return mk_ax(ResoluteRule::FARKAS, flits, param);
                };
                Term* f1 = mk_branch(t_lo, scale, n_terms);
                Term* f2 = mk_branch(t_hi, scale.mul(f0).div(one_minus_f0), p_terms);
                if (f1 && f2) {
                    Term* tot = mk_ax(ResoluteRule::TOTAL_INT, {t_lo, t_hi});
                    Term* r1 = th.term(b_res, t_lo, tot, f1);
                    Term* r2 = th.term(b_res, t_hi, r1, f2);
                    ann = engine_.own_annotation<ResoluteProofAnnotation>(r2);
                }
            }
        }
        if (!ann) return nullptr; // never emit uncertified GomoryCut under proof generation
    }
    std::vector<Literal> lits{cut_lit};
    for (Literal r : reasons) lits.push_back(r.negate());
    ++num_cuts_;
    Clause* cls = engine_.add_formula_clause(std::move(lits), ann);
    return (cls && engine_.has_conflict()) ? cls : nullptr;
}

bool LinArSolve::generate_hnf_cut() {
    // "Cuts from Proofs" unimodular Hermite Normal Form cut generator with
    // connected-component decomposition (Union-Find), flat vectors (no std::map),
    // binary search, and reusable merge buffers.
    struct SparseCol {
        std::vector<uint32_t> idx; // sorted LinVar ids (current non-basics)
        std::vector<BigInt> coeff;
        void negate() {
            for (auto& c : coeff) c = -c;
        }
        bool add_mul(const SparseCol& o, const BigInt& factor, size_t max_bits,
                     std::vector<uint32_t>& ni, std::vector<BigInt>& nc) {
            if (factor.is_zero()) return true;
            ni.clear();
            nc.clear();
            size_t i = 0, j = 0;
            while (i < idx.size() && j < o.idx.size()) {
                if (idx[i] == o.idx[j]) {
                    BigInt v = coeff[i] + o.coeff[j] * factor;
                    if (!v.is_zero()) {
                        if (v.bit_length() > max_bits) return false;
                        ni.push_back(idx[i]);
                        nc.push_back(std::move(v));
                    }
                    ++i; ++j;
                } else if (idx[i] < o.idx[j]) {
                    ni.push_back(idx[i]);
                    nc.push_back(std::move(coeff[i]));
                    ++i;
                } else {
                    BigInt v = o.coeff[j] * factor;
                    if (!v.is_zero()) {
                        if (v.bit_length() > max_bits) return false;
                        ni.push_back(o.idx[j]);
                        nc.push_back(std::move(v));
                    }
                    ++j;
                }
            }
            while (i < idx.size()) { ni.push_back(idx[i]); nc.push_back(std::move(coeff[i])); ++i; }
            while (j < o.idx.size()) {
                BigInt v = o.coeff[j] * factor;
                if (!v.is_zero()) {
                    if (v.bit_length() > max_bits) return false;
                    ni.push_back(o.idx[j]);
                    nc.push_back(std::move(v));
                }
                ++j;
            }
            idx.swap(ni);
            coeff.swap(nc);
            return true;
        }
    };
    struct URow {
        std::vector<uint32_t> idx; // sorted orig LinVar ids
        std::vector<BigInt> coeff;
        bool is_int = false;
        bool tight = false;
        bool fixed = false;
        Rational curval = Rational::zero();
        Rational eps = Rational::zero();
        void negate() {
            for (auto& c : coeff) c = -c;
        }
        bool add_mul(const URow& o, const BigInt& factor, size_t max_bits,
                     std::vector<uint32_t>& ni, std::vector<BigInt>& nc) {
            if (!is_int || factor.is_zero()) return true;
            if (!o.is_int) return false;
            ni.clear();
            nc.clear();
            size_t i = 0, j = 0;
            while (i < idx.size() && j < o.idx.size()) {
                if (idx[i] == o.idx[j]) {
                    BigInt v = coeff[i] + o.coeff[j] * factor;
                    if (!v.is_zero()) {
                        if (v.bit_length() > max_bits) return false;
                        ni.push_back(idx[i]);
                        nc.push_back(std::move(v));
                    }
                    ++i; ++j;
                } else if (idx[i] < o.idx[j]) {
                    ni.push_back(idx[i]);
                    nc.push_back(std::move(coeff[i]));
                    ++i;
                } else {
                    BigInt v = o.coeff[j] * factor;
                    if (!v.is_zero()) {
                        if (v.bit_length() > max_bits) return false;
                        ni.push_back(o.idx[j]);
                        nc.push_back(std::move(v));
                    }
                    ++j;
                }
            }
            while (i < idx.size()) { ni.push_back(idx[i]); nc.push_back(std::move(coeff[i])); ++i; }
            while (j < o.idx.size()) {
                BigInt v = o.coeff[j] * factor;
                if (!v.is_zero()) {
                    if (v.bit_length() > max_bits) return false;
                    ni.push_back(o.idx[j]);
                    nc.push_back(std::move(v));
                }
                ++j;
            }
            if (ni.empty()) return false;
            idx.swap(ni);
            coeff.swap(nc);
            return true;
        }
    };

    auto exact_from_inf = [](const InfinitesimalNumber& b) {
        return ExactInfinitesimalNumber(b.real(), Rational::value_of(b.eps(), 1));
    };

    const size_t nvars = vars_.size();
    std::vector<uint32_t> orig_to_col(nvars, UINT32_MAX);
    std::vector<uint32_t> col_orig_vid;
    std::vector<std::vector<std::pair<uint32_t, BigInt>>> col_entries;
    std::vector<uint32_t> uf_parent;
    std::vector<uint8_t> col_non_int;
    std::vector<uint8_t> col_skipped;
    std::vector<uint8_t> row_tight(nvars, 0);
    std::vector<uint8_t> row_fixed(nvars, 0);

    auto uf_find = [&](uint32_t x) -> uint32_t {
        uint32_t r = x;
        while (uf_parent[r] != r) r = uf_parent[r];
        while (uf_parent[x] != r) { uint32_t p = uf_parent[x]; uf_parent[x] = r; x = p; }
        return r;
    };
    auto uf_union = [&](uint32_t a, uint32_t b) {
        uint32_t ra = uf_find(a), rb = uf_find(b);
        if (ra == rb) return;
        if (ra > rb) std::swap(ra, rb);
        uf_parent[rb] = ra;
        col_non_int[ra] |= col_non_int[rb];
        col_skipped[ra] |= col_skipped[rb];
    };
    auto get_col = [&](uint32_t orig_vid) -> uint32_t {
        uint32_t c = orig_to_col[orig_vid];
        if (c != UINT32_MAX) return c;
        c = static_cast<uint32_t>(col_orig_vid.size());
        orig_to_col[orig_vid] = c;
        col_orig_vid.push_back(orig_vid);
        col_entries.emplace_back();
        uf_parent.push_back(c);
        const LinVar* ov = vars_[orig_vid];
        uint8_t ni = (ov->is_int && (!ov->value.real().is_integral() || !ov->value.eps().is_zero())) ? 1 : 0;
        col_non_int.push_back(ni);
        col_skipped.push_back(0);
        return c;
    };

    for (LinVar* lv : vars_) {
        if (lv->is_basic) continue;
        bool has_l = lv->lower.is_finite();
        bool has_u = lv->upper.is_finite();
        bool at_l = has_l && lv->value == exact_from_inf(lv->lower);
        bool at_u = has_u && lv->value == exact_from_inf(lv->upper);
        bool negated = has_l && lv->value.compare_to(exact_from_inf(lv->lower)) <= 0;
        row_tight[lv->id] = (at_l || at_u) ? 1 : 0;
        row_fixed[lv->id] = (has_l && has_u && lv->lower == lv->upper) ? 1 : 0;
        bool lv_non_int = lv->is_int && (!lv->value.real().is_integral() || !lv->value.eps().is_zero());
        if (lv->is_slack) {
            if (lv->def.empty()) continue;
            uint32_t first_col = UINT32_MAX;
            BigInt lcm = BigInt::one();
            bool lcm_too_big = false;
            for (const auto& [vid, r] : lv->def) {
                uint32_t cidx = get_col(vid);
                if (first_col == UINT32_MAX) first_col = cidx;
                else uf_union(first_col, cidx);
                if (!lcm_too_big) {
                    lcm = BigInt::lcm(lcm, r.denominator());
                    if (lcm.bit_length() > 512) lcm_too_big = true;
                }
            }
            uint32_t root = uf_find(first_col);
            if (lv_non_int) col_non_int[root] = 1;
            if (lcm_too_big) { col_skipped[root] = 1; continue; }
            for (const auto& [vid, r] : lv->def) {
                BigInt c = r.numerator() * (lcm / r.denominator());
                if (negated) c = -c;
                if (!c.is_zero()) col_entries[orig_to_col[vid]].emplace_back(lv->id, std::move(c));
            }
        } else {
            uint32_t cidx = get_col(lv->id);
            if (lv_non_int) col_non_int[uf_find(cidx)] = 1;
            col_entries[cidx].emplace_back(lv->id, negated ? BigInt::mone() : BigInt::one());
        }
    }
    const size_t total_cols = col_orig_vid.size();
    if (total_cols == 0) return false;

    // Partition columns into connected components; only run HNF on components with non-integral vars.
    std::vector<std::vector<uint32_t>> comp_map(total_cols);
    for (uint32_t c = 0; c < total_cols; ++c) {
        uint32_t r = uf_find(c);
        if (!col_non_int[r] || col_skipped[r]) continue;
        comp_map[r].push_back(c);
    }

    constexpr size_t MAX_BITS = 1024;
    std::vector<uint32_t> tmp_idx;
    std::vector<BigInt> tmp_coeff;
    bool has_best = false;
    URow best_ur;
    size_t best_len = SIZE_MAX;
    size_t best_bits = SIZE_MAX;

    auto run_component = [&](std::vector<uint32_t>& comp_cols) {
        std::sort(comp_cols.begin(), comp_cols.end(),
                  [&](uint32_t a, uint32_t b) { return col_orig_vid[a] < col_orig_vid[b]; });
        const size_t m = comp_cols.size();
        if (m == 0) return;

        std::vector<SparseCol> cols(m);
        std::vector<URow> urows(m);
        for (size_t ci = 0; ci < m; ++ci) {
            uint32_t gc = comp_cols[ci];
            auto& entries = col_entries[gc];
            std::sort(entries.begin(), entries.end(),
                      [](const auto& a, const auto& b) { return a.first < b.first; });
            cols[ci].idx.reserve(entries.size());
            cols[ci].coeff.reserve(entries.size());
            for (auto& [rid, c] : entries) {
                cols[ci].idx.push_back(rid);
                cols[ci].coeff.push_back(std::move(c));
            }
            uint32_t orig_vid = col_orig_vid[gc];
            LinVar* ov = vars_[orig_vid];
            urows[ci].is_int = ov->is_int;
            if (ov->is_int) {
                urows[ci].idx.push_back(orig_vid);
                urows[ci].coeff.push_back(BigInt::one());
            }
        }

        auto mul_a_row = [&](uint32_t r, const BigInt& factor) -> bool {
            if (factor.is_one()) return true;
            for (size_t k = 0; k < m; ++k) {
                auto it = std::lower_bound(cols[k].idx.begin(), cols[k].idx.end(), r);
                if (it != cols[k].idx.end() && *it == r) {
                    size_t j = static_cast<size_t>(it - cols[k].idx.begin());
                    BigInt v = cols[k].coeff[j] * factor;
                    if (v.bit_length() > MAX_BITS) return false;
                    cols[k].coeff[j] = std::move(v);
                }
            }
            return true;
        };

        for (size_t nr = 0; nr < m; ++nr) {
            if (cols[nr].idx.empty()) return;
            uint32_t row = cols[nr].idx[0];
            for (size_t i = nr + 1; i < m; ++i) {
                if (cols[i].idx.empty()) return;
                if (cols[i].idx[0] < row) row = cols[i].idx[0];
            }
            bool is_tight = row_tight[row] != 0;
            bool is_fixed = row_fixed[row] != 0;

            size_t end = m;
            while (end > nr + 1) {
                while (end > nr && cols[end - 1].idx[0] != row) --end;
                if (end <= nr + 1) break;
                for (size_t i = nr; i < end; ++i) {
                    while (end > nr && cols[end - 1].idx[0] != row) --end;
                    if (i >= end) break;
                    if (cols[i].idx[0] != row) {
                        --end;
                        std::swap(cols[i], cols[end]);
                        std::swap(urows[i], urows[end]);
                        while (end > i && cols[end - 1].idx[0] != row) --end;
                        if (i >= end) break;
                    }
                    if (urows[nr].is_int) {
                        if (!urows[i].is_int || cols[i].coeff[0].abs() < cols[nr].coeff[0].abs()) {
                            std::swap(cols[i], cols[nr]);
                            std::swap(urows[i], urows[nr]);
                        }
                    }
                }
                if (cols[nr].coeff[0].is_negative()) {
                    cols[nr].negate();
                    urows[nr].negate();
                }
                BigInt coeff_nr = cols[nr].coeff[0];
                if (!urows[nr].is_int && !coeff_nr.is_one()) {
                    for (size_t j = 0; j < cols[nr].idx.size(); ++j) {
                        BigInt g = BigInt::gcd(cols[nr].coeff[j], coeff_nr);
                        BigInt fac = coeff_nr / g;
                        if (!mul_a_row(cols[nr].idx[j], fac)) return;
                        cols[nr].coeff[j] = cols[nr].coeff[j] / coeff_nr;
                    }
                    coeff_nr = BigInt::one();
                }
                if (end <= nr + 1) break;
                BigInt coeff_nr2 = coeff_nr >> 1;
                for (size_t i = nr + 1; i < end; ++i) {
                    if (cols[i].idx.empty() || cols[i].idx[0] != row) continue;
                    BigInt ci_val = cols[i].coeff[0];
                    ci_val = ci_val.is_negative() ? (ci_val - coeff_nr2) : (ci_val + coeff_nr2);
                    BigInt div = ci_val / coeff_nr;
                    if (!cols[i].add_mul(cols[nr], -div, MAX_BITS, tmp_idx, tmp_coeff)) return;
                    if (!urows[nr].add_mul(urows[i], div, MAX_BITS, tmp_idx, tmp_coeff)) return;
                    if (cols[i].idx.empty()) return;
                }
            }
            if (cols[nr].coeff[0].is_negative()) {
                cols[nr].negate();
                urows[nr].negate();
            }
            BigInt coeff_nr = cols[nr].coeff[0];
            if (coeff_nr.is_one()) {
                for (size_t i = 0; i < nr; ++i) {
                    auto it = std::lower_bound(cols[i].idx.begin(), cols[i].idx.end(), row);
                    if (it == cols[i].idx.end() || *it != row) continue;
                    size_t j = static_cast<size_t>(it - cols[i].idx.begin());
                    if (!urows[i].is_int && urows[nr].is_int) {
                        is_fixed = is_fixed && urows[i].fixed;
                        is_tight = is_tight && (cols[i].coeff[j].signum() > 0 ? urows[i].fixed : urows[i].tight);
                        continue;
                    }
                    BigInt div = cols[i].coeff[j];
                    if (!cols[i].add_mul(cols[nr], -div, MAX_BITS, tmp_idx, tmp_coeff)) return;
                    if (!urows[nr].add_mul(urows[i], div, MAX_BITS, tmp_idx, tmp_coeff)) return;
                }
            } else {
                BigInt limit_half = coeff_nr >> 1;
                BigInt limit_small = coeff_nr >> 5;
                for (size_t i = 0; i < nr; ++i) {
                    auto it = std::lower_bound(cols[i].idx.begin(), cols[i].idx.end(), row);
                    if (it == cols[i].idx.end() || *it != row) continue;
                    size_t j = static_cast<size_t>(it - cols[i].idx.begin());
                    if (!urows[i].is_int && urows[nr].is_int) {
                        is_fixed = is_fixed && urows[i].fixed;
                        is_tight = is_tight && (cols[i].coeff[j].signum() > 0 ? urows[i].fixed : urows[i].tight);
                        continue;
                    }
                    BigInt ci_val = cols[i].coeff[j];
                    BigInt quo = ci_val / coeff_nr;
                    BigInt rem = ci_val - quo * coeff_nr;
                    if (!rem.is_zero()) {
                        int adjust = 0;
                        is_fixed = is_fixed && urows[i].fixed;
                        if (rem.is_negative()) {
                            rem += coeff_nr;
                            adjust = -1;
                        }
                        const BigInt& limit = (urows[i].fixed || !is_tight || !urows[i].tight)
                            ? limit_half : limit_small;
                        if (rem >= limit) {
                            rem -= coeff_nr;
                            ++adjust;
                        }
                        if (adjust != 0) quo += BigInt(adjust);
                        if (!urows[i].tight) is_tight = false;
                        else if (rem.signum() > 0) is_tight = is_tight && urows[i].fixed;
                    }
                    if (!quo.is_zero()) {
                        if (!cols[i].add_mul(cols[nr], -quo, MAX_BITS, tmp_idx, tmp_coeff)) return;
                        if (!urows[nr].add_mul(urows[i], quo, MAX_BITS, tmp_idx, tmp_coeff)) return;
                    }
                }
            }
            urows[nr].fixed = is_fixed;
            urows[nr].tight = is_tight;
            if (urows[nr].is_int) {
                Rational cv = Rational::zero();
                Rational ep = Rational::zero();
                for (size_t j = 0; j < urows[nr].idx.size(); ++j) {
                    Rational c = Rational::value_of(urows[nr].coeff[j]);
                    const auto& vv = vars_[urows[nr].idx[j]]->value;
                    if (!vv.real().is_zero()) cv.add_mul_inplace(c, vv.real());
                    if (!vv.eps().is_zero()) ep.add_mul_inplace(c, vv.eps());
                }
                urows[nr].curval = std::move(cv);
                urows[nr].eps = std::move(ep);
            }
        }

        // Compute badness (already integral or depends on an earlier non-bad row)
        std::vector<uint8_t> is_bad(m, 0);
        for (size_t i = 0; i < m; ++i) {
            if (!urows[i].is_int || (urows[i].curval.is_integral() && urows[i].eps.is_zero())) {
                is_bad[i] = 1;
            } else {
                size_t k = i + 1;
                for (size_t j = 1; j < cols[i].idx.size(); ++j) {
                    while (k < m && !cols[k].idx.empty() && cols[k].idx[0] < cols[i].idx[j]) ++k;
                    if (k < m && !cols[k].idx.empty() && cols[k].idx[0] == cols[i].idx[j]) {
                        is_bad[k] = 1;
                    }
                }
            }
        }

        for (size_t i = 0; i < m; ++i) {
            if (is_bad[i]) continue;
            if (has_best && !urows[i].tight && best_ur.tight) continue;
            size_t len = urows[i].coeff.size();
            if (has_best && best_ur.tight == urows[i].tight && len > best_len) continue;
            size_t max_b = 0;
            for (const auto& c : urows[i].coeff) max_b = std::max(max_b, c.bit_length());
            if (has_best && best_ur.tight == urows[i].tight && len == best_len && max_b >= best_bits) continue;
            has_best = true;
            best_ur = std::move(urows[i]);
            best_len = len;
            best_bits = max_b;
        }
    };

    for (auto& comp : comp_map) {
        if (!comp.empty()) run_component(comp);
    }
    if (!has_best) return false;

    const URow& ur = best_ur;
    SMTAffineTerm cut_lhs;
    for (size_t j = 0; j < ur.idx.size(); ++j) {
        LinVar* ov = vars_[ur.idx[j]];
        if (!ov->term) return false;
        cut_lhs.add(Rational::value_of(ur.coeff[j]), ov->term);
    }
    InfinitesimalNumber fl = InfinitesimalNumber(ur.curval, ur.eps.signum()).floor();
    cut_lhs.add(fl.real().negate());
    if (cut_lhs.is_constant()) return false;

    Theory& th = engine_.smt_theory();
    Sort* s = th.int_sort();
    Sort* s2[2] = {s, s};
    Term* cut_term = th.term(th.get_function(smtlib::LEQ, s2),
                             cut_lhs.to_term(th, s), th.constant(Rational::zero(), s));
    Literal cut_lit = create_bound_lit(cut_lhs, false, true, cut_term);
    if (cut_lit.is_null() || !engine_.is_undecided(cut_lit)) return false;

    ++num_cuts_;
    engine_.add_formula_clause({cut_lit, cut_lit.negate()}, taut_em());
    suggested_lit_ = cut_lit;
    return true;
}

Clause* LinArSolve::check_integer_feasibility() {
    compute_model_delta();
    bool has_non_int = false;
    LinVar* bb_base = nullptr;
    Rational bb_base_val = Rational::zero();
    double bb_base_score = -1.0;
    bool bb_base_bounded = false;
    LinVar* bb_slack = nullptr;
    Rational bb_slack_val = Rational::zero();
    double bb_slack_score = -1.0;
    bool bb_slack_bounded = false;

    // Single pass: GCD check + collect most-fractional base/slack B&B candidates
    for (LinVar* v : vars_) {
        if (!v->is_int) continue;
        Rational val = get_var_value(v);
        if (!val.is_integral()) {
            has_non_int = true;
            if (v->is_basic) {
                if (Clause* gc = check_integer_gcd(v)) return gc;
            }
            double f = val.frac().to_double();
            double score = std::min(f, 1.0 - f);
            bool bounded = v->lower.is_finite() && v->upper.is_finite();
            LinVar*& chosen = v->is_slack ? bb_slack : bb_base;
            Rational& chosen_val = v->is_slack ? bb_slack_val : bb_base_val;
            double& chosen_score = v->is_slack ? bb_slack_score : bb_base_score;
            bool& chosen_bounded = v->is_slack ? bb_slack_bounded : bb_base_bounded;
            bool better = !chosen ||
                (score > chosen_score + 1e-12) ||
                (std::abs(score - chosen_score) <= 1e-12 && bounded && !chosen_bounded) ||
                (std::abs(score - chosen_score) <= 1e-12 && bounded == chosen_bounded &&
                 v->col_rows.size() < chosen->col_rows.size());
            if (better) {
                chosen = v;
                chosen_val = std::move(val);
                chosen_score = score;
                chosen_bounded = bounded;
            }
        }
    }
    if (!has_non_int) return nullptr;

    // 0a. Rosser linear Diophantine system check for coupled fixed integer equations
    if (Clause* dc = check_diophantine_system()) return dc;

    // 0b. Period/phase residue-class bound tightening
    if (try_period_phase_tighten()) return nullptr;

    // 1. Cuts from Proofs (unimodular HNF cuts - kills tightrhombus & cut-lemmas!)
    if (num_cuts_ < 4000 && generate_hnf_cut()) {
        return nullptr;
    }

    // 2. Gomory Mixed-Integer cut fallback on basic non-integral integer vars
    for (LinVar* v : vars_) {
        if (!v->is_int || !v->is_basic) continue;
        Rational val = get_var_value(v);
        if (!val.is_integral()) {
            if (num_cuts_ < 4000) {
                TableauRow& row = rows_[v->basic_row];
                size_t before = num_cuts_;
                if (Clause* cut_c = make_gomory_or_branch_cut(v, row)) return cut_c;
                if (num_cuts_ > before) return nullptr;
            }
        }
    }
    // 3. Fall back to most-fractional branch-and-bound on non-integral vars (base vars first!)
    for (int pass = 0; pass < 2; ++pass) {
        LinVar* chosen = (pass == 0) ? bb_base : bb_slack;
        Rational& chosen_val = (pass == 0) ? bb_base_val : bb_slack_val;
        if (chosen) {
            LinVar* v = chosen;
            Rational fl = chosen_val.floor();
            BoundConstraint* bc = get_or_create_var_bound(v, InfinitesimalNumber(fl, 0));
            if (engine_.is_undecided(bc->get_pos_lit())) {
                ++num_cuts_;
                engine_.add_formula_clause({bc->get_pos_lit(), bc->get_neg_lit()}, taut_em());
                return nullptr;
            }
            // Force re-sync if already decided but value wasn't updated
            simplex_dirty_ = true;
            if (Clause* c = solve_simplex()) return c;
            model_delta_valid_ = false;
            compute_model_delta();
            Rational v2 = get_var_value(v);
            if (!v2.is_integral()) {
                Rational fl2 = v2.floor();
                BoundConstraint* bc2 = get_or_create_var_bound(v, InfinitesimalNumber(fl2, 0));
                if (engine_.is_undecided(bc2->get_pos_lit())) {
                    ++num_cuts_;
                    engine_.add_formula_clause({bc2->get_pos_lit(), bc2->get_neg_lit()}, taut_em());
                    return nullptr;
                }
                InfinitesimalNumber lb = v->lower;
                InfinitesimalNumber ub = v->upper;
                if (v->is_basic && ((lb.is_finite() && v->value.compare_to(lb) < 0) ||
                                    (ub.is_finite() && v->value.compare_to(ub) > 0))) {
                    return make_row_conflict(rows_[v->basic_row], v->value.compare_to(lb) < 0);
                }
                engine_.add_formula_clause({bc2->get_pos_lit(), bc2->get_neg_lit()}, taut_em());
                return nullptr;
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

void LinArSolve::compute_model_delta() {
    if (model_delta_valid_) return;
    Rational delta = Rational::one();
    for (LinVar* v : vars_) {
        if (v->lower.is_finite()) {
            Rational dr = v->value.real().sub(v->lower.real());
            Rational de = Rational::value_of(v->lower.eps(), 1).sub(v->value.eps());
            if (dr.signum() > 0 && de.signum() > 0) {
                Rational cand = dr.div(de);
                if (cand < delta) delta = cand;
            }
        }
        if (v->upper.is_finite()) {
            Rational dr = v->upper.real().sub(v->value.real());
            Rational de = v->value.eps().sub(Rational::value_of(v->upper.eps(), 1));
            if (dr.signum() > 0 && de.signum() > 0) {
                Rational cand = dr.div(de);
                if (cand < delta) delta = cand;
            }
        }
    }
    for (Literal dlit : active_diseqs_) {
        LAEquality* eq = static_cast<LAEquality*>(dlit.get_atom());
        LinVar* v = eq->var();
        if (v->value.eps().is_zero()) continue;
        Rational dr = eq->value().sub(v->value.real());
        if (dr.is_zero()) continue;
        Rational cand = dr.div(v->value.eps());
        if (cand.signum() > 0 && cand < delta) delta = cand;
    }
    model_delta_ = delta.div(Rational::two());
    model_delta_valid_ = true;
}

Rational LinArSolve::get_var_value(LinVar* v) {
    if (!v) return Rational::zero();
    if (v->value.eps().is_zero()) return v->value.real();
    compute_model_delta();
    return v->value.real().add(v->value.eps().mul(model_delta_));
}

Rational LinArSolve::get_model_value(Term* t) {
    if (t->is_constant()) return t->as_const()->rational();
    auto it = base_var_map_.find(t);
    if (it != base_var_map_.end()) return get_var_value(it->second);
    SMTAffineTerm aff = SMTAffineTerm::from_term(t);
    Rational val = aff.constant();
    for (const auto& e : aff.summands()) {
        auto vit = base_var_map_.find(e.key);
        if (vit != base_var_map_.end()) {
            val = val.add(e.value.mul(get_var_value(vit->second)));
        }
    }
    return val;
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

} // namespace helix

#include "theory/linar/linar_solve.hpp"
#include "logic/smtlib_constants.hpp"
#include "theory/cclosure/cclosure.hpp"

#include <algorithm>
#include <map>
#include <cassert>
#include <cmath>
#include <map>

namespace smtinterpol {

namespace {

inline uint64_t unordered_pair_key(uint32_t a, uint32_t b) noexcept {
    if (a > b) std::swap(a, b);
    return (static_cast<uint64_t>(a) << 32) | static_cast<uint64_t>(b);
}

} // namespace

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

void LinArSolve::add_col_entry(uint32_t var_id, uint32_t row_idx) {
    auto& col = vars_[var_id]->col_rows;
#ifndef NDEBUG
    assert(std::find(col.begin(), col.end(), row_idx) == col.end());
#endif
    col.push_back(row_idx);
}

void LinArSolve::remove_col_entry(uint32_t var_id, uint32_t row_idx) {
    auto& col = vars_[var_id]->col_rows;
    for (size_t i = 0; i < col.size(); ++i) {
        if (col[i] == row_idx) {
            col[i] = col.back();
            col.pop_back();
            return;
        }
    }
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
    ExactInfinitesimalNumber val(Rational::zero(), Rational::zero());
    for (const auto& [vid, coeff] : norm_def) {
        LinVar* x = vars_[vid];
        if (!x->is_basic) {
            if (Rational* cur = row.coeffs.find_ptr(vid)) {
                Rational sum = cur->add(coeff);
                if (sum.is_zero()) row.coeffs.erase(vid);
                else *cur = sum;
            } else {
                row.coeffs.put(vid, coeff);
            }
        } else {
            // Substitute basic variable's row so invariant holds!
            const TableauRow& xrow = rows_[x->basic_row];
            for (const auto& e : xrow.coeffs) {
                Rational prod = coeff.mul(e.value);
                if (Rational* cur = row.coeffs.find_ptr(e.key)) {
                    Rational sum = cur->add(prod);
                    if (sum.is_zero()) row.coeffs.erase(e.key);
                    else *cur = sum;
                } else {
                    row.coeffs.put(e.key, prod);
                }
            }
        }
    }
    for (const auto& e : row.coeffs) {
        val.add_mul(e.value, vars_[e.key]->value);
    }
    s->value = val;
    rows_.push_back(std::move(row));
    for (const auto& e : rows_[row_idx].coeffs) {
        add_col_entry(e.key, row_idx);
    }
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
    std::vector<std::pair<uint32_t, Rational>> def;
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
    for (auto& [vid, c] : def) c = c.mul(inv);
    out_scale = g;
    // A linear combination of all-int variables with integer normalized coeffs is integral!
    bool slack_is_int = is_int && all_vars_int;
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
    std::vector<std::pair<uint32_t, Rational>> def;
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
    for (auto& [vid, c] : def) c = c.mul(inv);
    out_scale = g;
    if (def.size() == 1 && def[0].second.is_one()) {
        return vars_[def[0].first];
    }
    SlackKey key{std::move(def)};
    auto sit = slack_map_.find(key);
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
    v->bounds.push_back(raw);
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
    LAEquality* raw = eq.get();
    owned_eqs_.push_back(std::move(eq));
    all_eqs_.push_back(raw);
    eq_map_.emplace(key, raw);
    v->equalities.push_back(raw);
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
    LAEquality* raw = eq.get();
    owned_eqs_.push_back(std::move(eq));
    all_eqs_.push_back(raw);
    eq_map_.emplace(key, raw);
    v->equalities.push_back(raw);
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
        shared_entries_.push_back({cc_term, v, Rational::zero(), false, false, {}});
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
                engine_.add_formula_clause({eq->get_pos_lit()},
                    engine_.own_annotation<TautologyAnnotation>("linarShare"));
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
    for (uint32_t ridx : v->col_rows) {
        TableauRow& row = rows_[ridx];
        const Rational* coeff = row.coeffs.find_ptr(v->id);
        if (coeff) {
            vars_[row.basic_var]->value.add_mul(*coeff, diff);
        }
    }
    model_delta_valid_ = false;
}

void LinArSolve::pivot(uint32_t row_idx, uint32_t entering_id) {
    ++num_pivots_;
    TableauRow& row = rows_[row_idx];
    uint32_t leaving_id = row.basic_var;
    const Rational* a_e_ptr = row.coeffs.find_ptr(entering_id);
    assert(a_e_ptr && !a_e_ptr->is_zero());
    Rational a_e = *a_e_ptr;
    Rational inv_a_e = a_e.inverse();
    Rational neg_inv = inv_a_e.negate();

    // Update column occurrences for the old row
    for (const auto& e : row.coeffs) {
        remove_col_entry(e.key, row_idx);
    }

    // Build new row: entering = inv_a_e * leaving + sum_{j != entering} (-a_j / a_e) * j
    LinkedHashMap<uint32_t, Rational> new_coeffs;
    new_coeffs.reserve(row.coeffs.size() + 1);
    new_coeffs.put(leaving_id, inv_a_e);
    for (const auto& e : row.coeffs) {
        if (e.key == entering_id) continue;
        new_coeffs.put(e.key, e.value.mul(neg_inv));
    }
    row.basic_var = entering_id;
    row.coeffs = std::move(new_coeffs);
    for (const auto& e : row.coeffs) {
        add_col_entry(e.key, row_idx);
    }

    // Update basic/non-basic flags
    vars_[leaving_id]->is_basic = false;
    vars_[leaving_id]->basic_row = -1;
    vars_[entering_id]->is_basic = true;
    vars_[entering_id]->basic_row = static_cast<int32_t>(row_idx);

    // Substitute entering_id in all other rows containing entering_id
    std::vector<uint32_t> other_rows = vars_[entering_id]->col_rows;
    for (uint32_t oridx : other_rows) {
        if (oridx == row_idx) continue;
        TableauRow& orow = rows_[oridx];
        auto factor_opt = orow.coeffs.remove(entering_id);
        if (!factor_opt.has_value()) continue;
        Rational factor = *factor_opt;
        remove_col_entry(entering_id, oridx);

        for (const auto& e : row.coeffs) {
            Rational prod = factor.mul(e.value);
            if (Rational* cur = orow.coeffs.find_ptr(e.key)) {
                Rational sum = cur->add(prod);
                if (sum.is_zero()) {
                    orow.coeffs.erase(e.key);
                    remove_col_entry(e.key, oridx);
                } else {
                    *cur = sum;
                }
            } else {
                orow.coeffs.put(e.key, prod);
                add_col_entry(e.key, oridx);
            }
        }
    }
}

Clause* LinArSolve::make_row_conflict(const TableauRow& row, bool violated_lower) {
    // If basic variable b violated its lower bound: b < lower_b, so b >= lower_b is infeasible.
    // Since b - sum(a_j * x_j) = 0, negate for upper:
    //   violated_lower: b >= L, each a_j > 0 has x_j <= U_j, each a_j < 0 has x_j >= L_j.
    //   violated_upper: b <= U, each a_j > 0 has x_j >= L_j, each a_j < 0 has x_j <= U_j.
    LinVar* b = vars_[row.basic_var];
    auto* ann = engine_.own_annotation<LAAnnotation>("Farkas");
    std::vector<Literal> lits;
    std::unordered_set<Literal, LiteralHash> seen;
    auto add_reason = [&](Literal r, const Rational& coeff) {
        if (r.is_null()) return;
        ann->add(r, coeff);
        Literal neg = r.negate();
        if (seen.insert(neg).second) lits.push_back(neg);
    };

    if (violated_lower) {
        add_reason(b->lower_reason, Rational::one());
        for (const auto& e : row.coeffs) {
            LinVar* x = vars_[e.key];
            if (e.value.is_negative()) add_reason(x->lower_reason, e.value.abs());
            else add_reason(x->upper_reason, e.value);
        }
    } else {
        add_reason(b->upper_reason, Rational::one());
        for (const auto& e : row.coeffs) {
            LinVar* x = vars_[e.key];
            if (e.value.is_negative()) add_reason(x->upper_reason, e.value.abs());
            else add_reason(x->lower_reason, e.value);
        }
    }
    return engine_.make_theory_clause(std::move(lits), ann);
}

Clause* LinArSolve::try_soi_step(bool& out_pivoted) {
    out_pivoted = false;
    // Sum-of-Infeasibilities (SOI, KBD2013 / SOIPivoter.java) pivot step:
    //  1. Immediately report single-row conflicts if every non-basic sits at its blocking bound.
    //  2. Accumulate gradient across all out-of-bounds basic rows and pick steepest move.
    //  3. On zero-freedom plateaus, fall back to a deterministic Bland limiter (smallest vid/row).
    // Use dense gradient accumulation over variable IDs (no RB-tree allocations).
    struct OobRow { uint32_t ridx; bool lower; };
    std::vector<OobRow> oobs;
    const size_t nvars = vars_.size();
    std::vector<Rational> grad_vals(nvars);
    std::vector<uint8_t> grad_seen(nvars, 0);
    std::vector<uint32_t> grad_ids;
    for (uint32_t ri = 0; ri < static_cast<uint32_t>(rows_.size()); ++ri) {
        LinVar* b = vars_[rows_[ri].basic_var];
        bool is_lo = b->lower.is_finite() && b->value.compare_to(b->lower) < 0;
        bool is_hi = !is_lo && b->upper.is_finite() && b->value.compare_to(b->upper) > 0;
        if (!is_lo && !is_hi) continue;
        bool row_conflict = true;
        for (const auto& e : rows_[ri].coeffs) {
            LinVar* x = vars_[e.key];
            bool can_enter = false;
            if (is_lo) {
                can_enter = e.value.is_negative()
                    ? (!x->lower.is_finite() || x->value.compare_to(x->lower) > 0)
                    : (!x->upper.is_finite() || x->value.compare_to(x->upper) < 0);
            } else {
                can_enter = e.value.is_negative()
                    ? (!x->upper.is_finite() || x->value.compare_to(x->upper) < 0)
                    : (!x->lower.is_finite() || x->value.compare_to(x->lower) > 0);
            }
            if (can_enter) row_conflict = false;
            Rational contrib = is_lo ? e.value.negate() : e.value;
            if (!grad_seen[e.key]) {
                grad_seen[e.key] = 1;
                grad_ids.push_back(e.key);
                grad_vals[e.key] = std::move(contrib);
            } else {
                grad_vals[e.key] = grad_vals[e.key].add(contrib);
            }
        }
        if (row_conflict) {
            return make_row_conflict(rows_[ri], is_lo);
        }
        oobs.push_back({ri, is_lo});
    }
    if (oobs.size() < 2) return nullptr;
    std::sort(grad_ids.begin(), grad_ids.end());

    uint32_t best_col = UINT32_MAX;
    bool best_inc = false;
    Rational best_abs = Rational::zero();
    for (uint32_t vid : grad_ids) {
        const Rational& grad = grad_vals[vid];
        if (grad.is_zero()) continue;
        LinVar* x = vars_[vid];
        bool inc = grad.is_negative(); // gradient < 0 => increasing x reduces SOI
        bool can_move = inc ? (!x->upper.is_finite() || x->value.compare_to(x->upper) < 0)
                            : (!x->lower.is_finite() || x->value.compare_to(x->lower) > 0);
        if (!can_move) continue;
        Rational gabs = grad.abs();
        if (best_col == UINT32_MAX || gabs > best_abs) {
            best_col = vid;
            best_inc = inc;
            best_abs = gabs;
        }
    }
    if (best_col == UINT32_MAX) {
        // Zero-freedom plateau: pick first movable column (deterministic Bland limiter)
        for (uint32_t vid : grad_ids) {
            const Rational& grad = grad_vals[vid];
            if (grad.is_zero()) continue;
            LinVar* x = vars_[vid];
            bool inc = grad.is_negative();
            bool can_move = inc ? (!x->upper.is_finite() || x->value.compare_to(x->upper) < 0)
                                : (!x->lower.is_finite() || x->value.compare_to(x->lower) > 0);
            if (can_move) { best_col = vid; best_inc = inc; break; }
        }
        if (best_col == UINT32_MAX) return nullptr;
    }

    // Pick the OOB row fixed soonest by moving best_col in direction best_inc.
    ExactInfinitesimalNumber zero_ex;
    uint32_t best_ridx = UINT32_MAX;
    ExactInfinitesimalNumber best_step;
    ExactInfinitesimalNumber best_target;
    for (const auto& ob : oobs) {
        const Rational* cp = rows_[ob.ridx].coeffs.find_ptr(best_col);
        if (!cp || cp->is_zero()) continue;
        bool moves_right = (cp->signum() > 0) == best_inc;
        if (moves_right != ob.lower) continue;
        LinVar* bv = vars_[rows_[ob.ridx].basic_var];
        InfinitesimalNumber tb = ob.lower ? bv->lower : bv->upper;
        ExactInfinitesimalNumber tex(tb.real(), Rational::value_of(tb.eps(), 1));
        ExactInfinitesimalNumber delta = tex.sub(bv->value).mul(cp->inverse());
        ExactInfinitesimalNumber mag = best_inc ? delta : delta.mul(Rational::mone());
        if (mag.compare_to(zero_ex) <= 0) continue;
        if (best_ridx == UINT32_MAX || mag.compare_to(best_step) < 0 ||
            (mag.compare_to(best_step) == 0 && rows_[ob.ridx].basic_var < rows_[best_ridx].basic_var)) {
            best_ridx = ob.ridx;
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
    pivot(best_ridx, best_col);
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

        // Find violated basic variable
        LinVar* viol = nullptr;
        bool viol_lower = false;
        for (size_t i = 0; i < rows_.size(); ++i) {
            LinVar* b = vars_[rows_[i].basic_var];
            if (b->lower.is_finite() && b->value.compare_to(b->lower) < 0) {
                viol = b; viol_lower = true;
                break;
            }
            if (b->upper.is_finite() && b->value.compare_to(b->upper) > 0) {
                viol = b; viol_lower = false;
                break;
            }
        }
        if (!viol) {
            simplex_dirty_ = false;
            return nullptr;
        }

        TableauRow& row = rows_[viol->basic_row];
        // Find suitable non-basic entering variable
        uint32_t entering = UINT32_MAX;
        for (const auto& e : row.coeffs) {
            LinVar* x = vars_[e.key];
            bool can_enter = false;
            if (viol_lower) {
                // Need to increase viol: if coeff > 0, can increase x; if coeff < 0, can decrease x
                if (e.value.is_negative()) {
                    can_enter = !x->lower.is_finite() || x->value.compare_to(x->lower) > 0;
                } else {
                    can_enter = !x->upper.is_finite() || x->value.compare_to(x->upper) < 0;
                }
            } else {
                // Need to decrease viol: if coeff > 0, can decrease x; if coeff < 0, can increase x
                if (e.value.is_negative()) {
                    can_enter = !x->upper.is_finite() || x->value.compare_to(x->upper) < 0;
                } else {
                    can_enter = !x->lower.is_finite() || x->value.compare_to(x->lower) > 0;
                }
            }
            if (can_enter) {
                if (use_bland) {
                    if (entering == UINT32_MAX || e.key < entering) entering = e.key;
                } else {
                    entering = e.key;
                    break;
                }
            }
        }

        if (entering == UINT32_MAX) {
            return make_row_conflict(row, viol_lower);
        }

        // Compute target value for viol (exact bound)
        InfinitesimalNumber target_b = viol_lower ? viol->lower : viol->upper;
        ExactInfinitesimalNumber target_exact(target_b.real(), Rational::value_of(target_b.eps(), 1));
        ExactInfinitesimalNumber b_diff = target_exact.sub(viol->value);
        const Rational& a_e = *row.coeffs.find_ptr(entering);
        ExactInfinitesimalNumber e_delta = b_diff.mul(a_e.inverse());
        ExactInfinitesimalNumber new_e_val = vars_[entering]->value.add(e_delta);

        // Perform pivot & update values
        uint32_t ridx = static_cast<uint32_t>(viol->basic_row);
        pivot(ridx, entering);
        // After pivot, old basic (viol) is now non-basic; update it to target_exact
        update_nonbasic_value(viol, target_exact);
        (void)new_e_val;
    }
}

Clause* LinArSolve::assert_lower(LinVar* v, const InfinitesimalNumber& bound, Literal reason, bool strict) {
    InfinitesimalNumber nb = v->is_int ? bound.ceil() : bound;
    if (v->upper.is_finite() && nb > v->upper) {
        auto* ann = engine_.own_annotation<LAAnnotation>("Bounds");
        std::vector<Literal> lits;
        if (!reason.is_null()) { ann->add(reason, Rational::one()); lits.push_back(reason.negate()); }
        if (!v->upper_reason.is_null() && v->upper_reason != reason) {
            ann->add(v->upper_reason, Rational::one());
            lits.push_back(v->upper_reason.negate());
        }
        return engine_.make_theory_clause(std::move(lits), ann);
    }
    if (!v->lower.is_finite() || nb > v->lower) {
        bound_undo_.push_back({v->id, true, v->lower, v->lower_reason, v->lower_is_strict});
        v->lower = nb;
        v->lower_reason = reason;
        v->lower_is_strict = strict;
        if (!v->is_basic && v->value.compare_to(nb) < 0) {
            ExactInfinitesimalNumber nv(nb.real(), Rational::value_of(nb.eps(), 1));
            update_nonbasic_value(v, nv);
        }
        simplex_dirty_ = true;
        propagate_bounds_for_var(v);
    }
    return nullptr;
}

Clause* LinArSolve::assert_upper(LinVar* v, const InfinitesimalNumber& bound, Literal reason, bool strict) {
    InfinitesimalNumber nb = v->is_int ? bound.floor() : bound;
    if (v->lower.is_finite() && nb < v->lower) {
        auto* ann = engine_.own_annotation<LAAnnotation>("Bounds");
        std::vector<Literal> lits;
        if (!reason.is_null()) { ann->add(reason, Rational::one()); lits.push_back(reason.negate()); }
        if (!v->lower_reason.is_null() && v->lower_reason != reason) {
            ann->add(v->lower_reason, Rational::one());
            lits.push_back(v->lower_reason.negate());
        }
        return engine_.make_theory_clause(std::move(lits), ann);
    }
    if (!v->upper.is_finite() || nb < v->upper) {
        bound_undo_.push_back({v->id, false, v->upper, v->upper_reason, v->upper_is_strict});
        v->upper = nb;
        v->upper_reason = reason;
        v->upper_is_strict = strict;
        if (!v->is_basic && v->value.compare_to(nb) > 0) {
            ExactInfinitesimalNumber nv(nb.real(), Rational::value_of(nb.eps(), 1));
            update_nonbasic_value(v, nv);
        }
        simplex_dirty_ = true;
        propagate_bounds_for_var(v);
    }
    return nullptr;
}

void LinArSolve::propagate_bounds_for_var(LinVar* v) {
    // Cheap direct bound propagation:
    //   if v <= upper and bc.bound >= upper => bc is TRUE
    //   if v >= lower and bc.bound < lower  => bc is FALSE
    for (BoundConstraint* bc : v->bounds) {
        if (!bc->is_undecided()) continue;
        if (v->upper.is_finite() && v->upper <= bc->bound()) {
            std::vector<Literal> rs;
            if (!v->upper_reason.is_null()) rs.push_back(v->upper_reason);
            prop_queue_.push_back({bc->get_pos_lit(), std::move(rs),
                engine_.own_annotation<LAAnnotation>("BoundProp")});
        } else if (v->lower.is_finite() && v->lower > bc->bound()) {
            std::vector<Literal> rs;
            if (!v->lower_reason.is_null()) rs.push_back(v->lower_reason);
            prop_queue_.push_back({bc->get_neg_lit(), std::move(rs),
                engine_.own_annotation<LAAnnotation>("BoundProp")});
        }
    }
    // Equalities: if lower == upper == val => eq is TRUE; if val < lower or val > upper => eq is FALSE
    for (LAEquality* eq : v->equalities) {
        if (!eq->is_undecided()) continue;
        InfinitesimalNumber ev(eq->value(), 0);
        if (v->lower.is_finite() && v->upper.is_finite() && v->lower == ev && v->upper == ev) {
            std::vector<Literal> rs;
            if (!v->lower_reason.is_null()) rs.push_back(v->lower_reason);
            if (!v->upper_reason.is_null() && v->upper_reason != v->lower_reason) rs.push_back(v->upper_reason);
            prop_queue_.push_back({eq->get_pos_lit(), std::move(rs),
                engine_.own_annotation<LAAnnotation>("EqProp")});
        } else if (v->lower.is_finite() && ev < v->lower) {
            std::vector<Literal> rs;
            if (!v->lower_reason.is_null()) rs.push_back(v->lower_reason);
            prop_queue_.push_back({eq->get_neg_lit(), std::move(rs),
                engine_.own_annotation<LAAnnotation>("EqProp")});
        } else if (v->upper.is_finite() && ev > v->upper) {
            std::vector<Literal> rs;
            if (!v->upper_reason.is_null()) rs.push_back(v->upper_reason);
            prop_queue_.push_back({eq->get_neg_lit(), std::move(rs),
                engine_.own_annotation<LAAnnotation>("EqProp")});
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
    literal_marks_.push_back({bound_undo_.size()});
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
        }
    }
    return nullptr;
}

void LinArSolve::backtrack_literal(Literal) {
    if (literal_marks_.empty()) return;
    size_t mark = literal_marks_.back().bound_undo_pos;
    literal_marks_.pop_back();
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
        } else {
            v->upper = u.old_bound;
            v->upper_reason = u.old_reason;
            v->upper_is_strict = u.old_strict;
        }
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
        } else {
            v->upper = u.old_bound;
            v->upper_reason = u.old_reason;
            v->upper_is_strict = u.old_strict;
        }
    }
    literal_marks_.clear();
    active_diseqs_.clear();
    literal_diseq_marks_.clear();
    // Reset all values to 0 safely
    for (LinVar* v : vars_) {
        v->value = ExactInfinitesimalNumber(Rational::zero(), Rational::zero());
    }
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
    lits.push_back(lit);
    std::unordered_set<Literal, LiteralHash> seen{lit};
    for (Literal r : reasons) {
        if (!r.is_null()) {
            Literal neg = r.negate();
            if (seen.insert(neg).second) lits.push_back(neg);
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
                auto* ann = engine_.own_annotation<LAAnnotation>("DiseqConflict");
                std::vector<Literal> lits{dlit.negate()};
                ann->add(dlit, Rational::one());
                if (!v->lower_reason.is_null() && v->lower_reason != dlit.negate()) {
                    ann->add(v->lower_reason, Rational::one());
                    lits.push_back(v->lower_reason.negate());
                }
                if (!v->upper_reason.is_null() && v->upper_reason != v->lower_reason && v->upper_reason != dlit.negate()) {
                    ann->add(v->upper_reason, Rational::one());
                    lits.push_back(v->upper_reason.negate());
                }
                return engine_.make_theory_clause(std::move(lits), ann);
            }
            // For an Int variable and a non-integral target (e.g. 4*x = 1 normalized to x = 1/4),
            // emitting (v <= floor(val-1)) | (v > floor(val)) leaves an unsound gap at floor(val)!
            if (v->is_int && !eq->value().is_integral()) {
                continue;
            }
            // Otherwise emit trichotomy split: (v = val) | (v < val) | (v > val)
            if (diseq_split_seen_.insert(eq->index_in_engine).second || true) {
                InfinitesimalNumber lt_bound = v->is_int
                    ? InfinitesimalNumber(eq->value().sub(Rational::one()), 0)
                    : InfinitesimalNumber(eq->value(), -1);
                InfinitesimalNumber le_bound(eq->value(), 0);
                BoundConstraint* lt_bc = get_or_create_var_bound(v, lt_bound);
                BoundConstraint* le_bc = get_or_create_var_bound(v, le_bound);
                // (v = val) | (v < val) | (v > val)
                if (engine_.is_undecided(lt_bc->get_pos_lit()) || engine_.is_undecided(le_bc->get_neg_lit())) {
                    auto* ann = engine_.own_annotation<LAAnnotation>("Trichotomy");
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
    if (v->lower != v->upper || !v->lower.is_finite() || !v->lower.is_integral()) return nullptr;
    // If all non-basic variables are integral and coefficients have GCD g not dividing residual, unsat!
    // (Simplified check for fixed integral rows.)
    Rational const_term = v->lower.real();
    Rational g = Rational::zero();
    for (const auto& e : row.coeffs) {
        LinVar* x = vars_[e.key];
        if (!x->is_int) return nullptr;
        if (x->lower.is_finite() && x->lower == x->upper && x->lower.is_integral()) {
            const_term = const_term.sub(e.value.mul(x->lower.real()));
        } else {
            g = g.gcd(e.value);
        }
    }
    if (!g.is_zero() && !const_term.div(g).is_integral()) {
        return make_row_conflict(row, false);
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
    std::unordered_set<Literal, LiteralHash> seen_r;
    auto add_r = [&](Literal r) {
        if (!r.is_null() && seen_r.insert(r).second) reasons.push_back(r);
    };

    for (const auto& e : row.coeffs) {
        LinVar* x = vars_[e.key];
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
        Rational d = at_lower ? e.value : e.value.negate();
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

    std::vector<Literal> lits{cut_lit};
    for (Literal r : reasons) lits.push_back(r.negate());
    ++num_cuts_;
    auto* ann = engine_.own_annotation<LAAnnotation>("GomoryCut");
    Clause* cls = engine_.add_formula_clause(std::move(lits), ann);
    return (cls && engine_.has_conflict()) ? cls : nullptr;
}

bool LinArSolve::generate_hnf_cut() {
    // Port of SMTInterpol's CutCreator ("Cuts from Proofs" unimodular Hermite Normal Form)
    // Generates a single unimodular cut/branch literal (sum c_i x_i <= floor(val))
    // which solves tightrhombus and cut-lemmas in milliseconds.
    struct SparseCol {
        std::vector<uint32_t> idx; // sorted LinVar ids (current non-basics)
        std::vector<BigInt> coeff;
        void negate() {
            for (auto& c : coeff) c = -c;
        }
        bool add_mul(const SparseCol& o, const BigInt& factor, size_t max_bits) {
            if (factor.is_zero()) return true;
            std::vector<uint32_t> ni;
            std::vector<BigInt> nc;
            ni.reserve(idx.size() + o.idx.size());
            nc.reserve(idx.size() + o.idx.size());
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
            idx = std::move(ni);
            coeff = std::move(nc);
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
        bool add_mul(const URow& o, const BigInt& factor, size_t max_bits) {
            if (!is_int || factor.is_zero()) return true;
            if (!o.is_int) return false;
            std::vector<uint32_t> ni;
            std::vector<BigInt> nc;
            ni.reserve(idx.size() + o.idx.size());
            nc.reserve(idx.size() + o.idx.size());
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
            idx = std::move(ni);
            coeff = std::move(nc);
            return true;
        }
    };

    auto exact_from_inf = [](const InfinitesimalNumber& b) {
        return ExactInfinitesimalNumber(b.real(), Rational::value_of(b.eps(), 1));
    };

    // Build A (columns = initial non-basic vars, rows = current non-basic vars)
    std::map<uint32_t, std::vector<std::pair<uint32_t, BigInt>>> colmap;
    std::vector<uint8_t> row_tight(vars_.size(), 0);
    std::vector<uint8_t> row_fixed(vars_.size(), 0);
    for (LinVar* lv : vars_) {
        if (lv->is_basic) continue;
        bool has_l = lv->lower.is_finite();
        bool has_u = lv->upper.is_finite();
        bool at_l = has_l && lv->value == exact_from_inf(lv->lower);
        bool at_u = has_u && lv->value == exact_from_inf(lv->upper);
        bool negated = has_l && lv->value.compare_to(exact_from_inf(lv->lower)) <= 0;
        row_tight[lv->id] = (at_l || at_u) ? 1 : 0;
        row_fixed[lv->id] = (has_l && has_u && lv->lower == lv->upper) ? 1 : 0;
        if (lv->is_slack) {
            BigInt lcm = BigInt::one();
            for (const auto& [vid, r] : lv->def) {
                lcm = BigInt::lcm(lcm, r.denominator());
                if (lcm.bit_length() > 512) return false;
            }
            for (const auto& [vid, r] : lv->def) {
                BigInt c = r.numerator() * (lcm / r.denominator());
                if (negated) c = -c;
                if (!c.is_zero()) colmap[vid].emplace_back(lv->id, std::move(c));
            }
        } else {
            colmap[lv->id].emplace_back(lv->id, negated ? BigInt::mone() : BigInt::one());
        }
    }
    size_t m = colmap.size();
    if (m == 0) return false;

    std::vector<SparseCol> cols(m);
    std::vector<URow> urows(m);
    size_t ci = 0;
    for (auto& [orig_vid, entries] : colmap) {
        std::sort(entries.begin(), entries.end(),
                  [](const auto& a, const auto& b) { return a.first < b.first; });
        cols[ci].idx.reserve(entries.size());
        cols[ci].coeff.reserve(entries.size());
        for (auto& [rid, c] : entries) {
            cols[ci].idx.push_back(rid);
            cols[ci].coeff.push_back(std::move(c));
        }
        LinVar* ov = vars_[orig_vid];
        urows[ci].is_int = ov->is_int;
        if (ov->is_int) {
            urows[ci].idx.push_back(orig_vid);
            urows[ci].coeff.push_back(BigInt::one());
        }
        ++ci;
    }

    constexpr size_t MAX_BITS = 1024;
    auto mul_a_row = [&](uint32_t r, const BigInt& factor) -> bool {
        if (factor.is_one()) return true;
        for (size_t k = 0; k < m; ++k) {
            for (size_t j = 0; j < cols[k].idx.size(); ++j) {
                if (cols[k].idx[j] == r) {
                    BigInt v = cols[k].coeff[j] * factor;
                    if (v.bit_length() > MAX_BITS) return false;
                    cols[k].coeff[j] = std::move(v);
                    break;
                }
                if (cols[k].idx[j] > r) break;
            }
        }
        return true;
    };

    for (size_t nr = 0; nr < m; ++nr) {
        if (cols[nr].idx.empty()) return false;
        uint32_t row = cols[nr].idx[0];
        for (size_t i = nr + 1; i < m; ++i) {
            if (cols[i].idx.empty()) return false;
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
                    if (!mul_a_row(cols[nr].idx[j], fac)) return false;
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
                if (!cols[i].add_mul(cols[nr], -div, MAX_BITS)) return false;
                if (!urows[nr].add_mul(urows[i], div, MAX_BITS)) return false;
                if (cols[i].idx.empty()) return false;
            }
        }
        if (cols[nr].coeff[0].is_negative()) {
            cols[nr].negate();
            urows[nr].negate();
        }
        BigInt coeff_nr = cols[nr].coeff[0];
        if (coeff_nr.is_one()) {
            for (size_t i = 0; i < nr; ++i) {
                size_t j = 0;
                while (j < cols[i].idx.size() && cols[i].idx[j] < row) ++j;
                if (j == cols[i].idx.size() || cols[i].idx[j] != row) continue;
                if (!urows[i].is_int && urows[nr].is_int) {
                    is_fixed = is_fixed && urows[i].fixed;
                    is_tight = is_tight && (cols[i].coeff[j].signum() > 0 ? urows[i].fixed : urows[i].tight);
                    continue;
                }
                BigInt div = cols[i].coeff[j];
                if (!cols[i].add_mul(cols[nr], -div, MAX_BITS)) return false;
                if (!urows[nr].add_mul(urows[i], div, MAX_BITS)) return false;
            }
        } else {
            BigInt limit_half = coeff_nr >> 1;
            BigInt limit_small = coeff_nr >> 5;
            for (size_t i = 0; i < nr; ++i) {
                size_t j = 0;
                while (j < cols[i].idx.size() && cols[i].idx[j] < row) ++j;
                if (j == cols[i].idx.size() || cols[i].idx[j] != row) continue;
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
                    if (!cols[i].add_mul(cols[nr], -quo, MAX_BITS)) return false;
                    if (!urows[nr].add_mul(urows[i], quo, MAX_BITS)) return false;
                }
            }
        }
        urows[nr].fixed = is_fixed;
        urows[nr].tight = is_tight;
        if (urows[nr].is_int) {
            Rational cv = Rational::zero();
            Rational ep = Rational::zero();
            for (size_t j = 0; j < urows[nr].idx.size(); ++j) {
                Rational c = Rational::value_of(urows[nr].coeff[j], BigInt::one());
                const auto& vv = vars_[urows[nr].idx[j]]->value;
                cv = cv.add(c.mul(vv.real()));
                ep = ep.add(c.mul(vv.eps()));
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

    int best = -1;
    size_t best_len = SIZE_MAX;
    size_t best_bits = SIZE_MAX;
    for (size_t i = 0; i < m; ++i) {
        if (is_bad[i]) continue;
        if (best >= 0 && !urows[i].tight && urows[best].tight) continue;
        size_t len = urows[i].coeff.size();
        if (best >= 0 && urows[best].tight == urows[i].tight && len > best_len) continue;
        size_t max_b = 0;
        for (const auto& c : urows[i].coeff) max_b = std::max(max_b, c.bit_length());
        if (best >= 0 && urows[best].tight == urows[i].tight && len == best_len && max_b >= best_bits) continue;
        best = static_cast<int>(i);
        best_len = len;
        best_bits = max_b;
    }
    if (best < 0) return false;

    const URow& ur = urows[best];
    SMTAffineTerm cut_lhs;
    for (size_t j = 0; j < ur.idx.size(); ++j) {
        LinVar* ov = vars_[ur.idx[j]];
        if (!ov->term) return false;
        cut_lhs.add(Rational::value_of(ur.coeff[j], BigInt::one()), ov->term);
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
    auto* ann = engine_.own_annotation<LAAnnotation>(ur.tight ? "HNFCut" : "HNFBranch");
    engine_.add_formula_clause({cut_lit, cut_lit.negate()}, ann);
    suggested_lit_ = cut_lit;
    return true;
}

Clause* LinArSolve::check_integer_feasibility() {
    compute_model_delta();
    bool has_non_int = false;
    for (LinVar* v : vars_) {
        if (!v->is_int) continue;
        Rational val = get_var_value(v);
        if (!val.is_integral()) {
            has_non_int = true;
            if (v->is_basic) {
                if (Clause* gc = check_integer_gcd(v)) return gc;
            }
        }
    }
    if (!has_non_int) return nullptr;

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
    // 2. Fall back to branch-and-bound on non-integral vars (base vars first!)
    for (int pass = 0; pass < 2; ++pass) {
        for (LinVar* v : vars_) {
            if (!v->is_int) continue;
            if ((pass == 0) == v->is_slack) continue;
            Rational val = get_var_value(v);
            if (!val.is_integral()) {
                if (v->is_basic) {
                    if (Clause* gc = check_integer_gcd(v)) return gc;
                }
                Rational fl = val.floor();
                BoundConstraint* bc = get_or_create_var_bound(v, InfinitesimalNumber(fl, 0));
                if (engine_.is_undecided(bc->get_pos_lit())) {
                    ++num_cuts_;
                    auto* ann = engine_.own_annotation<LAAnnotation>("BranchCut");
                    engine_.add_formula_clause({bc->get_pos_lit(), bc->get_neg_lit()}, ann);
                    return nullptr;
                }
                // Force re-sync if already decided but value wasn't updated
                simplex_dirty_ = true;
                if (Clause* c = solve_simplex()) return c;
                model_delta_valid_ = false;
                compute_model_delta();
                Rational v2 = get_var_value(v);
                if (!v2.is_integral()) {
                    // Split directly around v2
                    Rational fl2 = v2.floor();
                    BoundConstraint* bc2 = get_or_create_var_bound(v, InfinitesimalNumber(fl2, 0));
                    if (engine_.is_undecided(bc2->get_pos_lit())) {
                        ++num_cuts_;
                        auto* ann = engine_.own_annotation<LAAnnotation>("BranchCut");
                        engine_.add_formula_clause({bc2->get_pos_lit(), bc2->get_neg_lit()}, ann);
                        return nullptr;
                    }
                    // Assert the violated side explicitly as a conflict explanation
                    InfinitesimalNumber lb = v->lower;
                    InfinitesimalNumber ub = v->upper;
                    if (v->is_basic && ((lb.is_finite() && v->value.compare_to(lb) < 0) ||
                                        (ub.is_finite() && v->value.compare_to(ub) > 0))) {
                        return make_row_conflict(rows_[v->basic_row], v->value.compare_to(lb) < 0);
                    }
                    // Emit bound-consistency lemma (NEVER return a non-conflict lemma from final_check!)
                    auto* ann = engine_.own_annotation<LAAnnotation>("BranchCut");
                    engine_.add_formula_clause({bc2->get_pos_lit(), bc2->get_neg_lit()}, ann);
                    return nullptr;
                }
            }
        }
    }
    return nullptr;
}

void LinArSolve::mutate_shared_collisions(const std::vector<size_t>& active) {
    // Model-value mutation (modeled after SMTInterpol's LinArSolve.mutate()):
    // Perturb non-basic variables involved in shared-term value collisions so unrelated
    // unconstrained terms do not all sit at 0 and flood Pass 2b with spurious MBTC splits.
    if (active.size() < 2) return;
    struct RatHash {
        size_t operator()(const Rational& r) const noexcept { return r.hash_code(); }
    };
    std::unordered_map<Rational, CCTerm*, RatHash> first_rep;
    std::unordered_map<Rational, uint32_t, RatHash> val_counts;
    first_rep.reserve(active.size());
    val_counts.reserve(active.size());
    std::vector<uint8_t> is_colliding(vars_.size(), 0);
    std::vector<uint8_t> is_shared_var(vars_.size(), 0);
    bool any_collision = false;
    for (size_t idx : active) {
        const auto& e = shared_entries_[idx];
        Rational val = e.var ? get_var_value(e.var) : e.offset;
        ++val_counts[val];
        if (e.var) is_shared_var[e.var->id] = 1;
        auto [it, inserted] = first_rep.emplace(val, e.cc_term->rep());
        if (!inserted && it->second != e.cc_term->rep()) {
            any_collision = true;
            if (e.var) is_colliding[e.var->id] = 1;
        }
    }
    if (!any_collision) return;
    // Mark all entries sitting on colliding values (not just the 2nd+ entry)
    for (size_t idx : active) {
        const auto& e = shared_entries_[idx];
        if (!e.var) continue;
        Rational val = get_var_value(e.var);
        if (val_counts[val] >= 2) is_colliding[e.var->id] = 1;
    }

    size_t tried = 0;
    constexpr size_t kMaxVars = 1024;
    for (LinVar* v : vars_) {
        if (tried >= kMaxVars) break;
        if (v->is_basic || !v->value.eps().is_zero()) continue;
        bool touches_colliding = is_colliding[v->id] != 0;
        if (!touches_colliding) {
            for (uint32_t ridx : v->col_rows) {
                if (is_colliding[rows_[ridx].basic_var]) { touches_colliding = true; break; }
            }
        }
        if (!touches_colliding) continue;
        // Skip if v or any affected basic row carries an infinitesimal component or strict bound.
        if ((v->lower.is_finite() && v->lower.eps() != 0) ||
            (v->upper.is_finite() && v->upper.eps() != 0)) {
            continue;
        }
        struct Aff { LinVar* w; Rational coeff; };
        std::vector<Aff> aff{{v, Rational::one()}};
        bool skip = false;
        bool any_int = v->is_int;
        BigInt step_den = BigInt::one();
        for (uint32_t ridx : v->col_rows) {
            const Rational* cp = rows_[ridx].coeffs.find_ptr(v->id);
            if (!cp || cp->is_zero()) continue;
            LinVar* b = vars_[rows_[ridx].basic_var];
            if (!b->value.eps().is_zero() ||
                (b->lower.is_finite() && b->lower.eps() != 0) ||
                (b->upper.is_finite() && b->upper.eps() != 0)) {
                skip = true;
                break;
            }
            if (b->is_int) {
                any_int = true;
                step_den = BigInt::lcm(step_den, cp->denominator());
                if (step_den.bit_length() > 32) { skip = true; break; }
            }
            aff.push_back({b, *cp});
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
        std::vector<Rational> forbid;
        for (const auto& [w, c] : aff) {
            for (LAEquality* eq : w->equalities) {
                if (engine_.is_false(eq->get_pos_lit())) {
                    forbid.push_back(eq->value().sub(w->value.real()).div(c));
                }
            }
        }
        auto is_valid_delta = [&](const Rational& d, int& out_delta_score) -> bool {
            if (d.is_zero()) return false;
            if (has_lo && d < lo_d) return false;
            if (has_hi && d > hi_d) return false;
            for (const Rational& f : forbid) if (d == f) return false;
            int score = 0;
            for (const auto& [w, c] : aff) {
                if (!is_shared_var[w->id]) continue;
                Rational old_v = w->value.real();
                Rational new_v = old_v.add(c.mul(d));
                int old_c = val_counts.count(old_v) ? static_cast<int>(val_counts[old_v]) : 0;
                int new_c = val_counts.count(new_v) ? static_cast<int>(val_counts[new_v]) : 0;
                if (old_c >= 2) --score;
                if (new_c >= 1) ++score;
            }
            out_delta_score = score;
            return score < 0;
        };

        Rational step = Rational::value_of(step_den, BigInt::one());
        Rational chosen;
        bool found = false;
        int best_score = 0;
        for (int k = 1; k <= 256; ++k) {
            for (int sgn : {1, -1}) {
                Rational d = step.mul(Rational::value_of(k * sgn, 1));
                int sc = 0;
                if (is_valid_delta(d, sc) && sc < best_score) {
                    best_score = sc;
                    chosen = d;
                    found = true;
                    break;
                }
            }
            if (found) break;
        }
        if (!found && !any_int && has_lo && has_hi) {
            Rational mid = lo_d.add(hi_d).div(Rational::two());
            int sc = 0;
            if (is_valid_delta(mid, sc)) { chosen = mid; found = true; }
        }
        if (!found) continue;

        for (const auto& [w, c] : aff) {
            if (!is_shared_var[w->id]) continue;
            auto it = val_counts.find(w->value.real());
            if (it != val_counts.end() && it->second > 0) --it->second;
        }
        update_nonbasic_value(v, ExactInfinitesimalNumber(v->value.real().add(chosen), Rational::zero()));
        for (const auto& [w, c] : aff) {
            if (!is_shared_var[w->id]) continue;
            uint32_t& cnt = val_counts[w->value.real()];
            ++cnt;
            is_colliding[w->id] = (cnt >= 2) ? 1 : 0;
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
    // (catches unconstrained offset contradictions like `(car u) = (+ (car u) 1)` or `i = (+ i 1)`
    // with zero SMTAffineTerm / RB-tree allocation).
    {
        std::vector<std::pair<uint32_t, size_t>> all_by_rep;
        all_by_rep.reserve(shared_entries_.size());
        for (size_t i = 0; i < shared_entries_.size(); ++i) {
            all_by_rep.emplace_back(shared_entries_[i].cc_term->rep()->id(), i);
        }
        std::sort(all_by_rep.begin(), all_by_rep.end());
        for (size_t s = 0; s < all_by_rep.size(); ) {
            uint32_t rep = all_by_rep[s].first;
            size_t e = s + 1;
            while (e < all_by_rep.size() && all_by_rep[e].first == rep) ++e;
            if (e - s >= 2) {
                for (size_t gi = s; gi < e; ++gi) {
                    for (size_t gj = gi + 1; gj < e; ++gj) {
                        const auto& a = shared_entries_[all_by_rep[gi].second];
                        const auto& b = shared_entries_[all_by_rep[gj].second];
                        if (!a.cc_term->sort()->equals_sort(b.cc_term->sort())) continue;
                        bool const_nonzero = false;
                        CCTerm* extra_ba = nullptr;
                        CCTerm* extra_bb = nullptr;
                        Rational aff_diff;
                        if (a.var == b.var) {
                            const_nonzero = (a.offset != b.offset);
                        } else if (!(a.cc_term->affine_base == a.cc_term && b.cc_term->affine_base == b.cc_term) &&
                                   cc_->are_affine_equal(a.cc_term, b.cc_term, aff_diff) &&
                                   !aff_diff.is_zero()) {
                            const_nonzero = true;
                            CCTerm* ba = a.cc_term->affine_base ? a.cc_term->affine_base : a.cc_term;
                            CCTerm* bb = b.cc_term->affine_base ? b.cc_term->affine_base : b.cc_term;
                            if (ba != bb && ba->rep() == bb->rep()) {
                                extra_ba = ba;
                                extra_bb = bb;
                            }
                        } else if (a.var && b.var && !a.var->is_slack && !b.var->is_slack &&
                                   !a.is_def_affine && !b.is_def_affine) {
                            // Distinct non-alias base variables never have a constant nonzero difference.
                            continue;
                        } else {
                            Rational cdiff;
                            const_nonzero = affine_const_diff(a, b, cdiff) && !cdiff.is_zero();
                        }
                        if (const_nonzero) {
                            std::vector<Literal> reasons;
                            cc_->explain_eq(a.cc_term, b.cc_term, reasons);
                            if (extra_ba && extra_bb) cc_->explain_eq(extra_ba, extra_bb, reasons);
                            return cc_->make_conflict_from_reasons(reasons, engine_.own_annotation<TautologyAnnotation>("EQ"));
                        }
                    }
                }
            }
            s = e;
        }
    }

    // Only shared entries actually referenced by LinAr constraints/rows/offsets need value-sharing splits!
    // Unconstrained EUF-only terms (e.g. f^10000(x) in QF_UFLIA) can inherit any value from their CC class.
    auto is_la_active = [](const SharedEntry& e) -> bool {
        if (!e.var) return true; // numeric constant
        const LinVar* v = e.var;
        return !v->bounds.empty() || !v->equalities.empty() || v->is_basic || !v->col_rows.empty() ||
               v->lower.is_finite() || v->upper.is_finite();
    };
    std::vector<size_t> active;
    active.reserve(shared_entries_.size());
    for (size_t i = 0; i < shared_entries_.size(); ++i) {
        if (is_la_active(shared_entries_[i])) active.push_back(i);
    }
    if (active.size() < 2) return nullptr;

    // Group active entries by CC representative ID in deterministic order (flat vector + sort)
    std::vector<std::pair<uint32_t, size_t>> by_rep;
    by_rep.reserve(active.size());
    for (size_t idx : active) {
        by_rep.emplace_back(shared_entries_[idx].cc_term->rep()->id(), idx);
    }
    std::sort(by_rep.begin(), by_rep.end());

    // Perturb free non-basic variables away from shared-term value collisions (like Java's mutate())
    // before grouping active entries by LA value for Pass 1b & Pass 2b.
    mutate_shared_collisions(active);

    // Pass 1b: group active entries by current LA value to find equal-value pairs in O(active)
    struct RatHash {
        size_t operator()(const Rational& r) const noexcept { return r.hash_code(); }
    };
    std::unordered_map<Rational, std::vector<size_t>, RatHash> by_val;
    std::vector<Rational> val_order;
    by_val.reserve(active.size());
    for (size_t idx : active) {
        const auto& e = shared_entries_[idx];
        Rational v = e.var ? get_var_value(e.var) : e.offset;
        auto& vec = by_val[v];
        if (vec.empty()) val_order.push_back(v);
        vec.push_back(idx);
    }
    // Check constant-zero conflicts/merges across pairs sharing the same LA value
    // (also check explicit disequalities in case values drifted)
    for (const Rational& val : val_order) {
        const auto& grp = by_val[val];
        if (grp.size() < 2) continue;
        for (size_t gi = 0; gi < grp.size(); ++gi) {
            for (size_t gj = gi + 1; gj < grp.size(); ++gj) {
                const auto& a = shared_entries_[grp[gi]];
                const auto& b = shared_entries_[grp[gj]];
                if (!a.cc_term->sort()->equals_sort(b.cc_term->sort())) continue;
                if (a.cc_term->rep() == b.cc_term->rep()) continue;
                bool const_zero = false;
                if (a.var == b.var) {
                    const_zero = (a.offset == b.offset);
                } else if (a.var && b.var && !a.var->is_slack && !b.var->is_slack &&
                           !a.is_def_affine && !b.is_def_affine) {
                    // Distinct non-alias base variables cannot cancel to constant zero.
                    continue;
                } else {
                    Rational cdiff;
                    const_zero = affine_const_diff(a, b, cdiff) && cdiff.is_zero();
                }
                if (!const_zero) continue;
                std::vector<Literal> reasons;
                if (cc_->explain_diseq(a.cc_term, b.cc_term, reasons)) {
                    return cc_->make_conflict_from_reasons(reasons, engine_.own_annotation<TautologyAnnotation>("EQ"));
                }
                CCEquality* ceq = cc_->create_equality(a.cc_term, b.cc_term);
                if (ceq) {
                    engine_.add_formula_clause({ceq->get_pos_lit()}, engine_.own_annotation<TautologyAnnotation>("EQ"));
                    return nullptr;
                }
            }
        }
    }

    // Pass 2a: CC-equal pairs with differing LA values (forced equivalences: ceq is already true,
    // so batching up to 32 avoids redundant simplex/integer/array final_check passes without adding splits).
    size_t batched_forced = 0;
    constexpr size_t kMaxBatchedForced = 32;
    for (size_t s = 0; s < by_rep.size(); ) {
        uint32_t rep = by_rep[s].first;
        size_t e = s + 1;
        while (e < by_rep.size() && by_rep[e].first == rep) ++e;
        if (e - s >= 2) {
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
                        auto* ann = engine_.own_annotation<TautologyAnnotation>("EQ");
                        Clause* c1 = engine_.add_formula_clause({ceq->get_neg_lit(), leq->get_pos_lit()}, ann);
                        if (c1 && (c1->empty() || engine_.has_conflict())) return c1;
                        Clause* c2 = engine_.add_formula_clause({ceq->get_pos_lit(), leq->get_neg_lit()}, ann);
                        if (c2 && (c2->empty() || engine_.has_conflict())) return c2;
                        if (++batched_forced >= kMaxBatchedForced) return nullptr;
                    }
                }
            }
        }
        s = e;
    }
    if (batched_forced > 0) return nullptr;

    // Pass 2b: LA-equal pairs with differing CC reps (including explicitly disequal pairs!)
    for (const Rational& val : val_order) {
        const auto& grp = by_val[val];
        if (grp.size() < 2) continue;
        for (size_t gi = 0; gi < grp.size(); ++gi) {
            for (size_t gj = gi + 1; gj < grp.size(); ++gj) {
                const auto& a = shared_entries_[grp[gi]];
                const auto& b = shared_entries_[grp[gj]];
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
                    auto* ann = engine_.own_annotation<TautologyAnnotation>("EQ");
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
    if (Clause* c = solve_simplex()) return c;
    if (Clause* c = check_disequalities()) return c;
    if (Clause* c = check_integer_feasibility()) return c;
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
    var_marks_.push_back(vars_.size());
    row_marks_.push_back(rows_.size());
    bound_marks_.push_back(all_bounds_.size());
    eq_marks_.push_back(all_eqs_.size());
    shared_marks_.push_back(shared_entries_.size());
    nl_.push();
}

void LinArSolve::pop() {
    backtrack_all();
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
        for (const auto& [vid, coeff] : v->def) {
            row.coeffs.put(vid, coeff);
        }
        rows_.push_back(std::move(row));
        for (const auto& e : rows_[ridx].coeffs) {
            add_col_entry(e.key, ridx);
        }
    }
    no_split_seen_.clear();
    diseq_split_seen_.clear();
    nl_.pop();
}

} // namespace smtinterpol

#include "opt/lp_relaxation.hpp"
#include "logic/pb_utils.hpp"
#include "logic/smtlib_constants.hpp"
#include "logic/term_utils.hpp"
#include "smtlib2/helix_solver.hpp"

#include <algorithm>
#include <unordered_map>
#include <vector>

namespace helix::opt {

namespace {

struct LinearExpr {
    Rational constant = Rational::zero();
    std::vector<std::pair<size_t, Rational>> terms; // (lp_var_idx, coeff)

    bool is_constant() const noexcept { return terms.empty(); }

    void add(const LinearExpr& other, const Rational& scale) {
        if (scale.is_zero()) return;
        constant = constant.add(scale.mul(other.constant));
        for (const auto& [v, c] : other.terms) {
            Rational sc = scale.mul(c);
            if (!sc.is_zero()) terms.emplace_back(v, std::move(sc));
        }
    }

    void normalize() {
        std::sort(terms.begin(), terms.end(),
                  [](const auto& a, const auto& b) { return a.first < b.first; });
        size_t j = 0;
        for (size_t i = 0; i < terms.size(); ++i) {
            if (j > 0 && terms[j - 1].first == terms[i].first) {
                terms[j - 1].second = terms[j - 1].second.add(terms[i].second);
            } else {
                terms[j++] = terms[i];
            }
            if (j > 0 && terms[j - 1].second.is_zero()) {
                --j;
            }
        }
        terms.resize(j);
    }

    bool same_terms(const LinearExpr& other) const noexcept {
        if (terms.size() != other.terms.size()) return false;
        for (size_t i = 0; i < terms.size(); ++i) {
            if (terms[i].first != other.terms[i].first ||
                terms[i].second != other.terms[i].second) {
                return false;
            }
        }
        return true;
    }
};

struct LinearBound {
    LinearExpr l; // l <= 0 (or l < 0 if strict)
    bool strict = false;
};

struct IndicatorGroup {
    std::vector<LinearBound> when_true;
    std::vector<LinearBound> when_false;
};

Term* strip_annot_not(Term* t, bool& sign) {
    while (t) {
        while (t->is_annotated()) t = t->as_annot()->subterm();
        if (t->is_application() && t->as_app()->function()->name() == smtlib::NOT &&
            t->as_app()->num_params() == 1) {
            sign = !sign;
            t = t->as_app()->param(0);
        } else {
            break;
        }
    }
    return t;
}

bool is_uninterp_nullary(Term* t) {
    return t && t->is_application() && t->as_app()->num_params() == 0 &&
           !t->is_constant() && t->as_app()->function()->is_uninterpreted() &&
           !t->as_app()->function()->is_defined();
}

bool is_bool_const_sym(Term* t, bool& val) {
    if (!t || !t->is_application() || t->as_app()->num_params() != 0) return false;
    std::string_view nm = t->as_app()->function()->name();
    if (nm == "true") { val = true; return true; }
    if (nm == "false") { val = false; return true; }
    return false;
}

class LpRelaxationBuilder {
public:
    LpRelaxationBuilder() {
        lp_.set_option(":print-success", false);
        lp_.set_option(":produce-models", true);
        lp_.set_option(":diff-logic-fast", false);
        lp_.set_option(":core-preproc", false);
        lp_.set_option(":strict-logic-check", false);
        lp_.theory().set_logic(Logics::all_logic());
        real_s_ = lp_.theory().real_sort();
        zero_ = lp_.theory().constant(Rational::zero(), real_s_);
        one_ = lp_.theory().constant(Rational::one(), real_s_);
    }

    bool add_hard(Term* f) {
        if (!f) return true;
        if (relax_formula(f, false)) return true;
        ++num_dropped_;
        return false;
    }

    size_t num_dropped() const noexcept { return num_dropped_; }

    LpRelaxationResult solve(const std::vector<SoftConstraint>& softs,
                             uint64_t rlimit,
                             int64_t timeout_ms) {
        LpRelaxationResult res;
        relax_indicators();
        res.num_dropped = num_dropped_;

        LinearExpr satisfied;
        Rational literal_weight = Rational::zero();
        std::vector<std::pair<size_t, LinearExpr>> literals;
        literals.reserve(softs.size());
        for (size_t i = 0; i < softs.size(); ++i) {
            if (softs[i].weight.is_zero()) continue;
            LinearExpr l;
            if (!relax_literal(softs[i].formula, false, l)) continue;
            l.normalize();
            satisfied.add(l, softs[i].weight);
            literal_weight = literal_weight.add(softs[i].weight);
            literals.emplace_back(i, std::move(l));
        }
        if (literals.empty()) return res;
        satisfied.normalize();

        if (rlimit > 0) lp_.set_option(":reproducible-resource-limit", static_cast<int64_t>(rlimit));
        if (timeout_ms > 0) lp_.set_option(":timeout", timeout_ms);

        for (Term* c : constraints_) {
            lp_.assert_term(c);
        }

        Theory& lth = lp_.theory();
        Term* obj_expr = mk_expr(satisfied);
        Term* obj_var = lth.term(lth.declare_fun("@lp_obj", {}, real_s_));
        lp_.assert_term(lth.mk_eq(obj_var, obj_expr));

        LBool r0 = lp_.check_sat();
        if (r0 != LBool::SAT || !lp_.has_simplex_model()) return res;

        LinVar* obj_lv = lp_.linar()->find_base_var(obj_var);
        if (!obj_lv) return res;

        // Optimize on the continuous LP tableau and certify with a strict cut.
        constexpr uint32_t kMaxClimbRounds = 64;
        Rational best_val = Rational::zero();
        bool certified = false;
        uint32_t pushed = 0;
        std::vector<Rational> var_vals;

        auto snapshot_lp_vars = [&]() {
            var_vals.assign(lp_vars_.size(), Rational::zero());
            for (size_t i = 0; i < lp_vars_.size(); ++i) {
                if (LinVar* lv = lp_.linar()->find_base_var(lp_vars_[i])) {
                    var_vals[i] = lp_.linar()->get_var_value(lv);
                }
            }
        };

        for (uint32_t round = 0; round < kMaxClimbRounds; ++round) {
            LinVar* cur_lv = lp_.linar()->find_base_var(obj_var);
            if (!cur_lv) break;
            auto opt_r = lp_.linar()->optimize_var_max(cur_lv);
            if (opt_r.status != LinArSolve::OptResult::OPTIMAL) break;
            if (opt_r.value.eps().signum() > 0) break;
            best_val = opt_r.value.real();
            snapshot_lp_vars();
            lp_.invalidate_model();

            lp_.push(1);
            ++pushed;
            Sort* r2[2] = {real_s_, real_s_};
            lp_.assert_term(lth.term(lth.get_function(smtlib::GT, r2),
                                     obj_var, lth.constant(best_val, real_s_)));
            LBool above = lp_.check_sat();
            if (above == LBool::UNSAT) {
                certified = true;
                break;
            }
            if (above != LBool::SAT) break;
        }
        if (pushed > 0) lp_.pop(pushed);

        if (!certified) return res;

        Rational bound = literal_weight.sub(best_val);
        Rational step = lattice_step(softs, literals);
        if (step.signum() > 0) {
            bound = step.mul(bound.div(step).ceil());
        }
        if (bound.is_negative()) bound = Rational::zero();

        res.valid = true;
        res.lower = bound;
        res.rounding.reserve(literals.size());
        for (const auto& [idx, lin] : literals) {
            Rational val = lin.constant;
            for (const auto& [vid, coeff] : lin.terms) {
                if (vid < var_vals.size()) {
                    val = val.add(coeff.mul(var_vals[vid]));
                }
            }
            if (val.is_one()) {
                res.rounding.emplace_back(idx, true);
            } else if (val.is_zero()) {
                res.rounding.emplace_back(idx, false);
            }
        }
        return res;
    }

private:
    size_t proxy_var(Term* c, bool is_bool) {
        auto it = proxies_.find(c);
        if (it != proxies_.end()) return it->second;
        size_t id = lp_vars_.size();
        Theory& lth = lp_.theory();
        Term* v = lth.term(lth.declare_fun("r_" + std::to_string(id), {}, real_s_));
        lp_vars_.push_back(v);
        proxies_.emplace(c, id);
        if (is_bool) {
            Sort* r2[2] = {real_s_, real_s_};
            constraints_.push_back(lth.term(lth.get_function(smtlib::GEQ, r2), v, zero_));
            constraints_.push_back(lth.term(lth.get_function(smtlib::LEQ, r2), v, one_));
        }
        return id;
    }

    bool is_bool_literal(Term* t) const {
        bool sign = false;
        t = strip_annot_not(t, sign);
        if (!t) return false;
        bool bval = false;
        if (is_bool_const_sym(t, bval)) return true;
        return is_uninterp_nullary(t) && t->sort()->real_sort()->is_bool_sort();
    }

    bool relax_literal(Term* l, bool extra_sign, LinearExpr& out) {
        bool sign = extra_sign;
        l = strip_annot_not(l, sign);
        if (!l) return false;
        bool bval = false;
        if (is_bool_const_sym(l, bval)) {
            if (bval != sign) out.constant = out.constant.add(Rational::one());
            return true;
        }
        if (!is_uninterp_nullary(l) || !l->sort()->real_sort()->is_bool_sort()) return false;
        size_t vid = proxy_var(l, true);
        if (sign) {
            out.constant = out.constant.add(Rational::one());
            out.terms.emplace_back(vid, Rational::mone());
        } else {
            out.terms.emplace_back(vid, Rational::one());
        }
        return true;
    }

    bool relax_term(Term* t, const Rational& scale, LinearExpr& out) {
        if (!t) return false;
        while (t->is_annotated()) t = t->as_annot()->subterm();
        if (t->is_constant() && t->sort()->is_numeric_sort()) {
            out.constant = out.constant.add(scale.mul(t->as_const()->rational()));
            return true;
        }
        if (!t->is_application()) return false;
        auto* app = t->as_app();
        FunctionSymbol* fn = app->function();
        if (fn->is_uninterpreted() && !fn->is_defined() && app->num_params() == 0 &&
            t->sort()->real_sort()->is_numeric_sort()) {
            size_t vid = proxy_var(t, false);
            out.terms.emplace_back(vid, scale);
            return true;
        }
        std::string_view nm = fn->name();
        if (nm == smtlib::PLUS) {
            for (Term* p : app->parameters()) {
                if (!relax_term(p, scale, out)) return false;
            }
            return true;
        }
        if (nm == smtlib::MINUS) {
            if (app->num_params() == 0) return false;
            if (app->num_params() == 1) {
                return relax_term(app->param(0), scale.negate(), out);
            }
            if (!relax_term(app->param(0), scale, out)) return false;
            Rational nscale = scale.negate();
            for (size_t i = 1; i < app->num_params(); ++i) {
                if (!relax_term(app->param(i), nscale, out)) return false;
            }
            return true;
        }
        if (nm == smtlib::TO_REAL && app->num_params() == 1) {
            return relax_term(app->param(0), scale, out);
        }
        if (nm == smtlib::MUL) {
            Rational coeff = Rational::one();
            Term* var = nullptr;
            for (Term* p : app->parameters()) {
                LinearExpr pt;
                if (relax_term(p, Rational::one(), pt) && pt.is_constant()) {
                    coeff = coeff.mul(pt.constant);
                } else if (var != nullptr) {
                    return false;
                } else {
                    var = p;
                }
            }
            if (!var) {
                out.constant = out.constant.add(scale.mul(coeff));
                return true;
            }
            return relax_term(var, scale.mul(coeff), out);
        }
        if (nm == smtlib::DIVIDE && app->num_params() >= 2) {
            Rational denom = Rational::one();
            for (size_t i = 1; i < app->num_params(); ++i) {
                LinearExpr dt;
                if (!relax_term(app->param(i), Rational::one(), dt) || !dt.is_constant() ||
                    dt.constant.is_zero()) {
                    return false;
                }
                denom = denom.mul(dt.constant);
            }
            return relax_term(app->param(0), scale.div(denom), out);
        }
        if (nm == smtlib::ITE && app->num_params() == 3) {
            LinearExpr lc, lx, ly;
            if (!relax_literal(app->param(0), false, lc)) return false;
            if (!relax_term(app->param(1), Rational::one(), lx) || !lx.is_constant()) return false;
            if (!relax_term(app->param(2), Rational::one(), ly) || !ly.is_constant()) return false;
            out.constant = out.constant.add(scale.mul(ly.constant));
            out.add(lc, scale.mul(lx.constant.sub(ly.constant)));
            return true;
        }
        return false;
    }

    Term* mk_expr(const LinearExpr& l) {
        Theory& lth = lp_.theory();
        Sort* r2[2] = {real_s_, real_s_};
        std::vector<Term*> args;
        args.reserve(l.terms.size() + 1);
        if (!l.constant.is_zero()) {
            args.push_back(lth.constant(l.constant, real_s_));
        }
        for (const auto& [vid, coeff] : l.terms) {
            if (coeff.is_zero()) continue;
            if (coeff.is_one()) {
                args.push_back(lp_vars_[vid]);
            } else {
                args.push_back(lth.term(lth.get_function(smtlib::MUL, r2),
                                        lth.constant(coeff, real_s_), lp_vars_[vid]));
            }
        }
        if (args.empty()) return zero_;
        if (args.size() == 1) return args[0];
        return lth.term(lth.get_function(smtlib::PLUS, r2), args);
    }

    void add_constraint(const LinearExpr& l, bool strict_lt, bool eq) {
        Theory& lth = lp_.theory();
        Sort* r2[2] = {real_s_, real_s_};
        Term* e = mk_expr(l);
        if (eq) {
            constraints_.push_back(lth.mk_eq(e, zero_));
        } else if (strict_lt) {
            constraints_.push_back(lth.term(lth.get_function(smtlib::LT, r2), e, zero_));
        } else {
            constraints_.push_back(lth.term(lth.get_function(smtlib::LEQ, r2), e, zero_));
        }
    }

    bool comparison_bounds(Term* f, bool sign, std::vector<LinearBound>& out) {
        if (!f) return false;
        f = strip_annot_not(f, sign);
        if (!f || !f->is_application()) return false;
        auto* app = f->as_app();
        if (app->num_params() != 2) return false;
        std::string_view nm = app->function()->name();
        Term* x = app->param(0);
        Term* y = app->param(1);
        bool le = false, lt = false, eq = false;
        if (nm == smtlib::LEQ) {
            le = true;
        } else if (nm == smtlib::GEQ) {
            std::swap(x, y);
            le = true;
        } else if (nm == smtlib::LT) {
            lt = true;
        } else if (nm == smtlib::GT) {
            std::swap(x, y);
            lt = true;
        } else if (nm == smtlib::EQUALS && x->sort()->real_sort()->is_numeric_sort()) {
            eq = true;
        } else {
            return false;
        }
        if (sign) {
            if (eq) return false;
            std::swap(x, y);
            std::swap(le, lt);
        }
        LinearExpr l;
        if (!relax_term(x, Rational::one(), l) || !relax_term(y, Rational::mone(), l)) {
            return false;
        }
        if (lt && x->sort()->real_sort()->is_int_sort() && y->sort()->real_sort()->is_int_sort()) {
            l.constant = l.constant.add(Rational::one());
            lt = false;
        }
        l.normalize();
        out.push_back({l, lt});
        if (eq) {
            LinearExpr neg;
            neg.add(l, Rational::mone());
            neg.normalize();
            out.push_back({std::move(neg), false});
        }
        return true;
    }

    bool relax_comparison(Term* f, bool sign) {
        std::vector<LinearBound> bounds;
        if (!comparison_bounds(f, sign, bounds)) return false;
        for (const auto& b : bounds) {
            add_constraint(b.l, b.strict, false);
        }
        return true;
    }

    bool relax_pb(Term* f, bool sign) {
        auto* app = f->as_app();
        FunctionSymbol* fn = app->function();
        std::string_view nm = fn->name();
        auto indices = fn->indices();
        auto args = app->parameters();

        bool is_eq = (nm == smtlib::PBEQ);
        if (sign && is_eq) return false;

        bool is_le = (nm == smtlib::AT_MOST || nm == smtlib::PBLE);
        bool unit = (nm == smtlib::AT_MOST || nm == smtlib::AT_LEAST);
        BigInt k_int;
        if (indices.empty() || !pb::parse_pb_int(indices[0], k_int)) return false;
        Rational k = Rational::value_of(k_int);

        LinearExpr l;
        for (size_t i = 0; i < args.size(); ++i) {
            Rational c = Rational::one();
            if (!unit) {
                BigInt ci;
                if (1 + i >= indices.size() || !pb::parse_pb_int(indices[1 + i], ci)) return false;
                c = Rational::value_of(ci);
            }
            LinearExpr lit;
            if (!relax_literal(args[i], false, lit)) return false;
            l.add(lit, c);
        }
        if (sign) {
            // not (sum <= k) <=> sum >= k + 1; not (sum >= k) <=> sum <= k - 1
            k = k.add(is_le ? Rational::one() : Rational::mone());
            is_le = !is_le;
        }
        if (!is_le && !is_eq) {
            LinearExpr neg;
            neg.add(l, Rational::mone());
            neg.constant = neg.constant.add(k);
            neg.normalize();
            add_constraint(neg, false, false);
        } else {
            l.constant = l.constant.sub(k);
            l.normalize();
            add_constraint(l, false, is_eq);
        }
        return true;
    }

    bool relax_clause(std::span<Term* const> lits, bool negate_each) {
        if (lits.empty()) return false;
        LinearExpr l;
        for (Term* t : lits) {
            if (!relax_literal(t, negate_each, l)) return false;
        }
        LinearExpr neg;
        neg.add(l, Rational::mone());
        neg.constant = neg.constant.add(Rational::one());
        neg.normalize();
        add_constraint(neg, false, false);
        return true;
    }

    // 2-literal clause (lit | atom) where atom is a linear comparison:
    // atom holds when !lit holds.
    bool keep_indicator(Term* a, Term* b) {
        Term* lit = nullptr;
        Term* atom = nullptr;
        if (is_bool_literal(a) && !is_bool_literal(b)) {
            lit = a;
            atom = b;
        } else if (is_bool_literal(b) && !is_bool_literal(a)) {
            lit = b;
            atom = a;
        } else {
            return false;
        }
        bool lit_neg = false;
        Term* var = strip_annot_not(lit, lit_neg);
        if (!is_uninterp_nullary(var) || !var->sort()->real_sort()->is_bool_sort()) return false;

        std::vector<LinearBound> bounds;
        if (!comparison_bounds(atom, false, bounds)) return false;

        // (lit | atom): if lit_neg (i.e. !var | atom), then var => atom (when_true).
        // If !lit_neg (i.e. var | atom), then !var => atom (when_false).
        auto [it, inserted] = indicator_index_.emplace(var, indicators_.size());
        if (inserted) {
            indicators_.emplace_back();
            indicator_vars_.push_back(var);
        }
        auto& grp = indicators_[it->second];
        auto& side = lit_neg ? grp.when_true : grp.when_false;
        for (auto& bd : bounds) side.push_back(std::move(bd));
        return true;
    }

    void relax_indicators() {
        for (size_t idx = 0; idx < indicators_.size(); ++idx) {
            Term* b = indicator_vars_[idx];
            const auto& grp = indicators_[idx];
            LinearExpr r;
            if (!relax_literal(b, false, r)) {
                num_dropped_ += grp.when_true.size() + grp.when_false.size();
                continue;
            }
            std::vector<bool> used_false(grp.when_false.size(), false);
            for (const auto& t : grp.when_true) {
                bool matched = false;
                for (size_t j = 0; j < grp.when_false.size(); ++j) {
                    const auto& f = grp.when_false[j];
                    if (!t.l.same_terms(f.l)) continue;
                    LinearExpr l = f.l;
                    l.add(r, t.l.constant.sub(f.l.constant));
                    l.normalize();
                    add_constraint(l, t.strict && f.strict, false);
                    matched = true;
                    used_false[j] = true;
                }
                if (!matched) ++num_dropped_;
            }
            for (size_t j = 0; j < grp.when_false.size(); ++j) {
                if (!used_false[j]) ++num_dropped_;
            }
        }
        indicator_index_.clear();
        indicator_vars_.clear();
        indicators_.clear();
    }

    bool relax_formula(Term* f, bool sign) {
        f = strip_annot_not(f, sign);
        if (!f) return false;
        if (f->is_let()) {
            f = formula_unlet(f);
            f = strip_annot_not(f, sign);
        }
        bool bval = false;
        if (is_bool_const_sym(f, bval)) {
            if (bval != sign) return true;
            // Contradiction: 1 <= 0
            LinearExpr c;
            c.constant = Rational::one();
            add_constraint(c, false, false);
            return true;
        }
        if (!f->is_application()) return false;
        auto* app = f->as_app();
        FunctionSymbol* fn = app->function();
        if (fn->is_uninterpreted() && !fn->is_defined() && app->num_params() == 0 &&
            f->sort()->real_sort()->is_bool_sort()) {
            LinearExpr l;
            if (!relax_literal(f, false, l)) return false;
            l.constant = l.constant.sub(sign ? Rational::zero() : Rational::one());
            l.normalize();
            add_constraint(l, false, true);
            return true;
        }
        std::string_view nm = fn->name();
        auto ps = app->parameters();
        if (nm == smtlib::AND) {
            if (sign) {
                return relax_clause(ps, true);
            }
            bool all = true;
            for (Term* p : ps) {
                if (!relax_formula(p, false)) {
                    ++num_dropped_;
                    all = false;
                }
            }
            return all;
        }
        if (nm == smtlib::OR) {
            if (!sign) {
                if (relax_clause(ps, false)) return true;
                if (ps.size() == 2 && keep_indicator(ps[0], ps[1])) return true;
                return false;
            }
            bool all = true;
            for (Term* p : ps) {
                if (!relax_formula(p, true)) {
                    ++num_dropped_;
                    all = false;
                }
            }
            return all;
        }
        if (nm == smtlib::IMPLIES && ps.size() >= 2) {
            if (sign) {
                bool ok = true;
                for (size_t i = 0; i + 1 < ps.size(); ++i) {
                    if (!relax_formula(ps[i], false)) ok = false;
                }
                if (!relax_formula(ps.back(), true)) ok = false;
                return ok;
            }
            LinearExpr l;
            bool all_lits = true;
            for (size_t i = 0; i + 1 < ps.size(); ++i) {
                if (!relax_literal(ps[i], true, l)) { all_lits = false; break; }
            }
            if (all_lits && relax_literal(ps.back(), false, l)) {
                LinearExpr neg;
                neg.add(l, Rational::mone());
                neg.constant = neg.constant.add(Rational::one());
                neg.normalize();
                add_constraint(neg, false, false);
                return true;
            }
            // Check indicator: ps[0] => ps[1]
            if (ps.size() == 2 && is_bool_literal(ps[0]) && !is_bool_literal(ps[1])) {
                bool p0_neg = false;
                Term* var = strip_annot_not(ps[0], p0_neg);
                if (is_uninterp_nullary(var) && var->sort()->real_sort()->is_bool_sort()) {
                    std::vector<LinearBound> bounds;
                    if (comparison_bounds(ps[1], false, bounds)) {
                        auto [it, ins] = indicator_index_.emplace(var, indicators_.size());
                        if (ins) {
                            indicators_.emplace_back();
                            indicator_vars_.push_back(var);
                        }
                        auto& side = p0_neg ? indicators_[it->second].when_false
                                            : indicators_[it->second].when_true;
                        for (auto& bd : bounds) side.push_back(std::move(bd));
                        return true;
                    }
                }
            }
            return false;
        }
        if (nm == smtlib::DISTINCT && ps.size() == 2 && ps[0]->sort()->real_sort()->is_bool_sort()) {
            if (!is_bool_literal(ps[0]) || !is_bool_literal(ps[1])) return false;
            LinearExpr lx, ly;
            if (!relax_literal(ps[0], false, lx) || !relax_literal(ps[1], false, ly)) return false;
            if (sign) {
                lx.add(ly, Rational::mone());
                lx.normalize();
                add_constraint(lx, false, true);
                return true;
            }
            lx.add(ly, Rational::one());
            lx.constant = lx.constant.sub(Rational::one());
            lx.normalize();
            add_constraint(lx, false, true);
            return true;
        }
        if (nm == smtlib::EQUALS && ps.size() == 2 && ps[0]->sort()->real_sort()->is_bool_sort()) {
            if (!is_bool_literal(ps[0]) || !is_bool_literal(ps[1])) return false;
            LinearExpr lx, ly;
            if (!relax_literal(ps[0], false, lx) || !relax_literal(ps[1], false, ly)) return false;
            if (!sign) {
                lx.add(ly, Rational::mone());
                lx.normalize();
                add_constraint(lx, false, true);
                return true;
            }
            // x != y on {0, 1} <=> x + y = 1
            lx.add(ly, Rational::one());
            lx.constant = lx.constant.sub(Rational::one());
            lx.normalize();
            add_constraint(lx, false, true);
            return true;
        }
        if (nm == smtlib::XOR && ps.size() == 2 && ps[0]->sort()->real_sort()->is_bool_sort()) {
            if (!is_bool_literal(ps[0]) || !is_bool_literal(ps[1])) return false;
            LinearExpr lx, ly;
            if (!relax_literal(ps[0], false, lx) || !relax_literal(ps[1], false, ly)) return false;
            if (sign) {
                lx.add(ly, Rational::mone());
                lx.normalize();
                add_constraint(lx, false, true);
                return true;
            }
            lx.add(ly, Rational::one());
            lx.constant = lx.constant.sub(Rational::one());
            lx.normalize();
            add_constraint(lx, false, true);
            return true;
        }
        if (pb::is_pb_op(nm)) {
            return relax_pb(f, sign);
        }
        return relax_comparison(f, sign);
    }

    static Rational lattice_step(const std::vector<SoftConstraint>& softs,
                                 const std::vector<std::pair<size_t, LinearExpr>>& literals) {
        BigInt den = BigInt::one();
        for (const auto& [idx, _] : literals) {
            const Rational& rw = softs[idx].weight;
            if (rw.is_zero()) continue;
            BigInt d = rw.denominator();
            BigInt g = BigInt::gcd(den, d);
            den = BigInt::smt_div(den, g) * d;
        }
        BigInt g = BigInt::zero();
        Rational rden = Rational::value_of(den);
        for (const auto& [idx, _] : literals) {
            const Rational& rw = softs[idx].weight;
            if (rw.is_zero()) continue;
            BigInt w = rw.mul(rden).numerator().abs();
            g = g.is_zero() ? w : BigInt::gcd(g, w);
        }
        if (g.is_zero()) return Rational::zero();
        return Rational::value_of(g, den);
    }

    HelixSolver lp_;
    Sort* real_s_ = nullptr;
    Term* zero_ = nullptr;
    Term* one_ = nullptr;
    std::unordered_map<Term*, size_t, TermPtrHash, TermPtrEq> proxies_;
    std::vector<Term*> lp_vars_;
    std::vector<Term*> constraints_;
    std::unordered_map<Term*, size_t, TermPtrHash, TermPtrEq> indicator_index_;
    std::vector<Term*> indicator_vars_;
    std::vector<IndicatorGroup> indicators_;
    size_t num_dropped_ = 0;
};

} // namespace

LpRelaxationResult compute_lp_relaxation(std::span<Term* const> hard_constraints,
                                         const std::vector<SoftConstraint>& softs,
                                         uint64_t rlimit,
                                         int64_t timeout_ms) {
    if (softs.empty()) return {};
    LpRelaxationBuilder builder;
    for (Term* hf : hard_constraints) {
        builder.add_hard(hf);
    }
    return builder.solve(softs, rlimit, timeout_ms);
}

} // namespace helix::opt

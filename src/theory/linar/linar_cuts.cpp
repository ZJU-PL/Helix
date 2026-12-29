#include "theory/linar/linar_internal.hpp"
#include "logic/smtlib_constants.hpp"
#include "proof/resolute_rules.hpp"
#include "theory/cclosure/cclosure.hpp"

#include <algorithm>
#include <cassert>
#include <cmath>
#include <limits>

namespace helix {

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

} // namespace helix

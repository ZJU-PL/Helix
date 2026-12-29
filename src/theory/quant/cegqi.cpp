#include "theory/quant/cegqi.hpp"
#include "convert/clausifier.hpp"
#include "logic/smtlib_constants.hpp"
#include "logic/term_utils.hpp"
#include "theory/quant/quantifier_theory.hpp"

#include <algorithm>
#include <cmath>
#include <unordered_set>

namespace helix {

namespace {

bool has_huge_rational(const Rational& r) noexcept {
    if (!r.is_rational()) return true;
    // Guard against pathological GMP blowup during heuristic model arithmetic.
    return !r.is_small() && (r.numerator().to_string().size() > 80 || r.denominator().to_string().size() > 80);
}

bool affine_is_valid_for_sort(const SMTAffineTerm& aff, Sort* s) noexcept {
    s = s->real_sort();
    if (!aff.constant().is_rational()) return false;
    if (s->is_int_sort()) {
        if (!aff.is_integral()) return false;
        for (const auto& se : aff.summands()) {
            if (!se.key || !se.key->sort()->real_sort()->is_int_sort()) return false;
        }
    }
    return true;
}

bool is_numeric_const_term(const Term* t) noexcept {
    if (!t) return false;
    if (t->is_constant() && t->sort()->real_sort()->is_numeric_sort()) return true;
    if (t->is_application() && t->as_app()->function()->name() == smtlib::MINUS &&
        t->as_app()->num_params() == 1 && t->as_app()->param(0)->is_constant()) {
        return true;
    }
    return false;
}

} // namespace

CegqiEngine::CegqiEngine(QuantifierTheory& qt, DPLLEngine& engine, CClosure& cc,
                         LinArSolve& linar, Clausifier& clausifier)
    : qt_(qt),
      engine_(engine),
      th_(engine.smt_theory()),
      cc_(cc),
      linar_(linar),
      clausifier_(clausifier) {}

void CegqiEngine::push() {
    round_marks_.push_back(total_rounds_);
    per_quant_marks_.push_back(per_quant_insts_);
}

void CegqiEngine::pop(size_t new_num_quants) {
    if (!round_marks_.empty()) {
        total_rounds_ = round_marks_.back();
        round_marks_.pop_back();
    } else {
        total_rounds_ = 0;
    }
    if (!per_quant_marks_.empty()) {
        per_quant_insts_ = std::move(per_quant_marks_.back());
        per_quant_marks_.pop_back();
    }
    if (per_quant_insts_.size() > new_num_quants) {
        per_quant_insts_.resize(new_num_quants);
    }
}

void CegqiEngine::backtrack_all() {
    // Keep per-quantifier CEGQI counts across DPLL backtracks to guarantee termination,
    // while allowing fresh rounds if DPLL explores a new branch.
}

bool CegqiEngine::is_proof_safe_term(const Term* t) const {
    if (!t) return false;
    if (!t->free_vars().empty()) return false;
    if (qt_.term_contains_sygus_inst_skolem(t)) return false;
    auto is_forbidden_internal = [](std::string_view nm) noexcept -> bool {
        if (nm.empty() || nm[0] != '@') return false;
        // `@skolem.*` constants come directly from Clausifier::skolemize (:forall+ / :exists-)
        // and ARE valid, proof-safe ground witnesses!
        if (nm.rfind("@skolem.", 0) == 0) return false;
        return true;
    };
    if (!engine_.is_proof_generation_enabled()) {
        if (t->is_application() && is_forbidden_internal(t->as_app()->function()->name())) {
            return false;
        }
        return true;
    }
    std::unordered_set<const Term*> vis;
    std::vector<const Term*> st{t};
    while (!st.empty()) {
        const Term* cur = st.back();
        st.pop_back();
        if (!cur || !vis.insert(cur).second) continue;
        if (cur->is_quantified() || cur->is_let() || cur->is_lambda() || cur->is_match()) {
            return false;
        }
        if (cur->is_application()) {
            const auto* app = cur->as_app();
            FunctionSymbol* fn = app->function();
            if (is_forbidden_internal(fn->name())) return false;
            for (Term* p : app->parameters()) st.push_back(p);
        } else if (cur->is_annotated()) {
            st.push_back(cur->as_annot()->subterm());
        }
    }
    return true;
}

void CegqiEngine::extract_profile(Term* body, const std::vector<TermVariable*>& vars,
                                  QuantProfile& out) {
    std::unordered_set<TermVariable*> qvars(vars.begin(), vars.end());
    std::unordered_set<const Term*> vis;
    std::vector<std::pair<Term*, bool>> st{{body, false}};

    auto add_const = [&](const Rational& r, bool is_int) {
        if (has_huge_rational(r)) return;
        auto& vec = is_int ? out.int_consts : out.real_consts;
        if (vec.size() >= 12) return;
        for (const auto& prev : vec) {
            if (prev == r) return;
        }
        vec.push_back(r);
    };

    auto add_bv_const = [&](uint32_t w, const BigInt& v) {
        if (out.bv_consts.size() >= 12) return;
        for (const auto& [pw, pv] : out.bv_consts) {
            if (pw == w && pv == v) return;
        }
        out.bv_consts.emplace_back(w, v);
    };

    while (!st.empty()) {
        auto [t, neg] = st.back();
        st.pop_back();
        if (!t) continue;
        while (t && t->is_annotated()) t = t->as_annot()->subterm();
        if (!t || t->is_quantified()) continue;
        if (!neg && !vis.insert(t).second) continue;

        if (t->is_constant()) {
            auto* ct = t->as_const();
            Sort* rs = ct->sort()->real_sort();
            if (rs->is_int_sort() && ct->rational().is_integral()) {
                add_const(ct->rational(), true);
            } else if (rs->is_real_sort()) {
                add_const(ct->rational(), false);
            } else if (ct->is_bitvec() && rs->is_bitvec_sort()) {
                add_bv_const(rs->bitvec_width(), ct->as_bigint());
            }
            continue;
        }
        if (!t->is_application()) continue;
        auto* app = t->as_app();
        FunctionSymbol* f = app->function();
        std::string_view fn = f->name();

        if (fn == smtlib::NOT && app->num_params() == 1) {
            st.push_back({app->param(0), !neg});
            continue;
        }
        if ((fn == smtlib::AND || fn == smtlib::OR) && app->num_params() > 0) {
            for (Term* p : app->parameters()) st.push_back({p, neg});
            continue;
        }
        if (fn == smtlib::IMPLIES && app->num_params() == 2) {
            st.push_back({app->param(0), !neg});
            st.push_back({app->param(1), neg});
            continue;
        }
        if (fn == smtlib::ITE && app->num_params() == 3) {
            st.push_back({app->param(0), false});
            st.push_back({app->param(1), neg});
            st.push_back({app->param(2), neg});
            continue;
        }

        // DT tester `((_ is C) x)`
        if (f->is_tester() && app->num_params() == 1 && !f->indices().empty()) {
            Term* arg = app->param(0);
            while (arg && arg->is_annotated()) arg = arg->as_annot()->subterm();
            if (arg && arg->is_variable() && qvars.count(arg->as_var())) {
                auto& cv = out.dt_tested_ctors[arg->as_var()];
                std::string_view cname = f->indices()[0];
                if (std::find(cv.begin(), cv.end(), cname) == cv.end()) {
                    cv.push_back(cname);
                }
            }
        }

        // Linear arithmetic comparisons & equalities
        if (app->num_params() == 2) {
            Term* lhs = app->param(0);
            Term* rhs = app->param(1);
            while (lhs && lhs->is_annotated()) lhs = lhs->as_annot()->subterm();
            while (rhs && rhs->is_annotated()) rhs = rhs->as_annot()->subterm();

            // Record DT constructor equalities `(= x (C ...))`
            if (fn == smtlib::EQUALS && lhs && rhs) {
                auto rec_dt_eq = [&](Term* a, Term* b) {
                    if (a->is_variable() && qvars.count(a->as_var()) &&
                        b->is_application() && b->as_app()->function()->is_constructor()) {
                        auto& cv = out.dt_tested_ctors[a->as_var()];
                        std::string_view cname = b->as_app()->function()->name();
                        if (std::find(cv.begin(), cv.end(), cname) == cv.end()) {
                            cv.push_back(cname);
                        }
                    }
                };
                rec_dt_eq(lhs, rhs);
                rec_dt_eq(rhs, lhs);
            }

            bool is_cmp = (fn == smtlib::LEQ || fn == smtlib::LT ||
                           fn == smtlib::GEQ || fn == smtlib::GT ||
                           fn == smtlib::EQUALS || fn == smtlib::DISTINCT);
            if (is_cmp && lhs && rhs &&
                lhs->sort()->real_sort()->is_numeric_sort() &&
                rhs->sort()->real_sort()->is_numeric_sort() &&
                out.lin_atoms.size() < 48) {
                SMTAffineTerm diff;
                LinearAtomInfo::Kind kind = LinearAtomInfo::Kind::LEQ;
                if (fn == smtlib::LEQ || fn == smtlib::LT) {
                    diff = SMTAffineTerm::from_term(lhs);
                    diff.add(Rational::mone(), SMTAffineTerm::from_term(rhs));
                    kind = (fn == smtlib::LT) ? LinearAtomInfo::Kind::LT : LinearAtomInfo::Kind::LEQ;
                    if (neg) {
                        diff.negate();
                        kind = (kind == LinearAtomInfo::Kind::LT)
                                   ? LinearAtomInfo::Kind::LEQ
                                   : LinearAtomInfo::Kind::LT;
                    }
                } else if (fn == smtlib::GEQ || fn == smtlib::GT) {
                    diff = SMTAffineTerm::from_term(rhs);
                    diff.add(Rational::mone(), SMTAffineTerm::from_term(lhs));
                    kind = (fn == smtlib::GT) ? LinearAtomInfo::Kind::LT : LinearAtomInfo::Kind::LEQ;
                    if (neg) {
                        diff.negate();
                        kind = (kind == LinearAtomInfo::Kind::LT)
                                   ? LinearAtomInfo::Kind::LEQ
                                   : LinearAtomInfo::Kind::LT;
                    }
                } else {
                    diff = SMTAffineTerm::from_term(lhs);
                    diff.add(Rational::mone(), SMTAffineTerm::from_term(rhs));
                    bool is_eq = (fn == smtlib::EQUALS) ? !neg : neg;
                    kind = is_eq ? LinearAtomInfo::Kind::EQ : LinearAtomInfo::Kind::NEQ;
                }
                bool mentions_qvar = false;
                for (const auto& se : diff.summands()) {
                    if (se.key->is_variable() && qvars.count(se.key->as_var())) {
                        mentions_qvar = true;
                        break;
                    }
                }
                if (mentions_qvar) {
                    out.lin_atoms.push_back({std::move(diff), kind});
                }
            }
        }

        for (Term* p : app->parameters()) st.push_back({p, false});
    }
}

bool CegqiEngine::eval_arith_model(Term* t,
                                   const std::unordered_map<TermVariable*, Term*>& subst,
                                   bool linar_model_ok,
                                   Rational& out_val,
                                   int depth) const {
    if (!t || depth > 24) return false;
    while (t && t->is_annotated()) t = t->as_annot()->subterm();
    if (!t) return false;

    if (t->is_variable()) {
        auto it = subst.find(t->as_var());
        if (it == subst.end()) return false;
        return eval_arith_model(it->second, subst, linar_model_ok, out_val, depth + 1);
    }
    if (t->is_constant()) {
        if (!t->sort()->real_sort()->is_numeric_sort()) return false;
        const Rational& r = t->as_const()->rational();
        if (has_huge_rational(r)) return false;
        out_val = r;
        return true;
    }

    // Ground term: check LinAr model or constant member in CC equivalence class.
    if (t->free_vars().empty()) {
        if (CCTerm* ct = cc_.get_cc_term(t)) {
            for (CCTerm* m : ct->rep()->members) {
                if (m->flat_term()->is_constant() &&
                    m->flat_term()->sort()->real_sort()->is_numeric_sort()) {
                    const Rational& r = m->flat_term()->as_const()->rational();
                    if (!has_huge_rational(r)) {
                        out_val = r;
                        return true;
                    }
                }
            }
        }
        if (linar_model_ok && linar_.has_var(t)) {
            Rational mv = linar_.get_model_value(t);
            if (!has_huge_rational(mv) && (!t->sort()->real_sort()->is_int_sort() || mv.is_integral())) {
                out_val = mv;
                return true;
            }
        }
    }

    if (!t->is_application()) return false;
    auto* app = t->as_app();
    std::string_view fn = app->function()->name();
    size_t np = app->num_params();

    if (fn == smtlib::PLUS && np >= 1) {
        Rational acc = Rational::zero();
        for (size_t i = 0; i < np; ++i) {
            Rational v;
            if (!eval_arith_model(app->param(i), subst, linar_model_ok, v, depth + 1)) return false;
            acc = acc.add(v);
            if (has_huge_rational(acc)) return false;
        }
        out_val = acc;
        return true;
    }
    if (fn == smtlib::MINUS && np >= 1) {
        Rational acc;
        if (!eval_arith_model(app->param(0), subst, linar_model_ok, acc, depth + 1)) return false;
        if (np == 1) {
            out_val = acc.negate();
            return true;
        }
        for (size_t i = 1; i < np; ++i) {
            Rational v;
            if (!eval_arith_model(app->param(i), subst, linar_model_ok, v, depth + 1)) return false;
            acc = acc.sub(v);
            if (has_huge_rational(acc)) return false;
        }
        out_val = acc;
        return true;
    }
    if (fn == smtlib::MUL && np >= 1) {
        Rational acc = Rational::one();
        for (size_t i = 0; i < np; ++i) {
            Rational v;
            if (!eval_arith_model(app->param(i), subst, linar_model_ok, v, depth + 1)) return false;
            acc = acc.mul(v);
            if (has_huge_rational(acc)) return false;
        }
        out_val = acc;
        return true;
    }
    if (fn == smtlib::DIVIDE && np == 2) {
        Rational a, b;
        if (!eval_arith_model(app->param(0), subst, linar_model_ok, a, depth + 1)) return false;
        if (!eval_arith_model(app->param(1), subst, linar_model_ok, b, depth + 1)) return false;
        if (b.is_zero()) return false;
        out_val = a.div(b);
        return !has_huge_rational(out_val);
    }
    if (fn == smtlib::TO_REAL && np == 1) {
        return eval_arith_model(app->param(0), subst, linar_model_ok, out_val, depth + 1);
    }
    if (fn == smtlib::TO_INT && np == 1) {
        Rational v;
        if (!eval_arith_model(app->param(0), subst, linar_model_ok, v, depth + 1)) return false;
        out_val = v.floor();
        return true;
    }
    if (fn == smtlib::ABS && np == 1) {
        Rational v;
        if (!eval_arith_model(app->param(0), subst, linar_model_ok, v, depth + 1)) return false;
        out_val = v.signum() < 0 ? v.negate() : v;
        return true;
    }
    if (fn == smtlib::ITE && np == 3) {
        int c = eval_in_model(app->param(0), subst, linar_model_ok, depth + 1);
        if (c > 0) return eval_arith_model(app->param(1), subst, linar_model_ok, out_val, depth + 1);
        if (c < 0) return eval_arith_model(app->param(2), subst, linar_model_ok, out_val, depth + 1);
    }
    return false;
}

int CegqiEngine::eval_in_model(Term* t,
                               const std::unordered_map<TermVariable*, Term*>& subst,
                               bool linar_model_ok,
                               int depth) const {
    if (!t || depth > 28) return 0;
    while (t && t->is_annotated()) t = t->as_annot()->subterm();
    if (!t) return 0;
    if (t == th_.true_term()) return 1;
    if (t == th_.false_term()) return -1;

    if (t->is_variable()) {
        auto it = subst.find(t->as_var());
        if (it == subst.end()) return 0;
        return eval_in_model(it->second, subst, linar_model_ok, depth + 1);
    }
    if (t->is_quantified()) return 0;

    if (t->is_application()) {
        auto* app = t->as_app();
        FunctionSymbol* f = app->function();
        std::string_view fn = f->name();
        size_t np = app->num_params();

        if (fn == smtlib::NOT && np == 1) {
            return -eval_in_model(app->param(0), subst, linar_model_ok, depth + 1);
        }
        if (fn == smtlib::AND) {
            bool any_unk = false;
            for (Term* p : app->parameters()) {
                int s = eval_in_model(p, subst, linar_model_ok, depth + 1);
                if (s < 0) return -1;
                if (s == 0) any_unk = true;
            }
            return any_unk ? 0 : 1;
        }
        if (fn == smtlib::OR) {
            bool any_unk = false;
            for (Term* p : app->parameters()) {
                int s = eval_in_model(p, subst, linar_model_ok, depth + 1);
                if (s > 0) return 1;
                if (s == 0) any_unk = true;
            }
            return any_unk ? 0 : -1;
        }
        if (fn == smtlib::IMPLIES && np == 2) {
            int s0 = eval_in_model(app->param(0), subst, linar_model_ok, depth + 1);
            if (s0 < 0) return 1;
            int s1 = eval_in_model(app->param(1), subst, linar_model_ok, depth + 1);
            if (s1 > 0) return 1;
            if (s0 > 0 && s1 < 0) return -1;
            return 0;
        }
        if (fn == smtlib::XOR && np == 2) {
            int s0 = eval_in_model(app->param(0), subst, linar_model_ok, depth + 1);
            int s1 = eval_in_model(app->param(1), subst, linar_model_ok, depth + 1);
            if (s0 != 0 && s1 != 0) return (s0 != s1) ? 1 : -1;
            return 0;
        }
        if (fn == smtlib::ITE && np == 3 && t->sort()->real_sort()->is_bool_sort()) {
            int sc = eval_in_model(app->param(0), subst, linar_model_ok, depth + 1);
            if (sc > 0) return eval_in_model(app->param(1), subst, linar_model_ok, depth + 1);
            if (sc < 0) return eval_in_model(app->param(2), subst, linar_model_ok, depth + 1);
            return 0;
        }

        // Numeric inequalities
        if ((fn == smtlib::LEQ || fn == smtlib::LT || fn == smtlib::GEQ || fn == smtlib::GT) && np == 2) {
            Rational v0, v1;
            if (eval_arith_model(app->param(0), subst, linar_model_ok, v0, depth + 1) &&
                eval_arith_model(app->param(1), subst, linar_model_ok, v1, depth + 1)) {
                int cmp = v0.compare_to(v1);
                if (fn == smtlib::LEQ) return (cmp <= 0) ? 1 : -1;
                if (fn == smtlib::LT)  return (cmp < 0) ? 1 : -1;
                if (fn == smtlib::GEQ) return (cmp >= 0) ? 1 : -1;
                return (cmp > 0) ? 1 : -1;
            }
            return 0;
        }

        // Equality / Distinct
        if ((fn == smtlib::EQUALS || fn == smtlib::DISTINCT) && np == 2) {
            Term* p0 = app->param(0);
            Term* p1 = app->param(1);
            Term* g0 = subst.empty() ? p0 : substitute_term(th_, p0, subst);
            Term* g1 = subst.empty() ? p1 : substitute_term(th_, p1, subst);
            int eq_res = 0;
            if (g0 == g1) {
                eq_res = 1;
            } else if (g0->sort()->real_sort()->is_bool_sort()) {
                int b0 = eval_in_model(g0, {}, linar_model_ok, depth + 1);
                int b1 = eval_in_model(g1, {}, linar_model_ok, depth + 1);
                if (b0 != 0 && b1 != 0) eq_res = (b0 == b1) ? 1 : -1;
            } else if (g0->sort()->real_sort()->is_numeric_sort()) {
                Rational v0, v1;
                if (eval_arith_model(g0, {}, linar_model_ok, v0, depth + 1) &&
                    eval_arith_model(g1, {}, linar_model_ok, v1, depth + 1)) {
                    eq_res = (v0 == v1) ? 1 : -1;
                }
            } else if (g0->is_constant() && g1->is_constant() &&
                       g0->as_const()->is_bitvec() && g1->as_const()->is_bitvec()) {
                eq_res = (g0->as_const()->as_bigint() == g1->as_const()->as_bigint()) ? 1 : -1;
            } else if (g0->is_application() && g1->is_application() &&
                       g0->as_app()->function()->is_constructor() &&
                       g1->as_app()->function()->is_constructor()) {
                if (g0->as_app()->function() != g1->as_app()->function()) {
                    eq_res = -1;
                }
            }
            if (eq_res == 0) {
                CCTerm* c0 = cc_.get_cc_term(g0);
                CCTerm* c1 = cc_.get_cc_term(g1);
                if (c0 && c1) {
                    if (c0->rep() == c1->rep()) eq_res = 1;
                    else if (cc_.are_disequal(c0, c1)) eq_res = -1;
                }
            }
            return (fn == smtlib::EQUALS) ? eq_res : -eq_res;
        }

        // DT tester `((_ is C) x)`
        if (f->is_tester() && np == 1 && !f->indices().empty()) {
            Term* g = subst.empty() ? app->param(0) : substitute_term(th_, app->param(0), subst);
            std::string_view cname = f->indices()[0];
            if (g->is_application() && g->as_app()->function()->is_constructor()) {
                return (g->as_app()->function()->name() == cname) ? 1 : -1;
            }
            if (CCTerm* ct = cc_.get_cc_term(g)) {
                for (CCTerm* m : ct->rep()->members) {
                    if (m->flat_term()->is_application() &&
                        m->flat_term()->as_app()->function()->is_constructor()) {
                        return (m->flat_term()->as_app()->function()->name() == cname) ? 1 : -1;
                    }
                }
            }
        }
    }

    // Ground predicate lookup in DPLL / CClosure
    Term* g = subst.empty() ? t : substitute_term(th_, t, subst);
    Literal lit = clausifier_.find_literal(g);
    if (!lit.is_null()) {
        if (engine_.is_true(lit)) return 1;
        if (engine_.is_false(lit)) return -1;
    }
    if (CCTerm* ct = cc_.get_cc_term(g)) {
        if (cc_.true_cc() && ct->rep() == cc_.true_cc()->rep()) return 1;
        if (cc_.false_cc() && ct->rep() == cc_.false_cc()->rep()) return -1;
    }
    return 0;
}

std::vector<CegqiEngine::ScoredCand> CegqiEngine::collect_candidates_for_var(
    TermVariable* var,
    const QuantProfile& prof,
    const std::unordered_map<TermVariable*, Term*>& partial_subst,
    bool linar_model_ok) {
    std::vector<ScoredCand> out;
    std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen;

    Sort* vs = var->sort()->real_sort();
    auto push_cand = [&](Term* t, bool is_sym, int prio) {
        if (!t || out.size() >= 32) return;
        if (!t->sort()->real_sort()->equals_sort(vs)) return;
        if (!is_proof_safe_term(t)) return;
        if (seen.insert(t).second) {
            out.push_back({t, is_sym, prio});
        }
    };

    // 1. Bool sort: exact 2-element domain {false, true}.
    if (vs->is_bool_sort()) {
        push_cand(th_.false_term(), false, 0);
        push_cand(th_.true_term(), false, 0);
        return out;
    }

    // 2. Int / Real linear virtual-term selection + MBP-style bound projection.
    if (vs->is_int_sort() || vs->is_real_sort()) {
        const bool is_int = vs->is_int_sort();
        struct BoundTerm {
            Term* term = nullptr;
            Rational model_val = Rational::zero();
            bool has_model = false;
            bool strict = false;
            bool is_sym = false;
        };
        std::vector<BoundTerm> lowers;
        std::vector<BoundTerm> uppers;

        auto make_shifted = [&](Term* base, int64_t delta) -> Term* {
            if (!base) return nullptr;
            if (delta == 0) return base;
            SMTAffineTerm aff = SMTAffineTerm::from_term(base);
            aff.add(Rational::value_of(delta, 1));
            if (!affine_is_valid_for_sort(aff, vs)) return nullptr;
            return aff.to_term(th_, vs);
        };

        for (const auto& la : prof.lin_atoms) {
            // Substitute already-instantiated earlier variables into la.lhs_minus_rhs
            SMTAffineTerm cur;
            cur.add(la.lhs_minus_rhs.constant());
            Rational coeff = Rational::zero();
            bool has_other_qvar = false;
            for (const auto& se : la.lhs_minus_rhs.summands()) {
                if (se.key == var) {
                    coeff = coeff.add(se.value);
                } else if (se.key->is_variable()) {
                    auto it = partial_subst.find(se.key->as_var());
                    if (it == partial_subst.end()) {
                        has_other_qvar = true;
                        break;
                    }
                    cur.add(se.value, SMTAffineTerm::from_term(it->second));
                } else if (!se.key->free_vars().empty()) {
                    Term* sk = partial_subst.empty() ? se.key : substitute_term(th_, se.key, partial_subst);
                    if (!sk->free_vars().empty()) {
                        has_other_qvar = true;
                        break;
                    }
                    cur.add(se.value, SMTAffineTerm::from_term(sk));
                } else {
                    cur.add(se.value, se.key);
                }
            }
            if (has_other_qvar || coeff.is_zero()) continue;

            // coeff * var + cur <= / < / == / != 0  ==>  bound = -cur / coeff
            SMTAffineTerm b_aff = cur;
            b_aff.mul(coeff.negate().inverse());
            const bool is_lower = (coeff.signum() < 0);
            const bool strict = (la.kind == LinearAtomInfo::Kind::LT);

            // Case A: Exact symbolic bound term representable in `vs`
            if (affine_is_valid_for_sort(b_aff, vs)) {
                Term* bt = b_aff.to_term(th_, vs);
                bool sym = !is_numeric_const_term(bt);
                Rational mv;
                bool has_mv = eval_arith_model(bt, {}, linar_model_ok, mv);

                if (la.kind == LinearAtomInfo::Kind::EQ) {
                    push_cand(bt, sym, sym ? 0 : 2);
                    if (is_int) {
                        push_cand(make_shifted(bt, 1), sym, 4);
                        push_cand(make_shifted(bt, -1), sym, 4);
                    }
                } else if (la.kind == LinearAtomInfo::Kind::NEQ) {
                    push_cand(bt, sym, sym ? 1 : 3);
                    push_cand(make_shifted(bt, 1), sym, sym ? 1 : 3);
                    push_cand(make_shifted(bt, -1), sym, sym ? 1 : 3);
                } else if (is_lower) {
                    lowers.push_back({bt, mv, has_mv, strict, sym});
                } else {
                    uppers.push_back({bt, mv, has_mv, strict, sym});
                }
            } else if (is_int) {
                // Case B: |coeff| > 1 over Int -> use model-guided floor/ceil integer witnesses!
                Rational rest_val = cur.constant();
                bool ok_mv = !has_huge_rational(rest_val);
                if (ok_mv) {
                    for (const auto& se : cur.summands()) {
                        Rational sv;
                        if (!eval_arith_model(se.key, {}, linar_model_ok, sv)) {
                            ok_mv = false;
                            break;
                        }
                        rest_val = rest_val.add(se.value.mul(sv));
                        if (has_huge_rational(rest_val)) { ok_mv = false; break; }
                    }
                }
                if (ok_mv) {
                    Rational q = rest_val.negate().div(coeff);
                    if (!has_huge_rational(q)) {
                        Rational fl = q.floor();
                        Rational cl = q.ceil();
                        Term* tfl = th_.constant(fl, vs);
                        Term* tcl = th_.constant(cl, vs);
                        if (la.kind == LinearAtomInfo::Kind::EQ || la.kind == LinearAtomInfo::Kind::NEQ) {
                            push_cand(tfl, false, 2);
                            if (cl != fl) push_cand(tcl, false, 2);
                            push_cand(th_.constant(fl.sub(Rational::one()), vs), false, 5);
                            push_cand(th_.constant(cl.add(Rational::one()), vs), false, 5);
                        } else if (is_lower) {
                            lowers.push_back({tcl, cl, true, strict, false});
                        } else {
                            uppers.push_back({tfl, fl, true, strict, false});
                        }
                    }
                }
            }
        }

        // Sort lowers descending by model value (tightest lower bound first),
        // uppers ascending by model value (tightest upper bound first).
        std::sort(lowers.begin(), lowers.end(), [](const BoundTerm& a, const BoundTerm& b) {
            if (a.has_model != b.has_model) return a.has_model > b.has_model;
            if (a.has_model && a.model_val != b.model_val) return a.model_val > b.model_val;
            return a.is_sym > b.is_sym;
        });
        std::sort(uppers.begin(), uppers.end(), [](const BoundTerm& a, const BoundTerm& b) {
            if (a.has_model != b.has_model) return a.has_model > b.has_model;
            if (a.has_model && a.model_val != b.model_val) return a.model_val < b.model_val;
            return a.is_sym > b.is_sym;
        });

        // Emit tightest lower bounds & boundary shifts
        for (size_t i = 0; i < std::min<size_t>(lowers.size(), 4); ++i) {
            const auto& lb = lowers[i];
            if (is_int && lb.strict) {
                push_cand(make_shifted(lb.term, 1), lb.is_sym, lb.is_sym ? 0 : 2);
                push_cand(lb.term, lb.is_sym, lb.is_sym ? 1 : 3);
            } else {
                push_cand(lb.term, lb.is_sym, lb.is_sym ? 0 : 2);
                push_cand(make_shifted(lb.term, 1), lb.is_sym, lb.is_sym ? 1 : 3);
            }
            push_cand(make_shifted(lb.term, -1), lb.is_sym, lb.is_sym ? 2 : 4);
        }

        // Emit tightest upper bounds & boundary shifts
        for (size_t i = 0; i < std::min<size_t>(uppers.size(), 4); ++i) {
            const auto& ub = uppers[i];
            if (is_int && ub.strict) {
                push_cand(make_shifted(ub.term, -1), ub.is_sym, ub.is_sym ? 0 : 2);
                push_cand(ub.term, ub.is_sym, ub.is_sym ? 1 : 3);
            } else {
                push_cand(ub.term, ub.is_sym, ub.is_sym ? 0 : 2);
                push_cand(make_shifted(ub.term, -1), ub.is_sym, ub.is_sym ? 1 : 3);
            }
            push_cand(make_shifted(ub.term, 1), ub.is_sym, ub.is_sym ? 2 : 4);
        }

        // Midpoints between tightest lower and upper bounds!
        // Essential for Real dense order (`a < x /\ x < b`) and Int interior witnesses.
        if (!lowers.empty() && !uppers.empty()) {
            const auto& lb = lowers.front();
            const auto& ub = uppers.front();
            if (!is_int) {
                // Symbolic Real midpoint: 0.5 * lb + 0.5 * ub
                SMTAffineTerm mid = SMTAffineTerm::from_term(lb.term);
                mid.add(Rational::one(), SMTAffineTerm::from_term(ub.term));
                mid.mul(Rational::value_of(1, 2));
                if (affine_is_valid_for_sort(mid, vs)) {
                    push_cand(mid.to_term(th_, vs), lb.is_sym || ub.is_sym, 0);
                }
                if (lb.has_model && ub.has_model && lb.model_val < ub.model_val) {
                    Rational cmid = lb.model_val.add(ub.model_val).mul(Rational::value_of(1, 2));
                    if (!has_huge_rational(cmid)) push_cand(th_.constant(cmid, vs), false, 2);
                }
            } else if (lb.has_model && ub.has_model && lb.model_val.add(Rational::one()) < ub.model_val) {
                Rational cmid = lb.model_val.add(ub.model_val).mul(Rational::value_of(1, 2)).floor();
                if (!has_huge_rational(cmid) && cmid.is_integral()) {
                    push_cand(th_.constant(cmid, vs), false, 2);
                }
            }
        }

        // Active LinAr ground terms & finite bounds
        size_t linar_added = 0;
        for (LinVar* lv : linar_.vars()) {
            if (linar_added >= 8 || out.size() >= 28) break;
            if (!lv || lv->is_slack || !lv->term) continue;
            if (!lv->term->sort()->real_sort()->equals_sort(vs)) continue;
            push_cand(lv->term, true, 3);
            ++linar_added;
            if (lv->lower.is_finite()) {
                const Rational& r = lv->lower.real();
                if (!has_huge_rational(r) && (!is_int || r.is_integral())) {
                    push_cand(th_.constant(r, vs), false, 5);
                }
            }
            if (lv->upper.is_finite()) {
                const Rational& r = lv->upper.real();
                if (!has_huge_rational(r) && (!is_int || r.is_integral())) {
                    push_cand(th_.constant(r, vs), false, 5);
                }
            }
        }

        // Active CClosure ground numeric representatives (catches Int/Real UF constants & @skolem.*
        // terms that participate in CC equalities/predicates even before entering LinAr!).
        {
            std::unordered_set<CCTerm*> seen_cc_reps;
            size_t cc_added = 0;
            for (CCTerm* ct : cc_.all_terms()) {
                if (cc_added >= 10 || out.size() >= 30) break;
                if (!ct || !ct->sort()->real_sort()->equals_sort(vs)) continue;
                if (!seen_cc_reps.insert(ct->rep()).second) continue;
                Term* ft = ct->flat_term();
                bool is_nullary = ft->is_application() && ft->as_app()->num_params() == 0;
                push_cand(ft, !is_numeric_const_term(ft), is_nullary ? 2 : 4);
                ++cc_added;
            }
        }

        // Constants extracted from the formula body + canonical {0, 1, -1}
        const auto& cvec = is_int ? prof.int_consts : prof.real_consts;
        for (const Rational& r : cvec) {
            push_cand(th_.constant(r, vs), false, 4);
            if (is_int) {
                push_cand(th_.constant(r.add(Rational::one()), vs), false, 6);
                push_cand(th_.constant(r.sub(Rational::one()), vs), false, 6);
            }
        }
        push_cand(th_.constant(Rational::zero(), vs), false, 6);
        push_cand(th_.constant(Rational::one(), vs), false, 7);
        push_cand(th_.constant(Rational::mone(), vs), false, 7);
        return out;
    }

    // 3. Datatype sort: active constructor ground terms + nullary/tested constructors.
    if (vs->is_datatype_sort()) {
        std::unordered_set<CCTerm*> seen_reps;
        // Prefer active ground constructor terms in CClosure first
        for (CCTerm* t : cc_.all_terms()) {
            if (!t || !t->sort()->real_sort()->equals_sort(vs)) continue;
            Term* ft = t->flat_term();
            if (ft->is_application() && ft->as_app()->function()->is_constructor()) {
                if (seen_reps.insert(t->rep()).second) {
                    push_cand(ft, true, 0);
                }
            }
        }
        // Other active ground DT terms in CClosure
        for (CCTerm* t : cc_.all_terms()) {
            if (!t || !t->sort()->real_sort()->equals_sort(vs)) continue;
            if (seen_reps.insert(t->rep()).second) {
                push_cand(t->flat_term(), true, 1);
            }
            if (out.size() >= 12) break;
        }
        // Synthesize nullary constructors & tested constructors with available ground args
        SortSymbol* dsym = vs->symbol();
        if (dsym && dsym->is_datatype()) {
            const auto& ctors = dsym->dt_constructors();
            const auto tested_it = prof.dt_tested_ctors.find(var);
            auto pick_arg_for_sort = [&](Sort* as) -> Term* {
                as = as->real_sort();
                for (CCTerm* t : cc_.all_terms()) {
                    if (t && t->sort()->real_sort()->equals_sort(as) && is_proof_safe_term(t->flat_term())) {
                        return t->flat_term();
                    }
                }
                if (as->is_int_sort()) return th_.numeral(0, as);
                if (as->is_real_sort()) return th_.constant(Rational::zero(), as);
                if (as->is_bool_sort()) return th_.false_term();
                if (as->is_bitvec_sort()) return th_.bitvec_const(BigInt::zero(), as->bitvec_width());
                if (as->is_datatype_sort() && as->symbol()->is_datatype()) {
                    const auto& sub_ctors = as->symbol()->dt_constructors();
                    for (size_t sci = 0; sci < sub_ctors.size(); ++sci) {
                        if (sub_ctors[sci].selector_sorts.empty()) {
                            FunctionSymbol* cfn = th_.instantiate_dt_constructor(as->symbol(), sci, as->args());
                            if (cfn) return th_.term(cfn);
                        }
                    }
                }
                return nullptr;
            };
            for (size_t ci = 0; ci < ctors.size(); ++ci) {
                const auto& dc = ctors[ci];
                bool is_tested = (tested_it != prof.dt_tested_ctors.end() &&
                                  std::find(tested_it->second.begin(), tested_it->second.end(), dc.name) !=
                                      tested_it->second.end());
                if (dc.selector_sorts.empty()) {
                    FunctionSymbol* cfn = th_.instantiate_dt_constructor(dsym, ci, vs->args());
                    if (cfn) push_cand(th_.term(cfn), false, is_tested ? 0 : 2);
                } else if (is_tested || out.empty()) {
                    FunctionSymbol* cfn = th_.instantiate_dt_constructor(dsym, ci, vs->args());
                    if (!cfn) continue;
                    std::vector<Term*> cargs;
                    cargs.reserve(cfn->param_sorts().size());
                    bool ok = true;
                    for (Sort* ps : cfn->param_sorts()) {
                        Term* a = pick_arg_for_sort(ps);
                        if (!a) { ok = false; break; }
                        cargs.push_back(a);
                    }
                    if (ok) push_cand(th_.term(cfn, cargs), true, is_tested ? 1 : 3);
                }
            }
        }
        return out;
    }

    // 4. BitVec sort: boundary values {0, 1, ~0, 2^(w-1), 2^(w-1)-1}, body constants, and active CC terms.
    if (vs->is_bitvec_sort()) {
        uint32_t w = vs->bitvec_width();
        if (w == 0 || w > 256) return out;
        BigInt mod = BigInt::pow2(w);
        BigInt all_ones = mod - BigInt::one();
        BigInt sign_min = BigInt::pow2(w - 1);
        BigInt sign_max = sign_min - BigInt::one();

        // Active ground BV terms in CClosure
        std::unordered_set<CCTerm*> seen_reps;
        for (CCTerm* t : cc_.all_terms()) {
            if (!t || !t->sort()->real_sort()->equals_sort(vs)) continue;
            if (seen_reps.insert(t->rep()).second) {
                push_cand(t->flat_term(), true, 0);
                if (out.size() >= 8) break;
            }
        }
        // Constants extracted from the formula (plus +/- 1 mod 2^w)
        for (const auto& [cw, cv] : prof.bv_consts) {
            if (cw != w) continue;
            push_cand(th_.bitvec_const(cv, w), false, 1);
            push_cand(th_.bitvec_const((cv + BigInt::one()) & all_ones, w), false, 2);
            push_cand(th_.bitvec_const((cv + all_ones) & all_ones, w), false, 2);
        }
        push_cand(th_.bitvec_const(BigInt::zero(), w), false, 2);
        push_cand(th_.bitvec_const(BigInt::one(), w), false, 3);
        push_cand(th_.bitvec_const(all_ones, w), false, 3);
        if (w >= 2) {
            push_cand(th_.bitvec_const(sign_min, w), false, 4);
            push_cand(th_.bitvec_const(sign_max, w), false, 4);
        }
        return out;
    }

    // 5. Fallback for non-theory sort inside mixed quantifiers (e.g. UFLIA / UFDTLIA):
    // collect up to 6 active ground representatives from CClosure.
    std::unordered_set<CCTerm*> seen_reps;
    for (CCTerm* t : cc_.all_terms()) {
        if (!t || !t->sort()->real_sort()->equals_sort(vs)) continue;
        if (seen_reps.insert(t->rep()).second) {
            push_cand(t->flat_term(), true, 2);
            if (out.size() >= 6) break;
        }
    }
    return out;
}

bool CegqiEngine::instantiate_quant(size_t qidx, bool linar_model_ok, size_t& round_budget) {
    if (round_budget == 0 || qidx >= qt_.quants_.size()) return false;
    if (per_quant_insts_.size() <= qidx) per_quant_insts_.resize(qt_.quants_.size(), 0);
    const bool is_triggerless = qt_.quants_[qidx].patterns.empty();
    const uint32_t per_q_limit = is_triggerless ? kMaxInstPerQuant : 4u;
    if (per_quant_insts_[qidx] >= per_q_limit) return false;

    const auto vars_copy = qt_.quants_[qidx].vars;
    Term* const body = qt_.quants_[qidx].body;
    if (vars_copy.empty() || vars_copy.size() > 4) return false;

    // Require at least one CEGQI-supported sort (Int, Real, Bool, Datatype, BitVec).
    bool has_target_sort = false;
    bool all_theory_sorts = true;
    for (TermVariable* v : vars_copy) {
        Sort* vs = v->sort()->real_sort();
        if (vs->is_int_sort() || vs->is_real_sort() || vs->is_bool_sort() ||
            vs->is_datatype_sort() || vs->is_bitvec_sort()) {
            has_target_sort = true;
        } else {
            all_theory_sorts = false;
        }
    }
    if (!has_target_sort) return false;

    QuantProfile prof;
    extract_profile(body, vars_copy, prof);

    // Avoid blindly spawning nested quantifiers via exploratory `score == 0` guesses!
    bool has_nested_quant = false;
    {
        std::vector<Term*> qst{body};
        std::unordered_set<Term*> qvis;
        while (!qst.empty() && qvis.size() < 64) {
            Term* cur = qst.back(); qst.pop_back();
            if (!cur || !qvis.insert(cur).second) continue;
            if (cur->is_quantified()) { has_nested_quant = true; break; }
            if (cur->is_annotated()) qst.push_back(cur->as_annot()->subterm());
            else if (cur->is_application()) {
                for (Term* p : cur->as_app()->parameters()) qst.push_back(p);
            }
        }
    }

    // Only emit `score == 0` (unknown-in-model) exploratory instantiations when the quantifier
    // is triggerless, pure-theory sorted, and guided by arithmetic/DT/Bool/BV structure
    // (skip nested-quantifier linear-bound ranges like strong-IH `forall j. 0<=j<=k => forall y. ...`!).
    const bool allow_unknown_emit =
        is_triggerless && !(has_nested_quant && !prof.lin_atoms.empty()) &&
        all_theory_sorts && per_quant_insts_[qidx] < (has_nested_quant ? 1u : 4u) &&
        (!prof.lin_atoms.empty() || !prof.dt_tested_ctors.empty() ||
         std::any_of(vars_copy.begin(), vars_copy.end(), [](TermVariable* v) {
             Sort* s = v->sort()->real_sort();
             return s->is_bool_sort() || s->is_bitvec_sort();
         }));

    struct Witness {
        int score = 0; // -2 trail conflict, -1 model counterexample, 0 unknown
        int sym_rank = 0; // 0 if any symbolic term, 1 if pure concrete constants
        int prio_sum = 0;
        std::unordered_map<TermVariable*, Term*> subst;
    };
    std::vector<Witness> witnesses;
    size_t eval_budget = 64;
    std::unordered_map<TermVariable*, Term*> cur_subst;

    auto search = [&](auto& self, size_t vi, bool any_sym, int prio_sum) -> void {
        if (eval_budget == 0 || engine_.is_termination_requested()) return;
        if (vi == vars_copy.size()) {
            --eval_budget;
            Term* inst = substitute_term(th_, body, cur_subst);
            if (qt_.inst_seen_.count(inst)) return;
            int gsc = qt_.eval_ground_status(inst);
            if (gsc > 0) return; // already satisfied on trail
            if (gsc < 0) {
                witnesses.push_back({-2, any_sym ? 0 : 1, prio_sum, cur_subst});
                return;
            }
            int msc = eval_in_model(body, cur_subst, linar_model_ok);
            if (msc > 0) return; // satisfied in current ground model
            if (msc < 0) {
                witnesses.push_back({-1, any_sym ? 0 : 1, prio_sum, cur_subst});
            } else if (allow_unknown_emit && witnesses.size() < 8) {
                witnesses.push_back({0, any_sym ? 0 : 1, prio_sum, cur_subst});
            }
            return;
        }

        auto cands = collect_candidates_for_var(vars_copy[vi], prof, cur_subst, linar_model_ok);
        if (cands.empty()) return;
        std::sort(cands.begin(), cands.end(), [](const ScoredCand& a, const ScoredCand& b) {
            if (a.priority != b.priority) return a.priority < b.priority;
            if (a.is_symbolic != b.is_symbolic) return a.is_symbolic > b.is_symbolic;
            return a.term->id() < b.term->id();
        });
        const size_t branch_cap = (vars_copy.size() == 1) ? 24 : (vi == 0 ? 8 : 4);
        const size_t lim = std::min(cands.size(), branch_cap);
        for (size_t ci = 0; ci < lim && eval_budget > 0; ++ci) {
            cur_subst[vars_copy[vi]] = cands[ci].term;
            self(self, vi + 1, any_sym || cands[ci].is_symbolic, prio_sum + cands[ci].priority);
            cur_subst.erase(vars_copy[vi]);
        }
    };

    search(search, 0, false, 0);
    if (witnesses.empty()) return false;

    std::sort(witnesses.begin(), witnesses.end(), [](const Witness& a, const Witness& b) {
        if (a.score != b.score) return a.score < b.score;
        if (a.sym_rank != b.sym_rank) return a.sym_rank < b.sym_rank;
        return a.prio_sum < b.prio_sum;
    });

    // If we found any conflict or model counterexample (< 0), only emit those (never unknown).
    const bool has_ce = (witnesses.front().score < 0);
    const size_t max_emit = has_ce ? 4 : 2;
    size_t emitted = 0;
    for (const auto& w : witnesses) {
        if (emitted >= max_emit || round_budget == 0) break;
        if (has_ce && w.score >= 0) break;
        if (qidx >= qt_.quants_.size() || per_quant_insts_[qidx] >= per_q_limit) break;
        if (engine_.is_termination_requested() || engine_.is_unsat() || engine_.has_conflict()) break;
        // Mark CEGQI-synthesized terms at least gen 1 (never 0) and ONLY mark true trail
        // conflicts (score <= -2) as is_conflict so model guesses cannot un-throttle a loop!
        uint16_t ceg_gen = std::max<uint16_t>(qt_.compute_subst_gen(w.subst), static_cast<uint16_t>(1));
        if (qt_.emit_quant_inst(qidx, w.subst, ceg_gen, /*is_conflict=*/(w.score <= -2))) {
            ++per_quant_insts_[qidx];
            ++emitted;
            --round_budget;
        }
    }
    return emitted > 0;
}

bool CegqiEngine::run_round() {
    if (total_rounds_ >= kMaxTotalRounds || engine_.is_termination_requested()) {
        return false;
    }
    if (qt_.quants_.empty()) return false;
    if (per_quant_insts_.size() < qt_.quants_.size()) {
        per_quant_insts_.resize(qt_.quants_.size(), 0);
    }

    const bool linar_model_ok = !linar_.has_non_integral_int_var();

    // Prioritize triggerless & bound-constrained quantifiers first, then other theory-sorted quantifiers.
    std::vector<size_t> order;
    order.reserve(qt_.quants_.size());
    for (size_t i = 0; i < qt_.quants_.size(); ++i) {
        const auto& qe = qt_.quants_[i];
        if (!engine_.is_true(qe.guard_lit)) continue;
        if (qe.vars.empty() || qe.vars.size() > 4) continue;
        if (qe.body == th_.true_term()) continue;
        if (qe.is_throttled) continue;
        if (qe.inst_count >= qt_.max_inst_per_quant_) continue;
        const bool is_triggerless = qe.patterns.empty();
        // Skip triggered looping/already-active/user-pattern UF+theory axioms so CEGQI
        // focuses on triggerless or uninstantiated bounded quantifiers instead of feeding loops.
        if (!is_triggerless) {
            if (qe.has_looping_pattern || qe.inst_count >= 8) continue;
            if (qe.has_user_patterns && qe.bound_constraints.empty() && qe.inst_count > 0) continue;
            if (per_quant_insts_[i] >= 4u) continue;
        } else if (per_quant_insts_[i] >= kMaxInstPerQuant) {
            continue;
        }
        if (qt_.term_contains_sygus_inst_skolem(qe.body)) continue;
        // Skip user-pattern quantifiers that have NO bound constraints & NO pure-theory/Bool/DT/BV triggerless vars
        // unless they are single-var/small numeric/Bool/DT/BV quantifiers.
        bool has_target = false;
        for (TermVariable* v : qe.vars) {
            Sort* vs = v->sort()->real_sort();
            if (vs->is_int_sort() || vs->is_real_sort() || vs->is_bool_sort() ||
                vs->is_datatype_sort() || vs->is_bitvec_sort()) {
                has_target = true;
                break;
            }
        }
        if (!has_target) continue;
        order.push_back(i);
    }
    if (order.empty()) return false;

    std::stable_sort(order.begin(), order.end(), [&](size_t a, size_t b) {
        const auto& qa = qt_.quants_[a];
        const auto& qb = qt_.quants_[b];
        int ta = qa.patterns.empty() ? 0 : (!qa.bound_constraints.empty() ? 1 : (qa.has_user_patterns ? 3 : 2));
        int tb = qb.patterns.empty() ? 0 : (!qb.bound_constraints.empty() ? 1 : (qb.has_user_patterns ? 3 : 2));
        if (ta != tb) return ta < tb;
        return per_quant_insts_[a] < per_quant_insts_[b];
    });

    size_t budget = kMaxInstPerRound;
    bool added_any = false;
    for (size_t qi : order) {
        if (budget == 0 || engine_.is_termination_requested() ||
            engine_.is_unsat() || engine_.has_conflict()) {
            break;
        }
        if (instantiate_quant(qi, linar_model_ok, budget)) {
            added_any = true;
        }
    }
    if (added_any) {
        ++total_rounds_;
    }
    return added_any;
}

} // namespace helix

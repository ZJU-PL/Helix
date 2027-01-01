#include "convert/clausifier.hpp"
#include "convert/clausifier_internal.hpp"
#include "convert/core_preproc.hpp"
#include "convert/ite_flattener.hpp"
#include "convert/lambda_lift.hpp"
#include "logic/exceptions.hpp"
#include "logic/pb_utils.hpp"
#include "logic/smtlib_constants.hpp"
#include "logic/term_utils.hpp"
#include "proof/proof_tracker.hpp"
#include "proof/resolute_rules.hpp"
#include "theory/quant/quantifier_theory.hpp"
#include "theory/specrels/special_relations_theory.hpp"
#include "theory/strings/string_rewriter.hpp"
#include "theory/strings/string_state.hpp"
#include "theory/strings/string_theory.hpp"

#include <algorithm>
#include <functional>
#include <map>

namespace helix {

bool Clausifier::is_pure_arith_app(const Term* t) const noexcept {
    if (t->is_constant()) return t->sort()->is_numeric_sort();
    if (!t->is_application()) return false;
    std::string_view fn = t->as_app()->function()->name();
    if (fn == smtlib::PLUS || fn == smtlib::MINUS || fn == smtlib::TO_REAL) return true;
    if (fn == smtlib::MUL) {
        // Linear iff at most one non-constant argument
        int non_const = 0;
        for (Term* p : t->as_app()->parameters()) {
            if (!SMTAffineTerm::from_term(p).is_constant()) ++non_const;
        }
        return non_const <= 1;
    }
    if (fn == smtlib::DIVIDE) {
        for (size_t i = 1; i < t->as_app()->num_params(); ++i) {
            SMTAffineTerm d = SMTAffineTerm::from_term(t->as_app()->param(i));
            if (!d.is_constant() || d.constant().is_zero()) return false;
        }
        return true;
    }
    return false;
}

Term* Clausifier::lower_match(Term* root) {
    return transform_term(th_, root, [&](Term* t) -> Term* {
        if (!t->is_match()) return t;
        auto* mt = t->as_match();
        Term* d = mt->data_term();
        Sort* ds = d->sort()->real_sort();
        auto cases = mt->cases();
        // Build nested ite from back to front
        auto make_ctor_subst = [&](const MatchTerm::Case& c) {
            std::unordered_map<TermVariable*, Term*> sub;
            if (!c.constructor) {
                if (!c.vars.empty()) sub[c.vars[0]] = d;
                return sub;
            }
            const DataTypeConstructor* found = nullptr;
            for (const auto& dc : ds->symbol()->dt_constructors()) {
                if (dc.name == c.constructor->name()) { found = &dc; break; }
            }
            if (found) {
                for (size_t k = 0; k < c.vars.size() && k < found->selectors.size(); ++k) {
                    Sort* ss = found->selector_sorts[k]->map_sort(ds->args())->real_sort();
                    Sort* p1[1] = {ds};
                    FunctionSymbol* sf = th_.get_function_with_result(found->selectors[k], {}, ss, p1);
                    sub[c.vars[k]] = th_.term(sf, d);
                }
            }
            return sub;
        };
        Term* acc = substitute_term(th_, cases.back().body, make_ctor_subst(cases.back()));
        for (size_t i = cases.size() - 1; i > 0; --i) {
            const auto& c = cases[i - 1];
            if (!c.constructor) {
                acc = substitute_term(th_, c.body, make_ctor_subst(c));
                continue;
            }
            Term* body = substitute_term(th_, c.body, make_ctor_subst(c));
            std::string_view idx[1] = {c.constructor->name()};
            Sort* p1[1] = {ds};
            FunctionSymbol* tf = th_.get_function_with_result(smtlib::IS, idx, th_.bool_sort(), p1);
            Term* cond = th_.term(tf, d);
            acc = th_.mk_ite(cond, body, acc);
        }
        return acc;
    });
}

Term* Clausifier::preprocess(Term* t) {
    t = expand_definitions(th_, t);
    t = formula_unlet(t);
    t = strip_annotations(t);
    if (term_contains_lambda(t)) {
        std::vector<Term*> axs;
        t = lift_lambdas(th_, t, axs);
        if (!axs.empty()) {
            if (!th_.logic().is_quantified()) {
                throw SMTLIBException("lambda terms that cannot be beta-reduced require a logic with quantifiers");
            }
            for (Term* ax : axs) lambda_axioms_.push_back(ax);
        }
    }
    if (term_contains_datatype(t)) {
        t = lower_match(t);
    }
    if (th_.logic().is_string() && !skip_string_rewrite_) {
        bool has_str = false;
        std::unordered_set<const Term*> vis_s;
        std::vector<const Term*> stk_s{t};
        while (!stk_s.empty() && !has_str) {
            const Term* cur = stk_s.back();
            stk_s.pop_back();
            if (!cur || !vis_s.insert(cur).second) continue;
            Sort* rs = cur->sort()->real_sort();
            if (rs->is_string_sort() || rs->is_reglan_sort()) { has_str = true; break; }
            if (cur->is_constant() && cur->as_const()->is_string()) { has_str = true; break; }
            if (cur->is_application()) {
                auto* a = cur->as_app();
                if (!a->function()->is_uninterpreted() &&
                    strings::StringState::is_string_or_regex_op_name(a->function()->name())) {
                    has_str = true;
                    break;
                }
                for (Term* p : a->parameters()) stk_s.push_back(p);
            } else if (cur->is_quantified()) {
                for (TermVariable* tv : cur->as_quant()->variables()) {
                    Sort* ts = tv->sort()->real_sort();
                    if (ts->is_string_sort() || ts->is_reglan_sort()) { has_str = true; break; }
                }
                stk_s.push_back(cur->as_quant()->subformula());
            } else if (cur->is_annotated()) {
                stk_s.push_back(cur->as_annot()->subterm());
            }
        }
        if (has_str) {
            strings::RegexMatchFn rfn = strings_ ? strings_->regex_match_fn() : nullptr;
            strings::StringRewriter rw(th_, std::move(rfn));
            t = rw.rewrite(t);
        }
    }
    if (th_.logic().is_bit_vector()) {
        bv2int_.clear_axioms();
        // Top-down BV lowering so BvToIntUtils always sees original BitVec sorts!
        std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> memo;
        std::function<Term*(Term*)> lower_td = [&](Term* cur) -> Term* {
            if (auto it = memo.find(cur); it != memo.end()) return it->second;
            Term* res = cur;
            if (BvToIntUtils::sort_has_bv(cur->sort())) {
                res = bv2int_.lower_term(cur);
            } else if (cur->is_application()) {
                auto* app = cur->as_app();
                std::string_view fn = app->function()->name();
                auto ps = app->parameters();
                bool has_bv_arg = false;
                for (Term* p : ps) {
                    if (BvToIntUtils::sort_has_bv(p->sort())) { has_bv_arg = true; break; }
                }
                if (has_bv_arg) {
                    res = bv2int_.lower_term(cur);
                } else if (fn == smtlib::AND || fn == smtlib::OR || fn == smtlib::NOT ||
                           fn == smtlib::IMPLIES || fn == smtlib::XOR || fn == smtlib::ITE ||
                           fn == smtlib::EQUALS || fn == smtlib::DISTINCT ||
                           fn == smtlib::LEQ || fn == smtlib::LT || fn == smtlib::GEQ || fn == smtlib::GT ||
                           fn == smtlib::PLUS || fn == smtlib::MINUS || fn == smtlib::MUL ||
                           fn == smtlib::DIV || fn == smtlib::MOD || fn == smtlib::DIVIDE ||
                           fn == smtlib::ABS || fn == smtlib::TO_INT || fn == smtlib::TO_REAL ||
                           fn == smtlib::IS_INT || fn == smtlib::DIVISIBLE ||
                           fn == smtlib::SELECT || fn == smtlib::STORE || fn == smtlib::DIFF ||
                           app->function()->is_uninterpreted()) {
                    std::vector<Term*> nps;
                    nps.reserve(ps.size());
                    bool changed = false;
                    for (Term* p : ps) {
                        Term* np = lower_td(p);
                        if (np != p) changed = true;
                        nps.push_back(np);
                    }
                    if (changed) res = th_.term(app->function(), nps);
                }
            } else if (cur->is_quantified()) {
                // Do not run BvToIntUtils inside quantified formulas: BvToIntUtils creates
                // global @bvbit constants and free-variable range axioms, which are unsound
                // for bound BV variables. Keep quantified BV subformulas unlowered and mark
                // non-quantifier incompleteness so MBQI cannot certify a bogus SAT result.
                auto* q = cur->as_quant();
                bool has_bv = false;
                for (TermVariable* v : q->variables()) {
                    if (BvToIntUtils::sort_has_bv(v->sort())) { has_bv = true; break; }
                }
                if (!has_bv) {
                    std::unordered_set<Term*> vis;
                    std::vector<Term*> st{q->subformula()};
                    while (!st.empty() && !has_bv) {
                        Term* x = st.back(); st.pop_back();
                        if (!x || !vis.insert(x).second) continue;
                        if (BvToIntUtils::sort_has_bv(x->sort())) { has_bv = true; break; }
                        if (x->is_application()) for (Term* p : x->as_app()->parameters()) st.push_back(p);
                        else if (x->is_quantified()) st.push_back(x->as_quant()->subformula());
                        else if (x->is_let()) {
                            st.push_back(x->as_let()->subterm());
                            for (Term* v : x->as_let()->values()) st.push_back(v);
                        } else if (x->is_annotated()) st.push_back(x->as_annot()->subterm());
                    }
                }
                if (has_bv) {
                    saw_incomplete_ = true;
                    saw_nonquant_incomplete_ = true;
                    res = cur;
                } else {
                    Term* nb = lower_td(q->subformula());
                    if (nb != q->subformula()) res = th_.quantified_formula(q->quantifier(), q->variables(), nb);
                }
            }
            memo[cur] = res;
            return res;
        };
        t = lower_td(t);
    }
    return t;
}

Term* Clausifier::lift_term_ites_and_aux(Term* t, const SourceAnnotation* source) {
    if (t->is_constant() || t->is_variable()) return t;
    if (t->is_quantified()) return t;
    if (!t->is_application()) return t;
    if (!t->sort()->is_bool_sort()) {
        if (auto it = lift_cache_.find(t); it != lift_cache_.end()) {
            return it->second;
        }
    }

    auto* app = t->as_app();
    FunctionSymbol* fn = app->function();
    std::string_view name = fn->name();

    // Non-boolean term ITE: introduce fresh proxy variable p with c => p=then, !c => p=else
    if (!fn->is_uninterpreted() && name == smtlib::ITE && !t->sort()->is_bool_sort() && app->num_params() == 3) {
        if (auto it = ite_proxy_map_.find(t); it != ite_proxy_map_.end()) {
            return it->second;
        }
        std::string pname = "@ite." + std::to_string(ite_ctr_++);
        FunctionSymbol* pfun = th_.get_or_create_fresh_aux_fun(pname, {}, t->sort());
        Term* p = th_.term(pfun);
        ite_proxy_map_[t] = p;
        ite_proxy_order_.push_back(t);

        // Flatten nested non-Boolean ITE trees directly into
        // branch clauses (pruning dead branches and skipping shared inner ITE nodes).
        if (ite_flattening_ && !engine_.is_proof_generation_enabled()) {
            std::vector<IteBranch> branches;
            if (flatten_nested_ite(th_, t, shared_terms_, branches, 32) && branches.size() >= 2) {
                for (const auto& br : branches) {
                    std::vector<Literal> cl;
                    cl.reserve(br.conds.size() + 1);
                    bool taut = false;
                    for (const auto& [cond, req] : br.conds) {
                        Literal clit = get_literal(cond, true, true, source);
                        Literal guard = req ? clit.negate() : clit;
                        if (guard == true_lit_) { taut = true; break; }
                        if (guard != false_lit_) cl.push_back(guard);
                    }
                    if (taut) continue;
                    Term* leaf_lifted = lift_term_ites_and_aux(br.leaf, source);
                    cl.push_back(encode_eq(p, leaf_lifted, source));
                    add_clause(std::move(cl), source, t);
                }
                return p;
            }
        }

        Literal c_lit = get_literal(app->param(0), true, true, source);
        Term* then_t = lift_term_ites_and_aux(app->param(1), source);
        Term* else_t = lift_term_ites_and_aux(app->param(2), source);
        Literal eq_t = encode_eq(p, then_t, source);
        Literal eq_e = encode_eq(p, else_t, source);
        add_taut_clause({c_lit.negate(), eq_t}, source, t, "ite1");
        add_taut_clause({c_lit, eq_e}, source, t, "ite2");
        return p;
    }

    // Recurse on children first for non-boolean applications (fast iterative path for deep unary
    // chains like f^10000(x) and deep left/right-skewed +/- chains like (+ (+ x 0) 0)...!).
    if (!t->sort()->is_bool_sort()) {
        if ((app->num_params() == 1 && name != smtlib::ABS && name != smtlib::TO_INT) ||
            ((name == smtlib::PLUS || name == smtlib::MINUS) && app->num_params() == 2)) {
            struct ChainFrame {
                ApplicationTerm* app;
                uint32_t follow_idx;
            };
            std::vector<ChainFrame> chain;
            Term* cur = t;
            while (cur->is_application() && !cur->sort()->is_bool_sort()) {
                auto* ca = cur->as_app();
                std::string_view cn = ca->function()->name();
                if (ca->num_params() == 1 && cn != smtlib::ITE && cn != smtlib::ABS && cn != smtlib::TO_INT) {
                    chain.push_back({ca, 0});
                    cur = ca->param(0);
                } else if ((cn == smtlib::PLUS || cn == smtlib::MINUS) && ca->num_params() == 2) {
                    bool p0_leaf = ca->param(0)->is_constant() || ca->param(0)->is_variable();
                    bool p1_leaf = ca->param(1)->is_constant() || ca->param(1)->is_variable();
                    if (p1_leaf && !p0_leaf) {
                        chain.push_back({ca, 0});
                        cur = ca->param(0);
                    } else if (p0_leaf && !p1_leaf) {
                        chain.push_back({ca, 1});
                        cur = ca->param(1);
                    } else {
                        break;
                    }
                } else {
                    break;
                }
            }
            if (chain.size() >= 8) {
                Term* lifted = lift_term_ites_and_aux(cur, source);
                bool ch = (lifted != cur);
                for (size_t i = chain.size(); i > 0; --i) {
                    const ChainFrame& cf = chain[i - 1];
                    if (!ch) {
                        lifted = cf.app;
                    } else if (cf.app->num_params() == 1) {
                        lifted = th_.term(cf.app->function(), lifted);
                    } else if (cf.follow_idx == 0) {
                        lifted = th_.term(cf.app->function(), lifted, cf.app->param(1));
                    } else {
                        lifted = th_.term(cf.app->function(), cf.app->param(0), lifted);
                    }
                }
                if (lift_cache_.find(t) == lift_cache_.end()) {
                    lift_cache_[t] = lifted;
                    lift_cache_order_.push_back(t);
                }
                return lifted;
            }
        }
        std::vector<Term*> nps;
        nps.reserve(app->num_params());
        bool changed = false;
        for (Term* p : app->parameters()) {
            Term* np = lift_term_ites_and_aux(p, source);
            if (np != p) changed = true;
            nps.push_back(np);
        }
        Term* cur = changed ? th_.term(fn, nps) : t;

        // Normalize special integer/real operators via defining axioms
        if (!fn->is_uninterpreted() && name == smtlib::ABS && nps.size() == 1) {
            if (auto it = arith_aux_map_.find(cur); it != arith_aux_map_.end()) return it->second;
            Term* a = nps[0];
            if (a->is_constant()) {
                return th_.constant(a->as_const()->rational().abs(), a->sort());
            }
            if (!engine_.is_proof_generation_enabled()) {
                SMTAffineTerm aa = SMTAffineTerm::from_term(a);
                if (aa.is_constant()) {
                    return th_.constant(aa.constant().abs(), a->sort());
                }
            }
            Term* zero = th_.constant(Rational::zero(), a->sort());
            Sort* s2[2] = {a->sort(), a->sort()};
            Term* ge0 = th_.term(th_.get_function(smtlib::GEQ, s2), a, zero);
            Term* neg_a = th_.term(th_.get_function(smtlib::MINUS, std::array<Sort*, 1>{a->sort()}), a);
            Term* ite = th_.mk_ite(ge0, a, neg_a);
            Term* res = lift_term_ites_and_aux(ite, source);
            arith_aux_map_[cur] = res;
            arith_aux_order_.push_back(cur);
            return res;
        }
        if (name == smtlib::TO_INT && nps.size() == 1) {
            if (auto it = arith_aux_map_.find(cur); it != arith_aux_map_.end()) return it->second;
            Term* r = nps[0];
            if (r->is_constant()) {
                return th_.numeral(r->as_const()->rational().floor().numerator(), th_.int_sort());
            }
            if (r->is_application() && r->as_app()->function()->name() == smtlib::TO_REAL &&
                r->as_app()->num_params() == 1 && r->as_app()->param(0)->sort()->is_int_sort()) {
                return r->as_app()->param(0);
            }
            SMTAffineTerm ra = SMTAffineTerm::from_term(r);
            if (ra.is_constant()) {
                return th_.numeral(ra.constant().floor().numerator(), th_.int_sort());
            }
            if (ra.is_integral()) {
                bool all_int_vars = true;
                for (const auto& e : ra.summands()) {
                    if (!e.key->sort()->is_int_sort()) { all_int_vars = false; break; }
                }
                if (all_int_vars) {
                    return ra.to_term(th_, th_.int_sort());
                }
            }
            FunctionSymbol* qfun = th_.get_or_create_fresh_aux_fun("@to_int", {}, th_.int_sort());
            Term* q = th_.term(qfun);
            arith_aux_map_[cur] = q;
            arith_aux_order_.push_back(cur);
            Term* qr = th_.promote_to_real(q);
            Sort* r2[2] = {th_.real_sort(), th_.real_sort()};
            // qr <= r < qr + 1
            Term* c1 = th_.term(th_.get_function(smtlib::LEQ, r2), qr, r);
            Term* qr1 = th_.term(th_.get_function(smtlib::PLUS, r2), qr, th_.constant(Rational::one(), th_.real_sort()));
            Term* c2 = th_.term(th_.get_function(smtlib::LT, r2), r, qr1);
            if (engine_.is_proof_generation_enabled()) {
                ProofTracker pt(th_, true);
                Term* cur_r = th_.promote_to_real(cur);
                Term* c1_o = th_.term(th_.get_function(smtlib::LEQ, r2), cur_r, r);
                Term* cur_r1 = th_.term(th_.get_function(smtlib::PLUS, r2), cur_r, th_.constant(Rational::one(), th_.real_sort()));
                Term* c2_o = th_.term(th_.get_function(smtlib::LT, r2), r, cur_r1);
                Term* eq_cq = pt.rewrite_rule(ResoluteRule::EXPAND, cur, q);
                Term* eq_tr = (cur_r != qr)
                    ? pt.congruence(cur_r, qr, std::array<Term*, 1>{cur}, std::array<Term*, 1>{q}, std::array<Term*, 1>{eq_cq})
                    : eq_cq;
                Term* ax1 = pt.axiom(ResoluteRule::TO_INT_HIGH, std::array<Term*, 1>{c1_o});
                Term* eq_c1 = pt.congruence(c1_o, c1, std::array<Term*, 2>{cur_r, r}, std::array<Term*, 2>{qr, r},
                                            std::array<Term*, 2>{eq_tr, nullptr});
                Term* pf1 = pt.modus_ponens(ax1, c1_o, c1, eq_c1);
                Term* ax2 = pt.axiom(ResoluteRule::TO_INT_LOW, std::array<Term*, 1>{c2_o});
                Term* eq_p = pt.congruence(cur_r1, qr1,
                                           std::array<Term*, 2>{cur_r, th_.constant(Rational::one(), th_.real_sort())},
                                           std::array<Term*, 2>{qr, th_.constant(Rational::one(), th_.real_sort())},
                                           std::array<Term*, 2>{eq_tr, nullptr});
                Term* eq_c2 = pt.congruence(c2_o, c2, std::array<Term*, 2>{r, cur_r1}, std::array<Term*, 2>{r, qr1},
                                            std::array<Term*, 2>{nullptr, eq_p});
                Term* pf2 = pt.modus_ponens(ax2, c2_o, c2, eq_c2);
                assert_pos(c1, source, pf1);
                assert_pos(c2, source, pf2);
            } else {
                assert_pos(c1, source);
                assert_pos(c2, source);
            }
            return q;
        }
        if ((name == smtlib::DIV || name == smtlib::MOD) && nps.size() >= 2) {
            if (auto it = arith_aux_map_.find(cur); it != arith_aux_map_.end()) return it->second;
            Term* a = nps[0];
            Term* b = nps[1];
            // Support chained left-assoc div
            for (size_t i = 2; i < nps.size(); ++i) {
                a = lift_term_ites_and_aux(th_.term(fn, a, b), source);
                b = nps[i];
            }
            SMTAffineTerm ba = SMTAffineTerm::from_term(b);
            SMTAffineTerm aa = SMTAffineTerm::from_term(a);
            if (aa.is_constant() && ba.is_constant() && !ba.constant().is_zero()) {
                BigInt ai = aa.constant().numerator();
                BigInt bi = ba.constant().numerator();
                BigInt val = (name == smtlib::DIV) ? BigInt::smt_div(ai, bi) : BigInt::smt_mod(ai, bi);
                return th_.numeral(val, th_.int_sort());
            }
            if (ba.is_constant() && !ba.constant().is_zero()) {
                BigInt bi = ba.constant().numerator();
                BigInt abs_b = bi.abs();
                // Canonicalize negative divisors: Euclidean division satisfies
                // div(a, -b) = -div(a, |b|) and mod(a, -b) = mod(a, |b|).
                Sort* i2[2] = {th_.int_sort(), th_.int_sort()};
                Term* abs_b_term = th_.numeral(abs_b, th_.int_sort());
                Term* div_key = th_.term(th_.get_function(smtlib::DIV, i2), a, abs_b_term);
                Term* q = nullptr;
                if (auto qit = arith_aux_map_.find(div_key); qit != arith_aux_map_.end()) {
                    q = qit->second;
                } else {
                    FunctionSymbol* qfun = th_.get_or_create_fresh_aux_fun("@div", {}, th_.int_sort());
                    q = th_.term(qfun);
                    arith_aux_map_[div_key] = q;
                    arith_aux_order_.push_back(div_key);
                    // a - |b|*q >= 0  and  a - |b|*q < |b|
                    Term* bq = th_.term(th_.get_function(smtlib::MUL, i2), abs_b_term, q);
                    Term* rem = th_.term(th_.get_function(smtlib::MINUS, i2), a, bq);
                    Term* zero_i = th_.numeral(0, th_.int_sort());
                    Term* c_lo = th_.term(th_.get_function(smtlib::GEQ, i2), rem, zero_i);
                    Term* c_hi = th_.term(th_.get_function(smtlib::LT, i2), rem, abs_b_term);
                    if (engine_.is_proof_generation_enabled()) {
                        ProofTracker pt(th_, true);
                        Term* bq_o = th_.term(th_.get_function(smtlib::MUL, i2), abs_b_term, div_key);
                        Term* rem_o = th_.term(th_.get_function(smtlib::MINUS, i2), a, bq_o);
                        Term* lo_o = th_.term(th_.get_function(smtlib::GEQ, i2), rem_o, zero_i);
                        Term* hi_o = th_.term(th_.get_function(smtlib::LT, i2), rem_o, abs_b_term);
                        Term* eq_dq = pt.rewrite_rule(ResoluteRule::EXPAND, div_key, q);
                        Term* eq_bq = pt.congruence(bq_o, bq, std::array<Term*, 2>{abs_b_term, div_key},
                                                    std::array<Term*, 2>{abs_b_term, q}, std::array<Term*, 2>{nullptr, eq_dq});
                        Term* eq_rm = pt.congruence(rem_o, rem, std::array<Term*, 2>{a, bq_o},
                                                    std::array<Term*, 2>{a, bq}, std::array<Term*, 2>{nullptr, eq_bq});
                        Term* eq_lo = pt.congruence(lo_o, c_lo, std::array<Term*, 2>{rem_o, zero_i},
                                                    std::array<Term*, 2>{rem, zero_i}, std::array<Term*, 2>{eq_rm, nullptr});
                        Term* eq_hi = pt.congruence(hi_o, c_hi, std::array<Term*, 2>{rem_o, abs_b_term},
                                                    std::array<Term*, 2>{rem, abs_b_term}, std::array<Term*, 2>{eq_rm, nullptr});
                        Term* pf_lo = pt.modus_ponens(pt.axiom(ResoluteRule::DIV_LOW, std::array<Term*, 1>{lo_o}), lo_o, c_lo, eq_lo);
                        Term* pf_hi = pt.modus_ponens(pt.axiom(ResoluteRule::DIV_HIGH, std::array<Term*, 1>{hi_o}), hi_o, c_hi, eq_hi);
                        assert_pos(c_lo, source, pf_lo);
                        assert_pos(c_hi, source, pf_hi);
                    } else {
                        assert_pos(c_lo, source);
                        assert_pos(c_hi, source);
                    }
                }
                if (name == smtlib::DIV) {
                    if (bi.is_negative()) {
                        Term* neg_q = th_.term(th_.get_function(smtlib::MINUS, std::array<Sort*, 1>{th_.int_sort()}), q);
                        arith_aux_map_[cur] = neg_q;
                        arith_aux_order_.push_back(cur);
                        return neg_q;
                    }
                    return q;
                }
                Term* bq = th_.term(th_.get_function(smtlib::MUL, i2), abs_b_term, q);
                Term* rem = th_.term(th_.get_function(smtlib::MINUS, i2), a, bq);
                arith_aux_map_[cur] = rem;
                arith_aux_order_.push_back(cur);
                return rem;
            }
            // Non-constant divisor -> nonlinear arithmetic (emit exact Euclidean div/mod axioms & register with NonlinearSolve)
            if (ba.is_constant() && ba.constant().is_zero()) {
                return (nps.size() > 2) ? th_.term(fn, a, b) : cur;
            }
            Sort* int_s = th_.int_sort();
            Sort* i2[2] = {int_s, int_s};
            Term* a_can = aa.to_term(th_, int_s);
            Term* b_can = ba.to_term(th_, int_s);
            Term* div_term = th_.term(th_.get_function(smtlib::DIV, i2), a_can, b_can);
            Term* mod_term = th_.term(th_.get_function(smtlib::MOD, i2), a_can, b_can);
            linar_.register_nl_divmod(a_can, b_can, div_term, name == smtlib::MOD ? mod_term : nullptr);
            Term* out = (name == smtlib::DIV) ? div_term : mod_term;
            if (!arith_aux_map_.count(div_term)) {
                arith_aux_map_[div_term] = div_term;
                arith_aux_order_.push_back(div_term);
                Term* zero = th_.numeral(0, int_s);
                Term* b_eq_0 = th_.mk_eq(b_can, zero);
                Term* b_le_0 = th_.term(th_.get_function(smtlib::LEQ, i2), b_can, zero);
                Term* b_ge_0 = th_.term(th_.get_function(smtlib::GEQ, i2), b_can, zero);
                Term* bq = lift_term_ites_and_aux(th_.term(th_.get_function(smtlib::MUL, i2), b_can, div_term), source);
                Term* bq_raw = th_.term(th_.get_function(smtlib::MUL, i2), b_can, div_term);
                // div-low: b = 0 \/ b * (div a b) <= a
                Term* lo_ineq = th_.term(th_.get_function(smtlib::LEQ, i2), bq, a_can);
                Term* lo_raw = th_.term(th_.get_function(smtlib::LEQ, i2), bq_raw, a_can);
                Term* lo_cl = th_.mk_or(b_eq_0, lo_ineq);
                // div-high (b > 0): b = 0 \/ b <= 0 \/ a < b * (div a b) + b
                Term* bq_plus_b = th_.term(th_.get_function(smtlib::PLUS, i2), bq, b_can);
                Term* bq_plus_b_raw = th_.term(th_.get_function(smtlib::PLUS, i2), bq_raw, b_can);
                Term* hip_ineq = th_.term(th_.get_function(smtlib::LT, i2), a_can, bq_plus_b);
                Term* hip_raw = th_.term(th_.get_function(smtlib::LT, i2), a_can, bq_plus_b_raw);
                Term* hip_cl = th_.mk_or(std::array<Term*, 3>{b_eq_0, b_le_0, hip_ineq});
                // div-high (b < 0): b = 0 \/ b >= 0 \/ a < b * (div a b) - b
                Term* bq_minus_b = th_.term(th_.get_function(smtlib::MINUS, i2), bq, b_can);
                Term* bq_minus_b_raw = th_.term(th_.get_function(smtlib::MINUS, i2), bq_raw, b_can);
                Term* hin_ineq = th_.term(th_.get_function(smtlib::LT, i2), a_can, bq_minus_b);
                Term* hin_raw = th_.term(th_.get_function(smtlib::LT, i2), a_can, bq_minus_b_raw);
                Term* hin_cl = th_.mk_or(std::array<Term*, 3>{b_eq_0, b_ge_0, hin_ineq});
                if (engine_.is_proof_generation_enabled() && bq == bq_raw) {
                    ProofTracker pt(th_, true);
                    Term* lo_pf = pt.axiom(ResoluteRule::DIV_LOW, std::array<Term*, 2>{b_eq_0, lo_raw});
                    Term* hip_pf = pt.axiom(ResoluteRule::DIV_HIGH, std::array<Term*, 3>{b_eq_0, b_le_0, hip_raw});
                    Term* hin_pf = pt.axiom(ResoluteRule::DIV_HIGH, std::array<Term*, 3>{b_eq_0, b_ge_0, hin_raw});
                    if (lo_cl != th_.term(th_.or_fun(), b_eq_0, lo_raw)) lo_pf = nullptr;
                    if (hip_cl != th_.term(th_.or_fun(), std::array<Term*, 3>{b_eq_0, b_le_0, hip_raw})) hip_pf = nullptr;
                    if (hin_cl != th_.term(th_.or_fun(), std::array<Term*, 3>{b_eq_0, b_ge_0, hin_raw})) hin_pf = nullptr;
                    assert_pos(lo_cl, source, lo_pf);
                    assert_pos(hip_cl, source, hip_pf);
                    assert_pos(hin_cl, source, hin_pf);
                } else {
                    assert_pos(lo_cl, source);
                    assert_pos(hip_cl, source);
                    assert_pos(hin_cl, source);
                }
            }
            if (name == smtlib::MOD && !arith_aux_map_.count(mod_term)) {
                arith_aux_map_[mod_term] = mod_term;
                arith_aux_order_.push_back(mod_term);
                Term* zero = th_.numeral(0, int_s);
                Term* b_eq_0 = th_.mk_eq(b_can, zero);
                Term* bq_raw = th_.term(th_.get_function(smtlib::MUL, i2), b_can, div_term);
                Term* bq = lift_term_ites_and_aux(bq_raw, source);
                Term* sum = th_.term(th_.get_function(smtlib::PLUS, i2), bq, mod_term);
                Term* eq_m = th_.mk_eq(a_can, sum);
                // mod-def: b = 0 \/ a = b * (div a b) + (mod a b)
                Term* mod_cl = th_.mk_or(b_eq_0, eq_m);
                Term* mod_pf = nullptr;
                if (engine_.is_proof_generation_enabled() && bq == bq_raw &&
                    mod_cl == th_.term(th_.or_fun(), b_eq_0, eq_m)) {
                    ProofTracker pt(th_, true);
                    mod_pf = pt.axiom(ResoluteRule::MOD_DEF, std::array<Term*, 2>{b_eq_0, eq_m});
                }
                assert_pos(mod_cl, source, mod_pf);
            }
            arith_aux_map_[cur] = out;
            arith_aux_order_.push_back(cur);
            if (t != cur && t != out && !arith_aux_map_.count(t)) {
                arith_aux_map_[t] = out;
                arith_aux_order_.push_back(t);
            }
            return out;
        }
        if (name == smtlib::MUL && nps.size() >= 2) {
            int non_const = 0;
            for (Term* p : nps) {
                if (!SMTAffineTerm::from_term(p).is_constant()) ++non_const;
            }
            if (non_const >= 2) {
                // Expand polynomial multiplication (bounded) & sort monomial factors canonically (poly*)
                Sort* s = cur->sort()->real_sort();
                Sort* s2[2] = {s, s};
                FunctionSymbol* mul_f = th_.get_function(smtlib::MUL, s2);
                auto to_monos = [&](Term* term) -> std::vector<std::pair<Rational, std::vector<Term*>>> {
                    SMTAffineTerm aff = SMTAffineTerm::from_term(term);
                    std::vector<std::pair<Rational, std::vector<Term*>>> out;
                    if (!aff.constant().is_zero()) out.push_back({aff.constant(), {}});
                    for (const auto& e : aff.summands()) {
                        std::vector<Term*> facs;
                        std::vector<Term*> st{e.key};
                        while (!st.empty()) {
                            Term* x = st.back(); st.pop_back();
                            if (x->is_application() && x->as_app()->function()->name() == smtlib::MUL) {
                                for (Term* xp : x->as_app()->parameters()) st.push_back(xp);
                            } else if (x->is_application() && x->as_app()->function()->name() == smtlib::TO_REAL && x->as_app()->num_params() == 1) {
                                st.push_back(x->as_app()->param(0));
                            } else if (x->is_constant()) {
                                // Handled below if needed
                                facs.push_back(x);
                            } else {
                                facs.push_back(x);
                            }
                        }
                        out.push_back({e.value, std::move(facs)});
                    }
                    return out;
                };
                std::vector<std::pair<Rational, std::vector<Term*>>> acc{{Rational::one(), {}}};
                bool ok = true;
                for (Term* p : nps) {
                    auto pm = to_monos(p);
                    if (acc.size() * pm.size() > 32) { ok = false; break; }
                    std::vector<std::pair<Rational, std::vector<Term*>>> next;
                    for (const auto& [c1, f1] : acc) {
                        for (const auto& [c2, f2] : pm) {
                            Rational nc = c1.mul(c2);
                            std::vector<Term*> nf;
                            nf.reserve(f1.size() + f2.size());
                            for (Term* x : f1) {
                                if (x->is_constant()) nc = nc.mul(x->as_const()->rational());
                                else nf.push_back(x);
                            }
                            for (Term* x : f2) {
                                if (x->is_constant()) nc = nc.mul(x->as_const()->rational());
                                else nf.push_back(x);
                            }
                            if (nc.is_zero()) continue;
                            std::sort(nf.begin(), nf.end(), [](Term* a, Term* b) {
                                return a->id() < b->id();
                            });
                            next.push_back({std::move(nc), std::move(nf)});
                        }
                    }
                    acc = std::move(next);
                }
                if (ok) {
                    SMTAffineTerm res;
                    for (const auto& [c, facs] : acc) {
                        if (facs.empty()) {
                            res.add(c);
                        } else if (facs.size() == 1) {
                            res.add(c, facs[0]);
                        } else {
                            Term* m = th_.term(mul_f, facs);
                            linar_.register_nl_mul(m, facs);
                            res.add(c, m);
                        }
                    }
                    return res.to_term(th_, s);
                }
                saw_incomplete_ = true;
                saw_nonquant_incomplete_ = true;
            }
        }
        if (name == smtlib::DIVIDE && nps.size() >= 2) {
            bool non_const_den = false;
            for (size_t i = 1; i < nps.size(); ++i) {
                if (!SMTAffineTerm::from_term(nps[i]).is_constant()) non_const_den = true;
            }
            if (non_const_den) {
                if (nps.size() == 2) {
                    Sort* rs = th_.real_sort();
                    Sort* r2[2] = {rs, rs};
                    Term* a_r = nps[0]->sort()->is_int_sort() ? th_.promote_to_real(nps[0]) : nps[0];
                    Term* b_r = nps[1]->sort()->is_int_sort() ? th_.promote_to_real(nps[1]) : nps[1];
                    Term* div_cur = (a_r != nps[0] || b_r != nps[1]) ? th_.term(fn, a_r, b_r) : cur;
                    linar_.register_nl_divide(a_r, b_r, div_cur);
                    if (!arith_aux_map_.count(div_cur)) {
                        arith_aux_map_[div_cur] = div_cur;
                        arith_aux_order_.push_back(div_cur);
                        Term* zero = th_.constant(Rational::zero(), rs);
                        Term* b_eq_0 = th_.mk_eq(b_r, zero);
                        Term* bq_raw = th_.term(th_.get_function(smtlib::MUL, r2), b_r, div_cur);
                        Term* bq = lift_term_ites_and_aux(bq_raw, source);
                        Term* eq_d = th_.mk_eq(bq, a_r);
                        Term* d_cl = th_.mk_or(b_eq_0, eq_d);
                        Term* d_pf = nullptr;
                        if (engine_.is_proof_generation_enabled() && bq == bq_raw &&
                            d_cl == th_.term(th_.or_fun(), b_eq_0, eq_d)) {
                            ProofTracker pt(th_, true);
                            d_pf = pt.axiom(ResoluteRule::DIVIDE_DEF, std::array<Term*, 2>{b_eq_0, eq_d});
                        }
                        assert_pos(d_cl, source, d_pf);
                    }
                    if (t != div_cur && !arith_aux_map_.count(t)) {
                        arith_aux_map_[t] = div_cur;
                        arith_aux_order_.push_back(t);
                    }
                    return div_cur;
                }
                saw_incomplete_ = true;
                saw_nonquant_incomplete_ = true;
            }
        }
        if (lift_cache_.find(t) == lift_cache_.end()) {
            lift_cache_[t] = cur;
            lift_cache_order_.push_back(t);
        }
        return cur;
    }
    return t;
}

CCTerm* Clausifier::create_cc_term(Term* t, const SourceAnnotation* source) {
    t = lift_term_ites_and_aux(t, source);
    if (CCTerm* existing = cc_.get_cc_term(t)) return existing;
    if (t == th_.true_term()) return cc_.true_cc();
    if (t == th_.false_term()) return cc_.false_cc();

    auto emit_bool_cc_bridge = [&](Term* orig_t, Literal flit, Literal eq_lit, bool want_true) {
        Literal side = want_true ? flit.negate() : flit;
        if (!engine_.is_proof_generation_enabled()) {
            add_clause({side, eq_lit}, source, orig_t);
            return;
        }
        Term* eq_term = unwrap_annot_local(eq_lit.get_smt_formula(th_));
        Term *ea = nullptr, *eb = nullptr;
        if (!is_eq_pair_local(eq_term, ea, eb)) {
            add_clause({side, eq_lit}, source, orig_t);
            return;
        }
        bool cf = (ea == th_.true_term() || ea == th_.false_term());
        Term* t_opp = want_true ? mk_raw_not(orig_t) : orig_t;
        Term* pf_b = nullptr;
        if (want_true) {
            Term* nt = mk_raw_not(th_.true_term());
            std::vector<Term*> ax_lits = cf ? std::vector<Term*>{eq_term, nt, t_opp}
                                            : std::vector<Term*>{eq_term, t_opp, nt};
            Term* eq_ax = mk_res_axiom(ResoluteRule::IFF_PLUS1, ax_lits);
            Term* t_ax = mk_res_axiom(ResoluteRule::TRUE_PLUS, {th_.true_term()});
            pf_b = mk_res_step(th_.true_term(), eq_ax, t_ax);
        } else {
            std::vector<Term*> ax_lits = cf ? std::vector<Term*>{eq_term, th_.false_term(), t_opp}
                                            : std::vector<Term*>{eq_term, t_opp, th_.false_term()};
            Term* eq_ax = mk_res_axiom(ResoluteRule::IFF_PLUS2, ax_lits);
            Term* f_ax = mk_res_axiom(ResoluteRule::FALSE_MINUS, {mk_raw_not(th_.false_term())});
            pf_b = mk_res_step(th_.false_term(), eq_ax, f_ax);
        }
        Term* raw2[2] = {t_opp, eq_term};
        add_clause({side, eq_lit}, source, orig_t, pf_b, raw2);
    };

    if (t->is_quantified()) {
        CCTerm* c = cc_.create_base_term(t);
        Literal flit = get_literal(t, true, true, source);
        CCEquality* eq_t = cc_.create_equality(c, cc_.true_cc());
        CCEquality* eq_f = cc_.create_equality(c, cc_.false_cc());
        if (eq_t) emit_bool_cc_bridge(t, flit, eq_t->get_pos_lit(), true);
        if (eq_f) emit_bool_cc_bridge(t, flit, eq_f->get_pos_lit(), false);
        return c;
    }

    if (t->is_constant()) {
        CCTerm* c = cc_.create_base_term(t);
        if (t->sort()->is_numeric_sort()) {
            linar_.add_shared_term(c, SMTAffineTerm::from_term(t));
        }
        if (strings_ && t->sort()->real_sort()->is_string_sort()) {
            strings_->register_term(t, c);
        }
        return c;
    }
    if (t->is_application()) {
        auto* app = t->as_app();
        FunctionSymbol* fn = app->function();
        std::string_view name = fn->name();

        // Boolean formulas used as arguments to uninterpreted functions / arrays / datatypes
        if (t->sort()->is_bool_sort() && !fn->is_uninterpreted() &&
            name != smtlib::IS && name != smtlib::SELECT &&
            !strings::StringState::is_string_predicate_name(name) &&
            !fn->is_special_relation() &&
            !fn->is_constructor() && !fn->is_selector()) {
            CCTerm* c = cc_.create_base_term(t);
            Literal flit = get_literal(t, true, true, source);
            CCEquality* eq_t = cc_.create_equality(c, cc_.true_cc());
            CCEquality* eq_f = cc_.create_equality(c, cc_.false_cc());
            if (eq_t) emit_bool_cc_bridge(t, flit, eq_t->get_pos_lit(), true);
            if (eq_f) emit_bool_cc_bridge(t, flit, eq_f->get_pos_lit(), false);
            return c;
        }

        // Pure arithmetic expression appearing inside EUF/Array/DT -> treat as base term & share with LinAr!
        if (t->sort()->is_numeric_sort() && is_pure_arith_app(t)) {
            CCTerm* c = cc_.create_base_term(t);
            SMTAffineTerm aff = SMTAffineTerm::from_term(t);
            register_arith_shared_terms(aff, source);
            linar_.add_shared_term(c, aff);
            return c;
        }

        // Zero-arg constant/symbol
        if (app->num_params() == 0) {
            if (fn->is_constructor()) {
                // 0-ary constructor must be created as CCAppTerm (never CCBaseTerm)!
                CCAppTerm* ca = cc_.create_app_term(t, fn, {});
                dt_.register_constructor(ca);
                return ca;
            }
            CCTerm* c = cc_.create_base_term(t);
            if (t->sort()->is_bool_sort()) {
                CCEquality* eq_t = cc_.create_equality(c, cc_.true_cc());
                CCEquality* eq_f = cc_.create_equality(c, cc_.false_cc());
                if (eq_t && eq_f) {
                    add_taut_clause({eq_t->get_pos_lit(), eq_f->get_pos_lit()}, source, t, "not+");
                    if (!engine_.is_proof_generation_enabled()) {
                        add_taut_clause({eq_t->get_neg_lit(), eq_f->get_neg_lit()}, source, t, "not+");
                    }
                }
            }
            if (t->sort()->is_numeric_sort()) {
                linar_.add_shared_term(c, SMTAffineTerm::from_term(t));
            }
            if (t->sort()->is_array_sort()) {
                arr_.register_array_term(c);
            }
            if (t->sort()->is_datatype_sort()) {
                dt_.register_dt_term(c);
            }
            if (strings_ && (t->sort()->real_sort()->is_string_sort() ||
                             t->sort()->real_sort()->is_reglan_sort())) {
                strings_->register_term(t, c);
            }
            return c;
        }

        // Compound application: recurse on args and keep flat_term consistent
        // with lifted arg terms (Bool-sorted select/predicate/tester apps are
        // not rewritten by lift_term_ites_and_aux).
        std::vector<CCTerm*> arg_ccs;
        arg_ccs.reserve(app->num_params());
        std::vector<Term*> arg_terms;
        arg_terms.reserve(app->num_params());
        bool args_changed = false;
        for (Term* p : app->parameters()) {
            CCTerm* ac = create_cc_term(p, source);
            arg_ccs.push_back(ac);
            arg_terms.push_back(ac->flat_term());
            if (ac->flat_term() != p) args_changed = true;
        }
        Term* flat = args_changed ? th_.term(fn, arg_terms) : t;
        if (args_changed) {
            if (CCTerm* existing = cc_.get_cc_term(flat)) return existing;
        }
        CCAppTerm* c = cc_.create_app_term(flat, fn, std::move(arg_ccs));

        if (!fn->is_uninterpreted() && name == smtlib::SELECT && app->num_params() == 2) arr_.register_select(c);
        else if (!fn->is_uninterpreted() && name == smtlib::STORE && app->num_params() == 3) arr_.register_store(c);
        else if (!fn->is_uninterpreted() && name == smtlib::DIFF && app->num_params() == 2) arr_.register_diff(c);
        else if (!fn->is_uninterpreted() && name == smtlib::CONST_SYM && app->num_params() == 1 && flat->sort()->is_array_sort()) arr_.register_const(c);
        else if (fn->is_constructor()) dt_.register_constructor(c);
        else if (fn->is_selector()) dt_.register_selector(c);
        else if (fn->is_tester() && !fn->indices().empty()) dt_.register_tester(c, fn->indices()[0]);

        if (flat->sort()->is_bool_sort()) {
            CCEquality* eq_t = cc_.create_equality(c, cc_.true_cc(), flat);
            CCEquality* eq_f = cc_.create_equality(c, cc_.false_cc());
            if (eq_t && eq_f) {
                add_taut_clause({eq_t->get_pos_lit(), eq_f->get_pos_lit()}, source, flat, "not+");
            }
            if (strings_ && eq_t && !fn->is_uninterpreted() &&
                strings::StringState::is_string_predicate_name(name) && flat->is_application()) {
                strings_->register_predicate(eq_t->get_pos_lit(), c, flat->as_app());
            }
            if (specrels_ && eq_t && fn->is_special_relation() && flat->is_application()) {
                specrels_->register_predicate(eq_t->get_pos_lit(), c, flat->as_app());
            }
        }
        if (flat->sort()->is_array_sort()) arr_.register_array_term(c);
        if (flat->sort()->is_datatype_sort()) dt_.register_dt_term(c);
        if (flat->sort()->is_numeric_sort()) {
            linar_.add_shared_term(c, SMTAffineTerm(flat));
        }
        if (strings_ && (flat->sort()->real_sort()->is_string_sort() ||
                         flat->sort()->real_sort()->is_reglan_sort() ||
                         (!fn->is_uninterpreted() &&
                          strings::StringState::is_string_or_regex_op_name(name)))) {
            strings_->register_term(flat, c);
        }
        return c;
    }

    CCTerm* c = cc_.create_base_term(t);
    if (t->sort()->is_numeric_sort()) {
        linar_.add_shared_term(c, SMTAffineTerm(t));
    }
    if (strings_ && (t->sort()->real_sort()->is_string_sort() ||
                     t->sort()->real_sort()->is_reglan_sort())) {
        strings_->register_term(t, c);
    }
    return c;
}

void Clausifier::register_arith_shared_terms(const SMTAffineTerm& aff, const SourceAnnotation* source) {
    for (const auto& e : aff.summands()) {
        Term* t = e.key;
        if (t->is_application() && (!is_pure_arith_app(t))) {
            CCTerm* c = create_cc_term(t, source);
            linar_.add_shared_term(c, SMTAffineTerm(t));
        }
    }
}

Literal Clausifier::encode_eq(Term* a, Term* b, const SourceAnnotation* source) {
    if (a == b) return true_lit_;
    a = lift_term_ites_and_aux(a, source);
    b = lift_term_ites_and_aux(b, source);
    if (a == b) return true_lit_;

    Sort* s = a->sort()->real_sort();
    // Bool equality handled by caller as iff (or proxy here); bridge CC terms (e.g. select on Bool arrays!)
    if (s->is_bool_sort()) {
        Literal la = get_literal(a, true, true, source);
        Literal lb = get_literal(b, true, true, source);
        Term* eq_t = th_.mk_eq(a, b);
        Literal p = get_or_create_proxy(eq_t);
        if (engine_.is_proof_generation_enabled()) {
            Term* na = mk_raw_not(a);
            Term* nb = mk_raw_not(b);
            Term* neq = mk_raw_not(eq_t);
            Term* r1[3] = {neq, na, b};
            Term* r2[3] = {neq, a, nb};
            Term* r3[3] = {eq_t, a, b};
            Term* r4[3] = {eq_t, na, nb};
            add_taut_clause({p.negate(), la.negate(), lb}, source, eq_t, "=-1",
                            mk_res_axiom(ResoluteRule::IFF_MINUS1, {neq, na, b}), r1);
            add_taut_clause({p.negate(), la, lb.negate()}, source, eq_t, "=-2",
                            mk_res_axiom(ResoluteRule::IFF_MINUS2, {neq, a, nb}), r2);
            add_taut_clause({p, la, lb}, source, eq_t, "=+1",
                            mk_res_axiom(ResoluteRule::IFF_PLUS2, {eq_t, a, b}), r3);
            add_taut_clause({p, la.negate(), lb.negate()}, source, eq_t, "=+2",
                            mk_res_axiom(ResoluteRule::IFF_PLUS1, {eq_t, na, nb}), r4);
        } else {
            add_taut_clause({p.negate(), la.negate(), lb}, source, eq_t, "=-1");
            add_taut_clause({p.negate(), la, lb.negate()}, source, eq_t, "=-2");
            add_taut_clause({p, la, lb}, source, eq_t, "=+1");
            add_taut_clause({p, la.negate(), lb.negate()}, source, eq_t, "=+2");
        }
        // If either side is a non-nullary select/uninterpreted bool app, also bridge to CCEquality
        auto is_compound_cc_bool = [](Term* u) noexcept {
            return u->is_application() && u->as_app()->num_params() > 0 &&
                   (u->as_app()->function()->name() == smtlib::SELECT ||
                    u->as_app()->function()->is_uninterpreted());
        };
        if (is_compound_cc_bool(a) || is_compound_cc_bool(b)) {
            CCTerm* ca = create_cc_term(a, source);
            CCTerm* cb = create_cc_term(b, source);
            CCEquality* ceq = cc_.create_equality(ca, cb, th_.mk_eq(ca->flat_term(), cb->flat_term()));
            if (ceq) {
                add_taut_clause({p.negate(), ceq->get_pos_lit()}, source, eq_t, "not+");
                add_taut_clause({p, ceq->get_neg_lit()}, source, eq_t, "not+");
            }
        }
        return p;
    }

    // Numeric equality (Int / Real)
    if (s->is_numeric_sort()) {
        SMTAffineTerm diff = SMTAffineTerm::from_term(a);
        diff.add(Rational::mone(), SMTAffineTerm::from_term(b));
        if (diff.is_constant()) {
            return make_bool_const(diff.constant().is_zero());
        }
        bool is_int = s->is_int_sort();
        // Check if equation is of the form x = const where x is Int and const is non-integral
        if (is_int) {
            SMTAffineTerm norm = diff;
            Rational g = norm.gcd_coeffs();
            if (!g.is_zero() && norm.is_integral() && !norm.constant().div(g).is_integral()) {
                return false_lit_;
            }
        }
        register_arith_shared_terms(diff, source);
        Term* eq_t = th_.mk_eq(a, b);
        LAEquality* leq = linar_.create_equality(diff, is_int, eq_t);
        if (!leq) return true_lit_;

        // If either side contains EUF/array/dt terms or is already in CC, also bridge to CCEquality!
        bool need_cc = (a->is_application() && !is_pure_arith_app(a)) ||
                       (b->is_application() && !is_pure_arith_app(b)) ||
                       cc_.get_cc_term(a) != nullptr || cc_.get_cc_term(b) != nullptr;
        if (need_cc) {
            CCTerm* ca = create_cc_term(a, source);
            CCTerm* cb = create_cc_term(b, source);
            CCEquality* ceq = cc_.create_equality(ca, cb, th_.mk_eq(ca->flat_term(), cb->flat_term()));
            if (ceq) {
                auto* ann = engine_.own_annotation<TautologyAnnotation>("EQ");
                engine_.add_formula_clause({ceq->get_neg_lit(), leq->get_pos_lit()}, ann);
                engine_.add_formula_clause({ceq->get_pos_lit(), leq->get_neg_lit()}, ann);
                return ceq->get_pos_lit();
            }
        }
        return leq->get_pos_lit();
    }

    // String constant fast-path inequality
    if (s->is_string_sort() && !engine_.is_proof_generation_enabled() &&
        a->is_constant() && b->is_constant() &&
        a->as_const()->is_string() && b->as_const()->is_string()) {
        return make_bool_const(a->as_const()->raw_string() == b->as_const()->raw_string());
    }

    // EUF / Array / Datatype / String equality
    CCTerm* ca = create_cc_term(a, source);
    CCTerm* cb = create_cc_term(b, source);
    if (ca == cb) return true_lit_;
    Term* eq_t = th_.mk_eq(ca->flat_term(), cb->flat_term());
    CCEquality* ceq = cc_.create_equality(ca, cb, eq_t);
    return ceq ? ceq->get_pos_lit() : true_lit_;
}

Literal Clausifier::encode_ineq(std::string_view cmp, Term* a, Term* b, const SourceAnnotation* source) {
    a = lift_term_ites_and_aux(a, source);
    b = lift_term_ites_and_aux(b, source);
    SMTAffineTerm diff;
    bool strict = false;
    if (cmp == smtlib::LEQ) {
        diff = SMTAffineTerm::from_term(a);
        diff.add(Rational::mone(), SMTAffineTerm::from_term(b));
        strict = false;
    } else if (cmp == smtlib::LT) {
        diff = SMTAffineTerm::from_term(a);
        diff.add(Rational::mone(), SMTAffineTerm::from_term(b));
        strict = true;
    } else if (cmp == smtlib::GEQ) {
        diff = SMTAffineTerm::from_term(b);
        diff.add(Rational::mone(), SMTAffineTerm::from_term(a));
        strict = false;
    } else if (cmp == smtlib::GT) {
        diff = SMTAffineTerm::from_term(b);
        diff.add(Rational::mone(), SMTAffineTerm::from_term(a));
        strict = true;
    }
    if (diff.is_constant()) {
        int s = diff.constant().signum();
        return make_bool_const(strict ? (s < 0) : (s <= 0));
    }
    bool is_int = a->sort()->is_int_sort() && b->sort()->is_int_sort();
    register_arith_shared_terms(diff, source);
    Sort* s = is_int ? th_.int_sort() : th_.real_sort();
    Sort* s2[2] = {s, s};
    Term* orig = th_.term(th_.get_function(cmp, s2), a, b);
    Literal lit = linar_.create_bound_lit(diff, strict, is_int, orig);
    return lit.is_null() ? true_lit_ : lit;
}

Literal Clausifier::encode_pb(Term* f, const SourceAnnotation* source) {
    auto* app = f->as_app();
    std::vector<pb::NormalizedPbLe> ineqs;
    if (!pb::normalize_pb_to_le(app->function()->name(), app->function()->indices(), app->parameters(), ineqs)) {
        throw SMTLIBException("Invalid pseudo-Boolean constraint signature");
    }

    auto mk_aux = [&]() -> Literal {
        std::string nm = "@pb_aux." + std::to_string(aux_ctr_++);
        Term* t = th_.term(th_.get_or_create_fresh_aux_fun(nm, {}, th_.bool_sort()));
        return engine_.create_bool_var(t)->get_pos_lit();
    };
    auto emit_and = [&](Literal a, Literal b) -> Literal {
        if (a == false_lit_ || b == false_lit_) return false_lit_;
        if (a == true_lit_) return b;
        if (b == true_lit_) return a;
        if (a == b) return a;
        if (a == b.negate()) return false_lit_;
        Literal p = mk_aux();
        add_clause({p.negate(), a}, source, f);
        add_clause({p.negate(), b}, source, f);
        add_clause({p, a.negate(), b.negate()}, source, f);
        return p;
    };
    auto emit_or = [&](Literal a, Literal b) -> Literal {
        return emit_and(a.negate(), b.negate()).negate();
    };
    auto emit_xor = [&](Literal a, Literal b) -> Literal {
        if (a == false_lit_) return b;
        if (b == false_lit_) return a;
        if (a == true_lit_) return b.negate();
        if (b == true_lit_) return a.negate();
        if (a == b) return false_lit_;
        if (a == b.negate()) return true_lit_;
        Literal p = mk_aux();
        add_clause({p.negate(), a.negate(), b.negate()}, source, f);
        add_clause({p.negate(), a, b}, source, f);
        add_clause({p, a.negate(), b}, source, f);
        add_clause({p, a, b.negate()}, source, f);
        return p;
    };

    // Exact capped balanced binary-tree Totalizer returning outputs[0..cap-1]
    // where outputs[s-1] <=> (sum >= s).
    std::function<std::vector<Literal>(const std::vector<Literal>&, size_t, size_t, size_t)>
        build_tot = [&](const std::vector<Literal>& xs, size_t lo, size_t hi, size_t cap)
        -> std::vector<Literal> {
            const size_t n = hi - lo;
            if (n == 0 || cap == 0) return {};
            if (n == 1) return {xs[lo]};
            size_t mid = lo + n / 2;
            auto L = build_tot(xs, lo, mid, cap);
            auto R = build_tot(xs, mid, hi, cap);
            size_t nl = L.size(), nr = R.size();
            size_t out_len = std::min(nl + nr, cap);
            std::vector<Literal> out;
            out.reserve(out_len);
            for (size_t i = 0; i < out_len; ++i) out.push_back(mk_aux());
            // Forward: L(a) & R(b) => out(a + b) (1-indexed counts)
            for (size_t a = 0; a <= nl; ++a) {
                for (size_t b = 0; b <= nr; ++b) {
                    size_t s = a + b;
                    if (s == 0 || s > out_len) continue;
                    if (a == 0) add_clause({R[b - 1].negate(), out[s - 1]}, source, f);
                    else if (b == 0) add_clause({L[a - 1].negate(), out[s - 1]}, source, f);
                    else add_clause({L[a - 1].negate(), R[b - 1].negate(), out[s - 1]}, source, f);
                }
            }
            // Reverse: out(a + b + 1) => L(a + 1) | R(b + 1)
            for (size_t a = 0; a <= nl; ++a) {
                for (size_t b = 0; b <= nr; ++b) {
                    size_t s = a + b + 1;
                    if (s > out_len) continue;
                    if (a == nl && b < nr) add_clause({R[b], out[s - 1].negate()}, source, f);
                    else if (b == nr && a < nl) add_clause({L[a], out[s - 1].negate()}, source, f);
                    else if (a < nl && b < nr) add_clause({L[a], R[b], out[s - 1].negate()}, source, f);
                }
            }
            return out;
        };

    auto encode_le = [&](const pb::NormalizedPbLe& le) -> Literal {
        if (le.rhs.is_negative()) return false_lit_;
        if (le.total_weight <= le.rhs) return true_lit_;

        std::vector<Literal> lits;
        lits.reserve(le.lits.size());
        for (const auto& [t, neg] : le.lits) {
            Literal l = get_literal(t, true, true, source);
            lits.push_back(neg ? l.negate() : l);
        }

        if (le.unit_weights) {
            size_t n = lits.size();
            size_t k = static_cast<size_t>(le.rhs.to_u64());
            if (k == 0) {
                Literal acc = true_lit_;
                for (Literal l : lits) acc = emit_and(acc, l.negate());
                return acc;
            }
            if (k == n - 1) {
                Literal acc = false_lit_;
                for (Literal l : lits) acc = emit_or(acc, l.negate());
                return acc;
            }
            if (k <= n / 2) {
                auto out = build_tot(lits, 0, n, k + 1);
                return out[k].negate();
            }
            std::vector<Literal> neg_lits;
            neg_lits.reserve(n);
            for (Literal l : lits) neg_lits.push_back(l.negate());
            size_t need = n - k;
            auto out = build_tot(neg_lits, 0, n, need);
            return out[need - 1];
        }

        // General weighted PB: exact binary ripple-carry adder + constant comparator.
        std::vector<Literal> acc;
        for (size_t i = 0; i < lits.size(); ++i) {
            Literal li = lits[i];
            const BigInt& w = le.weights[i];
            size_t wbits = w.bit_length();
            Literal carry = false_lit_;
            size_t b = 0;
            while (b < wbits || carry != false_lit_) {
                Literal wb = (b < wbits && w.test_bit(b)) ? li : false_lit_;
                Literal ab = (b < acc.size()) ? acc[b] : false_lit_;
                Literal s1 = emit_xor(ab, wb);
                Literal sum = emit_xor(s1, carry);
                Literal next_c = emit_or(emit_and(ab, wb), emit_and(carry, s1));
                if (b < acc.size()) acc[b] = sum;
                else acc.push_back(sum);
                carry = next_c;
                ++b;
            }
        }
        size_t cmp_bits = std::max(acc.size(), le.rhs.bit_length());
        Literal le_lit = true_lit_;
        for (size_t b = 0; b < cmp_bits; ++b) {
            Literal ab = (b < acc.size()) ? acc[b] : false_lit_;
            if (le.rhs.test_bit(b)) le_lit = emit_or(ab.negate(), le_lit);
            else le_lit = emit_and(ab.negate(), le_lit);
        }
        return le_lit;
    };

    Literal res = true_lit_;
    for (const auto& ineq : ineqs) {
        res = emit_and(res, encode_le(ineq));
    }
    return res;
}

Literal Clausifier::encode_divisible(const std::string& k_str, Term* a, const SourceAnnotation* source) {
    a = lift_term_ites_and_aux(a, source);
    BigInt k(k_str);
    if (k.is_zero()) {
        return encode_eq(a, th_.numeral(0, th_.int_sort()), source);
    }
    if (k.is_one()) return true_lit_;
    // (exists ((q Int)) (= a (* k q))) -> use a = k * (a div k)
    Sort* i2[2] = {th_.int_sort(), th_.int_sort()};
    Term* k_term = th_.numeral(k, th_.int_sort());
    Term* mod_t = th_.term(th_.get_function(smtlib::MOD, i2), a, k_term);
    Literal lit = encode_eq(mod_t, th_.numeral(0, th_.int_sort()), source);

    // Emit sound number-theoretic divisibility axioms among atoms sharing `a`:
    //   k1 | a => k2 | a          when k2 | k1
    //   k1 | a && k2 | a => k3 | a when lcm(k1, k2) == k3
    auto& prev = div_atoms_[a];
    BigInt ak = k.abs();
    auto* div_ann = engine_.own_annotation<TautologyAnnotation>("divisibleLCM");
    for (size_t i = 0; i < prev.size(); ++i) {
        const auto& [k1, l1] = prev[i];
        if (k1 == ak) continue;
        BigInt lcm1 = BigInt::lcm(k1, ak);
        if (lcm1 == k1) {
            engine_.add_formula_clause({l1.negate(), lit}, div_ann);
        } else if (lcm1 == ak) {
            engine_.add_formula_clause({lit.negate(), l1}, div_ann);
        } else {
            for (size_t j = 0; j < prev.size(); ++j) {
                if (prev[j].first == lcm1) {
                    engine_.add_formula_clause({l1.negate(), lit.negate(), prev[j].second}, div_ann);
                }
            }
        }
    }
    for (size_t i = 0; i < prev.size(); ++i) {
        for (size_t j = i + 1; j < prev.size(); ++j) {
            if (BigInt::lcm(prev[i].first, prev[j].first) == ak) {
                engine_.add_formula_clause({prev[i].second.negate(), prev[j].second.negate(), lit}, div_ann);
            }
        }
    }
    prev.emplace_back(ak, lit);
    div_order_.push_back({a, ak, lit});
    return lit;
}

Literal Clausifier::encode_is_tester(Term* app_t, const SourceAnnotation* source) {
    CCTerm* c = create_cc_term(app_t, source);
    CCEquality* eq = cc_.create_equality(c, cc_.true_cc());
    return eq ? eq->get_pos_lit() : true_lit_;
}

Literal Clausifier::encode_predicate_app(Term* app_t, const SourceAnnotation* source) {
    CCTerm* c = create_cc_term(app_t, source);
    CCEquality* eq = cc_.create_equality(c, cc_.true_cc(), c->flat_term());
    if (eq && c->is_app() && c->flat_term() && c->flat_term()->is_application()) {
        auto* fa = c->flat_term()->as_app();
        if (strings_ && !fa->function()->is_uninterpreted() &&
            strings::StringState::is_string_predicate_name(fa->function()->name())) {
            strings_->register_predicate(eq->get_pos_lit(), c->as_app(), fa);
        }
        if (specrels_ && fa->function()->is_special_relation()) {
            specrels_->register_predicate(eq->get_pos_lit(), c->as_app(), fa);
        }
    }
    return eq ? eq->get_pos_lit() : true_lit_;
}

Term* Clausifier::skolemize(QuantifiedFormula* q, bool positive, const SourceAnnotation* /*source*/) {
    // Exists in positive position or Forall in negative position => Skolem constants!
    std::unordered_map<TermVariable*, Term*> subst;
    for (TermVariable* v : q->variables()) {
        std::string sname = "@skolem." + std::to_string(skolem_ctr_++);
        FunctionSymbol* sk = th_.get_or_create_fresh_aux_fun(sname, {}, v->sort());
        subst[v] = th_.term(sk);
    }
    Term* body = substitute_term(th_, q->subformula(), subst);
    return positive ? body : (engine_.is_proof_generation_enabled() ? mk_raw_not(body) : th_.mk_not(body));
}

} // namespace helix

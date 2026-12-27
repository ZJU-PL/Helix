#include "model/model_diagnostics.hpp"

#include "logic/print_term.hpp"
#include "logic/smtlib_constants.hpp"
#include "logic/term_utils.hpp"
#include "model/model.hpp"
#include "smtlib2/helix_solver.hpp"
#include "smtlib2/smtlib2_parser.hpp"
#include "util/logger.hpp"

#include <algorithm>
#include <functional>
#include <sstream>
#include <unordered_map>
#include <unordered_set>

namespace helix {

namespace {

Term* unwrap_annotations(Term* t) {
    while (t && t->is_annotated()) t = t->as_annot()->subterm();
    return t;
}

std::string extract_top_named_label(const Term* t) {
    while (t && t->is_annotated()) {
        const auto* at = t->as_annot();
        for (const auto& a : at->annotations()) {
            if (a.key == smtlib::NAMED && std::holds_alternative<std::string_view>(a.value)) {
                auto sv = std::get<std::string_view>(a.value);
                if (!sv.empty()) return std::string(sv);
            }
        }
        t = at->subterm();
    }
    return {};
}

Term* strip_named_annotations(Theory& th, Term* root) {
    if (!root) return root;
    return transform_term(th, root, [&](Term* t) -> Term* {
        if (!t->is_annotated()) return t;
        auto* at = t->as_annot();
        bool has_named = false;
        for (const auto& a : at->annotations()) {
            if (a.key == smtlib::NAMED) {
                has_named = true;
                break;
            }
        }
        if (!has_named) return t;
        std::vector<Annotation> kept;
        for (const auto& a : at->annotations()) {
            if (a.key != smtlib::NAMED) kept.push_back(a);
        }
        if (kept.empty()) return at->subterm();
        return th.annotated_term(kept, at->subterm());
    });
}

Term* normalize_for_analysis(Theory& th, Term* t) {
    if (!t) return t;
    t = strip_named_annotations(th, t);
    t = formula_unlet(t);
    if (th.has_defined_funs()) {
        if (Term* exp = expand_definitions(th, t)) {
            t = exp;
        }
    }
    return t;
}

bool is_user_uninterpreted_sym(const FunctionSymbol* fn) {
    return fn && fn->is_uninterpreted() && !fn->is_defined() &&
           !fn->is_constructor() && !fn->is_selector() &&
           !fn->is_tester() && !fn->is_model_value();
}

bool is_nullary_user_const(const Term* t, FunctionSymbol*& out_fn) {
    if (!t || !t->is_application()) return false;
    const auto* app = t->as_app();
    if (app->num_params() != 0) return false;
    FunctionSymbol* fn = app->function();
    if (!is_user_uninterpreted_sym(fn)) return false;
    out_fn = fn;
    return true;
}

bool extract_rational_const(const Term* t, Rational& out) {
    if (!t) return false;
    while (t->is_annotated()) t = t->as_annot()->subterm();
    if (t->is_constant()) {
        const auto* c = t->as_const();
        const Sort* rs = t->sort()->real_sort();
        if (!c->is_string() && (rs->is_int_sort() || rs->is_real_sort())) {
            out = c->rational();
            return true;
        }
        return false;
    }
    if (t->is_application()) {
        const auto* app = t->as_app();
        std::string_view name = app->function()->name();
        if (name == smtlib::MINUS && app->num_params() == 1) {
            Rational sub;
            if (extract_rational_const(app->param(0), sub)) {
                out = sub.negate();
                return true;
            }
        } else if (name == smtlib::DIVIDE && app->num_params() == 2) {
            Rational n, d;
            if (extract_rational_const(app->param(0), n) &&
                extract_rational_const(app->param(1), d) && !d.is_zero()) {
                out = n.div(d);
                return true;
            }
        } else if (name == smtlib::TO_REAL && app->num_params() == 1) {
            return extract_rational_const(app->param(0), out);
        }
    }
    return false;
}

bool extract_bv_const(const Term* t, BigInt& out, uint32_t& width) {
    if (!t) return false;
    while (t->is_annotated()) t = t->as_annot()->subterm();
    const Sort* rs = t->sort()->real_sort();
    if (!rs->is_bitvec_sort() || !t->is_constant()) return false;
    width = rs->bitvec_width();
    BigInt mod = BigInt::pow2(width);
    BigInt v = BigInt::smt_mod(t->as_const()->rational().numerator(), mod);
    if (v.signum() < 0) v = v + mod;
    out = std::move(v);
    return true;
}

bool normalized_values_equal(Term* a, Term* b) {
    if (a == b) return true;
    if (!a || !b) return false;
    a = unwrap_annotations(a);
    b = unwrap_annotations(b);
    if (a == b) return true;
    if (!a->sort()->real_sort()->equals_sort(b->sort()->real_sort())) return false;
    Sort* rs = a->sort()->real_sort();
    if (rs->is_int_sort() || rs->is_real_sort()) {
        Rational ra, rb;
        if (extract_rational_const(a, ra) && extract_rational_const(b, rb)) {
            return ra == rb;
        }
    }
    if (rs->is_bitvec_sort()) {
        BigInt ba, bb;
        uint32_t wa = 0, wb = 0;
        if (extract_bv_const(a, ba, wa) && extract_bv_const(b, bb, wb)) {
            return wa == wb && ba == bb;
        }
    }
    return false;
}

bool is_zero_value(const Term* v) {
    if (!v) return false;
    while (v->is_annotated()) v = v->as_annot()->subterm();
    const Sort* rs = v->sort()->real_sort();
    if (rs->is_int_sort() || rs->is_real_sort()) {
        Rational r;
        return extract_rational_const(v, r) && r.is_zero();
    }
    if (rs->is_bitvec_sort()) {
        BigInt b;
        uint32_t w = 0;
        return extract_bv_const(v, b, w) && b.is_zero();
    }
    if (rs->is_finite_field_sort() && v->is_constant()) {
        return v->as_const()->rational().is_zero();
    }
    return false;
}

bool is_all_ones_bv_value(const Term* v) {
    if (!v) return false;
    BigInt b;
    uint32_t w = 0;
    if (!extract_bv_const(v, b, w) || w == 0) return false;
    return b == BigInt::pow2(w) - BigInt::one();
}

bool is_empty_string_value(const Term* v) {
    if (!v) return false;
    while (v->is_annotated()) v = v->as_annot()->subterm();
    return v->is_constant() && v->as_const()->is_string() && v->as_const()->raw_string().empty();
}

bool is_compound_bool_connective(const Term* t) {
    if (!t || !t->is_application()) return false;
    const auto* app = t->as_app();
    const FunctionSymbol* fn = app->function();
    if (!fn->is_intern()) return false;
    std::string_view name = fn->name();
    if (name == smtlib::AND || name == smtlib::OR || name == smtlib::IMPLIES ||
        name == smtlib::XOR) {
        return true;
    }
    if (name == smtlib::ITE && app->sort()->real_sort()->is_bool_sort()) {
        return true;
    }
    if ((name == smtlib::EQUALS || name == smtlib::DISTINCT) &&
        app->num_params() >= 2 && app->param(0)->sort()->real_sort()->is_bool_sort()) {
        return true;
    }
    return false;
}

// Flatten top-level conjunctions (including double-negated conjunctions and negated disjunctions).
void flatten_top_conjuncts(Theory& th, Term* root, std::vector<Term*>& out) {
    struct Item {
        Term* t;
        bool pol;
    };
    std::vector<Item> stk;
    stk.push_back({root, true});
    while (!stk.empty()) {
        auto [cur, pol] = stk.back();
        stk.pop_back();
        cur = unwrap_annotations(cur);
        if (!cur) continue;
        if (cur->is_application()) {
            auto* app = cur->as_app();
            FunctionSymbol* fn = app->function();
            std::string_view name = fn->name();
            if (fn->is_intern() && name == smtlib::NOT && app->num_params() == 1) {
                stk.push_back({app->param(0), !pol});
                continue;
            }
            if (fn->is_intern() && ((name == smtlib::AND && pol) || (name == smtlib::OR && !pol))) {
                for (size_t i = app->num_params(); i > 0; --i) {
                    stk.push_back({app->param(i - 1), pol});
                }
                continue;
            }
            if (fn->is_intern() && name == smtlib::IMPLIES && !pol && app->num_params() >= 2) {
                stk.push_back({app->param(app->num_params() - 1), false});
                for (size_t i = app->num_params() - 1; i > 0; --i) {
                    stk.push_back({app->param(i - 1), true});
                }
                continue;
            }
        }
        Term* lit = pol ? cur : th.mk_not(cur);
        if (lit != th.true_term()) {
            out.push_back(lit);
        }
    }
}

using KnownMap = std::unordered_map<FunctionSymbol*, Term*>;

// Partial constant evaluator under a map of known nullary constant assignments.
// Returns a normalized constant value iff the subterm evaluates concretely, else nullptr.
Term* partial_eval(Theory& th, Term* t, const KnownMap& known,
                   std::unordered_map<Term*, Term*>& memo, int depth = 0) {
    if (!t || depth > 128) return nullptr;
    t = unwrap_annotations(t);
    if (auto it = memo.find(t); it != memo.end()) return it->second;

    Term* res = nullptr;
    if (t->is_constant()) {
        res = ModelBuilder::normalize_constant(th, t);
    } else if (t->is_application()) {
        auto* app = t->as_app();
        FunctionSymbol* fn = app->function();
        std::string_view name = fn->name();
        if (app->num_params() == 0) {
            if (t == th.true_term() || t == th.false_term()) {
                res = t;
            } else if (is_user_uninterpreted_sym(fn)) {
                if (auto kit = known.find(fn); kit != known.end()) {
                    res = kit->second;
                }
            } else if (fn->is_constructor() || fn->is_intern()) {
                // Nullary constructor or built-in constant (e.g. RNE, +zero, re.none).
                if (is_closed_model_value(t)) {
                    res = t;
                }
            }
        } else if (fn->is_intern()) {
            auto eval_child = [&](Term* c) -> Term* {
                return partial_eval(th, c, known, memo, depth + 1);
            };
            if (name == smtlib::NOT && app->num_params() == 1) {
                Term* v = eval_child(app->param(0));
                if (v == th.true_term()) res = th.false_term();
                else if (v == th.false_term()) res = th.true_term();
            } else if (name == smtlib::AND) {
                bool all_true = true;
                for (Term* p : app->parameters()) {
                    Term* v = eval_child(p);
                    if (v == th.false_term()) { res = th.false_term(); all_true = false; break; }
                    if (v != th.true_term()) all_true = false;
                }
                if (!res && all_true) res = th.true_term();
            } else if (name == smtlib::OR) {
                bool all_false = true;
                for (Term* p : app->parameters()) {
                    Term* v = eval_child(p);
                    if (v == th.true_term()) { res = th.true_term(); all_false = false; break; }
                    if (v != th.false_term()) all_false = false;
                }
                if (!res && all_false) res = th.false_term();
            } else if (name == smtlib::IMPLIES && app->num_params() >= 2) {
                bool determined = false;
                bool all_lhs_true = true;
                for (size_t i = 0; i + 1 < app->num_params(); ++i) {
                    Term* v = eval_child(app->param(i));
                    if (v == th.false_term()) { res = th.true_term(); determined = true; break; }
                    if (v != th.true_term()) all_lhs_true = false;
                }
                if (!determined) {
                    Term* rv = eval_child(app->param(app->num_params() - 1));
                    if (rv == th.true_term()) res = th.true_term();
                    else if (rv == th.false_term() && all_lhs_true) res = th.false_term();
                }
            } else if (name == smtlib::XOR) {
                bool acc = false;
                bool ok = true;
                for (Term* p : app->parameters()) {
                    Term* v = eval_child(p);
                    if (v != th.true_term() && v != th.false_term()) { ok = false; break; }
                    acc ^= (v == th.true_term());
                }
                if (ok) res = acc ? th.true_term() : th.false_term();
            } else if (name == smtlib::ITE && app->num_params() == 3) {
                Term* cv = eval_child(app->param(0));
                if (cv == th.true_term()) res = eval_child(app->param(1));
                else if (cv == th.false_term()) res = eval_child(app->param(2));
            } else if (name == smtlib::EQUALS && app->num_params() >= 2) {
                std::vector<Term*> vs;
                vs.reserve(app->num_params());
                bool ok = true;
                for (Term* p : app->parameters()) {
                    Term* v = eval_child(p);
                    if (!v) { ok = false; break; }
                    vs.push_back(v);
                }
                if (ok) {
                    bool eq = true;
                    for (size_t i = 1; i < vs.size(); ++i) {
                        if (!normalized_values_equal(vs[0], vs[i])) { eq = false; break; }
                    }
                    res = eq ? th.true_term() : th.false_term();
                }
            } else if (name == smtlib::DISTINCT && app->num_params() >= 2) {
                std::vector<Term*> vs;
                vs.reserve(app->num_params());
                bool ok = true;
                for (Term* p : app->parameters()) {
                    Term* v = eval_child(p);
                    if (!v) { ok = false; break; }
                    vs.push_back(v);
                }
                if (ok) {
                    bool dist = true;
                    for (size_t i = 0; i < vs.size() && dist; ++i) {
                        for (size_t j = i + 1; j < vs.size(); ++j) {
                            if (normalized_values_equal(vs[i], vs[j])) { dist = false; break; }
                        }
                    }
                    res = dist ? th.true_term() : th.false_term();
                }
            } else if (name == smtlib::PLUS || name == smtlib::MINUS || name == smtlib::MUL ||
                       name == smtlib::DIVIDE || name == smtlib::DIV || name == smtlib::MOD ||
                       name == smtlib::ABS || name == smtlib::TO_REAL || name == smtlib::TO_INT ||
                       name == smtlib::IS_INT || name == smtlib::LT || name == smtlib::LEQ ||
                       name == smtlib::GT || name == smtlib::GEQ) {
                std::vector<Rational> rs;
                rs.reserve(app->num_params());
                bool ok = true;
                for (Term* p : app->parameters()) {
                    Term* v = eval_child(p);
                    Rational rv;
                    if (!v || !extract_rational_const(v, rv)) { ok = false; break; }
                    rs.push_back(rv);
                }
                if (ok && !rs.empty()) {
                    Sort* ret_s = app->sort()->real_sort();
                    auto mk_num = [&](const Rational& r) -> Term* {
                        if (ret_s->is_int_sort() && r.is_integral()) return th.numeral(r.numerator(), ret_s);
                        return th.constant(r, ret_s);
                    };
                    if (name == smtlib::PLUS) {
                        Rational acc = Rational::zero();
                        for (const auto& r : rs) acc = acc.add(r);
                        res = mk_num(acc);
                    } else if (name == smtlib::MINUS) {
                        if (rs.size() == 1) res = mk_num(rs[0].negate());
                        else {
                            Rational acc = rs[0];
                            for (size_t i = 1; i < rs.size(); ++i) acc = acc.sub(rs[i]);
                            res = mk_num(acc);
                        }
                    } else if (name == smtlib::MUL) {
                        Rational acc = Rational::one();
                        for (const auto& r : rs) acc = acc.mul(r);
                        res = mk_num(acc);
                    } else if (name == smtlib::DIVIDE && rs.size() == 2 && !rs[1].is_zero()) {
                        res = mk_num(rs[0].div(rs[1]));
                    } else if (name == smtlib::DIV && rs.size() == 2 && !rs[1].is_zero() &&
                               rs[0].is_integral() && rs[1].is_integral()) {
                        BigInt q = BigInt::smt_div(rs[0].numerator(), rs[1].numerator());
                        res = th.numeral(q, ret_s);
                    } else if (name == smtlib::MOD && rs.size() == 2 && !rs[1].is_zero() &&
                               rs[0].is_integral() && rs[1].is_integral()) {
                        BigInt m = BigInt::smt_mod(rs[0].numerator(), rs[1].numerator());
                        res = th.numeral(m, ret_s);
                    } else if (name == smtlib::ABS && rs.size() == 1) {
                        res = mk_num(rs[0].abs());
                    } else if (name == smtlib::TO_REAL && rs.size() == 1) {
                        res = th.constant(rs[0], ret_s);
                    } else if (name == smtlib::TO_INT && rs.size() == 1) {
                        res = th.numeral(rs[0].floor().numerator(), ret_s);
                    } else if (name == smtlib::IS_INT && rs.size() == 1) {
                        res = rs[0].is_integral() ? th.true_term() : th.false_term();
                    } else if (name == smtlib::LT || name == smtlib::LEQ ||
                               name == smtlib::GT || name == smtlib::GEQ) {
                        bool hold = true;
                        for (size_t i = 0; i + 1 < rs.size(); ++i) {
                            if (name == smtlib::LT && !(rs[i] < rs[i + 1])) { hold = false; break; }
                            if (name == smtlib::LEQ && !(rs[i] <= rs[i + 1])) { hold = false; break; }
                            if (name == smtlib::GT && !(rs[i] > rs[i + 1])) { hold = false; break; }
                            if (name == smtlib::GEQ && !(rs[i] >= rs[i + 1])) { hold = false; break; }
                        }
                        res = hold ? th.true_term() : th.false_term();
                    }
                }
            } else {
                // Delegate to theory evaluators for BV / FP / String / FF.
                if (Term* bv_r = ModelBuilder::eval_bv_app(th, app, eval_child)) {
                    res = ModelBuilder::normalize_constant(th, bv_r);
                } else if (Term* fp_r = ModelBuilder::eval_fp_app(th, app, eval_child, false)) {
                    res = ModelBuilder::normalize_constant(th, fp_r);
                } else if (Term* st_r = ModelBuilder::eval_string_app(th, app, eval_child)) {
                    res = ModelBuilder::normalize_constant(th, st_r);
                } else if (Term* ff_r = ModelBuilder::eval_ff_app(th, app, eval_child)) {
                    res = ModelBuilder::normalize_constant(th, ff_r);
                }
            }
        } else if (fn->is_constructor()) {
            std::vector<Term*> args;
            args.reserve(app->num_params());
            bool ok = true;
            for (Term* p : app->parameters()) {
                Term* v = partial_eval(th, p, known, memo, depth + 1);
                if (!v) { ok = false; break; }
                args.push_back(v);
            }
            if (ok) res = th.term(fn, args);
        }
    }

    memo[t] = res;
    return res;
}

// Extract a linear arithmetic form sum(coeffs[fn] * fn) + constant for `t` under `known`.
bool extract_linear_form(Theory& th, Term* t, const KnownMap& known,
                         std::unordered_map<Term*, Term*>& eval_memo,
                         std::unordered_map<FunctionSymbol*, Rational>& coeffs,
                         Rational& constant, int depth = 0) {
    if (!t || depth > 128) return false;
    t = unwrap_annotations(t);

    Rational rc;
    if (extract_rational_const(t, rc)) {
        constant = constant.add(rc);
        return true;
    }
    FunctionSymbol* sym = nullptr;
    if (is_nullary_user_const(t, sym)) {
        if (auto it = known.find(sym); it != known.end()) {
            Rational kv;
            if (!extract_rational_const(it->second, kv)) return false;
            constant = constant.add(kv);
            return true;
        }
        coeffs[sym] = coeffs[sym].add(Rational::one());
        return true;
    }
    if (!t->is_application()) return false;
    auto* app = t->as_app();
    FunctionSymbol* fn = app->function();
    if (!fn->is_intern()) {
        if (Term* ev = partial_eval(th, t, known, eval_memo)) {
            if (extract_rational_const(ev, rc)) {
                constant = constant.add(rc);
                return true;
            }
        }
        return false;
    }
    std::string_view name = fn->name();
    if (name == smtlib::TO_REAL && app->num_params() == 1) {
        return extract_linear_form(th, app->param(0), known, eval_memo, coeffs, constant, depth + 1);
    }
    if (name == smtlib::PLUS) {
        for (Term* p : app->parameters()) {
            if (!extract_linear_form(th, p, known, eval_memo, coeffs, constant, depth + 1)) {
                return false;
            }
        }
        return true;
    }
    if (name == smtlib::MINUS) {
        if (app->num_params() == 1) {
            std::unordered_map<FunctionSymbol*, Rational> sub_c;
            Rational sub_k = Rational::zero();
            if (!extract_linear_form(th, app->param(0), known, eval_memo, sub_c, sub_k, depth + 1)) {
                return false;
            }
            for (const auto& [k, v] : sub_c) coeffs[k] = coeffs[k].sub(v);
            constant = constant.sub(sub_k);
            return true;
        }
        if (app->num_params() >= 2) {
            if (!extract_linear_form(th, app->param(0), known, eval_memo, coeffs, constant, depth + 1)) {
                return false;
            }
            for (size_t i = 1; i < app->num_params(); ++i) {
                std::unordered_map<FunctionSymbol*, Rational> sub_c;
                Rational sub_k = Rational::zero();
                if (!extract_linear_form(th, app->param(i), known, eval_memo, sub_c, sub_k, depth + 1)) {
                    return false;
                }
                for (const auto& [k, v] : sub_c) coeffs[k] = coeffs[k].sub(v);
                constant = constant.sub(sub_k);
            }
            return true;
        }
        return false;
    }
    if (name == smtlib::MUL) {
        Rational const_factor = Rational::one();
        bool have_nonconst = false;
        std::unordered_map<FunctionSymbol*, Rational> nc_c;
        Rational nc_k = Rational::zero();
        for (Term* p : app->parameters()) {
            std::unordered_map<FunctionSymbol*, Rational> sub_c;
            Rational sub_k = Rational::zero();
            if (!extract_linear_form(th, p, known, eval_memo, sub_c, sub_k, depth + 1)) {
                return false;
            }
            for (auto it = sub_c.begin(); it != sub_c.end(); ) {
                if (it->second.is_zero()) it = sub_c.erase(it);
                else ++it;
            }
            if (sub_c.empty()) {
                const_factor = const_factor.mul(sub_k);
            } else {
                if (have_nonconst) return false;
                have_nonconst = true;
                nc_c = std::move(sub_c);
                nc_k = sub_k;
            }
        }
        if (!have_nonconst) {
            constant = constant.add(const_factor);
        } else if (!const_factor.is_zero()) {
            for (const auto& [k, v] : nc_c) coeffs[k] = coeffs[k].add(v.mul(const_factor));
            constant = constant.add(nc_k.mul(const_factor));
        }
        return true;
    }
    if (name == smtlib::DIVIDE && app->num_params() == 2) {
        std::unordered_map<FunctionSymbol*, Rational> den_c;
        Rational den_k = Rational::zero();
        if (!extract_linear_form(th, app->param(1), known, eval_memo, den_c, den_k, depth + 1)) {
            return false;
        }
        for (const auto& [_, v] : den_c) {
            if (!v.is_zero()) return false;
        }
        if (den_k.is_zero()) return false;
        std::unordered_map<FunctionSymbol*, Rational> num_c;
        Rational num_k = Rational::zero();
        if (!extract_linear_form(th, app->param(0), known, eval_memo, num_c, num_k, depth + 1)) {
            return false;
        }
        for (const auto& [k, v] : num_c) coeffs[k] = coeffs[k].add(v.div(den_k));
        constant = constant.add(num_k.div(den_k));
        return true;
    }
    if (Term* ev = partial_eval(th, t, known, eval_memo)) {
        if (extract_rational_const(ev, rc)) {
            constant = constant.add(rc);
            return true;
        }
    }
    return false;
}

// Attempt to deduce a new unknown nullary constant assignment from a single conjunct `cj`.
bool try_deduce_from_conjunct(Theory& th, Term* cj, KnownMap& known,
                              std::unordered_map<Term*, Term*>& eval_memo, int depth = 0) {
    if (!cj || depth > 16) return false;
    cj = unwrap_annotations(cj);

    // Direct Bool literal: `u`
    FunctionSymbol* sym = nullptr;
    if (is_nullary_user_const(cj, sym) && cj->sort()->real_sort()->is_bool_sort()) {
        if (!known.count(sym)) {
            known[sym] = th.true_term();
            return true;
        }
        return false;
    }
    if (!cj->is_application()) return false;
    auto* app = cj->as_app();
    FunctionSymbol* fn = app->function();
    if (!fn->is_intern()) return false;
    std::string_view name = fn->name();

    // Negated literal: `(not u)` or `(not (= u bool_const))`
    if (name == smtlib::NOT && app->num_params() == 1) {
        Term* inner = unwrap_annotations(app->param(0));
        if (is_nullary_user_const(inner, sym) && inner->sort()->real_sort()->is_bool_sort()) {
            if (!known.count(sym)) {
                known[sym] = th.false_term();
                return true;
            }
            return false;
        }
        if (inner->is_application() && inner->as_app()->function()->is_intern() &&
            inner->as_app()->function()->name() == smtlib::EQUALS &&
            inner->as_app()->num_params() == 2 &&
            inner->as_app()->param(0)->sort()->real_sort()->is_bool_sort()) {
            Term* a = unwrap_annotations(inner->as_app()->param(0));
            Term* b = unwrap_annotations(inner->as_app()->param(1));
            if (is_nullary_user_const(a, sym) && !known.count(sym)) {
                Term* bv = partial_eval(th, b, known, eval_memo);
                if (bv == th.true_term() || bv == th.false_term()) {
                    known[sym] = (bv == th.true_term()) ? th.false_term() : th.true_term();
                    return true;
                }
            }
            if (is_nullary_user_const(b, sym) && !known.count(sym)) {
                Term* av = partial_eval(th, a, known, eval_memo);
                if (av == th.true_term() || av == th.false_term()) {
                    known[sym] = (av == th.true_term()) ? th.false_term() : th.true_term();
                    return true;
                }
            }
        }
        return false;
    }

    // Unit-resolving disjunction: `(or d0 d1 ...)` where all but one evaluate to false.
    if (name == smtlib::OR) {
        Term* open = nullptr;
        size_t open_cnt = 0;
        for (Term* p : app->parameters()) {
            Term* ev = partial_eval(th, p, known, eval_memo);
            if (ev == th.true_term()) return false;
            if (ev != th.false_term()) {
                open = p;
                ++open_cnt;
                if (open_cnt > 1) return false;
            }
        }
        if (open_cnt == 1 && open) {
            return try_deduce_from_conjunct(th, open, known, eval_memo, depth + 1);
        }
        return false;
    }

    // Implication where all antecedents are true -> deduce from consequent.
    if (name == smtlib::IMPLIES && app->num_params() >= 2) {
        bool all_lhs_true = true;
        for (size_t i = 0; i + 1 < app->num_params(); ++i) {
            if (partial_eval(th, app->param(i), known, eval_memo) != th.true_term()) {
                all_lhs_true = false;
                break;
            }
        }
        if (all_lhs_true) {
            return try_deduce_from_conjunct(th, app->param(app->num_params() - 1), known, eval_memo, depth + 1);
        }
        return false;
    }

    // Equality `(= lhs rhs ...)`
    if (name == smtlib::EQUALS && app->num_params() >= 2) {
        // Handle chainable n-ary equality pairwise against any known side.
        if (app->num_params() > 2) {
            bool any = false;
            for (size_t i = 0; i + 1 < app->num_params(); ++i) {
                Term* eq2 = th.mk_eq(app->param(i), app->param(i + 1));
                if (try_deduce_from_conjunct(th, eq2, known, eval_memo, depth + 1)) {
                    any = true;
                }
            }
            return any;
        }
        Term* lhs = unwrap_annotations(app->param(0));
        Term* rhs = unwrap_annotations(app->param(1));

        // 1. Direct `u = eval(rhs)` or `eval(lhs) = u` (any sort).
        if (is_nullary_user_const(lhs, sym) && !known.count(sym)) {
            if (Term* rv = partial_eval(th, rhs, known, eval_memo)) {
                known[sym] = ModelBuilder::normalize_constant(th, rv);
                return true;
            }
        }
        if (is_nullary_user_const(rhs, sym) && !known.count(sym)) {
            if (Term* lv = partial_eval(th, lhs, known, eval_memo)) {
                known[sym] = ModelBuilder::normalize_constant(th, lv);
                return true;
            }
        }

        // 2. Linear arithmetic equality over Int or Real.
        Sort* s = lhs->sort()->real_sort();
        if (s->is_int_sort() || s->is_real_sort()) {
            std::unordered_map<FunctionSymbol*, Rational> c_l, c_r;
            Rational k_l = Rational::zero(), k_r = Rational::zero();
            if (extract_linear_form(th, lhs, known, eval_memo, c_l, k_l) &&
                extract_linear_form(th, rhs, known, eval_memo, c_r, k_r)) {
                for (const auto& [k, v] : c_r) c_l[k] = c_l[k].sub(v);
                Rational k_diff = k_l.sub(k_r);
                FunctionSymbol* solo = nullptr;
                Rational solo_coeff = Rational::zero();
                size_t nz = 0;
                for (const auto& [k, v] : c_l) {
                    if (!v.is_zero()) {
                        solo = k;
                        solo_coeff = v;
                        ++nz;
                        if (nz > 1) break;
                    }
                }
                if (nz == 1 && solo && !known.count(solo)) {
                    Rational sol = k_diff.negate().div(solo_coeff);
                    Sort* us = solo->return_sort()->real_sort();
                    if (us->is_int_sort()) {
                        if (sol.is_integral()) {
                            known[solo] = ModelBuilder::normalize_constant(th, th.numeral(sol.numerator(), us));
                            return true;
                        }
                    } else if (us->is_real_sort()) {
                        known[solo] = ModelBuilder::normalize_constant(th, th.constant(sol, us));
                        return true;
                    }
                }
            }
        }

        // 3. Invertible BV equalities: `op(u, k1) = k2`.
        if (s->is_bitvec_sort()) {
            const uint32_t w = s->bitvec_width();
            const BigInt mod = BigInt::pow2(w);
            auto wrap_bv = [&](const BigInt& x) -> Term* {
                BigInt m = BigInt::smt_mod(x, mod);
                if (m.signum() < 0) m = m + mod;
                return th.bitvec_const(m, w);
            };
            auto try_bv_side = [&](Term* expr, Term* other) -> bool {
                Term* ov = partial_eval(th, other, known, eval_memo);
                BigInt k2;
                uint32_t w2 = 0;
                if (!ov || !extract_bv_const(ov, k2, w2) || w2 != w) return false;
                if (!expr->is_application()) return false;
                auto* ea = expr->as_app();
                if (!ea->function()->is_intern()) return false;
                std::string_view en = ea->function()->name();
                FunctionSymbol* u = nullptr;
                if (en == smtlib::BVNOT && ea->num_params() == 1 &&
                    is_nullary_user_const(unwrap_annotations(ea->param(0)), u) && !known.count(u)) {
                    known[u] = wrap_bv((mod - BigInt::one()) - k2);
                    return true;
                }
                if (en == smtlib::BVNEG && ea->num_params() == 1 &&
                    is_nullary_user_const(unwrap_annotations(ea->param(0)), u) && !known.count(u)) {
                    known[u] = wrap_bv(mod - k2);
                    return true;
                }
                if (ea->num_params() == 2 &&
                    (en == smtlib::BVADD || en == smtlib::BVSUB || en == smtlib::BVXOR)) {
                    Term* p0 = unwrap_annotations(ea->param(0));
                    Term* p1 = unwrap_annotations(ea->param(1));
                    BigInt k1;
                    uint32_t w1 = 0;
                    if (is_nullary_user_const(p0, u) && !known.count(u)) {
                        Term* v1 = partial_eval(th, p1, known, eval_memo);
                        if (v1 && extract_bv_const(v1, k1, w1) && w1 == w) {
                            if (en == smtlib::BVADD) known[u] = wrap_bv(k2 - k1);
                            else if (en == smtlib::BVSUB) known[u] = wrap_bv(k2 + k1);
                            else known[u] = wrap_bv(k2 ^ k1);
                            return true;
                        }
                    }
                    if (is_nullary_user_const(p1, u) && !known.count(u)) {
                        Term* v0 = partial_eval(th, p0, known, eval_memo);
                        if (v0 && extract_bv_const(v0, k1, w1) && w1 == w) {
                            if (en == smtlib::BVADD) known[u] = wrap_bv(k2 - k1);
                            else if (en == smtlib::BVSUB) known[u] = wrap_bv(k1 - k2);
                            else known[u] = wrap_bv(k2 ^ k1);
                            return true;
                        }
                    }
                }
                return false;
            };
            if (try_bv_side(lhs, rhs) || try_bv_side(rhs, lhs)) return true;
        }
    }

    return false;
}

Sort* clone_sort_into(Theory& dst_th, Sort* src_sort) {
    Sort* rs = src_sort->real_sort();
    std::vector<Sort*> args;
    args.reserve(rs->num_args());
    for (Sort* a : rs->args()) {
        args.push_back(clone_sort_into(dst_th, a));
    }
    return dst_th.get_sort(rs->name(), rs->indices(), args);
}

void collect_user_syms_in_term(const Term* root, std::unordered_set<FunctionSymbol*>& out) {
    if (!root) return;
    std::unordered_set<const Term*> seen;
    std::vector<const Term*> stk;
    stk.push_back(root);
    while (!stk.empty()) {
        const Term* t = stk.back();
        stk.pop_back();
        if (!t || !seen.insert(t).second) continue;
        switch (t->kind()) {
            case TermKind::Constant:
            case TermKind::Variable:
                break;
            case TermKind::Application: {
                const auto* app = t->as_app();
                FunctionSymbol* fn = app->function();
                if (is_user_uninterpreted_sym(fn)) out.insert(fn);
                for (Term* p : app->parameters()) stk.push_back(p);
                break;
            }
            case TermKind::Annotated:
                stk.push_back(t->as_annot()->subterm());
                break;
            case TermKind::Let:
                stk.push_back(t->as_let()->subterm());
                for (Term* v : t->as_let()->values()) stk.push_back(v);
                break;
            case TermKind::Quantified:
                stk.push_back(t->as_quant()->subformula());
                break;
            case TermKind::Lambda:
                stk.push_back(t->as_lambda()->subterm());
                break;
            case TermKind::Match:
                stk.push_back(t->as_match()->data_term());
                for (const auto& c : t->as_match()->cases()) stk.push_back(c.body);
                break;
        }
    }
}

} // namespace

bool is_closed_model_value(const Term* root) {
    if (!root) return false;
    std::unordered_set<const Term*> seen;
    std::vector<const Term*> stk;
    stk.push_back(root);
    while (!stk.empty()) {
        const Term* t = stk.back();
        stk.pop_back();
        if (!t || !seen.insert(t).second) continue;
        switch (t->kind()) {
            case TermKind::Constant:
                break;
            case TermKind::Variable:
            case TermKind::Quantified:
            case TermKind::Lambda:
            case TermKind::Match:
            case TermKind::Let:
                return false;
            case TermKind::Annotated:
                stk.push_back(t->as_annot()->subterm());
                break;
            case TermKind::Application: {
                const auto* app = t->as_app();
                const FunctionSymbol* fn = app->function();
                if (fn->is_model_value()) return false;
                if (fn->is_uninterpreted() && !fn->is_constructor()) return false;
                for (Term* p : app->parameters()) stk.push_back(p);
                break;
            }
        }
    }
    return true;
}

Term* clone_value_term(Theory& dst_th, Term* src_val) {
    if (!src_val) return nullptr;
    src_val = unwrap_annotations(src_val);
    if (src_val->is_constant()) {
        const auto* c = src_val->as_const();
        Sort* dst_s = clone_sort_into(dst_th, src_val->sort());
        if (c->is_string()) {
            return dst_th.string_lit(c->raw_string());
        }
        if (dst_s->is_bitvec_sort()) {
            return dst_th.bitvec_const(c->rational().numerator(), dst_s->bitvec_width());
        }
        if (dst_s->is_finite_field_sort()) {
            return dst_th.ff_const(c->rational().numerator(), dst_s->ff_order());
        }
        if (dst_s->is_int_sort() && c->rational().is_integral()) {
            return dst_th.numeral(c->rational().numerator(), dst_s);
        }
        return dst_th.constant(c->rational(), dst_s);
    }
    if (src_val->is_application()) {
        auto* app = src_val->as_app();
        FunctionSymbol* fn = app->function();
        Sort* dst_ret = clone_sort_into(dst_th, app->sort());
        if (fn->is_model_value() && app->num_params() == 0) {
            FunctionSymbol* mv = dst_th.get_or_create_model_value(fn->name(), dst_ret);
            return dst_th.term(mv);
        }
        std::vector<Term*> dst_args;
        std::vector<Sort*> dst_ps;
        dst_args.reserve(app->num_params());
        dst_ps.reserve(app->num_params());
        for (Term* p : app->parameters()) {
            Term* dp = clone_value_term(dst_th, p);
            if (!dp) return nullptr;
            dst_args.push_back(dp);
            dst_ps.push_back(dp->sort()->real_sort());
        }
        if (fn->name() == smtlib::CONST_SYM && dst_ret->is_array_sort() && dst_args.size() == 1) {
            return dst_th.term(dst_th.get_const_array_fun(dst_ret), dst_args[0]);
        }
        if (fn->name() == smtlib::STORE && dst_ret->is_array_sort() && dst_args.size() == 3) {
            return dst_th.term(dst_th.get_store_fun(dst_ret), dst_args);
        }
        FunctionSymbol* dst_fn = dst_th.get_function_with_result(
            fn->name(), fn->indices(), dst_ret, dst_ps);
        if (dst_fn) {
            return dst_args.empty() ? dst_th.term(dst_fn) : dst_th.term(dst_fn, dst_args);
        }
        if (FunctionSymbol* df = dst_th.get_function(fn->name(), dst_ps)) {
            return dst_args.empty() ? dst_th.term(df) : dst_th.term(df, dst_args);
        }
    }
    return nullptr;
}

Term* compute_model_blocker(HelixSolver& solver,
                            const std::vector<Term*>& assertions,
                            const std::vector<Term*>& assumptions,
                            BlockModelsMode mode,
                            std::span<Term* const> exprs_to_block) {
    Theory& th = solver.theory();

    std::vector<Term*> all_asserts;
    all_asserts.reserve(assertions.size() + assumptions.size());
    for (Term* a : assertions) all_asserts.push_back(normalize_for_analysis(th, a));
    for (Term* a : assumptions) all_asserts.push_back(normalize_for_analysis(th, a));

    if (mode == BlockModelsMode::VALUES) {
        std::vector<Term*> targets;
        std::unordered_set<Term*> seen_targets;
        auto add_target = [&](Term* t) {
            if (t && seen_targets.insert(t).second) {
                targets.push_back(t);
            }
        };

        if (!exprs_to_block.empty()) {
            for (Term* t : exprs_to_block) add_target(t);
        } else {
            // Collect free nullary constants and ground UF applications in assertions.
            std::unordered_set<const Term*> visited;
            std::vector<const Term*> stk;
            for (Term* a : all_asserts) stk.push_back(a);
            while (!stk.empty()) {
                const Term* cur = stk.back();
                stk.pop_back();
                if (!cur || !visited.insert(cur).second) continue;
                switch (cur->kind()) {
                    case TermKind::Constant:
                    case TermKind::Variable:
                        break;
                    case TermKind::Annotated:
                        stk.push_back(cur->as_annot()->subterm());
                        break;
                    case TermKind::Let:
                        stk.push_back(cur->as_let()->subterm());
                        for (Term* v : cur->as_let()->values()) stk.push_back(v);
                        break;
                    case TermKind::Quantified:
                        stk.push_back(cur->as_quant()->subformula());
                        break;
                    case TermKind::Lambda:
                        stk.push_back(cur->as_lambda()->subterm());
                        break;
                    case TermKind::Match:
                        stk.push_back(cur->as_match()->data_term());
                        for (const auto& c : cur->as_match()->cases()) stk.push_back(c.body);
                        break;
                    case TermKind::Application: {
                        const auto* app = cur->as_app();
                        FunctionSymbol* fn = app->function();
                        if (is_user_uninterpreted_sym(fn) && cur->free_vars().empty()) {
                            add_target(const_cast<Term*>(cur));
                        }
                        for (Term* p : app->parameters()) stk.push_back(p);
                        break;
                    }
                }
            }
            // If assertions contain no uninterpreted constants/apps, fall back to
            // declared nullary constants so empty-assertion enumeration still works.
            if (targets.empty()) {
                for (FunctionSymbol* fn : th.all_declared_funs_order()) {
                    if (is_user_uninterpreted_sym(fn) && fn->num_params() == 0) {
                        add_target(th.term(fn));
                    }
                }
            }
        }

        if (targets.empty()) {
            return th.false_term();
        }

        auto vals = solver.get_value(targets);
        std::vector<Term*> blockers;
        std::unordered_set<Term*> blocker_set;
        auto add_blocker = [&](Term* b) {
            if (b && b != th.true_term() && blocker_set.insert(b).second) {
                blockers.push_back(b);
            }
        };

        std::unordered_map<Sort*, std::vector<std::pair<Term*, Term*>>> non_closed_by_sort;
        std::vector<Sort*> non_closed_sort_order;
        for (const auto& gv : vals) {
            Term* t = gv.term;
            Term* v = ModelBuilder::normalize_constant(th, gv.value);
            if (is_closed_model_value(v)) {
                if (t->sort()->real_sort()->is_bool_sort()) {
                    if (v == th.true_term()) add_blocker(t);
                    else if (v == th.false_term()) add_blocker(th.mk_not(t));
                    else add_blocker(th.mk_eq(t, v));
                } else {
                    add_blocker(th.mk_eq(t, v));
                }
            } else {
                Sort* rs = t->sort()->real_sort();
                if (!non_closed_by_sort.count(rs)) non_closed_sort_order.push_back(rs);
                non_closed_by_sort[rs].emplace_back(t, v);
            }
        }

        // For non-closed model values (e.g. uninterpreted sort domain elements @k),
        // block the induced equivalence/disequality arrangement among terms of each sort.
        for (Sort* rs : non_closed_sort_order) {
            const auto& group = non_closed_by_sort[rs];
            for (size_t i = 0; i < group.size(); ++i) {
                for (size_t j = i + 1; j < group.size(); ++j) {
                    Term* eq = th.mk_eq(group[i].first, group[j].first);
                    if (normalized_values_equal(group[i].second, group[j].second)) {
                        add_blocker(eq);
                    } else {
                        add_blocker(th.mk_not(eq));
                    }
                }
            }
        }

        if (blockers.empty()) return th.false_term();
        if (blockers.size() == 1) return th.mk_not(blockers[0]);
        return th.mk_not(th.mk_and(blockers));
    }

    // BlockModelsMode::LITERALS
    std::vector<Term*> flat_asserts;
    for (Term* a : all_asserts) {
        flatten_top_conjuncts(th, a, flat_asserts);
    }

    std::unordered_set<Term*> blockers_triv;
    std::vector<Term*> compound_roots;
    for (Term* a : flat_asserts) {
        Term* inner = a;
        bool neg = false;
        while (inner && inner->is_application() && inner->as_app()->function()->is_intern() &&
               inner->as_app()->function()->name() == smtlib::NOT &&
               inner->as_app()->num_params() == 1) {
            inner = unwrap_annotations(inner->as_app()->param(0));
            neg = !neg;
        }
        if (is_compound_bool_connective(inner)) {
            compound_roots.push_back(a);
        } else {
            Term* lit = neg ? th.mk_not(inner) : inner;
            blockers_triv.insert(lit);
        }
    }

    std::unordered_map<Term*, bool> bool_eval_cache;
    auto eval_bool = [&](Term* t) -> bool {
        t = unwrap_annotations(t);
        if (t == th.true_term()) return true;
        if (t == th.false_term()) return false;
        if (auto it = bool_eval_cache.find(t); it != bool_eval_cache.end()) {
            return it->second;
        }
        Term* arr[1] = {t};
        Term* v = solver.get_value(arr)[0].value;
        bool b = (v == th.true_term());
        bool_eval_cache[t] = b;
        return b;
    };

    struct Frame {
        Term* t;
        bool pol;
    };
    std::vector<Frame> stk;
    std::unordered_set<Term*> visited_pos;
    std::unordered_set<Term*> visited_neg;
    std::vector<Term*> raw_blockers;
    std::unordered_set<Term*> raw_blocker_set;

    auto mark_visited = [&](Term* t, bool pol) -> bool {
        return pol ? visited_pos.insert(t).second : visited_neg.insert(t).second;
    };
    auto is_visited = [&](Term* t, bool pol) -> bool {
        return pol ? (visited_pos.count(t) != 0) : (visited_neg.count(t) != 0);
    };

    for (Term* r : compound_roots) {
        stk.push_back({r, true});
    }

    while (!stk.empty()) {
        auto [cur, pol] = stk.back();
        stk.pop_back();
        cur = unwrap_annotations(cur);
        if (!cur || !mark_visited(cur, pol)) continue;

        if (cur == th.true_term() || cur == th.false_term()) continue;

        if (cur->is_application()) {
            auto* app = cur->as_app();
            FunctionSymbol* fn = app->function();
            std::string_view name = fn->name();
            if (fn->is_intern()) {
                if (name == smtlib::NOT && app->num_params() == 1) {
                    stk.push_back({app->param(0), !pol});
                    continue;
                }
                if ((name == smtlib::AND && pol) || (name == smtlib::OR && !pol)) {
                    for (size_t i = app->num_params(); i > 0; --i) {
                        stk.push_back({app->param(i - 1), pol});
                    }
                    continue;
                }
                if ((name == smtlib::OR && pol) || (name == smtlib::AND && !pol)) {
                    Term* chosen = nullptr;
                    for (Term* p : app->parameters()) {
                        if (eval_bool(p) == pol) {
                            if (is_visited(unwrap_annotations(p), pol)) {
                                chosen = p;
                                break;
                            }
                            if (!chosen) chosen = p;
                        }
                    }
                    if (chosen) stk.push_back({chosen, pol});
                    continue;
                }
                if (name == smtlib::IMPLIES && app->num_params() >= 2) {
                    if (!pol) {
                        stk.push_back({app->param(app->num_params() - 1), false});
                        for (size_t i = app->num_params() - 1; i > 0; --i) {
                            stk.push_back({app->param(i - 1), true});
                        }
                    } else {
                        Term* chosen = nullptr;
                        bool chosen_pol = true;
                        for (size_t i = 0; i + 1 < app->num_params(); ++i) {
                            Term* p = app->param(i);
                            if (!eval_bool(p)) {
                                if (is_visited(unwrap_annotations(p), false)) {
                                    chosen = p;
                                    chosen_pol = false;
                                    break;
                                }
                                if (!chosen) {
                                    chosen = p;
                                    chosen_pol = false;
                                }
                            }
                        }
                        if (!chosen) {
                            Term* last = app->param(app->num_params() - 1);
                            if (eval_bool(last)) {
                                chosen = last;
                                chosen_pol = true;
                            }
                        }
                        if (chosen) stk.push_back({chosen, chosen_pol});
                    }
                    continue;
                }
                if (name == smtlib::ITE && app->num_params() == 3 &&
                    app->sort()->real_sort()->is_bool_sort()) {
                    bool cv = eval_bool(app->param(0));
                    stk.push_back({cv ? app->param(1) : app->param(2), pol});
                    stk.push_back({app->param(0), cv});
                    continue;
                }
                if ((name == smtlib::XOR || name == smtlib::EQUALS || name == smtlib::DISTINCT) &&
                    app->num_params() >= 2 &&
                    app->param(0)->sort()->real_sort()->is_bool_sort()) {
                    for (size_t i = app->num_params(); i > 0; --i) {
                        Term* p = app->param(i - 1);
                        stk.push_back({p, eval_bool(p)});
                    }
                    continue;
                }
            }
        }

        Term* lit = pol ? cur : th.mk_not(cur);
        if (lit != th.true_term() && !blockers_triv.count(lit) && raw_blocker_set.insert(lit).second) {
            raw_blockers.push_back(lit);
        }
    }

    // Prune literals that are implied by equality-to-constant literals in raw_blockers
    // (or in blockers_triv).
    if (raw_blockers.size() > 1) {
        KnownMap eq_defs;
        auto record_eq_lit = [&](Term* lit) {
            lit = unwrap_annotations(lit);
            FunctionSymbol* u = nullptr;
            if (is_nullary_user_const(lit, u) && lit->sort()->real_sort()->is_bool_sort()) {
                eq_defs[u] = th.true_term();
                return;
            }
            if (!lit->is_application()) return;
            auto* app = lit->as_app();
            if (!app->function()->is_intern()) return;
            if (app->function()->name() == smtlib::NOT && app->num_params() == 1) {
                Term* in = unwrap_annotations(app->param(0));
                if (is_nullary_user_const(in, u) && in->sort()->real_sort()->is_bool_sort()) {
                    eq_defs[u] = th.false_term();
                }
                return;
            }
            if (app->function()->name() == smtlib::EQUALS && app->num_params() == 2) {
                Term* a = unwrap_annotations(app->param(0));
                Term* b = unwrap_annotations(app->param(1));
                if (is_nullary_user_const(a, u) && is_closed_model_value(b)) {
                    eq_defs[u] = ModelBuilder::normalize_constant(th, b);
                } else if (is_nullary_user_const(b, u) && is_closed_model_value(a)) {
                    eq_defs[u] = ModelBuilder::normalize_constant(th, a);
                }
            }
        };
        for (Term* t : blockers_triv) record_eq_lit(t);
        for (Term* t : raw_blockers) record_eq_lit(t);

        if (!eq_defs.empty()) {
            std::vector<Term*> pruned;
            pruned.reserve(raw_blockers.size());
            std::unordered_map<Term*, Term*> eval_memo;
            for (Term* lit : raw_blockers) {
                // Keep direct equality-to-constant / unit Bool literals that define eq_defs.
                bool is_def = false;
                Term* u_lit = unwrap_annotations(lit);
                FunctionSymbol* u = nullptr;
                if (is_nullary_user_const(u_lit, u)) {
                    is_def = true;
                } else if (u_lit->is_application() && u_lit->as_app()->function()->is_intern()) {
                    std::string_view ln = u_lit->as_app()->function()->name();
                    if (ln == smtlib::NOT && u_lit->as_app()->num_params() == 1 &&
                        is_nullary_user_const(unwrap_annotations(u_lit->as_app()->param(0)), u)) {
                        is_def = true;
                    } else if (ln == smtlib::EQUALS && u_lit->as_app()->num_params() == 2) {
                        Term* a = unwrap_annotations(u_lit->as_app()->param(0));
                        Term* b = unwrap_annotations(u_lit->as_app()->param(1));
                        if ((is_nullary_user_const(a, u) && is_closed_model_value(b)) ||
                            (is_nullary_user_const(b, u) && is_closed_model_value(a))) {
                            is_def = true;
                        }
                    }
                }
                if (is_def) {
                    pruned.push_back(lit);
                    continue;
                }
                if (partial_eval(th, lit, eq_defs, eval_memo) == th.true_term()) {
                    continue;
                }
                pruned.push_back(lit);
            }
            raw_blockers = std::move(pruned);
        }
    }

    if (raw_blockers.empty()) return th.false_term();
    if (raw_blockers.size() == 1) return th.mk_not(raw_blockers[0]);
    return th.mk_not(th.mk_and(raw_blockers));
}

std::unordered_set<FunctionSymbol*> compute_model_core_symbols(
    HelixSolver& solver,
    const std::vector<Term*>& assertions,
    const std::vector<Term*>& assumptions,
    ModelCoresMode mode) {
    Theory& th = solver.theory();
    std::unordered_set<FunctionSymbol*> req_syms;

    if (mode == ModelCoresMode::NONE) {
        for (FunctionSymbol* fn : th.all_declared_funs_order()) {
            if (is_user_uninterpreted_sym(fn)) req_syms.insert(fn);
        }
        return req_syms;
    }

    std::vector<Term*> work_asserts;
    work_asserts.reserve(assertions.size() + assumptions.size());
    for (Term* a : assertions) work_asserts.push_back(normalize_for_analysis(th, a));
    for (Term* a : assumptions) work_asserts.push_back(normalize_for_analysis(th, a));

    // Detect non-nullary UF symbols whose model interpretation is identically constant
    // (every table entry returns the same value as else_val).
    std::unordered_set<FunctionSymbol*> const_ufs;
    for (const auto& fi : solver.get_model_func_interps()) {
        if (!fi.fun || !fi.else_val) continue;
        Term* def_v = ModelBuilder::normalize_constant(th, fi.else_val);
        bool is_const = true;
        for (const auto& e : fi.entries) {
            if (!normalized_values_equal(ModelBuilder::normalize_constant(th, e.ret), def_v)) {
                is_const = false;
                break;
            }
        }
        if (is_const) const_ufs.insert(fi.fun);
    }

    std::unordered_map<Term*, Term*> eval_cache;
    auto eval_cached = [&](Term* t) -> Term* {
        t = unwrap_annotations(t);
        if (auto it = eval_cache.find(t); it != eval_cache.end()) return it->second;
        Term* arr[1] = {t};
        Term* v = ModelBuilder::normalize_constant(th, solver.get_value(arr)[0].value);
        eval_cache[t] = v;
        return v;
    };

    // Phase 1 (SIMPLE): top-down justification walk with singular/absorbing argument pruning.
    std::unordered_set<Term*> visited;
    std::vector<Term*> stk;
    for (Term* a : work_asserts) stk.push_back(a);

    auto pick_matching_child = [&](std::span<Term* const> params,
                                   const std::function<bool(Term*)>& pred) -> Term* {
        Term* fallback = nullptr;
        for (Term* p : params) {
            if (pred(p)) {
                if (visited.count(unwrap_annotations(p))) return p;
                if (!fallback) fallback = p;
            }
        }
        return fallback;
    };

    while (!stk.empty()) {
        Term* cur = unwrap_annotations(stk.back());
        stk.pop_back();
        if (!cur || !visited.insert(cur).second) continue;

        if (cur->is_constant() || cur->is_variable()) continue;

        if (cur->is_quantified() || cur->is_lambda() || cur->is_match() || cur->is_let()) {
            collect_user_syms_in_term(cur, req_syms);
            continue;
        }

        if (!cur->is_application()) continue;
        auto* app = cur->as_app();
        FunctionSymbol* fn = app->function();

        if (is_user_uninterpreted_sym(fn)) {
            req_syms.insert(fn);
            if (fn->num_params() > 0 && const_ufs.count(fn)) {
                // Constant UF interpretation ignores its arguments.
                continue;
            }
            for (Term* p : app->parameters()) stk.push_back(p);
            continue;
        }

        if (!fn->is_intern()) {
            for (Term* p : app->parameters()) stk.push_back(p);
            continue;
        }

        std::string_view name = fn->name();
        auto params = app->parameters();

        if (name == smtlib::ITE && params.size() == 3) {
            Term* cv = eval_cached(params[0]);
            stk.push_back(params[0]);
            stk.push_back(cv == th.true_term() ? params[1] : params[2]);
            continue;
        }
        if (name == smtlib::AND && eval_cached(cur) == th.false_term()) {
            if (Term* c = pick_matching_child(params, [&](Term* p) { return eval_cached(p) == th.false_term(); })) {
                stk.push_back(c);
                continue;
            }
        }
        if (name == smtlib::OR && eval_cached(cur) == th.true_term()) {
            if (Term* c = pick_matching_child(params, [&](Term* p) { return eval_cached(p) == th.true_term(); })) {
                stk.push_back(c);
                continue;
            }
        }
        if (name == smtlib::IMPLIES && params.size() >= 2 && eval_cached(cur) == th.true_term()) {
            Term* c = pick_matching_child(params.subspan(0, params.size() - 1),
                                          [&](Term* p) { return eval_cached(p) == th.false_term(); });
            if (c) {
                stk.push_back(c);
                continue;
            }
            if (eval_cached(params.back()) == th.true_term()) {
                stk.push_back(params.back());
                continue;
            }
        }
        if (name == smtlib::MUL) {
            if (Term* c = pick_matching_child(params, [&](Term* p) { return is_zero_value(eval_cached(p)); })) {
                stk.push_back(c);
                continue;
            }
        }
        if (name == smtlib::BVAND || name == smtlib::BVMUL) {
            if (Term* c = pick_matching_child(params, [&](Term* p) { return is_zero_value(eval_cached(p)); })) {
                stk.push_back(c);
                continue;
            }
        }
        if (name == smtlib::BVOR) {
            if (Term* c = pick_matching_child(params, [&](Term* p) { return is_all_ones_bv_value(eval_cached(p)); })) {
                stk.push_back(c);
                continue;
            }
        }
        if ((name == smtlib::BVSHL || name == smtlib::BVLSHR || name == smtlib::BVASHR) &&
            params.size() == 2) {
            Term* v0 = eval_cached(params[0]);
            if (is_zero_value(v0) || (name == smtlib::BVASHR && is_all_ones_bv_value(v0))) {
                stk.push_back(params[0]);
                continue;
            }
        }
        if (name == smtlib::STR_CONTAINS && params.size() == 2 &&
            is_empty_string_value(eval_cached(params[1]))) {
            stk.push_back(params[1]);
            continue;
        }
        if ((name == smtlib::STR_PREFIXOF || name == smtlib::STR_SUFFIXOF) &&
            params.size() == 2 && is_empty_string_value(eval_cached(params[0]))) {
            stk.push_back(params[0]);
            continue;
        }
        if (name == smtlib::STR_SUBSTR && params.size() == 3) {
            if (is_empty_string_value(eval_cached(params[0]))) {
                stk.push_back(params[0]);
                continue;
            }
            Rational r1, r2;
            if (extract_rational_const(eval_cached(params[1]), r1) && r1.signum() < 0) {
                stk.push_back(params[1]);
                continue;
            }
            if (extract_rational_const(eval_cached(params[2]), r2) && r2.signum() <= 0) {
                stk.push_back(params[2]);
                continue;
            }
        }
        if (name == smtlib::STR_INDEXOF && params.size() == 3) {
            Rational r2;
            if (extract_rational_const(eval_cached(params[2]), r2) && r2.signum() < 0) {
                stk.push_back(params[2]);
                continue;
            }
        }
        if (name == smtlib::DISTINCT && params.size() > 2 && eval_cached(cur) == th.false_term()) {
            bool found_pair = false;
            for (size_t i = 0; i < params.size() && !found_pair; ++i) {
                Term* vi = eval_cached(params[i]);
                for (size_t j = i + 1; j < params.size(); ++j) {
                    if (normalized_values_equal(vi, eval_cached(params[j]))) {
                        stk.push_back(params[i]);
                        stk.push_back(params[j]);
                        found_pair = true;
                        break;
                    }
                }
            }
            if (found_pair) continue;
        }
        if (name == smtlib::EQUALS && params.size() > 2 && eval_cached(cur) == th.false_term()) {
            bool found_pair = false;
            for (size_t i = 0; i < params.size() && !found_pair; ++i) {
                Term* vi = eval_cached(params[i]);
                for (size_t j = i + 1; j < params.size(); ++j) {
                    if (!normalized_values_equal(vi, eval_cached(params[j]))) {
                        stk.push_back(params[i]);
                        stk.push_back(params[j]);
                        found_pair = true;
                        break;
                    }
                }
            }
            if (found_pair) continue;
        }

        for (Term* p : params) stk.push_back(p);
    }

    // Phase 2 (NON_IMPLIED): iteratively drop nullary constants whose model values
    // are uniquely implied by the remaining kept constants + top-level conjuncts.
    if (mode == ModelCoresMode::NON_IMPLIED && !req_syms.empty()) {
        std::vector<Term*> conjuncts;
        for (Term* a : work_asserts) {
            flatten_top_conjuncts(th, a, conjuncts);
        }

        std::vector<FunctionSymbol*> nullary_req;
        KnownMap val_map;
        for (FunctionSymbol* fn : th.all_declared_funs_order()) {
            if (!req_syms.count(fn) || fn->num_params() != 0) continue;
            Term* v = eval_cached(th.term(fn));
            if (is_closed_model_value(v)) {
                nullary_req.push_back(fn);
                val_map[fn] = v;
            }
        }

        std::unordered_set<FunctionSymbol*> keep(nullary_req.begin(), nullary_req.end());
        for (FunctionSymbol* cand : nullary_req) {
            KnownMap known;
            known.reserve(keep.size());
            for (FunctionSymbol* k : keep) {
                if (k != cand) known[k] = val_map[k];
            }

            bool progress = true;
            while (progress && !known.count(cand)) {
                progress = false;
                std::unordered_map<Term*, Term*> eval_memo;
                for (Term* cj : conjuncts) {
                    if (try_deduce_from_conjunct(th, cj, known, eval_memo)) {
                        progress = true;
                        eval_memo.clear();
                        if (known.count(cand)) break;
                    }
                }
            }

            if (auto it = known.find(cand);
                it != known.end() && normalized_values_equal(it->second, val_map[cand])) {
                keep.erase(cand);
                req_syms.erase(cand);
            }
        }
    }

    return req_syms;
}

std::string format_model_core_string(HelixSolver& solver,
                                     const std::vector<Term*>& assertions,
                                     const std::vector<Term*>& assumptions,
                                     ModelCoresMode mode) {
    Theory& th = solver.theory();
    auto req_syms = compute_model_core_symbols(solver, assertions, assumptions, mode);

    std::unordered_map<FunctionSymbol*, ModelBuilder::FuncInterpData> fi_map;
    for (auto& fi : solver.get_model_func_interps()) {
        if (fi.fun) fi_map[fi.fun] = std::move(fi);
    }

    std::ostringstream os;
    os << "(";
    bool first = true;
    for (FunctionSymbol* fn : th.all_declared_funs_order()) {
        if (!is_user_uninterpreted_sym(fn) || !req_syms.count(fn)) continue;
        if (!first) os << "\n ";
        else os << "\n ";
        first = false;
        os << "(define-fun " << print_term::quote_identifier(fn->name()) << " (";
        std::vector<std::string> pnames;
        for (uint32_t i = 0; i < fn->num_params(); ++i) {
            if (i > 0) os << " ";
            std::string pn = "x" + std::to_string(i);
            pnames.push_back(pn);
            os << "(" << pn << " " << fn->param_sorts()[i]->to_string() << ")";
        }
        os << ") " << fn->return_sort()->to_string() << " ";

        if (fn->num_params() == 0) {
            Term* ft = th.term(fn);
            Term* arr[1] = {ft};
            Term* val = ModelBuilder::normalize_constant(th, solver.get_value(arr)[0].value);
            os << print_term::format_term(val, false) << ")";
            continue;
        }

        auto fit = fi_map.find(fn);
        if (fit == fi_map.end() || !fit->second.else_val) {
            // Fallback: default value for return sort if backend had no UF table.
            Term* mv = th.term(th.get_or_create_model_value("@0", fn->return_sort()->real_sort()));
            os << print_term::format_term(mv, false) << ")";
            continue;
        }
        const auto& fi = fit->second;
        Term* def_v = ModelBuilder::normalize_constant(th, fi.else_val);
        std::vector<const ModelBuilder::FunEntry*> non_def;
        for (const auto& e : fi.entries) {
            if (!normalized_values_equal(ModelBuilder::normalize_constant(th, e.ret), def_v)) {
                non_def.push_back(&e);
            }
        }
        for (auto rit = non_def.rbegin(); rit != non_def.rend(); ++rit) {
            const auto* e = *rit;
            os << "(ite ";
            if (fn->num_params() == 1) {
                os << "(= " << pnames[0] << " "
                   << print_term::format_term(ModelBuilder::normalize_constant(th, e->args[0]), false)
                   << ")";
            } else {
                os << "(and";
                for (uint32_t i = 0; i < fn->num_params(); ++i) {
                    os << " (= " << pnames[i] << " "
                       << print_term::format_term(ModelBuilder::normalize_constant(th, e->args[i]), false)
                       << ")";
                }
                os << ")";
            }
            os << " " << print_term::format_term(ModelBuilder::normalize_constant(th, e->ret), false)
               << " ";
        }
        os << print_term::format_term(def_v, false);
        for (size_t i = 0; i < non_def.size(); ++i) os << ")";
        os << ")";
    }
    if (!first) os << "\n";
    os << ")";
    return os.str();
}

TimeoutCoreResult compute_timeout_core(
    HelixSolver& solver,
    const std::vector<Term*>& assertions,
    const std::vector<std::string>& assertion_names,
    std::span<Term* const> assumptions,
    std::unique_ptr<HelixSolver>& out_model_solver) {
    out_model_solver.reset();
    TimeoutCoreResult result;
    Theory& th = solver.theory();

    struct Candidate {
        Term* orig_term = nullptr;
        Term* norm_term = nullptr;
        std::string name;
        std::string smt_str;
        std::unordered_set<FunctionSymbol*> syms;
    };

    auto serialize_term = [&](Term* t) -> std::string {
        return print_term::format_term(t, dag_size(t) > 64);
    };

    std::vector<std::string> global_strs;
    std::vector<Candidate> candidates;

    if (!assumptions.empty()) {
        global_strs.reserve(assertions.size());
        for (Term* a : assertions) {
            Term* norm = normalize_for_analysis(th, a);
            if (norm == th.true_term()) continue;
            global_strs.push_back(serialize_term(norm));
        }
        candidates.reserve(assumptions.size());
        for (Term* a : assumptions) {
            Term* norm = normalize_for_analysis(th, a);
            if (norm == th.true_term()) continue;
            Candidate c;
            c.orig_term = a;
            c.norm_term = norm;
            c.name = extract_top_named_label(a);
            c.smt_str = serialize_term(norm);
            collect_user_syms_in_term(norm, c.syms);
            candidates.push_back(std::move(c));
        }
    } else {
        candidates.reserve(assertions.size());
        for (size_t i = 0; i < assertions.size(); ++i) {
            Term* a = assertions[i];
            Term* norm = normalize_for_analysis(th, a);
            if (norm == th.true_term()) continue;
            Candidate c;
            c.orig_term = a;
            c.norm_term = norm;
            c.name = (i < assertion_names.size() && !assertion_names[i].empty())
                ? assertion_names[i]
                : extract_top_named_label(a);
            c.smt_str = serialize_term(norm);
            collect_user_syms_in_term(norm, c.syms);
            candidates.push_back(std::move(c));
        }
    }

    // Immediate trivial false candidate when no background global assertions exist.
    if (global_strs.empty()) {
        for (const auto& c : candidates) {
            if (c.norm_term == th.false_term()) {
                result.status = LBool::UNSAT;
                result.reason = ReasonUnknown::NONE;
                result.core.push_back(c.orig_term);
                result.core_names.push_back(c.name);
                return result;
            }
        }
    }

    const int64_t sub_timeout_ms = solver.options().timeout_core_timeout_ms();

    // Fast path: nothing to assert at all.
    if (global_strs.empty() && candidates.empty()) {
        result.status = LBool::SAT;
        result.reason = ReasonUnknown::NONE;
        if (solver.options().produce_models() || solver.options().model_check_mode()) {
            // Create a lightweight SAT sub-solver so immediate (get-model) works.
            auto sub = std::make_unique<HelixSolver>();
            sub->options().set(smtlib::PRODUCE_MODELS, true);
            solver.clone_declarations_to(*sub);
            sub->check_sat();
            out_model_solver = std::move(sub);
        }
        return result;
    }

    // Model-guided hitting-set state.
    std::unordered_set<size_t> core_set;
    std::vector<size_t> core_order;
    std::unordered_set<size_t> ever_added;
    // model_evals[m][j]: -1 = false, 0 = unknown, +1 = true
    std::vector<std::vector<int8_t>> model_evals;
    std::vector<bool> model_is_unk;
    std::vector<size_t> model_owner;
    std::unordered_map<size_t, size_t> cover_count;

    auto build_core_output = [&](LBool st, ReasonUnknown rsn) -> TimeoutCoreResult {
        result.status = st;
        result.reason = rsn;
        result.core.clear();
        result.core_names.clear();
        for (size_t idx : core_order) {
            if (core_set.count(idx)) {
                result.core.push_back(candidates[idx].orig_term);
                result.core_names.push_back(candidates[idx].name);
            }
        }
        return result;
    };

    const size_t max_iters = std::max<size_t>(candidates.size() * 2 + 4, 8);
    for (size_t iter = 0; iter < max_iters; ++iter) {
        if (solver.is_cancelled()) {
            result.status = LBool::UNKNOWN;
            result.reason = ReasonUnknown::CANCELLED;
            return result;
        }

        // Build a self-contained sub-solver so out_model_solver can outlive this call on SAT.
        auto sub = std::make_unique<HelixSolver>();
        sub->options().logger().set_loglevel(LogProxy::LOGLEVEL_OFF);
        sub->options().set(smtlib::PRODUCE_MODELS, true);
        sub->options().set(smtlib::MODEL_CORES, std::string("none"));
        if (sub_timeout_ms > 0) {
            sub->options().set(smtlib::TIMEOUT, sub_timeout_ms);
        }
        solver.clone_declarations_to(*sub);
        {
            SMTLIB2Parser parser(*sub, sub->options(), std::cerr);
            for (const std::string& gs : global_strs) {
                sub->assert_term(parser.parse_term_from_string(gs));
            }
            for (size_t idx : core_order) {
                if (!core_set.count(idx)) continue;
                sub->assert_term(parser.parse_term_from_string(candidates[idx].smt_str));
            }
        }

        LBool sr = sub->check_sat();
        if (sr == LBool::UNSAT) {
            return build_core_output(LBool::UNSAT, ReasonUnknown::NONE);
        }
        if (sr == LBool::UNKNOWN) {
            ReasonUnknown rsn = sub->reason_unknown();
            if (rsn == ReasonUnknown::TIMEOUT || rsn == ReasonUnknown::RESOURCE_OUT) {
                return build_core_output(LBool::UNKNOWN, ReasonUnknown::TIMEOUT);
            }
            if (rsn == ReasonUnknown::CANCELLED) {
                result.status = LBool::UNKNOWN;
                result.reason = ReasonUnknown::CANCELLED;
                return result;
            }
            // Non-timeout UNKNOWN (e.g. INCOMPLETE): if all candidates are already in core, stop.
            if (core_set.size() == candidates.size()) {
                result.status = LBool::UNKNOWN;
                result.reason = rsn;
                return result;
            }
        }

        // Evaluate all candidates in `sub`'s model.
        std::vector<int8_t> evals(candidates.size(), 0);
        bool has_false = false;
        bool has_unk = false;
        {
            SMTLIB2Parser parser(*sub, sub->options(), std::cerr);
            for (size_t j = 0; j < candidates.size(); ++j) {
                if (core_set.count(j)) {
                    evals[j] = (sr == LBool::SAT) ? 1 : 0;
                    continue;
                }
                if (sr == LBool::SAT) {
                    Term* t_sub = parser.parse_term_from_string(candidates[j].smt_str);
                    if (sub->is_verified_true(t_sub)) {
                        evals[j] = 1;
                    } else if (sub->is_verified_true(sub->theory().mk_not(t_sub))) {
                        evals[j] = -1;
                        has_false = true;
                    } else {
                        evals[j] = 0;
                        has_unk = true;
                    }
                } else {
                    evals[j] = 0;
                    has_unk = true;
                }
            }
        }

        if (sr == LBool::SAT && !has_false && !has_unk) {
            result.status = LBool::SAT;
            result.reason = ReasonUnknown::NONE;
            out_model_solver = std::move(sub);
            return result;
        }

        // Collect symbols currently present in active core assertions for shared-symbol scoring.
        std::unordered_set<FunctionSymbol*> core_syms;
        for (size_t idx : core_order) {
            if (!core_set.count(idx)) continue;
            for (FunctionSymbol* s : candidates[idx].syms) core_syms.insert(s);
        }

        // Choose next candidate assertion to add to the core.
        size_t best_idx = candidates.size();
        int64_t best_score = -1;
        for (size_t j = 0; j < candidates.size(); ++j) {
            if (core_set.count(j)) continue;
            if (has_false) {
                if (evals[j] != -1) continue;
            } else {
                if (evals[j] == 1) continue;
            }
            bool shares = false;
            for (FunctionSymbol* s : candidates[j].syms) {
                if (core_syms.count(s)) { shares = true; break; }
            }
            // Prefer assertions that falsify more previously seen models (better hitting set).
            int64_t prev_covers = 0;
            for (size_t m = 0; m < model_evals.size(); ++m) {
                if (model_evals[m][j] == -1 || (model_is_unk[m] && model_evals[m][j] == 0)) {
                    ++prev_covers;
                }
            }
            int64_t score = (evals[j] == -1 ? 1000000LL : 0LL) +
                            (shares ? 10000LL : 0LL) +
                            prev_covers;
            if (best_idx == candidates.size() || score > best_score) {
                best_idx = j;
                best_score = score;
            }
        }

        if (best_idx == candidates.size()) {
            // No remaining falsified/unknown candidate.
            if (sr == LBool::SAT) {
                result.status = LBool::SAT;
                result.reason = ReasonUnknown::NONE;
                out_model_solver = std::move(sub);
                return result;
            }
            result.status = LBool::UNKNOWN;
            result.reason = sub->reason_unknown();
            return result;
        }

        // Record new model and update minimal hitting set via ownership stealing.
        const size_t curr_model = model_evals.size();
        model_evals.push_back(std::move(evals));
        model_is_unk.push_back(!has_false);
        model_owner.push_back(best_idx);

        const bool first_time = ever_added.insert(best_idx).second;
        core_set.insert(best_idx);
        if (std::find(core_order.begin(), core_order.end(), best_idx) == core_order.end()) {
            core_order.push_back(best_idx);
        }
        cover_count[best_idx] += 1;

        // Only prune prior owners on first-time addition of `best_idx` to guarantee
        // strict progress and finite termination even under incomplete/quantified models.
        if (first_time) {
            for (size_t m = 0; m < curr_model; ++m) {
                if (model_evals[m][best_idx] == -1 ||
                    (model_is_unk[m] && model_evals[m][best_idx] == 0)) {
                    size_t old_owner = model_owner[m];
                    if (old_owner == best_idx) continue;
                    model_owner[m] = best_idx;
                    cover_count[best_idx] += 1;
                    auto cit = cover_count.find(old_owner);
                    if (cit != cover_count.end() && cit->second > 0) {
                        cit->second -= 1;
                        if (cit->second == 0) {
                            core_set.erase(old_owner);
                        }
                    }
                }
            }
        }
    }

    return build_core_output(LBool::UNKNOWN, ReasonUnknown::INCOMPLETE);
}

} // namespace helix

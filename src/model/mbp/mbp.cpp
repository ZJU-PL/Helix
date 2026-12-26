#include "model/mbp/mbp_internal.hpp"
#include "convert/smt_affine_term.hpp"
#include "logic/smtlib_constants.hpp"
#include "logic/term_utils.hpp"
#include "model/model.hpp"

#include <algorithm>
#include <array>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

namespace helix::mbp {

namespace detail {

Term* strip_ann(Term* t) {
    while (t && t->is_annotated()) t = t->as_annot()->subterm();
    return t;
}

bool is_bool_op(const Term* t, std::string_view op) noexcept {
    return t && t->is_application() && t->sort()->is_bool_sort() &&
           t->as_app()->function()->name() == op;
}

bool extract_rational(const Term* raw, Rational& out) {
    const Term* t = raw;
    while (t && t->is_annotated()) t = t->as_annot()->subterm();
    if (!t) return false;
    if (t->is_constant()) {
        const auto* c = t->as_const();
        if (c->is_numeral() || c->is_decimal() || c->const_kind() == ConstantKind::RationalVal) {
            out = c->rational();
            return true;
        }
        return false;
    }
    if (t->is_application()) {
        const auto* app = t->as_app();
        std::string_view nm = app->function()->name();
        if (nm == smtlib::MINUS && app->num_params() == 1) {
            Rational sub;
            if (extract_rational(app->param(0), sub)) {
                out = sub.negate();
                return true;
            }
        } else if (nm == smtlib::DIVIDE && app->num_params() == 2) {
            Rational a, b;
            if (extract_rational(app->param(0), a) && extract_rational(app->param(1), b) && !b.is_zero()) {
                out = a.div(b);
                return true;
            }
        }
    }
    return false;
}

bool eval_bool(Theory& th, const EvalFn& eval_fn, Term* f) {
    Term* v = eval_fn(f);
    return v == th.true_term();
}

Rational eval_rat(const EvalFn& eval_fn, Term* t) {
    Term* v = eval_fn(t);
    Rational r;
    if (extract_rational(v, r)) return r;
    return Rational::zero();
}

Term* mk_and_list(Theory& th, const std::vector<Term*>& lits) {
    if (lits.empty()) return th.true_term();
    if (lits.size() == 1) return lits[0];
    return th.mk_and(lits);
}

Term* mk_or_list(Theory& th, const std::vector<Term*>& lits) {
    if (lits.empty()) return th.false_term();
    if (lits.size() == 1) return lits[0];
    return th.mk_or(lits);
}

// Simultaneous substitution of nullary ground constant terms (`Term* -> Term*`).
Term* subst_ground_terms(Theory& th,
                         Term* root,
                         const std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq>& map) {
    if (map.empty() || !root) return root;
    std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> memo;
    auto rec = [&](auto&& self, Term* t) -> Term* {
        if (!t) return t;
        if (auto it = memo.find(t); it != memo.end()) return it->second;
        if (auto mt = map.find(t); mt != map.end()) { memo[t] = mt->second; return mt->second; }
        if (t->is_constant() || t->is_variable() || t->is_quantified() || t->is_match()) {
            memo[t] = t;
            return t;
        }
        if (t->is_annotated()) {
            Term* n = self(self, t->as_annot()->subterm());
            memo[t] = n;
            return n;
        }
        if (t->is_let()) {
            auto* lt = t->as_let();
            bool ch = false;
            std::vector<Term*> nvs;
            for (Term* v : lt->values()) {
                Term* nv = self(self, v);
                if (nv != v) ch = true;
                nvs.push_back(nv);
            }
            Term* ns = self(self, lt->subterm());
            if (ns != lt->subterm()) ch = true;
            Term* res = ch ? th.let(lt->variables(), nvs, ns) : t;
            memo[t] = res;
            return res;
        }
        if (t->is_application()) {
            auto* app = t->as_app();
            if (app->num_params() == 0) { memo[t] = t; return t; }
            bool ch = false;
            std::vector<Term*> nps;
            nps.reserve(app->num_params());
            for (Term* p : app->parameters()) {
                Term* np = self(self, p);
                if (np != p) ch = true;
                nps.push_back(np);
            }
            Term* res = ch ? th.term(app->function(), nps) : t;
            memo[t] = res;
            return res;
        }
        memo[t] = t;
        return t;
    };
    return rec(rec, root);
}

bool contains_any(Term* root, const std::unordered_set<Term*, TermPtrHash, TermPtrEq>& targets) {
    if (targets.empty() || !root) return false;
    std::unordered_set<Term*, TermPtrHash, TermPtrEq> vis;
    std::vector<Term*> stk{root};
    while (!stk.empty()) {
        Term* t = stk.back();
        stk.pop_back();
        if (targets.count(t)) return true;
        if (!t || !vis.insert(t).second) continue;
        if (t->is_annotated()) stk.push_back(t->as_annot()->subterm());
        else if (t->is_let()) {
            for (Term* v : t->as_let()->values()) stk.push_back(v);
            stk.push_back(t->as_let()->subterm());
        } else if (t->is_application()) {
            for (Term* p : t->as_app()->parameters()) stk.push_back(p);
        }
    }
    return false;
}

bool is_bare_bool_sym(Theory& th, Term* t) {
    if (!t || !t->sort()->is_bool_sort()) return false;
    if (t == th.true_term() || t == th.false_term()) return false;
    if (t->is_variable()) return true;
    return t->is_application() && t->as_app()->num_params() == 0 &&
           t->as_app()->function()->is_uninterpreted();
}

Term* mk_bv_un(Theory& th, std::string_view op, Term* a) {
    Sort* s1[1] = {a->sort()};
    return th.term(th.get_function(op, s1), a);
}

Term* mk_bv_bin(Theory& th, std::string_view op, Term* a, Term* b) {
    Sort* s2[2] = {a->sort(), b->sort()};
    return th.term(th.get_function(op, s2), a, b);
}

Term* mk_bv_extract(Theory& th, Term* a, uint32_t hi, uint32_t lo) {
    uint32_t w = a->sort()->real_sort()->bitvec_width();
    if (lo == 0 && hi + 1 == w) return a;
    std::string s_hi = std::to_string(hi);
    std::string s_lo = std::to_string(lo);
    std::array<std::string_view, 2> idxs{s_hi, s_lo};
    std::array<Sort*, 1> s1{a->sort()};
    return th.term(th.get_function_with_result(smtlib::EXTRACT, idxs, nullptr, s1), a);
}

Term* mk_bv_concat(Theory& th, Term* hi, Term* lo) {
    Sort* s2[2] = {hi->sort(), lo->sort()};
    return th.term(th.get_function(smtlib::CONCAT, s2), hi, lo);
}

bool is_concrete_value_term(Theory& th, const Term* raw) {
    const Term* t = raw;
    while (t && t->is_annotated()) t = t->as_annot()->subterm();
    if (!t) return false;
    if (t == th.true_term() || t == th.false_term()) return true;
    if (t->is_constant()) return true;
    Rational r;
    if (extract_rational(t, r)) return true;
    if (t->is_application()) {
        const auto* app = t->as_app();
        FunctionSymbol* fn = app->function();
        if (fn->is_constructor()) {
            for (Term* p : app->parameters()) {
                if (!is_concrete_value_term(th, p)) return false;
            }
            return true;
        }
        std::string_view nm = fn->name();
        if (nm == smtlib::CONST_SYM && app->num_params() == 1 && app->sort()->real_sort()->is_array_sort()) {
            return is_concrete_value_term(th, app->param(0));
        }
        if (nm == smtlib::STORE && app->num_params() == 3) {
            return is_concrete_value_term(th, app->param(0)) &&
                   is_concrete_value_term(th, app->param(1)) &&
                   is_concrete_value_term(th, app->param(2));
        }
    }
    return false;
}

Term* lookup_array_model(Theory& th, Term* arr, Term* idx, bool& found_exact) {
    found_exact = false;
    Term* cur = strip_ann(arr);
    while (cur && cur->is_application()) {
        auto* app = cur->as_app();
        std::string_view nm = app->function()->name();
        if (nm == smtlib::STORE && app->num_params() == 3) {
            if (values_equal(th, app->param(1), idx)) {
                found_exact = true;
                return strip_ann(app->param(2));
            }
            cur = strip_ann(app->param(0));
        } else if (nm == smtlib::CONST_SYM && app->num_params() == 1) {
            found_exact = true;
            return strip_ann(app->param(0));
        } else {
            break;
        }
    }
    return nullptr;
}

void decompose_array_model(Term* arr,
                           std::vector<std::pair<Term*, Term*>>& entries,
                           Term*& base) {
    entries.clear();
    Term* cur = strip_ann(arr);
    while (cur && cur->is_application() && cur->as_app()->function()->name() == smtlib::STORE &&
           cur->as_app()->num_params() == 3) {
        auto* app = cur->as_app();
        entries.emplace_back(strip_ann(app->param(1)), strip_ann(app->param(2)));
        cur = strip_ann(app->param(0));
    }
    base = cur;
}

bool values_equal(Theory& th, Term* raw_a, Term* raw_b) {
    Term* a = strip_ann(raw_a);
    Term* b = strip_ann(raw_b);
    if (!a || !b) return a == b;
    if (a == b) return true;
    if (a->sort()->real_sort()->is_numeric_sort() && b->sort()->real_sort()->is_numeric_sort()) {
        Rational ra, rb;
        if (extract_rational(a, ra) && extract_rational(b, rb)) return ra == rb;
    }
    if (a->is_constant() && b->is_constant() &&
        a->as_const()->is_bitvec() && b->as_const()->is_bitvec()) {
        return a->sort()->real_sort()->bitvec_width() == b->sort()->real_sort()->bitvec_width() &&
               a->as_const()->as_bigint() == b->as_const()->as_bigint();
    }
    if (a->sort()->real_sort()->is_bool_sort() && b->sort()->real_sort()->is_bool_sort()) {
        if ((a == th.true_term() || a == th.false_term()) &&
            (b == th.true_term() || b == th.false_term())) {
            return a == b;
        }
    }
    if (a->is_application() && b->is_application() &&
        a->as_app()->function()->is_constructor() && b->as_app()->function()->is_constructor()) {
        auto* aa = a->as_app();
        auto* ba = b->as_app();
        if (aa->function()->name() != ba->function()->name() || aa->num_params() != ba->num_params()) {
            return false;
        }
        for (size_t i = 0; i < aa->num_params(); ++i) {
            if (!values_equal(th, aa->param(i), ba->param(i))) return false;
        }
        return true;
    }
    if (a->sort()->real_sort()->is_array_sort() && b->sort()->real_sort()->is_array_sort()) {
        std::vector<std::pair<Term*, Term*>> ea, eb;
        Term *ba = nullptr, *bb = nullptr;
        decompose_array_model(a, ea, ba);
        decompose_array_model(b, eb, bb);
        std::vector<Term*> keys;
        keys.reserve(ea.size() + eb.size());
        for (const auto& [k, _] : ea) keys.push_back(k);
        for (const auto& [k, _] : eb) keys.push_back(k);
        for (Term* k : keys) {
            bool fa = false, fb = false;
            Term* va = lookup_array_model(th, a, k, fa);
            Term* vb = lookup_array_model(th, b, k, fb);
            if (!fa || !fb) return false;
            if (!values_equal(th, va, vb)) return false;
        }
        Sort* idx_s = a->sort()->real_sort()->args()[0]->real_sort();
        if (idx_s->is_bool_sort()) {
            bool ft_a = false, ft_b = false, ff_a = false, ff_b = false;
            Term* vt_a = lookup_array_model(th, a, th.true_term(), ft_a);
            Term* vt_b = lookup_array_model(th, b, th.true_term(), ft_b);
            Term* vf_a = lookup_array_model(th, a, th.false_term(), ff_a);
            Term* vf_b = lookup_array_model(th, b, th.false_term(), ff_b);
            if (ft_a && ft_b && ff_a && ff_b) {
                return values_equal(th, vt_a, vt_b) && values_equal(th, vf_a, vf_b);
            }
        } else if (idx_s->is_bitvec_sort()) {
            uint32_t w = idx_s->bitvec_width();
            // By pigeonhole principle, if `keys` covers all 2^w distinct BV values,
            // every domain index was already verified equal above regardless of base defaults!
            if (w > 0 && w <= 20 && keys.size() >= (1ULL << w)) {
                std::unordered_set<uint64_t> covered;
                covered.reserve(keys.size());
                for (Term* k : keys) {
                    if (k && k->is_constant() && k->as_const()->is_bitvec()) {
                        BigInt bv = k->as_const()->as_bigint();
                        if (!bv.is_negative()) {
                            covered.insert(static_cast<uint64_t>(std::stoull(bv.to_string())));
                        }
                    }
                }
                if (covered.size() == (1ULL << w)) return true;
            }
        } else if (idx_s->is_datatype_sort()) {
            const auto& ctors = idx_s->symbol()->dt_constructors();
            bool all_nullary = !ctors.empty();
            for (const auto& c : ctors) {
                if (!c.selectors.empty()) { all_nullary = false; break; }
            }
            if (all_nullary && keys.size() >= ctors.size()) {
                std::unordered_set<std::string_view> covered;
                for (Term* k : keys) {
                    if (k && k->is_application() && k->as_app()->function()->is_constructor()) {
                        covered.insert(k->as_app()->function()->name());
                    }
                }
                if (covered.size() == ctors.size()) return true;
            }
        }
        if (ba == bb) return true;
        if (ba && bb && ba->is_application() && bb->is_application() &&
            ba->as_app()->function()->name() == smtlib::CONST_SYM &&
            bb->as_app()->function()->name() == smtlib::CONST_SYM &&
            ba->as_app()->num_params() == 1 && bb->as_app()->num_params() == 1) {
            return values_equal(th, ba->as_app()->param(0), bb->as_app()->param(0));
        }
        return false;
    }
    return false;
}

Term* MbpEval::eval(Term* raw) const {
    Term* t = strip_ann(raw);
    if (!t) return th_.false_term();
    if (auto it = fresh_vals_.find(t); it != fresh_vals_.end()) return it->second;
    if (t == th_.true_term() || t == th_.false_term() || t->is_constant()) return t;
    if (t->is_variable()) {
        Term* v = base_eval_(t);
        return v ? strip_ann(v) : t;
    }
    if (t->is_let()) return eval(formula_unlet(t));
    if (!t->is_application()) return base_eval_(t);

    auto* app = t->as_app();
    FunctionSymbol* fn = app->function();
    std::string_view nm = fn->name();
    auto ps = app->parameters();

    if (ps.empty()) {
        if (fn->is_constructor()) return t;
        Term* v = base_eval_(t);
        return v ? strip_ann(v) : t;
    }

    // Boolean connectives
    if (nm == smtlib::NOT && ps.size() == 1) {
        return eval_bool(ps[0]) ? th_.false_term() : th_.true_term();
    }
    if (nm == smtlib::AND) {
        for (Term* p : ps) {
            if (!eval_bool(p)) return th_.false_term();
        }
        return th_.true_term();
    }
    if (nm == smtlib::OR) {
        for (Term* p : ps) {
            if (eval_bool(p)) return th_.true_term();
        }
        return th_.false_term();
    }
    if (nm == smtlib::IMPLIES && ps.size() >= 2) {
        for (size_t i = 0; i + 1 < ps.size(); ++i) {
            if (!eval_bool(ps[i])) return th_.true_term();
        }
        return eval_bool(ps.back()) ? th_.true_term() : th_.false_term();
    }
    if (nm == smtlib::XOR) {
        bool acc = false;
        for (Term* p : ps) {
            if (eval_bool(p)) acc = !acc;
        }
        return acc ? th_.true_term() : th_.false_term();
    }
    if (nm == smtlib::ITE && ps.size() == 3) {
        return eval_bool(ps[0]) ? eval(ps[1]) : eval(ps[2]);
    }

    // Equality & Distinct
    if (nm == smtlib::EQUALS && ps.size() >= 2) {
        std::vector<Term*> vs;
        vs.reserve(ps.size());
        bool all_concrete = true;
        for (Term* p : ps) {
            Term* v = eval(p);
            vs.push_back(v);
            if (!is_concrete_value_term(th_, v)) all_concrete = false;
        }
        if (all_concrete) {
            for (size_t i = 1; i < vs.size(); ++i) {
                if (!values_equal(th_, vs[0], vs[i])) return th_.false_term();
            }
            return th_.true_term();
        }
        bool all_ptr_eq = true;
        for (size_t i = 1; i < vs.size(); ++i) {
            if (vs[0] != vs[i]) { all_ptr_eq = false; break; }
        }
        if (all_ptr_eq) return th_.true_term();
        if (!contains_any(t, fresh_set_)) {
            Term* fb = base_eval_(t);
            if (fb == th_.true_term() || fb == th_.false_term()) return fb;
        }
        return th_.false_term();
    }
    if (nm == smtlib::DISTINCT && ps.size() >= 2) {
        std::vector<Term*> vs;
        vs.reserve(ps.size());
        bool all_concrete = true;
        for (Term* p : ps) {
            Term* v = eval(p);
            vs.push_back(v);
            if (!is_concrete_value_term(th_, v)) all_concrete = false;
        }
        if (all_concrete) {
            for (size_t i = 0; i < vs.size(); ++i) {
                for (size_t j = i + 1; j < vs.size(); ++j) {
                    if (values_equal(th_, vs[i], vs[j])) return th_.false_term();
                }
            }
            return th_.true_term();
        }
        if (!contains_any(t, fresh_set_)) {
            Term* fb = base_eval_(t);
            if (fb == th_.true_term() || fb == th_.false_term()) return fb;
        }
        for (size_t i = 0; i < vs.size(); ++i) {
            for (size_t j = i + 1; j < vs.size(); ++j) {
                if (vs[i] == vs[j]) return th_.false_term();
            }
        }
        return th_.true_term();
    }

    // Numeric arithmetic & comparisons
    if (t->sort()->real_sort()->is_numeric_sort()) {
        if (nm == smtlib::PLUS) {
            Rational acc = Rational::zero();
            bool ok = true;
            for (Term* p : ps) {
                Rational r;
                if (!extract_rational(eval(p), r)) { ok = false; break; }
                acc = acc.add(r);
            }
            if (ok) return th_.constant(acc, t->sort());
        } else if (nm == smtlib::MINUS) {
            Rational r0;
            if (extract_rational(eval(ps[0]), r0)) {
                if (ps.size() == 1) return th_.constant(r0.negate(), t->sort());
                bool ok = true;
                for (size_t i = 1; i < ps.size(); ++i) {
                    Rational ri;
                    if (!extract_rational(eval(ps[i]), ri)) { ok = false; break; }
                    r0 = r0.sub(ri);
                }
                if (ok) return th_.constant(r0, t->sort());
            }
        } else if (nm == smtlib::MUL) {
            Rational acc = Rational::one();
            bool ok = true;
            for (Term* p : ps) {
                Rational r;
                if (!extract_rational(eval(p), r)) { ok = false; break; }
                acc = acc.mul(r);
            }
            if (ok) return th_.constant(acc, t->sort());
        } else if (nm == smtlib::DIVIDE && ps.size() == 2) {
            Rational a, b;
            if (extract_rational(eval(ps[0]), a) && extract_rational(eval(ps[1]), b) && !b.is_zero()) {
                return th_.constant(a.div(b), t->sort());
            }
        } else if (nm == smtlib::DIV && ps.size() == 2) {
            Rational a, b;
            if (extract_rational(eval(ps[0]), a) && extract_rational(eval(ps[1]), b) &&
                a.is_integral() && b.is_integral() && !b.is_zero()) {
                return th_.numeral(BigInt::smt_div(a.numerator(), b.numerator()), t->sort());
            }
        } else if (nm == smtlib::MOD && ps.size() == 2) {
            Rational a, b;
            if (extract_rational(eval(ps[0]), a) && extract_rational(eval(ps[1]), b) &&
                a.is_integral() && b.is_integral() && !b.is_zero()) {
                return th_.numeral(BigInt::smt_mod(a.numerator(), b.numerator()), t->sort());
            }
        } else if (nm == smtlib::ABS && ps.size() == 1) {
            Rational a;
            if (extract_rational(eval(ps[0]), a)) return th_.constant(a.abs(), t->sort());
        } else if (nm == smtlib::TO_REAL && ps.size() == 1) {
            Rational a;
            if (extract_rational(eval(ps[0]), a)) return th_.constant(a, th_.real_sort());
        } else if (nm == smtlib::TO_INT && ps.size() == 1) {
            Rational a;
            if (extract_rational(eval(ps[0]), a)) {
                BigInt q = a.is_integral() ? a.numerator() : BigInt::smt_div(a.numerator(), a.denominator());
                return th_.numeral(q, th_.int_sort());
            }
        }
    }
    if ((nm == smtlib::LEQ || nm == smtlib::LT || nm == smtlib::GEQ || nm == smtlib::GT) &&
        ps.size() >= 2 && ps[0]->sort()->real_sort()->is_numeric_sort()) {
        std::vector<Rational> rs;
        rs.reserve(ps.size());
        bool ok = true;
        for (Term* p : ps) {
            Rational r;
            if (!extract_rational(eval(p), r)) { ok = false; break; }
            rs.push_back(std::move(r));
        }
        if (ok) {
            for (size_t i = 0; i + 1 < rs.size(); ++i) {
                bool step = false;
                if (nm == smtlib::LEQ) step = (rs[i] <= rs[i + 1]);
                else if (nm == smtlib::LT) step = (rs[i] < rs[i + 1]);
                else if (nm == smtlib::GEQ) step = (rs[i] >= rs[i + 1]);
                else step = (rs[i] > rs[i + 1]);
                if (!step) return th_.false_term();
            }
            return th_.true_term();
        }
    }
    if (nm == smtlib::DIVISIBLE && ps.size() == 1 && !fn->indices().empty()) {
        BigInt d(std::string(fn->indices()[0]));
        Rational a;
        if (extract_rational(eval(ps[0]), a) && a.is_integral()) {
            if (d.is_zero()) return a.is_zero() ? th_.true_term() : th_.false_term();
            return BigInt::smt_mod(a.numerator(), d.abs()).is_zero() ? th_.true_term() : th_.false_term();
        }
    }

    // Arrays
    if (nm == smtlib::SELECT && ps.size() == 2) {
        Term* av = eval(ps[0]);
        Term* iv = eval(ps[1]);
        bool found = false;
        Term* val = lookup_array_model(th_, av, iv, found);
        if (found && val) return val;
        if (!contains_any(t, fresh_set_)) {
            Term* fb = base_eval_(t);
            if (fb) return strip_ann(fb);
        }
        Term* sub = subst_ground_terms(th_, t, fresh_vals_);
        Term* fb = base_eval_(sub);
        return fb ? strip_ann(fb) : t;
    }
    if (nm == smtlib::STORE && ps.size() == 3) {
        return th_.term(fn, eval(ps[0]), eval(ps[1]), eval(ps[2]));
    }
    if (nm == smtlib::CONST_SYM && ps.size() == 1 && t->sort()->real_sort()->is_array_sort()) {
        return th_.term(fn, eval(ps[0]));
    }

    // Datatypes
    if (fn->is_constructor()) {
        std::vector<Term*> evs;
        evs.reserve(ps.size());
        for (Term* p : ps) evs.push_back(eval(p));
        return th_.term(fn, evs);
    }
    if (fn->is_selector() && ps.size() == 1) {
        Term* dv = eval(ps[0]);
        if (dv && dv->is_application() && dv->as_app()->function()->is_constructor()) {
            Sort* ds = dv->sort()->real_sort();
            if (ds->is_datatype_sort()) {
                for (const auto& c : ds->symbol()->dt_constructors()) {
                    if (c.name == dv->as_app()->function()->name()) {
                        for (size_t si = 0; si < c.selectors.size() && si < dv->as_app()->num_params(); ++si) {
                            if (c.selectors[si] == nm) return dv->as_app()->param(si);
                        }
                    }
                }
            }
        }
        if (!contains_any(t, fresh_set_)) {
            Term* fb = base_eval_(t);
            if (fb) return strip_ann(fb);
        }
    }
    if (fn->is_tester() && ps.size() == 1 && fn->indices().size() == 1) {
        Term* dv = eval(ps[0]);
        if (dv && dv->is_application() && dv->as_app()->function()->is_constructor()) {
            return (dv->as_app()->function()->name() == fn->indices()[0]) ? th_.true_term() : th_.false_term();
        }
        if (!contains_any(t, fresh_set_)) {
            Term* fb = base_eval_(t);
            if (fb) return strip_ann(fb);
        }
    }

    // BitVectors (via ModelBuilder::eval_bv_app)
    if (Term* bv_res = ModelBuilder::eval_bv_app(th_, app, [this](Term* p) { return eval(p); })) {
        return strip_ann(bv_res);
    }

    // Fallback (uninterpreted functions, etc.)
    if (!contains_any(t, fresh_set_)) {
        Term* fb = base_eval_(t);
        if (fb) return strip_ann(fb);
    }
    Term* sub = subst_ground_terms(th_, t, fresh_vals_);
    Term* fb = base_eval_(sub);
    return fb ? strip_ann(fb) : sub;
}

// Lightweight bottom-up simplification for MBP cubes (selectors, testers, const arrays,
// identity select-of-store, trivial equalities, BV identities & constant folding).
Term* simplify_mbp_term(Theory& th, Term* root) {
    if (!root) return root;
    Term* cur = strip_ann(root);
    for (int pass = 0; pass < 4; ++pass) {
        Term* next = transform_term(th, cur, [&](Term* t) -> Term* {
            if (!t || !t->is_application()) return t;
            auto* app = t->as_app();
            FunctionSymbol* fn = app->function();
            std::string_view nm = fn->name();
            auto ps = app->parameters();

            if (nm == smtlib::NOT && ps.size() == 1) {
                if (ps[0] == th.true_term()) return th.false_term();
                if (ps[0] == th.false_term()) return th.true_term();
                if (is_bool_op(ps[0], smtlib::NOT) && ps[0]->as_app()->num_params() == 1) {
                    return ps[0]->as_app()->param(0);
                }
                return t;
            }
            if (nm == smtlib::EQUALS && ps.size() == 2) {
                if (ps[0] == ps[1]) return th.true_term();
                if (ps[0]->sort()->is_bool_sort()) {
                    if (ps[0] == th.true_term()) return ps[1];
                    if (ps[1] == th.true_term()) return ps[0];
                    if (ps[0] == th.false_term()) return th.mk_not(ps[1]);
                    if (ps[1] == th.false_term()) return th.mk_not(ps[0]);
                }
                Rational r0, r1;
                if (extract_rational(ps[0], r0) && extract_rational(ps[1], r1)) {
                    return (r0 == r1) ? th.true_term() : th.false_term();
                }
                if (ps[0]->is_constant() && ps[1]->is_constant() &&
                    ps[0]->as_const()->is_bitvec() && ps[1]->as_const()->is_bitvec()) {
                    return (ps[0]->as_const()->as_bigint() == ps[1]->as_const()->as_bigint())
                               ? th.true_term() : th.false_term();
                }
                if (ps[0]->is_application() && ps[1]->is_application() &&
                    ps[0]->as_app()->function()->is_constructor() &&
                    ps[1]->as_app()->function()->is_constructor() &&
                    ps[0]->as_app()->function()->name() != ps[1]->as_app()->function()->name()) {
                    return th.false_term();
                }
                return t;
            }
            if (nm == smtlib::ITE && ps.size() == 3) {
                if (ps[0] == th.true_term()) return ps[1];
                if (ps[0] == th.false_term()) return ps[2];
                if (ps[1] == ps[2]) return ps[1];
                return t;
            }
            // Datatype reductions
            if (fn->is_selector() && ps.size() == 1 && ps[0]->is_application() &&
                ps[0]->as_app()->function()->is_constructor()) {
                Sort* ds = ps[0]->sort()->real_sort();
                if (ds->is_datatype_sort()) {
                    for (const auto& c : ds->symbol()->dt_constructors()) {
                        if (c.name == ps[0]->as_app()->function()->name()) {
                            for (size_t si = 0; si < c.selectors.size() && si < ps[0]->as_app()->num_params(); ++si) {
                                if (c.selectors[si] == nm) return ps[0]->as_app()->param(si);
                            }
                        }
                    }
                }
            }
            if (fn->is_tester() && ps.size() == 1 && ps[0]->is_application() &&
                ps[0]->as_app()->function()->is_constructor() && fn->indices().size() == 1) {
                return (fn->indices()[0] == ps[0]->as_app()->function()->name())
                           ? th.true_term() : th.false_term();
            }
            // Array reductions
            if (nm == smtlib::SELECT && ps.size() == 2 && ps[0]->is_application()) {
                auto* aa = ps[0]->as_app();
                std::string_view anm = aa->function()->name();
                if (anm == smtlib::CONST_SYM && aa->num_params() == 1) return aa->param(0);
                if (anm == smtlib::STORE && aa->num_params() == 3) {
                    if (aa->param(1) == ps[1]) return aa->param(2);
                    if (is_concrete_value_term(th, aa->param(1)) && is_concrete_value_term(th, ps[1])) {
                        if (values_equal(th, aa->param(1), ps[1])) return aa->param(2);
                        return th.term(th.get_select_fun(aa->param(0)->sort()), aa->param(0), ps[1]);
                    }
                }
            }
            // BV algebraic identities & constant folding
            if (t->sort()->real_sort()->is_bitvec_sort() ||
                (!ps.empty() && ps[0]->sort()->real_sort()->is_bitvec_sort())) {
                bool all_const = true;
                for (Term* p : ps) {
                    if (!p->is_constant() || !p->as_const()->is_bitvec()) { all_const = false; break; }
                }
                if (all_const) {
                    if (Term* folded = ModelBuilder::eval_bv_app(th, app, [](Term* p) { return p; })) {
                        return folded;
                    }
                }
                if (nm == smtlib::BVNOT && ps.size() == 1 && ps[0]->is_application()) {
                    auto* sub = ps[0]->as_app();
                    std::string_view snm = sub->function()->name();
                    if (snm == smtlib::BVNOT && sub->num_params() == 1) {
                        return sub->param(0);
                    }
                    if (snm == smtlib::CONCAT && sub->num_params() == 2) {
                        return mk_bv_concat(th, mk_bv_un(th, smtlib::BVNOT, sub->param(0)),
                                            mk_bv_un(th, smtlib::BVNOT, sub->param(1)));
                    }
                }
                if (nm == smtlib::BVNEG && ps.size() == 1 && ps[0]->is_application() &&
                    ps[0]->as_app()->function()->name() == smtlib::BVNEG && ps[0]->as_app()->num_params() == 1) {
                    return ps[0]->as_app()->param(0);
                }
                if (nm == smtlib::BVADD && ps.size() == 2) {
                    if (ps[0]->is_constant() && ps[0]->as_const()->is_bitvec() && ps[0]->as_const()->as_bigint().is_zero()) return ps[1];
                    if (ps[1]->is_constant() && ps[1]->as_const()->is_bitvec() && ps[1]->as_const()->as_bigint().is_zero()) return ps[0];
                }
                if (nm == smtlib::BVSUB && ps.size() == 2) {
                    if (ps[1]->is_constant() && ps[1]->as_const()->is_bitvec() && ps[1]->as_const()->as_bigint().is_zero()) return ps[0];
                    if (ps[0] == ps[1]) return th.bitvec_const(BigInt(0), t->sort()->real_sort()->bitvec_width());
                }
                if (nm == smtlib::BVMUL && ps.size() == 2) {
                    uint32_t w = t->sort()->real_sort()->bitvec_width();
                    if (ps[0]->is_constant() && ps[0]->as_const()->is_bitvec()) {
                        const BigInt& c = ps[0]->as_const()->as_bigint();
                        if (c.is_zero()) return th.bitvec_const(BigInt(0), w);
                        if (c.is_one()) return ps[1];
                    }
                    if (ps[1]->is_constant() && ps[1]->as_const()->is_bitvec()) {
                        const BigInt& c = ps[1]->as_const()->as_bigint();
                        if (c.is_zero()) return th.bitvec_const(BigInt(0), w);
                        if (c.is_one()) return ps[0];
                    }
                }
                if ((nm == smtlib::BVAND || nm == smtlib::BVOR || nm == smtlib::BVXOR) && ps.size() == 2) {
                    uint32_t w = t->sort()->real_sort()->bitvec_width();
                    BigInt all1 = BigInt::pow2(w) - BigInt(1);
                    if (ps[0] == ps[1]) {
                        return (nm == smtlib::BVXOR) ? th.bitvec_const(BigInt(0), w) : ps[0];
                    }
                    for (int ci = 0; ci < 2; ++ci) {
                        Term* ct = ps[ci];
                        Term* ot = ps[1 - ci];
                        if (!ct->is_constant() || !ct->as_const()->is_bitvec()) continue;
                        const BigInt& c = ct->as_const()->as_bigint();
                        if (nm == smtlib::BVAND) {
                            if (c.is_zero()) return th.bitvec_const(BigInt(0), w);
                            if (c == all1) return ot;
                        } else if (nm == smtlib::BVOR) {
                            if (c.is_zero()) return ot;
                            if (c == all1) return th.bitvec_const(all1, w);
                        } else {
                            if (c.is_zero()) return ot;
                            if (c == all1) return mk_bv_un(th, smtlib::BVNOT, ot);
                        }
                        if (ot->is_application() && ot->as_app()->function()->name() == smtlib::CONCAT &&
                            ot->as_app()->num_params() == 2) {
                            Term* a_hi = ot->as_app()->param(0);
                            Term* b_lo = ot->as_app()->param(1);
                            uint32_t w_hi = a_hi->sort()->real_sort()->bitvec_width();
                            uint32_t w_lo = b_lo->sort()->real_sort()->bitvec_width();
                            BigInt c_hi = (c >> w_lo) & (BigInt::pow2(w_hi) - BigInt(1));
                            BigInt c_lo = c & (BigInt::pow2(w_lo) - BigInt(1));
                            return mk_bv_concat(
                                th,
                                mk_bv_bin(th, nm, th.bitvec_const(c_hi, w_hi), a_hi),
                                mk_bv_bin(th, nm, th.bitvec_const(c_lo, w_lo), b_lo));
                        }
                    }
                }
                if ((nm == smtlib::BVSHL || nm == smtlib::BVLSHR || nm == smtlib::BVASHR) && ps.size() == 2) {
                    if (ps[1]->is_constant() && ps[1]->as_const()->is_bitvec()) {
                        uint32_t w = t->sort()->real_sort()->bitvec_width();
                        const BigInt& sh = ps[1]->as_const()->as_bigint();
                        if (sh.is_zero()) return ps[0];
                        if (sh >= BigInt(w) && (nm == smtlib::BVSHL || nm == smtlib::BVLSHR)) {
                            return th.bitvec_const(BigInt(0), w);
                        }
                    }
                }
                if (ps.size() == 2 && t->sort()->is_bool_sort() && ps[0]->sort()->real_sort()->is_bitvec_sort()) {
                    uint32_t w = ps[0]->sort()->real_sort()->bitvec_width();
                    BigInt all1 = BigInt::pow2(w) - BigInt(1);
                    BigInt min_s = BigInt::pow2(w - 1);
                    BigInt max_s = min_s - BigInt(1);
                    if (ps[0] == ps[1]) {
                        if (nm == smtlib::BVULE || nm == smtlib::BVUGE ||
                            nm == smtlib::BVSLE || nm == smtlib::BVSGE) return th.true_term();
                        if (nm == smtlib::BVULT || nm == smtlib::BVUGT ||
                            nm == smtlib::BVSLT || nm == smtlib::BVSGT) return th.false_term();
                    }
                    bool c0 = ps[0]->is_constant() && ps[0]->as_const()->is_bitvec();
                    bool c1 = ps[1]->is_constant() && ps[1]->as_const()->is_bitvec();
                    if (c0) {
                        const BigInt& v0 = ps[0]->as_const()->as_bigint();
                        if (nm == smtlib::BVULE && v0.is_zero()) return th.true_term();
                        if (nm == smtlib::BVUGE && v0 == all1) return th.true_term();
                        if (nm == smtlib::BVULT && v0 == all1) return th.false_term();
                        if (nm == smtlib::BVUGT && v0.is_zero()) return th.false_term();
                        if (nm == smtlib::BVSLE && v0 == min_s) return th.true_term();
                        if (nm == smtlib::BVSGE && v0 == max_s) return th.true_term();
                        if (nm == smtlib::BVSLT && v0 == max_s) return th.false_term();
                        if (nm == smtlib::BVSGT && v0 == min_s) return th.false_term();
                    }
                    if (c1) {
                        const BigInt& v1 = ps[1]->as_const()->as_bigint();
                        if (nm == smtlib::BVULE && v1 == all1) return th.true_term();
                        if (nm == smtlib::BVUGE && v1.is_zero()) return th.true_term();
                        if (nm == smtlib::BVULT && v1.is_zero()) return th.false_term();
                        if (nm == smtlib::BVUGT && v1 == all1) return th.false_term();
                        if (nm == smtlib::BVSLE && v1 == max_s) return th.true_term();
                        if (nm == smtlib::BVSGE && v1 == min_s) return th.true_term();
                        if (nm == smtlib::BVSLT && v1 == min_s) return th.false_term();
                        if (nm == smtlib::BVSGT && v1 == max_s) return th.false_term();
                    }
                }
                if (nm == smtlib::EXTRACT && ps.size() == 1 && fn->indices().size() == 2) {
                    uint32_t hi = static_cast<uint32_t>(std::stoul(std::string(fn->indices()[0])));
                    uint32_t lo = static_cast<uint32_t>(std::stoul(std::string(fn->indices()[1])));
                    uint32_t ws = ps[0]->sort()->real_sort()->bitvec_width();
                    if (lo == 0 && hi + 1 == ws) return ps[0];
                    if (ps[0]->is_application()) {
                        auto* sub = ps[0]->as_app();
                        std::string_view snm = sub->function()->name();
                        if (snm == smtlib::EXTRACT && sub->num_params() == 1 && sub->function()->indices().size() == 2) {
                            uint32_t lo2 = static_cast<uint32_t>(std::stoul(std::string(sub->function()->indices()[1])));
                            return mk_bv_extract(th, sub->param(0), lo2 + hi, lo2 + lo);
                        }
                        if (snm == smtlib::CONCAT && sub->num_params() == 2) {
                            Term* a_hi = sub->param(0);
                            Term* b_lo = sub->param(1);
                            uint32_t wb = b_lo->sort()->real_sort()->bitvec_width();
                            if (hi < wb) return mk_bv_extract(th, b_lo, hi, lo);
                            if (lo >= wb) return mk_bv_extract(th, a_hi, hi - wb, lo - wb);
                            return mk_bv_concat(th, mk_bv_extract(th, a_hi, hi - wb, 0),
                                                mk_bv_extract(th, b_lo, wb - 1, lo));
                        }
                    }
                }
            }
            return t;
        });
        if (next == cur) break;
        cur = next;
    }
    return cur;
}

void dedup_and_clean_lits(Theory& th, std::vector<Term*>& lits) {
    TermSet seen;
    std::vector<Term*> out;
    out.reserve(lits.size());
    for (Term* raw : lits) {
        Term* t = simplify_mbp_term(th, raw);
        if (!t || t == th.true_term()) continue;
        if (is_bool_op(t, smtlib::AND)) {
            std::vector<Term*> stk{t};
            while (!stk.empty()) {
                Term* c = strip_ann(stk.back());
                stk.pop_back();
                if (!c || c == th.true_term()) continue;
                if (is_bool_op(c, smtlib::AND)) {
                    auto ps = c->as_app()->parameters();
                    for (size_t i = ps.size(); i-- > 0;) stk.push_back(ps[i]);
                } else if (seen.insert(c).second) {
                    out.push_back(c);
                }
            }
        } else if (seen.insert(t).second) {
            out.push_back(t);
        }
    }
    lits.swap(out);
}

void collect_cube_rec_impl(Theory& th,
                           const EvalFn& eval_fn,
                           Term* raw,
                           bool polarity,
                           TermSet& seen,
                           std::vector<Term*>& out) {
    Term* t = strip_ann(raw);
    if (!t) return;
    if (t->is_let()) t = strip_ann(formula_unlet(t));
    while (is_bool_op(t, smtlib::NOT) && t->as_app()->num_params() == 1) {
        polarity = !polarity;
        t = strip_ann(t->as_app()->param(0));
        if (t && t->is_let()) t = strip_ann(formula_unlet(t));
    }
    if (t == th.true_term() || t == th.false_term()) return;
    if (t->is_application()) {
        auto* app = t->as_app();
        std::string_view nm = app->function()->name();
        auto ps = app->parameters();
        if (nm == smtlib::AND && polarity) {
            for (Term* p : ps) collect_cube_rec_impl(th, eval_fn, p, true, seen, out);
            return;
        }
        if (nm == smtlib::OR && !polarity) {
            for (Term* p : ps) collect_cube_rec_impl(th, eval_fn, p, false, seen, out);
            return;
        }
        if (nm == smtlib::OR && polarity) {
            for (Term* p : ps) {
                if (eval_bool(th, eval_fn, p)) {
                    collect_cube_rec_impl(th, eval_fn, p, true, seen, out);
                    return;
                }
            }
            return;
        }
        if (nm == smtlib::AND && !polarity) {
            for (Term* p : ps) {
                if (!eval_bool(th, eval_fn, p)) {
                    collect_cube_rec_impl(th, eval_fn, p, false, seen, out);
                    return;
                }
            }
            return;
        }
        if (nm == smtlib::IMPLIES && ps.size() >= 2) {
            if (polarity) {
                for (size_t i = 0; i + 1 < ps.size(); ++i) {
                    if (!eval_bool(th, eval_fn, ps[i])) {
                        collect_cube_rec_impl(th, eval_fn, ps[i], false, seen, out);
                        return;
                    }
                }
                collect_cube_rec_impl(th, eval_fn, ps.back(), true, seen, out);
            } else {
                for (size_t i = 0; i + 1 < ps.size(); ++i) {
                    collect_cube_rec_impl(th, eval_fn, ps[i], true, seen, out);
                }
                collect_cube_rec_impl(th, eval_fn, ps.back(), false, seen, out);
            }
            return;
        }
        if (nm == smtlib::ITE && ps.size() == 3) {
            bool cval = eval_bool(th, eval_fn, ps[0]);
            collect_cube_rec_impl(th, eval_fn, ps[0], cval, seen, out);
            collect_cube_rec_impl(th, eval_fn, cval ? ps[1] : ps[2], polarity, seen, out);
            return;
        }
        // Decompose Bool equality / xor when at least one side is compound or true/false.
        if (nm == smtlib::EQUALS && ps.size() == 2 && ps[0]->sort()->is_bool_sort()) {
            Term* p0 = strip_ann(ps[0]);
            Term* p1 = strip_ann(ps[1]);
            if (!is_bare_bool_sym(th, p0) || !is_bare_bool_sym(th, p1)) {
                bool v0 = eval_bool(th, eval_fn, p0);
                bool v1 = eval_bool(th, eval_fn, p1);
                collect_cube_rec_impl(th, eval_fn, p0, v0, seen, out);
                collect_cube_rec_impl(th, eval_fn, p1, v1, seen, out);
                return;
            }
        }
        if (nm == smtlib::XOR && ps.size() >= 2 && ps[0]->sort()->is_bool_sort()) {
            for (Term* p : ps) {
                bool vp = eval_bool(th, eval_fn, p);
                collect_cube_rec_impl(th, eval_fn, p, vp, seen, out);
            }
            return;
        }
        // Decompose chainable equality (= a b c ...) and pairwise (distinct a b ...)
        if (nm == smtlib::EQUALS && ps.size() > 2) {
            if (polarity) {
                for (size_t i = 0; i + 1 < ps.size(); ++i) {
                    collect_cube_rec_impl(th, eval_fn, th.mk_eq(ps[i], ps[i + 1]), true, seen, out);
                }
            } else {
                for (size_t i = 0; i + 1 < ps.size(); ++i) {
                    Term* eqi = th.mk_eq(ps[i], ps[i + 1]);
                    if (!eval_bool(th, eval_fn, eqi)) {
                        collect_cube_rec_impl(th, eval_fn, eqi, false, seen, out);
                        return;
                    }
                }
            }
            return;
        }
        if (nm == smtlib::DISTINCT && ps.size() >= 2) {
            if (polarity) {
                for (size_t i = 0; i < ps.size(); ++i) {
                    for (size_t j = i + 1; j < ps.size(); ++j) {
                        collect_cube_rec_impl(th, eval_fn, th.mk_eq(ps[i], ps[j]), false, seen, out);
                    }
                }
            } else {
                for (size_t i = 0; i < ps.size(); ++i) {
                    for (size_t j = i + 1; j < ps.size(); ++j) {
                        Term* eq = th.mk_eq(ps[i], ps[j]);
                        if (eval_bool(th, eval_fn, eq)) {
                            collect_cube_rec_impl(th, eval_fn, eq, true, seen, out);
                            return;
                        }
                    }
                }
            }
            return;
        }
    }
    Term* lit = polarity ? t : th.mk_not(t);
    if (seen.insert(lit).second) out.push_back(lit);
}

// Split non-Boolean ITE terms and multi-arity distinct/equals touching `elim_set`.
void normalize_cube_for_elim(Theory& th,
                             const MbpEval& meval,
                             std::vector<Term*>& lits,
                             const TermSet& elim_set) {
    EvalFn efn = meval.as_fn();
    bool changed = true;
    int guard = 0;
    while (changed && guard++ < 16) {
        changed = false;
        std::vector<Term*> next;
        TermSet extra_seen;
        std::vector<Term*> extra_conds;
        for (Term* raw : lits) {
            Term* lit = simplify_mbp_term(th, raw);
            if (!lit || lit == th.true_term()) continue;
            if (!contains_any(lit, elim_set)) {
                next.push_back(lit);
                continue;
            }
            // Strip negation for distinct / n-ary =
            bool neg = false;
            Term* atom = strip_ann(lit);
            while (is_bool_op(atom, smtlib::NOT) && atom->as_app()->num_params() == 1) {
                neg = !neg;
                atom = strip_ann(atom->as_app()->param(0));
            }
            if (atom->is_application()) {
                auto* app = atom->as_app();
                std::string_view nm = app->function()->name();
                auto ps = app->parameters();
                if ((nm == smtlib::DISTINCT && ps.size() >= 2) ||
                    (nm == smtlib::EQUALS && ps.size() > 2)) {
                    collect_cube_rec_impl(th, efn, atom, !neg, extra_seen, extra_conds);
                    changed = true;
                    continue;
                }
            }
            // Eliminate any ITE subterms inside this literal using model polarity.
            bool had_ite = false;
            Term* rewritten = transform_term(th, lit, [&](Term* sub) -> Term* {
                if (!sub || !sub->is_application()) return sub;
                auto* sapp = sub->as_app();
                if (sapp->function()->name() == smtlib::ITE && sapp->num_params() == 3) {
                    had_ite = true;
                    bool cv = meval.eval_bool(sapp->param(0));
                    collect_cube_rec_impl(th, efn, sapp->param(0), cv, extra_seen, extra_conds);
                    return cv ? sapp->param(1) : sapp->param(2);
                }
                return sub;
            });
            if (had_ite) changed = true;
            next.push_back(simplify_mbp_term(th, rewritten));
        }
        for (Term* ec : extra_conds) next.push_back(ec);
        dedup_and_clean_lits(th, next);
        lits.swap(next);
    }
}

// Parse a literal as (neg, lhs, rhs) if it is `(= lhs rhs)` or `(not (= lhs rhs))`.
bool parse_eq_lit(Term* lit, bool& is_neg, Term*& lhs, Term*& rhs) {
    is_neg = false;
    Term* t = strip_ann(lit);
    while (is_bool_op(t, smtlib::NOT) && t->as_app()->num_params() == 1) {
        is_neg = !is_neg;
        t = strip_ann(t->as_app()->param(0));
    }
    if (t && t->is_application() && t->as_app()->function()->name() == smtlib::EQUALS &&
        t->as_app()->num_params() == 2) {
        lhs = strip_ann(t->as_app()->param(0));
        rhs = strip_ann(t->as_app()->param(1));
        return true;
    }
    return false;
}

// Count occurrences of `target` inside `root` (stops at 2).
uint32_t count_occurrences(Term* root, Term* target) {
    if (!root || !target) return 0;
    uint32_t cnt = 0;
    std::vector<Term*> stk{root};
    while (!stk.empty() && cnt < 2) {
        Term* t = strip_ann(stk.back());
        stk.pop_back();
        if (!t) continue;
        if (t == target) {
            ++cnt;
            continue;
        }
        if (t->is_application()) {
            for (Term* p : t->as_app()->parameters()) stk.push_back(p);
        } else if (t->is_let()) {
            for (Term* v : t->as_let()->values()) stk.push_back(v);
            stk.push_back(t->as_let()->subterm());
        }
    }
    return cnt;
}

bool contains_term(Term* root, Term* target) {
    return count_occurrences(root, target) > 0;
}

// Eliminate variables in `elim_set` that have an exact defining equality `(= v rhs)`
// (or unit-coefficient linear equality over Int/Real) where `v` does not occur in `rhs`.
void apply_exact_eq_substitutions(Theory& th,
                                  std::vector<Term*>& lits,
                                  TermSet& elim_set) {
    bool progress = true;
    while (progress && !elim_set.empty()) {
        progress = false;
        for (size_t i = 0; i < lits.size(); ++i) {
            bool neg = false;
            Term *lhs = nullptr, *rhs = nullptr;
            if (!parse_eq_lit(lits[i], neg, lhs, rhs) || neg) continue;

            Term* solved_var = nullptr;
            Term* solved_rhs = nullptr;
            if (elim_set.count(lhs) && !contains_term(rhs, lhs)) {
                solved_var = lhs;
                solved_rhs = rhs;
            } else if (elim_set.count(rhs) && !contains_term(lhs, rhs)) {
                solved_var = rhs;
                solved_rhs = lhs;
            } else if (lhs->sort()->real_sort()->is_numeric_sort() &&
                       rhs->sort()->real_sort()->is_numeric_sort()) {
                // Check unit-coefficient linear equality `(+/- 1) * v + rest = 0` for any numeric elim var v.
                SMTAffineTerm diff = SMTAffineTerm::from_term(lhs);
                diff.add(Rational::mone(), SMTAffineTerm::from_term(rhs));
                for (const auto& se : diff.summands()) {
                    Term* cand = se.key;
                    if (!elim_set.count(cand)) continue;
                    bool is_int = cand->sort()->real_sort()->is_int_sort();
                    if (is_int && !(se.value == Rational::one() || se.value == Rational::mone())) {
                        continue;
                    }
                    if (!is_int && se.value.is_zero()) continue;
                    // Verify cand does not also occur nested inside another summand key
                    bool nested = false;
                    for (const auto& se2 : diff.summands()) {
                        if (se2.key != cand && contains_term(se2.key, cand)) {
                            nested = true;
                            break;
                        }
                    }
                    if (nested) continue;
                    SMTAffineTerm rest = diff;
                    rest.add(se.value.negate(), cand);
                    rest.mul(Rational::mone().div(se.value));
                    solved_var = cand;
                    solved_rhs = rest.to_term(th, cand->sort());
                    break;
                }
            }

            if (solved_var && solved_rhs) {
                TermMap sub{{solved_var, solved_rhs}};
                std::vector<Term*> next;
                next.reserve(lits.size());
                for (size_t j = 0; j < lits.size(); ++j) {
                    if (j == i) continue;
                    next.push_back(simplify_mbp_term(th, subst_ground_terms(th, lits[j], sub)));
                }
                dedup_and_clean_lits(th, next);
                lits.swap(next);
                elim_set.erase(solved_var);
                progress = true;
                break;
            }
        }
    }
}

void eliminate_all_vars(Theory& th,
                        MbpEval& meval,
                        std::vector<Term*>& cur,
                        std::vector<Term*> elim_vars) {
    if (elim_vars.empty()) return;

    std::vector<Term*> dt_elims, arr_elims, bv_elims, real_elims, int_elims, bool_elims, uninterp_elims;
    TermSet all_elims;

    auto route_var = [&](Term* v) {
        if (!v || !all_elims.insert(v).second) return;
        Sort* rs = v->sort()->real_sort();
        if (rs->is_datatype_sort()) dt_elims.push_back(v);
        else if (rs->is_array_sort()) arr_elims.push_back(v);
        else if (rs->is_bitvec_sort()) bv_elims.push_back(v);
        else if (rs->is_real_sort()) real_elims.push_back(v);
        else if (rs->is_int_sort()) int_elims.push_back(v);
        else if (rs->is_bool_sort()) bool_elims.push_back(v);
        else uninterp_elims.push_back(v);
    };
    for (Term* v : elim_vars) route_var(v);

    // Pre-pass: exact equality substitution across ALL sorts before theory projection.
    const bool had_arr_elim = !arr_elims.empty();
    const bool had_dt_elim = !dt_elims.empty();
    normalize_cube_for_elim(th, meval, cur, all_elims);
    apply_exact_eq_substitutions(th, cur, all_elims);
    if (had_arr_elim) {
        normalize_array_row(th, meval, cur, all_elims, true);
        apply_exact_eq_substitutions(th, cur, all_elims);
    }
    if (had_dt_elim) {
        (void)decompose_dt_eqs(th, meval, cur, all_elims);
        apply_exact_eq_substitutions(th, cur, all_elims);
    }

    auto prune_eliminated = [&](std::vector<Term*>& vec) {
        vec.erase(std::remove_if(vec.begin(), vec.end(),
                                 [&](Term* v) { return !all_elims.count(v); }),
                  vec.end());
    };
    prune_eliminated(dt_elims);
    prune_eliminated(arr_elims);
    prune_eliminated(bv_elims);
    prune_eliminated(real_elims);
    prune_eliminated(int_elims);
    prune_eliminated(bool_elims);
    prune_eliminated(uninterp_elims);

    // Helper: eliminate Bool variables eagerly (true/false never leak aux symbols).
    auto elim_bools = [&]() {
        if (bool_elims.empty()) return;
        TermSet bset(bool_elims.begin(), bool_elims.end());
        apply_exact_eq_substitutions(th, cur, bset);
        TermMap bsub;
        for (Term* v : bool_elims) {
            if (bset.count(v)) bsub[v] = meval.eval(v);
            all_elims.erase(v);
        }
        if (!bsub.empty()) {
            for (Term*& l : cur) l = simplify_mbp_term(th, subst_ground_terms(th, l, bsub));
            dedup_and_clean_lits(th, cur);
        }
        bool_elims.clear();
    };
    elim_bools();

    // Stages 1 & 2: DT <-> Array fixpoint loop (handles nested DT-of-Array-of-DT!).
    for (int iter = 0; iter < 16 && (!dt_elims.empty() || !arr_elims.empty()); ++iter) {
        if (!dt_elims.empty()) {
            std::vector<Term*> next;
            std::vector<Term*> fresh_vars;
            TermMap fresh_vals = meval.fresh_vals();
            if (project_dt_cube(th, meval.as_fn(), cur, dt_elims, next, &fresh_vars, &fresh_vals)) {
                cur.swap(next);
                for (Term* v : dt_elims) all_elims.erase(v);
                dt_elims.clear();
                for (Term* fv : fresh_vars) {
                    if (auto it = fresh_vals.find(fv); it != fresh_vals.end()) meval.set_fresh(fv, it->second);
                    route_var(fv);
                }
            } else {
                TermMap sub;
                for (Term* v : dt_elims) {
                    sub[v] = meval.eval(v);
                    all_elims.erase(v);
                }
                for (Term*& l : cur) l = simplify_mbp_term(th, subst_ground_terms(th, l, sub));
                dedup_and_clean_lits(th, cur);
                dt_elims.clear();
            }
            elim_bools();
        }
        if (!arr_elims.empty()) {
            std::vector<Term*> next;
            std::vector<Term*> fresh_vars;
            TermMap fresh_vals = meval.fresh_vals();
            if (project_array_cube(th, meval.as_fn(), cur, arr_elims, next, &fresh_vars, &fresh_vals)) {
                cur.swap(next);
                for (Term* v : arr_elims) all_elims.erase(v);
                arr_elims.clear();
                for (Term* fv : fresh_vars) {
                    if (auto it = fresh_vals.find(fv); it != fresh_vals.end()) meval.set_fresh(fv, it->second);
                    route_var(fv);
                }
            } else {
                TermMap sub;
                for (Term* v : arr_elims) {
                    sub[v] = meval.eval(v);
                    all_elims.erase(v);
                }
                for (Term*& l : cur) l = simplify_mbp_term(th, subst_ground_terms(th, l, sub));
                dedup_and_clean_lits(th, cur);
                arr_elims.clear();
            }
            elim_bools();
        }
        if (!all_elims.empty()) {
            apply_exact_eq_substitutions(th, cur, all_elims);
            prune_eliminated(dt_elims);
            prune_eliminated(arr_elims);
            prune_eliminated(bv_elims);
            prune_eliminated(real_elims);
            prune_eliminated(int_elims);
            prune_eliminated(bool_elims);
            prune_eliminated(uninterp_elims);
        }
    }

    // Store-on-keep-array-with-elim-index normalization BEFORE BV/Real/Int stages!
    if (!all_elims.empty()) {
        normalize_kept_array_stores(th, meval, cur, all_elims);
        apply_exact_eq_substitutions(th, cur, all_elims);
        prune_eliminated(bv_elims);
        prune_eliminated(real_elims);
        prune_eliminated(int_elims);
        prune_eliminated(bool_elims);
        prune_eliminated(uninterp_elims);
        elim_bools();
    }

    // Stage 3: BitVec MBP
    if (!bv_elims.empty()) {
        std::vector<Term*> next;
        if (project_bv_cube(th, meval.as_fn(), cur, bv_elims, next)) {
            cur.swap(next);
        } else {
            TermMap sub;
            for (Term* v : bv_elims) sub[v] = meval.eval(v);
            for (Term*& l : cur) l = simplify_mbp_term(th, subst_ground_terms(th, l, sub));
            dedup_and_clean_lits(th, cur);
        }
        for (Term* v : bv_elims) all_elims.erase(v);
        bv_elims.clear();
    }

    // Exact equality re-pass before arithmetic (fresh vars from DT/Array often have `f = expr`).
    if (!real_elims.empty() || !int_elims.empty()) {
        normalize_cube_for_elim(th, meval, cur, all_elims);
        apply_exact_eq_substitutions(th, cur, all_elims);
        prune_eliminated(real_elims);
        prune_eliminated(int_elims);
        prune_eliminated(uninterp_elims);
    }

    // Stage 4: LRA MBP (with per-variable fallback for vars trapped in non-arithmetic terms).
    if (!real_elims.empty()) {
        EvalFn efn = meval.as_fn();
        std::vector<Term*> clean_reals;
        TermMap trapped_sub;
        for (Term* v : real_elims) {
            if (var_is_linear_in_cube(v, cur, efn, false)) clean_reals.push_back(v);
            else trapped_sub[v] = meval.eval(v);
        }
        if (!trapped_sub.empty()) {
            for (Term*& l : cur) l = simplify_mbp_term(th, subst_ground_terms(th, l, trapped_sub));
            dedup_and_clean_lits(th, cur);
        }
        if (!clean_reals.empty()) {
            std::vector<Term*> next;
            if (project_lra_cube(th, efn, cur, clean_reals, next)) {
                cur.swap(next);
            } else {
                TermMap sub;
                for (Term* v : clean_reals) sub[v] = meval.eval(v);
                for (Term*& l : cur) l = simplify_mbp_term(th, subst_ground_terms(th, l, sub));
                dedup_and_clean_lits(th, cur);
            }
        }
        for (Term* v : real_elims) all_elims.erase(v);
        real_elims.clear();
    }

    // Stage 5: LIA MBP (with per-variable fallback for vars trapped in select/UF/nonlinear).
    if (!int_elims.empty()) {
        EvalFn efn = meval.as_fn();
        std::vector<Term*> clean_ints;
        TermMap trapped_sub;
        for (Term* v : int_elims) {
            if (var_is_linear_in_cube(v, cur, efn, true)) clean_ints.push_back(v);
            else trapped_sub[v] = meval.eval(v);
        }
        if (!trapped_sub.empty()) {
            for (Term*& l : cur) l = simplify_mbp_term(th, subst_ground_terms(th, l, trapped_sub));
            dedup_and_clean_lits(th, cur);
        }
        if (!clean_ints.empty()) {
            std::vector<Term*> next;
            if (project_lia_cube(th, efn, cur, clean_ints, next)) {
                cur.swap(next);
            } else {
                TermMap sub;
                for (Term* v : clean_ints) sub[v] = meval.eval(v);
                for (Term*& l : cur) l = simplify_mbp_term(th, subst_ground_terms(th, l, sub));
                dedup_and_clean_lits(th, cur);
            }
        }
        for (Term* v : int_elims) all_elims.erase(v);
        int_elims.clear();
    }

    // Stage 6: Deferred uninterpreted-sort elimination (after BV/LRA/LIA so fresh diff-witness
    // index variables whose element values were already projected away disappear cleanly!).
    if (!uninterp_elims.empty()) {
        TermSet uset(uninterp_elims.begin(), uninterp_elims.end());
        apply_exact_eq_substitutions(th, cur, uset);
        for (Term* v : uninterp_elims) {
            if (!uset.count(v)) { all_elims.erase(v); continue; }
            bool present = false;
            for (Term* l : cur) {
                if (contains_term(l, v)) { present = true; break; }
            }
            if (!present) { all_elims.erase(v); continue; }

            Term* repl = meval.eval(v);
            // Avoid leaking synthetic model values when an existing kept term of the same sort
            // satisfies all literals mentioning `v` under `meval`!
            if (repl && repl->is_application() && repl->as_app()->function()->is_model_value()) {
                Sort* vs = v->sort()->real_sort();
                TermSet vis;
                std::vector<Term*> stk(cur.begin(), cur.end());
                std::vector<Term*> kept_cands;
                while (!stk.empty()) {
                    Term* t = strip_ann(stk.back());
                    stk.pop_back();
                    if (!t || !vis.insert(t).second) continue;
                    if (t->sort()->real_sort()->equals_sort(vs) && !contains_any(t, all_elims) &&
                        !(t->is_application() && t->as_app()->function()->is_model_value())) {
                        kept_cands.push_back(t);
                    }
                    if (t->is_application()) {
                        for (Term* p : t->as_app()->parameters()) stk.push_back(p);
                    }
                }
                for (Term* cand : kept_cands) {
                    TermMap csub{{v, cand}};
                    bool all_sat = true;
                    for (Term* l : cur) {
                        if (!contains_term(l, v)) continue;
                        if (!meval.eval_bool(subst_ground_terms(th, l, csub))) {
                            all_sat = false;
                            break;
                        }
                    }
                    if (all_sat) { repl = cand; break; }
                }
            }
            TermMap vsub{{v, repl}};
            for (Term*& l : cur) l = simplify_mbp_term(th, subst_ground_terms(th, l, vsub));
            dedup_and_clean_lits(th, cur);
            all_elims.erase(v);
        }
        uninterp_elims.clear();
    }

    // Final safety guarantee: ensure NO eliminated or fresh variable leaks into `cur`.
    TermMap leak_sub;
    for (Term* v : elim_vars) {
        for (Term* l : cur) {
            if (contains_term(l, v)) { leak_sub[v] = meval.eval(v); break; }
        }
    }
    for (const auto& [fv, fval] : meval.fresh_vals()) {
        for (Term* l : cur) {
            if (contains_term(l, fv)) { leak_sub[fv] = fval; break; }
        }
    }
    if (!leak_sub.empty()) {
        for (Term*& l : cur) l = simplify_mbp_term(th, subst_ground_terms(th, l, leak_sub));
    }
    dedup_and_clean_lits(th, cur);
}

} // namespace detail

// ---------------------- collect_implicant_cube ----------------------

bool collect_implicant_cube(Theory& th,
                            const EvalFn& eval_fn,
                            std::span<Term* const> formulas,
                            std::vector<Term*>& out_literals) {
    using namespace detail;
    out_literals.clear();
    TermSet seen;
    for (Term* f : formulas) {
        if (!f) continue;
        Term* uf = formula_unlet(f);
        if (!eval_bool(th, eval_fn, uf)) return false;
        collect_cube_rec_impl(th, eval_fn, uf, true, seen, out_literals);
    }
    return true;
}

// ---------------------- Staged Multi-Theory MBP & generalize_model ----------------------

namespace {

using namespace detail;

Term* project_cube_lits(Theory& th,
                        const EvalFn& eval_fn,
                        const std::vector<Term*>& cube,
                        std::span<Term* const> elim_vars) {
    MbpEval meval(th, eval_fn);
    std::vector<Term*> cur = cube;
    std::vector<Term*> ev(elim_vars.begin(), elim_vars.end());
    eliminate_all_vars(th, meval, cur, std::move(ev));
    return mk_and_list(th, cur);
}

Term* gen_wide(Theory& th,
               const EvalFn& eval_fn,
               std::span<Term* const> formulas,
               std::span<Term* const> elim_vars,
               uint32_t cube_budget) {
    // Genuine recursive disjunctive implicant-cube enumeration with cube blocking
    // and diversity-guided branch ordering up to `cube_budget`.
    MbpEval meval(th, eval_fn);
    EvalFn efn = meval.as_fn();

    std::vector<std::pair<Term*, bool>> init_tasks;
    init_tasks.reserve(formulas.size());
    for (Term* f : formulas) {
        if (!f) continue;
        Term* uf = strip_ann(formula_unlet(f));
        if (!eval_bool(th, efn, uf)) return th.false_term();
        init_tasks.emplace_back(uf, true);
    }

    const uint32_t limit = cube_budget == 0 ? 64u : cube_budget;
    std::vector<std::vector<Term*>> blocked_cubes;
    std::unordered_map<Term*, uint32_t, TermPtrHash, TermPtrEq> lit_freq;
    std::vector<Term*> disj_projs;
    TermSet seen_projs;

    auto is_subsumed_by_blocked = [&](const TermSet& cur_set) -> bool {
        for (const auto& b : blocked_cubes) {
            if (b.size() > cur_set.size()) continue;
            bool all_in = true;
            for (Term* bl : b) {
                if (!cur_set.count(bl)) { all_in = false; break; }
            }
            if (all_in) return true;
        }
        return false;
    };

    auto branch_score = [&](Term* t, bool pol) -> uint32_t {
        Term* s = strip_ann(t);
        while (is_bool_op(s, smtlib::NOT) && s->as_app()->num_params() == 1) {
            pol = !pol;
            s = strip_ann(s->as_app()->param(0));
        }
        Term* lit = pol ? s : th.mk_not(s);
        auto it = lit_freq.find(lit);
        return it == lit_freq.end() ? 0u : it->second;
    };

    for (uint32_t iter = 0; iter < limit; ++iter) {
        std::vector<Term*> found_cube;
        TermSet cur_set;
        std::vector<Term*> cur_lits;
        uint32_t node_budget = 4096;

        auto search = [&](auto&& self, std::vector<std::pair<Term*, bool>> tasks) -> bool {
            if (node_budget == 0) return false;
            --node_budget;

            while (!tasks.empty()) {
                auto [raw, pol] = tasks.back();
                tasks.pop_back();
                Term* t = strip_ann(raw);
                if (!t) continue;
                if (t->is_let()) t = strip_ann(formula_unlet(t));
                while (is_bool_op(t, smtlib::NOT) && t->as_app()->num_params() == 1) {
                    pol = !pol;
                    t = strip_ann(t->as_app()->param(0));
                    if (t && t->is_let()) t = strip_ann(formula_unlet(t));
                }
                if (t == th.true_term() || t == th.false_term()) continue;

                if (t->is_application()) {
                    auto* app = t->as_app();
                    std::string_view nm = app->function()->name();
                    auto ps = app->parameters();

                    if ((nm == smtlib::AND && pol) || (nm == smtlib::OR && !pol)) {
                        for (size_t i = ps.size(); i-- > 0;) tasks.emplace_back(ps[i], pol);
                        continue;
                    }
                    if ((nm == smtlib::OR && pol) || (nm == smtlib::AND && !pol)) {
                        std::vector<std::pair<Term*, bool>> cands;
                        for (Term* p : ps) {
                            if (eval_bool(th, efn, p) == pol) cands.emplace_back(p, pol);
                        }
                        if (cands.empty()) return false;
                        std::stable_sort(cands.begin(), cands.end(), [&](const auto& a, const auto& b) {
                            return branch_score(a.first, a.second) < branch_score(b.first, b.second);
                        });
                        for (const auto& br : cands) {
                            auto next_tasks = tasks;
                            next_tasks.push_back(br);
                            size_t saved_sz = cur_lits.size();
                            if (self(self, std::move(next_tasks))) return true;
                            while (cur_lits.size() > saved_sz) {
                                cur_set.erase(cur_lits.back());
                                cur_lits.pop_back();
                            }
                            if (node_budget == 0) return false;
                        }
                        return false;
                    }
                    if (nm == smtlib::IMPLIES && ps.size() >= 2) {
                        if (!pol) {
                            tasks.emplace_back(ps.back(), false);
                            for (size_t i = ps.size() - 1; i-- > 0;) tasks.emplace_back(ps[i], true);
                            continue;
                        }
                        std::vector<std::pair<Term*, bool>> cands;
                        for (size_t i = 0; i + 1 < ps.size(); ++i) {
                            if (!eval_bool(th, efn, ps[i])) cands.emplace_back(ps[i], false);
                        }
                        if (eval_bool(th, efn, ps.back())) cands.emplace_back(ps.back(), true);
                        if (cands.empty()) return false;
                        std::stable_sort(cands.begin(), cands.end(), [&](const auto& a, const auto& b) {
                            return branch_score(a.first, a.second) < branch_score(b.first, b.second);
                        });
                        for (const auto& br : cands) {
                            auto next_tasks = tasks;
                            next_tasks.push_back(br);
                            size_t saved_sz = cur_lits.size();
                            if (self(self, std::move(next_tasks))) return true;
                            while (cur_lits.size() > saved_sz) {
                                cur_set.erase(cur_lits.back());
                                cur_lits.pop_back();
                            }
                            if (node_budget == 0) return false;
                        }
                        return false;
                    }
                    if (nm == smtlib::ITE && ps.size() == 3) {
                        bool cval = eval_bool(th, efn, ps[0]);
                        bool both_match = (eval_bool(th, efn, ps[1]) == pol) &&
                                          (eval_bool(th, efn, ps[2]) == pol);
                        if (!both_match) {
                            tasks.emplace_back(cval ? ps[1] : ps[2], pol);
                            tasks.emplace_back(ps[0], cval);
                            continue;
                        }
                        // Try active branch first, then condition-free `t /\ e` branch!
                        for (int mode = 0; mode < 2; ++mode) {
                            auto next_tasks = tasks;
                            if (mode == 0) {
                                next_tasks.emplace_back(cval ? ps[1] : ps[2], pol);
                                next_tasks.emplace_back(ps[0], cval);
                            } else {
                                next_tasks.emplace_back(ps[2], pol);
                                next_tasks.emplace_back(ps[1], pol);
                            }
                            size_t saved_sz = cur_lits.size();
                            if (self(self, std::move(next_tasks))) return true;
                            while (cur_lits.size() > saved_sz) {
                                cur_set.erase(cur_lits.back());
                                cur_lits.pop_back();
                            }
                            if (node_budget == 0) return false;
                        }
                        return false;
                    }
                    if (nm == smtlib::EQUALS && ps.size() == 2 && ps[0]->sort()->is_bool_sort()) {
                        Term* p0 = strip_ann(ps[0]);
                        Term* p1 = strip_ann(ps[1]);
                        if (!is_bare_bool_sym(th, p0) || !is_bare_bool_sym(th, p1)) {
                            tasks.emplace_back(p1, eval_bool(th, efn, p1));
                            tasks.emplace_back(p0, eval_bool(th, efn, p0));
                            continue;
                        }
                    }
                    if (nm == smtlib::XOR && ps.size() >= 2 && ps[0]->sort()->is_bool_sort()) {
                        for (size_t i = ps.size(); i-- > 0;) {
                            tasks.emplace_back(ps[i], eval_bool(th, efn, ps[i]));
                        }
                        continue;
                    }
                    if (nm == smtlib::EQUALS && ps.size() > 2) {
                        if (pol) {
                            for (size_t i = ps.size() - 1; i-- > 0;) {
                                tasks.emplace_back(th.mk_eq(ps[i], ps[i + 1]), true);
                            }
                            continue;
                        }
                        std::vector<std::pair<Term*, bool>> cands;
                        for (size_t i = 0; i + 1 < ps.size(); ++i) {
                            Term* eqi = th.mk_eq(ps[i], ps[i + 1]);
                            if (!eval_bool(th, efn, eqi)) cands.emplace_back(eqi, false);
                        }
                        if (cands.empty()) return false;
                        for (const auto& br : cands) {
                            auto next_tasks = tasks;
                            next_tasks.push_back(br);
                            size_t saved_sz = cur_lits.size();
                            if (self(self, std::move(next_tasks))) return true;
                            while (cur_lits.size() > saved_sz) {
                                cur_set.erase(cur_lits.back());
                                cur_lits.pop_back();
                            }
                            if (node_budget == 0) return false;
                        }
                        return false;
                    }
                    if (nm == smtlib::DISTINCT && ps.size() >= 2) {
                        if (pol) {
                            for (size_t i = 0; i < ps.size(); ++i) {
                                for (size_t j = i + 1; j < ps.size(); ++j) {
                                    tasks.emplace_back(th.mk_eq(ps[i], ps[j]), false);
                                }
                            }
                            continue;
                        }
                        std::vector<std::pair<Term*, bool>> cands;
                        for (size_t i = 0; i < ps.size(); ++i) {
                            for (size_t j = i + 1; j < ps.size(); ++j) {
                                Term* eq = th.mk_eq(ps[i], ps[j]);
                                if (eval_bool(th, efn, eq)) cands.emplace_back(eq, true);
                            }
                        }
                        if (cands.empty()) return false;
                        for (const auto& br : cands) {
                            auto next_tasks = tasks;
                            next_tasks.push_back(br);
                            size_t saved_sz = cur_lits.size();
                            if (self(self, std::move(next_tasks))) return true;
                            while (cur_lits.size() > saved_sz) {
                                cur_set.erase(cur_lits.back());
                                cur_lits.pop_back();
                            }
                            if (node_budget == 0) return false;
                        }
                        return false;
                    }
                }

                // Atomic literal leaf
                Term* lit = pol ? t : th.mk_not(t);
                if (cur_set.insert(lit).second) {
                    cur_lits.push_back(lit);
                    if (is_subsumed_by_blocked(cur_set)) return false;
                }
            }

            if (is_subsumed_by_blocked(cur_set)) return false;
            found_cube = cur_lits;
            return true;
        };

        if (!search(search, init_tasks)) break;
        std::vector<Term*> sorted_c = found_cube;
        std::sort(sorted_c.begin(), sorted_c.end());
        blocked_cubes.push_back(std::move(sorted_c));
        for (Term* l : found_cube) ++lit_freq[l];

        Term* p = project_cube_lits(th, eval_fn, found_cube, elim_vars);
        if (p == th.true_term()) return th.true_term();
        if (p && p != th.false_term() && seen_projs.insert(p).second) {
            disj_projs.push_back(p);
        }
    }

    if (disj_projs.empty()) {
        std::vector<Term*> fallback_cube;
        if (!collect_implicant_cube(th, efn, formulas, fallback_cube)) return th.false_term();
        return project_cube_lits(th, eval_fn, fallback_cube, elim_vars);
    }
    return mk_or_list(th, disj_projs);
}

} // namespace

Term* generalize_model(Theory& th,
                       const EvalFn& eval_fn,
                       std::span<Term* const> formulas,
                       std::span<Term* const> elim_vars,
                       GenMode mode,
                       uint32_t cube_budget) {
    using namespace detail;
    if (formulas.empty()) return th.true_term();
    if (elim_vars.empty()) {
        std::vector<Term*> fs(formulas.begin(), formulas.end());
        return mk_and_list(th, fs);
    }

    if (mode == GenMode::SUBST) {
        MbpEval meval(th, eval_fn);
        TermMap sub;
        for (Term* v : elim_vars) sub[v] = meval.eval(v);
        std::vector<Term*> res;
        res.reserve(formulas.size());
        for (Term* f : formulas) res.push_back(subst_ground_terms(th, f, sub));
        return mk_and_list(th, res);
    }

    bool has_mbp_sort = false;
    for (Term* v : elim_vars) {
        Sort* rs = v->sort()->real_sort();
        if (rs->is_numeric_sort() || rs->is_array_sort() || rs->is_datatype_sort() || rs->is_bitvec_sort()) {
            has_mbp_sort = true;
            break;
        }
    }
    if (mode == GenMode::DEFAULT && !has_mbp_sort) {
        return generalize_model(th, eval_fn, formulas, elim_vars, GenMode::SUBST, cube_budget);
    }
    if (mode == GenMode::PROJ_WIDE) {
        return gen_wide(th, eval_fn, formulas, elim_vars, cube_budget);
    }

    MbpEval meval(th, eval_fn);
    std::vector<Term*> cube;
    if (!collect_implicant_cube(th, meval.as_fn(), formulas, cube)) {
        return th.false_term();
    }
    return project_cube_lits(th, eval_fn, cube, elim_vars);
}

} // namespace helix::mbp

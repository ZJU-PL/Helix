#include "sygus/sygus_rewriter.hpp"

#include "convert/smt_affine_term.hpp"
#include "logic/bigint.hpp"
#include "logic/rational.hpp"
#include "logic/smtlib_constants.hpp"
#include "logic/term_utils.hpp"
#include "model/model.hpp"
#include "theory/fp/fp_rewriter.hpp"
#include "theory/strings/string_state.hpp"

#include <algorithm>
#include <array>
#include <string>
#include <unordered_set>
#include <vector>

namespace helix::sygus {

namespace {

constexpr uint32_t kMaxRewriteDepth = 64;
constexpr int kMaxHeadIters = 8;

bool is_not_of(const Term* a, const Term* b) noexcept {
    if (!a || !b) return false;
    if (a->is_application() && a->as_app()->function()->is_intern() &&
        a->as_app()->function()->name() == smtlib::NOT &&
        a->as_app()->num_params() == 1 && a->as_app()->param(0) == b) {
        return true;
    }
    if (b->is_application() && b->as_app()->function()->is_intern() &&
        b->as_app()->function()->name() == smtlib::NOT &&
        b->as_app()->num_params() == 1 && b->as_app()->param(0) == a) {
        return true;
    }
    return false;
}

bool is_unary_not(const Term* t, Term*& inner) noexcept {
    if (t && t->is_application() && t->as_app()->function()->is_intern() &&
        t->as_app()->function()->name() == smtlib::NOT &&
        t->as_app()->num_params() == 1) {
        inner = t->as_app()->param(0);
        return true;
    }
    return false;
}

bool extract_rational_const(const Term* t, Rational& out) {
    if (!t) return false;
    while (t->is_annotated()) t = t->as_annot()->subterm();
    if (t->is_constant() && t->sort()->real_sort()->is_numeric_sort()) {
        const Rational& r = t->as_const()->rational();
        if (r.is_rational()) {
            out = r;
            return true;
        }
        return false;
    }
    if (t->is_application() && t->as_app()->function()->is_intern()) {
        const auto* app = t->as_app();
        std::string_view fn = app->function()->name();
        if (fn == smtlib::MINUS && app->num_params() == 1) {
            Rational sub;
            if (extract_rational_const(app->param(0), sub)) {
                out = -sub;
                return true;
            }
        } else if (fn == smtlib::TO_REAL && app->num_params() == 1) {
            return extract_rational_const(app->param(0), out);
        }
    }
    return false;
}

bool is_bv_op_name(std::string_view name) noexcept {
    return name == smtlib::CONCAT || name == smtlib::EXTRACT ||
           name == smtlib::BVNOT || name == smtlib::BVAND || name == smtlib::BVOR ||
           name == smtlib::BVNEG || name == smtlib::BVADD || name == smtlib::BVMUL ||
           name == smtlib::BVUDIV || name == smtlib::BVUREM ||
           name == smtlib::BVSHL || name == smtlib::BVLSHR || name == smtlib::BVASHR ||
           name == smtlib::BVNAND || name == smtlib::BVNOR ||
           name == smtlib::BVXOR || name == smtlib::BVXNOR || name == smtlib::BVCOMP ||
           name == smtlib::BVSUB || name == smtlib::BVSDIV ||
           name == smtlib::BVSREM || name == smtlib::BVSMOD ||
           name == smtlib::REPEAT || name == smtlib::ZERO_EXTEND || name == smtlib::SIGN_EXTEND ||
           name == smtlib::ROTATE_LEFT || name == smtlib::ROTATE_RIGHT ||
           name == smtlib::BVULT || name == smtlib::BVULE ||
           name == smtlib::BVUGT || name == smtlib::BVUGE ||
           name == smtlib::BVSLT || name == smtlib::BVSLE ||
           name == smtlib::BVSGT || name == smtlib::BVSGE ||
           name == smtlib::BVNEGO || name == smtlib::BVUADDO || name == smtlib::BVSADDO ||
           name == smtlib::BVUMULO || name == smtlib::BVSMULO ||
           name == smtlib::BVUSUBO || name == smtlib::BVSSUBO || name == smtlib::BVSDIVO ||
           name == smtlib::BV2NAT || name == smtlib::UBV_TO_INT || name == smtlib::SBV_TO_INT ||
           name == "bv2int" || name == smtlib::INT_TO_BV || name == smtlib::NAT2BV || name == "int2bv";
}

bool is_ff_op_name(std::string_view name) noexcept {
    return name == smtlib::FF_ADD || name == smtlib::FF_SUB ||
           name == smtlib::FF_NEG || name == smtlib::FF_MUL || name == smtlib::FF_BITSUM;
}

bool is_arith_op_name(std::string_view name) noexcept {
    return name == smtlib::PLUS || name == smtlib::MINUS || name == smtlib::MUL ||
           name == smtlib::DIVIDE || name == smtlib::DIV || name == smtlib::MOD ||
           name == smtlib::ABS || name == smtlib::DIVISIBLE ||
           name == smtlib::LT || name == smtlib::LEQ ||
           name == smtlib::GT || name == smtlib::GEQ ||
           name == smtlib::TO_REAL || name == smtlib::TO_INT || name == smtlib::IS_INT;
}

bool is_concrete_constant_value(const Term* t) noexcept {
    if (!t) return false;
    if (t->is_constant()) return true;
    if (t->is_application()) {
        const auto* app = t->as_app();
        if (app->num_params() == 0 && app->function()->is_intern()) {
            std::string_view n = app->function()->name();
            if (n == smtlib::TRUE_SYM || n == smtlib::FALSE_SYM) return true;
            if (Theory::is_rm_const(t)) return true;
        }
    }
    return false;
}

// Sound linear affine extraction into SMTAffineTerm.
// Unlike SMTAffineTerm::from_term, nonlinear products with constant coefficients
// such as `(* 2 x y)` strip the constant factor into the affine coefficient
// rather than double-multiplying it.
SMTAffineTerm extract_affine(Theory& th, Term* t, Sort* target_sort) {
    SMTAffineTerm res;
    if (!t) return res;
    while (t->is_annotated()) t = t->as_annot()->subterm();

    if (t->is_constant() && t->sort()->real_sort()->is_numeric_sort()) {
        if (t->as_const()->rational().is_rational()) {
            res.add(t->as_const()->rational());
            return res;
        }
    }

    if (t->is_application() && t->as_app()->function()->is_intern()) {
        auto* app = t->as_app();
        std::string_view fn = app->function()->name();
        auto ps = app->parameters();

        if (fn == smtlib::TO_REAL && ps.size() == 1) {
            return extract_affine(th, ps[0], target_sort);
        }
        if (fn == smtlib::PLUS) {
            for (Term* p : ps) res.add(extract_affine(th, p, target_sort));
            return res;
        }
        if (fn == smtlib::MINUS) {
            if (ps.size() == 1) {
                res = extract_affine(th, ps[0], target_sort);
                res.negate();
                return res;
            }
            if (ps.size() >= 2) {
                res = extract_affine(th, ps[0], target_sort);
                for (size_t i = 1; i < ps.size(); ++i) {
                    res.add(Rational::mone(), extract_affine(th, ps[i], target_sort));
                }
                return res;
            }
        }
        if (fn == smtlib::MUL && !ps.empty()) {
            Rational factor = Rational::one();
            std::vector<Term*> non_const;
            non_const.reserve(ps.size());
            // Flatten nested MUL factors so (* 2 (* 3 x y)) -> 6 * (* x y).
            std::vector<Term*> work;
            for (size_t i = ps.size(); i-- > 0;) work.push_back(ps[i]);
            while (!work.empty()) {
                Term* cur = work.back();
                work.pop_back();
                if (cur->is_application() && cur->as_app()->function()->is_intern() &&
                    cur->as_app()->function()->name() == smtlib::MUL &&
                    cur->as_app()->num_params() >= 1) {
                    auto cps = cur->as_app()->parameters();
                    for (size_t i = cps.size(); i-- > 0;) work.push_back(cps[i]);
                    continue;
                }
                Rational c;
                if (extract_rational_const(cur, c)) {
                    factor = factor.mul(c);
                } else {
                    non_const.push_back(cur);
                }
            }
            if (factor.is_zero()) return SMTAffineTerm();
            if (non_const.empty()) {
                res.add(factor);
                return res;
            }
            if (non_const.size() == 1) {
                res = extract_affine(th, non_const[0], target_sort);
                res.mul(factor);
                return res;
            }
            // Nonlinear monomial: canonicalize factor order and keep factor outside the monomial.
            Sort* ms = app->sort()->real_sort();
            std::vector<Term*> norm_factors;
            norm_factors.reserve(non_const.size());
            for (Term* nf : non_const) {
                if (ms->is_real_sort() && nf->sort()->real_sort()->is_int_sort()) {
                    nf = th.promote_to_real(nf);
                }
                norm_factors.push_back(nf);
            }
            std::sort(norm_factors.begin(), norm_factors.end(),
                      [](const Term* a, const Term* b) { return a->id() < b->id(); });
            Sort* s2[2] = {ms, ms};
            FunctionSymbol* mul_f = th.get_function(smtlib::MUL, s2);
            Term* mon = th.term(mul_f, norm_factors);
            if (target_sort->is_real_sort() && mon->sort()->real_sort()->is_int_sort()) {
                mon = th.promote_to_real(mon);
            }
            res.add(factor, mon);
            return res;
        }
        if (fn == smtlib::DIVIDE && ps.size() >= 2 && target_sort->is_real_sort()) {
            // Only fold Real division by provably non-zero constants (preserve div-by-0 partiality).
            Rational denom = Rational::one();
            bool all_nz_const = true;
            for (size_t i = 1; i < ps.size(); ++i) {
                Rational d;
                if (!extract_rational_const(ps[i], d) || d.is_zero()) {
                    all_nz_const = false;
                    break;
                }
                denom = denom.mul(d);
            }
            if (all_nz_const && !denom.is_zero()) {
                res = extract_affine(th, ps[0], target_sort);
                res.mul(denom.inverse());
                return res;
            }
        }
    }

    Term* leaf = t;
    if (target_sort->is_real_sort() && leaf->sort()->real_sort()->is_int_sort()) {
        leaf = th.promote_to_real(leaf);
    }
    res.add(Rational::one(), leaf);
    return res;
}

Term* mk_canonical_num(Theory& th, const Rational& r, Sort* sort) {
    Sort* rs = sort->real_sort();
    if (rs->is_int_sort()) {
        return th.numeral(r.numerator(), rs);
    }
    return th.constant(r, rs);
}

Term* affine_to_canonical_term(Theory& th, const SMTAffineTerm& aff, Sort* sort) {
    Sort* rs = sort->real_sort();
    if (aff.is_constant()) {
        return mk_canonical_num(th, aff.constant(), rs);
    }

    std::vector<std::pair<Term*, Rational>> items;
    items.reserve(aff.num_summands());
    for (const auto& e : aff.summands()) {
        Term* k = e.key;
        if (rs->is_real_sort() && k->sort()->real_sort()->is_int_sort()) {
            k = th.promote_to_real(k);
        }
        items.emplace_back(k, e.value);
    }
    std::sort(items.begin(), items.end(),
              [](const auto& a, const auto& b) { return a.first->id() < b.first->id(); });

    std::vector<Term*> parts;
    parts.reserve(items.size() + 1);
    Sort* s1[1] = {rs};
    Sort* s2[2] = {rs, rs};
    FunctionSymbol* neg_f = nullptr;
    FunctionSymbol* mul_f = nullptr;

    for (const auto& [t, c] : items) {
        if (c.is_one()) {
            parts.push_back(t);
        } else if (c.is_mone()) {
            if (!neg_f) neg_f = th.get_function(smtlib::MINUS, s1);
            parts.push_back(th.term(neg_f, t));
        } else {
            if (!mul_f) mul_f = th.get_function(smtlib::MUL, s2);
            parts.push_back(th.term(mul_f, mk_canonical_num(th, c, rs), t));
        }
    }

    if (!aff.constant().is_zero()) {
        parts.push_back(mk_canonical_num(th, aff.constant(), rs));
    }

    if (parts.empty()) return mk_canonical_num(th, Rational::zero(), rs);
    if (parts.size() == 1) return parts[0];
    FunctionSymbol* add_f = th.get_function(smtlib::PLUS, s2);
    return th.term(add_f, parts);
}

// Compute ceil(a / b) for integer a and positive integer b.
BigInt int_ceil_div_pos(const BigInt& a, const BigInt& b) {
    return BigInt::ceil_div(a, b);
}

bool is_dt_constructor_app(const Term* t) noexcept {
    return t && t->is_application() && t->as_app()->function()->is_constructor();
}

} // namespace

SygusRewriter::SygusRewriter(Theory& th, RewriteLevel level)
    : th_(th), level_(level), bv_rewriter_(th), str_rewriter_(th) {}

Term* SygusRewriter::mk_canonical_numeric(const Rational& r, Sort* sort) const {
    return mk_canonical_num(th_, r, sort);
}

Term* SygusRewriter::rewrite(Term* t) {
    if (!t || level_ == RewriteLevel::NONE) return t;
    return rewrite_rec(t, 0);
}

Term* SygusRewriter::rewrite_const(ConstantTerm* ct) {
    Sort* rs = ct->sort()->real_sort();
    if (rs->is_int_sort() && ct->rational().is_integral()) {
        return th_.numeral(ct->rational().numerator(), rs);
    }
    if (rs->is_real_sort() && ct->rational().is_rational()) {
        return th_.constant(ct->rational(), rs);
    }
    return ct;
}

Term* SygusRewriter::rewrite_rec(Term* t, uint32_t depth) {
    if (!t || depth >= kMaxRewriteDepth) return t;
    while (t->is_annotated()) t = t->as_annot()->subterm();

    if (binder_depth_ == 0) {
        if (auto it = cache_.find(t); it != cache_.end()) return it->second;
    }

    Term* res = t;
    switch (t->kind()) {
        case TermKind::Variable:
            break;

        case TermKind::Constant:
            res = rewrite_const(t->as_const());
            break;

        case TermKind::Annotated:
            // Already stripped above.
            break;

        case TermKind::Let: {
            Term* unlet = formula_unlet(t);
            res = (unlet != t) ? rewrite_rec(unlet, depth + 1) : t;
            break;
        }

        case TermKind::Quantified: {
            auto* q = t->as_quant();
            ++binder_depth_;
            Term* body = rewrite_rec(q->subformula(), depth + 1);
            --binder_depth_;
            if (body == th_.true_term() || body == th_.false_term()) {
                res = body;
            } else if (body != q->subformula()) {
                res = th_.quantified_formula(q->quantifier(), q->variables(), body);
            }
            break;
        }

        case TermKind::Lambda: {
            auto* l = t->as_lambda();
            ++binder_depth_;
            Term* body = rewrite_rec(l->subterm(), depth + 1);
            --binder_depth_;
            if (body != l->subterm()) {
                res = th_.lambda(l->variables(), body);
            }
            break;
        }

        case TermKind::Match: {
            auto* m = t->as_match();
            Term* nd = rewrite_rec(m->data_term(), depth + 1);
            // Constant/constructor folding of match expression.
            if (is_dt_constructor_app(nd)) {
                auto* ctor_app = nd->as_app();
                FunctionSymbol* ctor_fn = ctor_app->function();
                for (const auto& c : m->cases()) {
                    if (c.constructor == nullptr) {
                        // Variable / wildcard default case.
                        std::unordered_map<TermVariable*, Term*> subst;
                        if (c.vars.size() == 1) subst[c.vars[0]] = nd;
                        Term* inst = subst.empty() ? c.body : substitute_term(th_, c.body, subst);
                        res = rewrite_rec(inst, depth + 1);
                        goto done_match;
                    }
                    if (c.constructor->name() == ctor_fn->name() &&
                        c.vars.size() == ctor_app->num_params()) {
                        std::unordered_map<TermVariable*, Term*> subst;
                        for (size_t i = 0; i < c.vars.size(); ++i) {
                            subst[c.vars[i]] = ctor_app->param(i);
                        }
                        Term* inst = subst.empty() ? c.body : substitute_term(th_, c.body, subst);
                        res = rewrite_rec(inst, depth + 1);
                        goto done_match;
                    }
                }
            }
            {
                bool changed = (nd != m->data_term());
                std::vector<MatchTerm::Case> ncases;
                ncases.reserve(m->cases().size());
                ++binder_depth_;
                for (const auto& c : m->cases()) {
                    MatchTerm::Case nc = c;
                    nc.body = rewrite_rec(c.body, depth + 1);
                    if (nc.body != c.body) changed = true;
                    ncases.push_back(std::move(nc));
                }
                --binder_depth_;
                if (changed) res = th_.match(nd, ncases);
            }
        done_match:
            break;
        }

        case TermKind::Application: {
            auto* app = t->as_app();
            bool changed = false;
            std::vector<Term*> args;
            args.reserve(app->num_params());
            for (Term* p : app->parameters()) {
                Term* rp = rewrite_rec(p, depth + 1);
                if (rp != p) changed = true;
                args.push_back(rp);
            }
            Term* rebuilt = changed ? th_.term(app->function(), args) : t;
            res = rewrite_head(rebuilt);
            if (res != rebuilt && depth + 1 < kMaxRewriteDepth) {
                res = rewrite_rec(res, depth + 1);
            }
            break;
        }
    }

    if (binder_depth_ == 0) {
        cache_[t] = res;
        if (res && res != t) cache_[res] = res;
    }
    return res;
}

Term* SygusRewriter::rewrite_head(Term* t) {
    if (!t || level_ == RewriteLevel::NONE) return t;
    while (t->is_annotated()) t = t->as_annot()->subterm();
    if (t->is_constant()) return rewrite_const(t->as_const());
    if (!t->is_application()) return t;

    Term* cur = t;
    for (int iter = 0; iter < kMaxHeadIters; ++iter) {
        if (cur->is_constant()) {
            cur = rewrite_const(cur->as_const());
            break;
        }
        if (!cur->is_application()) break;
        Term* nxt = rewrite_app_head(cur->as_app());
        if (!nxt || nxt == cur) break;
        cur = nxt;
    }
    return cur;
}

Term* SygusRewriter::rewrite_app_head(ApplicationTerm* app) {
    FunctionSymbol* fn = app->function();
    std::string_view name = fn->name();
    auto ps = app->parameters();

    // 1. Datatype constructors, selectors, testers.
    if (fn->is_constructor() || fn->is_selector() || fn->is_tester()) {
        return rewrite_dt_app(app);
    }
    if (fn->is_uninterpreted()) {
        return app;
    }

    // 2. Core Bool / ITE / Eq / Distinct.
    if (name == smtlib::NOT || name == smtlib::AND || name == smtlib::OR ||
        name == smtlib::IMPLIES || name == smtlib::XOR) {
        return rewrite_bool_app(app);
    }
    if (name == smtlib::ITE && ps.size() == 3) {
        return rewrite_ite(ps[0], ps[1], ps[2]);
    }
    if (name == smtlib::EQUALS) {
        if (ps.size() == 2) return rewrite_eq(ps[0], ps[1]);
        if (ps.size() > 2) {
            std::vector<Term*> eqs;
            eqs.reserve(ps.size() - 1);
            for (size_t i = 0; i + 1 < ps.size(); ++i) {
                Term* eq = rewrite_eq(ps[i], ps[i + 1]);
                if (eq == th_.false_term()) return th_.false_term();
                if (eq != th_.true_term()) eqs.push_back(eq);
            }
            if (eqs.empty()) return th_.true_term();
            if (eqs.size() == 1) return eqs[0];
            return rewrite_head(th_.mk_and(eqs));
        }
        return app;
    }
    if (name == smtlib::DISTINCT) {
        return rewrite_distinct(ps);
    }

    // 3. FloatingPoint (both BASIC and EXTENDED preserve partiality).
    if (fp::is_fp_operator_name(name)) {
        if (Term* r = fp::rewrite_fp_app(th_, fn, ps)) return r;
        return app;
    }

    // 4. Arithmetic (Int / Real).
    if (is_arith_op_name(name)) {
        return rewrite_arith_app(app);
    }

    // 5. BitVectors.
    if (is_bv_op_name(name)) {
        if (level_ == RewriteLevel::EXTENDED) {
            return bv_rewriter_.rewrite(app);
        }
        return rewrite_bv_basic(app);
    }

    // 6. Arrays.
    if (name == smtlib::SELECT || name == smtlib::STORE) {
        if (level_ == RewriteLevel::EXTENDED) {
            return bv_rewriter_.rewrite(app);
        }
        return rewrite_array_basic(app);
    }

    // 7. Strings & RegLan.
    if (strings::StringState::is_string_or_regex_op_name(name)) {
        if (level_ == RewriteLevel::EXTENDED) {
            return str_rewriter_.rewrite_head(app);
        }
        return rewrite_string_basic(app);
    }

    // 8. FiniteFields.
    if (is_ff_op_name(name)) {
        return rewrite_ff_app(app);
    }

    return app;
}

Term* SygusRewriter::rewrite_bool_app(ApplicationTerm* app) {
    std::string_view name = app->function()->name();
    auto ps = app->parameters();

    if (name == smtlib::NOT && ps.size() == 1) {
        Term* a = ps[0];
        if (a == th_.true_term()) return th_.false_term();
        if (a == th_.false_term()) return th_.true_term();
        Term* inner = nullptr;
        if (is_unary_not(a, inner)) return inner;

        if (level_ == RewriteLevel::EXTENDED && a->is_application() && a->as_app()->function()->is_intern()) {
            auto* ia = a->as_app();
            std::string_view iname = ia->function()->name();
            auto ips = ia->parameters();
            // Negated arithmetic comparisons -> canonical flipped comparison.
            if (ips.size() == 2 && ips[0]->sort()->real_sort()->is_numeric_sort()) {
                if (iname == smtlib::LT) return rewrite_arith_cmp(smtlib::GEQ, ips[0], ips[1]);
                if (iname == smtlib::LEQ) return rewrite_arith_cmp(smtlib::GT, ips[0], ips[1]);
                if (iname == smtlib::GT) return rewrite_arith_cmp(smtlib::LEQ, ips[0], ips[1]);
                if (iname == smtlib::GEQ) return rewrite_arith_cmp(smtlib::LT, ips[0], ips[1]);
            }
            // 1-bit BV disequality normalization: (not (= x #b0)) -> (= x #b1).
            if (iname == smtlib::EQUALS && ips.size() == 2 &&
                ips[0]->sort()->real_sort()->is_bitvec_sort() &&
                ips[0]->sort()->real_sort()->bitvec_width() == 1) {
                if (ips[1]->is_constant() && !ips[0]->is_constant()) {
                    Term* flipped = th_.bitvec_const(BigInt(1) - ips[1]->as_const()->as_bigint(), 1);
                    return rewrite_eq(ips[0], flipped);
                }
                if (ips[0]->is_constant() && !ips[1]->is_constant()) {
                    Term* flipped = th_.bitvec_const(BigInt(1) - ips[0]->as_const()->as_bigint(), 1);
                    return rewrite_eq(ips[1], flipped);
                }
            }
        }
        return app;
    }

    if (name == smtlib::AND || name == smtlib::OR) {
        const bool is_and = (name == smtlib::AND);
        Term* absorb = is_and ? th_.false_term() : th_.true_term();
        Term* ident = is_and ? th_.true_term() : th_.false_term();

        std::vector<Term*> flat;
        flat.reserve(ps.size());
        std::vector<Term*> stk;
        for (size_t i = ps.size(); i-- > 0;) stk.push_back(ps[i]);

        std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen;
        while (!stk.empty()) {
            Term* x = stk.back();
            stk.pop_back();
            if (x == absorb) return absorb;
            if (x == ident) continue;
            if (x->is_application() && x->as_app()->function()->is_intern() &&
                x->as_app()->function()->name() == name) {
                auto xps = x->as_app()->parameters();
                for (size_t i = xps.size(); i-- > 0;) stk.push_back(xps[i]);
                continue;
            }
            if (seen.insert(x).second) flat.push_back(x);
        }

        // Complementary literal detection: (and x (not x)) -> false, (or x (not x)) -> true.
        for (Term* x : flat) {
            Term* inner = nullptr;
            if (is_unary_not(x, inner) && seen.count(inner)) return absorb;
        }

        if (flat.empty()) return ident;
        if (flat.size() == 1) return flat[0];
        if (level_ == RewriteLevel::EXTENDED) {
            std::sort(flat.begin(), flat.end(),
                      [](const Term* a, const Term* b) { return a->id() < b->id(); });
        }
        return is_and ? th_.mk_and(flat) : th_.mk_or(flat);
    }

    if (name == smtlib::IMPLIES && ps.size() >= 2) {
        Term* acc = ps.back();
        for (size_t i = ps.size() - 1; i-- > 0;) {
            Term* a = ps[i];
            if (a == th_.false_term() || acc == th_.true_term() || a == acc) {
                acc = th_.true_term();
            } else if (a == th_.true_term()) {
                // acc unchanged
            } else if (acc == th_.false_term()) {
                acc = rewrite_head(th_.mk_not(a));
            } else if (is_not_of(a, acc)) {
                // (=> (not b) b) -> b, (=> a (not a)) -> (not a)
                // In both cases the result equals `acc`.
            } else if (level_ == RewriteLevel::EXTENDED) {
                Term* na = rewrite_head(th_.mk_not(a));
                acc = rewrite_head(th_.mk_or(na, acc));
            } else {
                acc = th_.mk_implies(a, acc);
            }
        }
        return acc;
    }

    if (name == smtlib::XOR && ps.size() >= 2) {
        bool flip = false;
        std::unordered_set<Term*, TermPtrHash, TermPtrEq> odd;
        std::vector<Term*> order;
        std::vector<Term*> stk;
        for (size_t i = ps.size(); i-- > 0;) stk.push_back(ps[i]);
        while (!stk.empty()) {
            Term* p = stk.back();
            stk.pop_back();
            if (p == th_.true_term()) { flip = !flip; continue; }
            if (p == th_.false_term()) continue;
            if (p->is_application() && p->as_app()->function()->is_intern() &&
                p->as_app()->function()->name() == smtlib::XOR) {
                auto xps = p->as_app()->parameters();
                for (size_t i = xps.size(); i-- > 0;) stk.push_back(xps[i]);
                continue;
            }
            Term* inner = nullptr;
            if (is_unary_not(p, inner)) {
                flip = !flip;
                p = inner;
            }
            if (!odd.erase(p)) {
                odd.insert(p);
                order.push_back(p);
            }
        }
        std::vector<Term*> rem;
        rem.reserve(odd.size());
        for (Term* p : order) {
            if (odd.erase(p)) rem.push_back(p);
        }
        if (rem.empty()) return flip ? th_.true_term() : th_.false_term();
        if (level_ == RewriteLevel::EXTENDED) {
            std::sort(rem.begin(), rem.end(),
                      [](const Term* a, const Term* b) { return a->id() < b->id(); });
        }
        if (rem.size() == 1) return flip ? rewrite_head(th_.mk_not(rem[0])) : rem[0];
        Term* acc = rem[0];
        for (size_t i = 1; i < rem.size(); ++i) acc = th_.mk_xor(acc, rem[i]);
        return flip ? rewrite_head(th_.mk_not(acc)) : acc;
    }

    return app;
}

Term* SygusRewriter::rewrite_ite(Term* c, Term* t, Term* e) {
    if (c == th_.true_term()) return t;
    if (c == th_.false_term()) return e;
    if (t == e) return t;

    Term* nc = nullptr;
    if (is_unary_not(c, nc)) {
        return rewrite_ite(nc, e, t);
    }

    if (t->sort()->real_sort()->is_bool_sort()) {
        if (t == th_.true_term() && e == th_.false_term()) return c;
        if (t == th_.false_term() && e == th_.true_term()) return rewrite_head(th_.mk_not(c));
        if (t == th_.true_term() || t == c) return rewrite_head(th_.mk_or(c, e));
        if (e == th_.false_term() || e == c) return rewrite_head(th_.mk_and(c, t));
        if (t == th_.false_term()) return rewrite_head(th_.mk_and(rewrite_head(th_.mk_not(c)), e));
        if (e == th_.true_term()) return rewrite_head(th_.mk_or(rewrite_head(th_.mk_not(c)), t));
    }

    if (level_ == RewriteLevel::EXTENDED) {
        // Redundant nested ITE on the same condition.
        if (t->is_application() && t->as_app()->function()->is_intern() &&
            t->as_app()->function()->name() == smtlib::ITE && t->as_app()->num_params() == 3 &&
            t->as_app()->param(0) == c) {
            return rewrite_ite(c, t->as_app()->param(1), e);
        }
        if (e->is_application() && e->as_app()->function()->is_intern() &&
            e->as_app()->function()->name() == smtlib::ITE && e->as_app()->num_params() == 3 &&
            e->as_app()->param(0) == c) {
            return rewrite_ite(c, t, e->as_app()->param(2));
        }
    }

    return th_.mk_ite(c, t, e);
}

Term* SygusRewriter::rewrite_eq(Term* a, Term* b) {
    if (a == b) return th_.true_term();
    Sort* sa = a->sort()->real_sort();
    Sort* sb = b->sort()->real_sort();

    // Bool equality.
    if (sa->is_bool_sort()) {
        if (a == th_.true_term()) return b;
        if (b == th_.true_term()) return a;
        if (a == th_.false_term()) return rewrite_head(th_.mk_not(b));
        if (b == th_.false_term()) return rewrite_head(th_.mk_not(a));
        if (is_not_of(a, b)) return th_.false_term();
        Term *na = nullptr, *nb = nullptr;
        if (is_unary_not(a, na) && is_unary_not(b, nb)) return rewrite_eq(na, nb);
        if (a->id() > b->id()) std::swap(a, b);
        return th_.mk_eq(a, b);
    }

    // FloatingPoint / RoundingMode equality.
    if (sa->is_fp_sort() || sa->is_rm_sort()) {
        if (Term* fp_r = fp::rewrite_fp_eq(th_, a, b)) return fp_r;
        if (a->id() > b->id()) std::swap(a, b);
        return th_.mk_eq(a, b);
    }

    // Numeric equality (Int / Real).
    if (sa->is_numeric_sort() && sb->is_numeric_sort()) {
        return rewrite_arith_eq(a, b);
    }

    // BitVec equality.
    if (sa->is_bitvec_sort()) {
        if (a->is_constant() && b->is_constant()) {
            return (a->as_const()->as_bigint() == b->as_const()->as_bigint())
                       ? th_.true_term() : th_.false_term();
        }
        if (level_ == RewriteLevel::EXTENDED) {
            return bv_rewriter_.rewrite(th_.mk_eq(a, b));
        }
        if (a->id() > b->id()) std::swap(a, b);
        return th_.mk_eq(a, b);
    }

    // String / RegLan equality.
    if (sa->is_string_sort() || sa->is_reglan_sort()) {
        if (a->is_constant() && b->is_constant() && a->as_const()->is_string() && b->as_const()->is_string()) {
            return (a->as_const()->raw_string() == b->as_const()->raw_string())
                       ? th_.true_term() : th_.false_term();
        }
        if (level_ == RewriteLevel::EXTENDED) {
            Term* r = str_rewriter_.rewrite_head(th_.mk_eq(a, b));
            if (r->is_application() && r->as_app()->function()->name() == smtlib::EQUALS &&
                r->as_app()->num_params() == 2 && r->as_app()->param(0)->id() > r->as_app()->param(1)->id()) {
                return th_.mk_eq(r->as_app()->param(1), r->as_app()->param(0));
            }
            return r;
        }
        if (a->id() > b->id()) std::swap(a, b);
        return th_.mk_eq(a, b);
    }

    // FiniteField equality.
    if (sa->is_finite_field_sort()) {
        if (a->is_constant() && b->is_constant()) {
            return (a->as_const()->as_bigint() == b->as_const()->as_bigint())
                       ? th_.true_term() : th_.false_term();
        }
        if (a->id() > b->id()) std::swap(a, b);
        return th_.mk_eq(a, b);
    }

    // Datatype constructor clash & injectivity.
    if (is_dt_constructor_app(a) && is_dt_constructor_app(b)) {
        auto* ca = a->as_app();
        auto* cb = b->as_app();
        if (ca->function()->name() != cb->function()->name()) {
            return th_.false_term();
        }
        if (level_ == RewriteLevel::EXTENDED && ca->num_params() == cb->num_params()) {
            std::vector<Term*> eqs;
            eqs.reserve(ca->num_params());
            for (uint32_t i = 0; i < ca->num_params(); ++i) {
                Term* sub_eq = rewrite_eq(ca->param(i), cb->param(i));
                if (sub_eq == th_.false_term()) return th_.false_term();
                if (sub_eq != th_.true_term()) eqs.push_back(sub_eq);
            }
            if (eqs.empty()) return th_.true_term();
            if (eqs.size() == 1) return eqs[0];
            return rewrite_head(th_.mk_and(eqs));
        }
    }

    // Model value distinctness: distinct @k model values of the same sort are distinct.
    if (a->is_application() && b->is_application() &&
        a->as_app()->function()->is_model_value() && b->as_app()->function()->is_model_value()) {
        return th_.false_term();
    }

    if (a->id() > b->id()) std::swap(a, b);
    return th_.mk_eq(a, b);
}

Term* SygusRewriter::rewrite_distinct(std::span<Term* const> ps) {
    if (ps.size() < 2) return th_.true_term();
    if (ps.size() == 2) {
        Term* eq = rewrite_eq(ps[0], ps[1]);
        if (eq == th_.true_term()) return th_.false_term();
        if (eq == th_.false_term()) return th_.true_term();
        if (level_ == RewriteLevel::EXTENDED) {
            return rewrite_head(th_.mk_not(eq));
        }
        Term* a = ps[0];
        Term* b = ps[1];
        if (a->id() > b->id()) std::swap(a, b);
        Term* pair[2] = {a, b};
        return th_.mk_distinct(pair);
    }

    // Check pairwise syntactic duplicates and all-distinct concrete values.
    std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen;
    bool all_concrete = true;
    for (Term* p : ps) {
        if (!seen.insert(p).second) return th_.false_term();
        if (!is_concrete_constant_value(p)) all_concrete = false;
    }
    if (all_concrete) return th_.true_term();

    std::vector<Term*> sorted(ps.begin(), ps.end());
    if (level_ == RewriteLevel::EXTENDED) {
        std::sort(sorted.begin(), sorted.end(),
                  [](const Term* a, const Term* b) { return a->id() < b->id(); });
    }
    return th_.mk_distinct(sorted);
}

Term* SygusRewriter::rewrite_arith_eq(Term* a, Term* b) {
    if (a == b) return th_.true_term();
    Rational ra, rb;
    if (extract_rational_const(a, ra) && extract_rational_const(b, rb)) {
        return (ra == rb) ? th_.true_term() : th_.false_term();
    }
    if (level_ == RewriteLevel::BASIC) {
        if (a->id() > b->id()) std::swap(a, b);
        return th_.mk_eq(a, b);
    }

    Sort* s = (a->sort()->real_sort()->is_real_sort() || b->sort()->real_sort()->is_real_sort())
                  ? th_.real_sort()
                  : th_.int_sort();
    SMTAffineTerm diff = extract_affine(th_, a, s);
    diff.add(Rational::mone(), extract_affine(th_, b, s));

    if (diff.is_constant()) {
        return diff.constant().is_zero() ? th_.true_term() : th_.false_term();
    }

    // Clear denominators and divide by gcd of summand coefficients.
    diff.normalize_to_int();
    Rational g = diff.gcd_coeffs();
    if (!g.is_zero() && !g.is_one()) {
        if (s->is_int_sort()) {
            // Check divisibility of constant by gcd of integer coefficients.
            BigInt gb = g.numerator().abs();
            if (!BigInt::smt_mod(diff.constant().numerator(), gb).is_zero()) {
                return th_.false_term();
            }
        }
        diff.mul(g.inverse());
    }

    // Sort summands by Term::id() and orient leading coefficient > 0.
    std::vector<std::pair<Term*, Rational>> items;
    items.reserve(diff.num_summands());
    for (const auto& e : diff.summands()) items.emplace_back(e.key, e.value);
    std::sort(items.begin(), items.end(),
              [](const auto& x, const auto& y) { return x.first->id() < y.first->id(); });
    if (items[0].second.is_negative()) {
        diff.negate();
        for (auto& it : items) it.second = it.second.negate();
    }

    // Clean canonical forms:
    //  - `1*x + c = 0` -> `(= x -c)`
    //  - `1*x - 1*y = 0` -> `(= x y)` (ordered by id)
    //  - general: `(= affine_without_const -const)`
    if (items.size() == 1 && items[0].second.is_one()) {
        Term* lhs = items[0].first;
        if (s->is_real_sort() && lhs->sort()->real_sort()->is_int_sort()) lhs = th_.promote_to_real(lhs);
        Term* rhs = mk_canonical_num(th_, diff.constant().negate(), s);
        return th_.mk_eq(lhs, rhs);
    }
    if (items.size() == 2 && diff.constant().is_zero() &&
        items[0].second.is_one() && items[1].second.is_mone()) {
        Term* t0 = items[0].first;
        Term* t1 = items[1].first;
        if (s->is_real_sort()) {
            if (t0->sort()->real_sort()->is_int_sort()) t0 = th_.promote_to_real(t0);
            if (t1->sort()->real_sort()->is_int_sort()) t1 = th_.promote_to_real(t1);
        }
        if (t0->id() > t1->id()) std::swap(t0, t1);
        return th_.mk_eq(t0, t1);
    }

    Rational rhs_val = diff.constant().negate();
    diff.set_constant(Rational::zero());
    Term* lhs = affine_to_canonical_term(th_, diff, s);
    Term* rhs = mk_canonical_num(th_, rhs_val, s);
    return th_.mk_eq(lhs, rhs);
}

Term* SygusRewriter::rewrite_arith_cmp(std::string_view op, Term* a, Term* b) {
    if (a == b) {
        return (op == smtlib::LEQ || op == smtlib::GEQ) ? th_.true_term() : th_.false_term();
    }
    Rational ra, rb;
    if (extract_rational_const(a, ra) && extract_rational_const(b, rb)) {
        bool r = false;
        if (op == smtlib::LEQ) r = (ra <= rb);
        else if (op == smtlib::LT) r = (ra < rb);
        else if (op == smtlib::GEQ) r = (ra >= rb);
        else r = (ra > rb);
        return r ? th_.true_term() : th_.false_term();
    }

    Sort* s = (a->sort()->real_sort()->is_real_sort() || b->sort()->real_sort()->is_real_sort())
                  ? th_.real_sort()
                  : th_.int_sort();

    if (level_ == RewriteLevel::BASIC) {
        Sort* s2[2] = {s, s};
        Term* pa = (s->is_real_sort() && a->sort()->real_sort()->is_int_sort()) ? th_.promote_to_real(a) : a;
        Term* pb = (s->is_real_sort() && b->sort()->real_sort()->is_int_sort()) ? th_.promote_to_real(b) : b;
        return th_.term(th_.get_function(op, s2), pa, pb);
    }

    // EXTENDED: canonicalize all inequalities to `diff <= 0` (for Int, `<` becomes `<= -1`)
    // or `diff < 0` / `diff <= 0` (for Real).
    bool strict = (op == smtlib::LT || op == smtlib::GT);
    bool flip = (op == smtlib::GEQ || op == smtlib::GT);

    SMTAffineTerm diff = flip ? extract_affine(th_, b, s) : extract_affine(th_, a, s);
    diff.add(Rational::mone(), flip ? extract_affine(th_, a, s) : extract_affine(th_, b, s));

    if (s->is_int_sort() && strict) {
        diff.add(Rational::one());
        strict = false;
    }

    if (diff.is_constant()) {
        bool holds = strict ? diff.constant().is_negative() : (diff.constant() <= Rational::zero());
        return holds ? th_.true_term() : th_.false_term();
    }

    // Scale by positive LCM of denominators so all summand coefficients are integers.
    diff.normalize_to_int();
    Rational g = diff.gcd_coeffs();
    if (!g.is_zero() && !g.is_one()) {
        if (s->is_int_sort()) {
            // g * S + c <= 0  <=>  S + ceil(c / g) <= 0  (for positive integer g)
            BigInt gb = g.numerator().abs();
            BigInt new_c = int_ceil_div_pos(diff.constant().numerator(), gb);
            diff.set_constant(Rational::zero());
            diff.mul(Rational::value_of(gb).inverse());
            diff.set_constant(Rational::value_of(new_c));
        } else {
            diff.mul(g.abs().inverse());
        }
    }

    Rational rhs_val = diff.constant().negate();
    diff.set_constant(Rational::zero());
    Term* lhs = affine_to_canonical_term(th_, diff, s);
    Term* rhs = mk_canonical_num(th_, rhs_val, s);
    Sort* s2[2] = {s, s};
    std::string_view canon_op = strict ? smtlib::LT : smtlib::LEQ;
    return th_.term(th_.get_function(canon_op, s2), lhs, rhs);
}

Term* SygusRewriter::rewrite_arith_app(ApplicationTerm* app) {
    FunctionSymbol* fn = app->function();
    std::string_view name = fn->name();
    auto ps = app->parameters();
    Sort* ret_s = app->sort()->real_sort();

    // Comparisons (chainable).
    if (name == smtlib::LT || name == smtlib::LEQ || name == smtlib::GT || name == smtlib::GEQ) {
        if (ps.size() == 2) return rewrite_arith_cmp(name, ps[0], ps[1]);
        if (ps.size() > 2) {
            std::vector<Term*> parts;
            parts.reserve(ps.size() - 1);
            for (size_t i = 0; i + 1 < ps.size(); ++i) {
                Term* c = rewrite_arith_cmp(name, ps[i], ps[i + 1]);
                if (c == th_.false_term()) return th_.false_term();
                if (c != th_.true_term()) parts.push_back(c);
            }
            if (parts.empty()) return th_.true_term();
            if (parts.size() == 1) return parts[0];
            return rewrite_head(th_.mk_and(parts));
        }
        return app;
    }

    // Linear affine normalization (+, -, *, /).
    if (name == smtlib::PLUS || name == smtlib::MINUS || name == smtlib::MUL || name == smtlib::DIVIDE) {
        if (level_ == RewriteLevel::BASIC) {
            // BASIC: constant folding + trivial identities.
            if (name == smtlib::MINUS && ps.size() == 1) {
                Rational r;
                if (extract_rational_const(ps[0], r)) return mk_canonical_num(th_, -r, ret_s);
                if (ps[0]->is_application() && ps[0]->as_app()->function()->is_intern() &&
                    ps[0]->as_app()->function()->name() == smtlib::MINUS &&
                    ps[0]->as_app()->num_params() == 1) {
                    return ps[0]->as_app()->param(0);
                }
                return app;
            }
            if (name == smtlib::MINUS && ps.size() == 2) {
                if (ps[0] == ps[1]) return mk_canonical_num(th_, Rational::zero(), ret_s);
                Rational r0, r1;
                if (extract_rational_const(ps[1], r1) && r1.is_zero()) return ps[0];
                if (extract_rational_const(ps[0], r0) && extract_rational_const(ps[1], r1)) {
                    return mk_canonical_num(th_, r0 - r1, ret_s);
                }
                return app;
            }
            if (name == smtlib::PLUS) {
                Rational acc = Rational::zero();
                std::vector<Term*> rem;
                for (Term* p : ps) {
                    Rational r;
                    if (extract_rational_const(p, r)) acc = acc + r;
                    else rem.push_back(p);
                }
                if (rem.empty()) return mk_canonical_num(th_, acc, ret_s);
                if (!acc.is_zero()) rem.push_back(mk_canonical_num(th_, acc, ret_s));
                if (rem.size() == 1) return rem[0];
                return th_.term(fn, rem);
            }
            if (name == smtlib::MUL) {
                Rational acc = Rational::one();
                std::vector<Term*> rem;
                for (Term* p : ps) {
                    Rational r;
                    if (extract_rational_const(p, r)) acc = acc * r;
                    else rem.push_back(p);
                }
                if (acc.is_zero()) return mk_canonical_num(th_, Rational::zero(), ret_s);
                if (rem.empty()) return mk_canonical_num(th_, acc, ret_s);
                if (!acc.is_one()) rem.insert(rem.begin(), mk_canonical_num(th_, acc, ret_s));
                if (rem.size() == 1) return rem[0];
                return th_.term(fn, rem);
            }
            if (name == smtlib::DIVIDE && ps.size() == 2) {
                Rational r0, r1;
                if (extract_rational_const(ps[1], r1) && !r1.is_zero()) {
                    if (r1.is_one()) return ps[0];
                    if (extract_rational_const(ps[0], r0)) {
                        return mk_canonical_num(th_, r0 / r1, ret_s);
                    }
                }
                return app;
            }
        }
        // EXTENDED: full SMTAffineTerm normalization.
        SMTAffineTerm aff = extract_affine(th_, app, ret_s);
        return affine_to_canonical_term(th_, aff, ret_s);
    }

    // abs
    if (name == smtlib::ABS && ps.size() == 1) {
        Rational r;
        if (extract_rational_const(ps[0], r)) return mk_canonical_num(th_, r.abs(), ret_s);
        if (ps[0]->is_application() && ps[0]->as_app()->function()->is_intern()) {
            auto* ia = ps[0]->as_app();
            if (ia->function()->name() == smtlib::ABS && ia->num_params() == 1) return ps[0];
            if (ia->function()->name() == smtlib::MINUS && ia->num_params() == 1) {
                return th_.term(fn, ia->param(0));
            }
        }
        return app;
    }

    // Euclidean div and mod (strictly preserve div-by-0 partiality!).
    if ((name == smtlib::DIV || name == smtlib::MOD) && ps.size() == 2 && ret_s->is_int_sort()) {
        Rational r0, r1;
        bool c0 = extract_rational_const(ps[0], r0) && r0.is_integral();
        bool c1 = extract_rational_const(ps[1], r1) && r1.is_integral();
        if (c1 && !r1.is_zero()) {
            BigInt b = r1.numerator();
            if (c0) {
                BigInt a = r0.numerator();
                BigInt res = (name == smtlib::DIV) ? BigInt::smt_div(a, b) : BigInt::smt_mod(a, b);
                return th_.numeral(res, ret_s);
            }
            if (b.is_one()) {
                return (name == smtlib::DIV) ? ps[0] : th_.numeral(0, ret_s);
            }
            if (b == BigInt::mone()) {
                if (name == smtlib::MOD) return th_.numeral(0, ret_s);
                Sort* i1[1] = {ret_s};
                return rewrite_head(th_.term(th_.get_function(smtlib::MINUS, i1), ps[0]));
            }
        }
        return app;
    }

    // ((_ divisible n) x)
    if (name == smtlib::DIVISIBLE && ps.size() == 1 && fn->indices().size() == 1) {
        BigInt n(fn->indices()[0]);
        if (n.is_one()) return th_.true_term();
        Rational rx;
        if (extract_rational_const(ps[0], rx) && rx.is_integral()) {
            BigInt x = rx.numerator();
            bool ok = n.is_zero() ? x.is_zero() : BigInt::smt_mod(x, n).is_zero();
            return ok ? th_.true_term() : th_.false_term();
        }
        return app;
    }

    // to_real / to_int / is_int
    if (name == smtlib::TO_REAL && ps.size() == 1) {
        Rational r;
        if (extract_rational_const(ps[0], r)) return th_.constant(r, th_.real_sort());
        return app;
    }
    if (name == smtlib::TO_INT && ps.size() == 1) {
        Rational r;
        if (extract_rational_const(ps[0], r)) return th_.numeral(r.floor().numerator(), th_.int_sort());
        if (ps[0]->is_application() && ps[0]->as_app()->function()->is_intern() &&
            ps[0]->as_app()->function()->name() == smtlib::TO_REAL &&
            ps[0]->as_app()->num_params() == 1) {
            return ps[0]->as_app()->param(0);
        }
        return app;
    }
    if (name == smtlib::IS_INT && ps.size() == 1) {
        Rational r;
        if (extract_rational_const(ps[0], r)) {
            return r.is_integral() ? th_.true_term() : th_.false_term();
        }
        if (ps[0]->is_application() && ps[0]->as_app()->function()->is_intern() &&
            ps[0]->as_app()->function()->name() == smtlib::TO_REAL) {
            return th_.true_term();
        }
        return app;
    }

    return app;
}

Term* SygusRewriter::rewrite_bv_basic(ApplicationTerm* app) {
    // Ground constant folding via ModelBuilder::eval_bv_app.
    bool all_const = true;
    for (Term* p : app->parameters()) {
        if (!p->is_constant()) { all_const = false; break; }
    }
    if (all_const) {
        if (Term* folded = ModelBuilder::eval_bv_app(th_, app, [](Term* p) { return p; })) {
            return folded;
        }
    }

    std::string_view name = app->function()->name();
    auto ps = app->parameters();
    Sort* rs = app->sort()->real_sort();
    if (!rs->is_bitvec_sort()) return app;
    uint32_t w = rs->bitvec_width();

    auto is_bv_c = [](const Term* t, uint64_t val) {
        return t->is_constant() && t->as_const()->is_bitvec() &&
               t->as_const()->as_bigint() == BigInt(val);
    };

    if (name == smtlib::BVNOT && ps.size() == 1 && ps[0]->is_application() &&
        ps[0]->as_app()->function()->is_intern() &&
        ps[0]->as_app()->function()->name() == smtlib::BVNOT && ps[0]->as_app()->num_params() == 1) {
        return ps[0]->as_app()->param(0);
    }
    if (name == smtlib::BVNEG && ps.size() == 1 && ps[0]->is_application() &&
        ps[0]->as_app()->function()->is_intern() &&
        ps[0]->as_app()->function()->name() == smtlib::BVNEG && ps[0]->as_app()->num_params() == 1) {
        return ps[0]->as_app()->param(0);
    }
    if (ps.size() == 2) {
        if (name == smtlib::BVADD) {
            if (is_bv_c(ps[0], 0)) return ps[1];
            if (is_bv_c(ps[1], 0)) return ps[0];
        } else if (name == smtlib::BVSUB) {
            if (ps[0] == ps[1]) return th_.bitvec_const(BigInt(0), w);
            if (is_bv_c(ps[1], 0)) return ps[0];
        } else if (name == smtlib::BVMUL) {
            if (is_bv_c(ps[0], 0) || is_bv_c(ps[1], 0)) return th_.bitvec_const(BigInt(0), w);
            if (is_bv_c(ps[0], 1)) return ps[1];
            if (is_bv_c(ps[1], 1)) return ps[0];
        } else if (name == smtlib::BVAND) {
            if (is_bv_c(ps[0], 0) || is_bv_c(ps[1], 0)) return th_.bitvec_const(BigInt(0), w);
            if (ps[0] == ps[1]) return ps[0];
        } else if (name == smtlib::BVOR) {
            if (is_bv_c(ps[0], 0)) return ps[1];
            if (is_bv_c(ps[1], 0)) return ps[0];
            if (ps[0] == ps[1]) return ps[0];
        } else if (name == smtlib::BVXOR) {
            if (is_bv_c(ps[0], 0)) return ps[1];
            if (is_bv_c(ps[1], 0)) return ps[0];
            if (ps[0] == ps[1]) return th_.bitvec_const(BigInt(0), w);
        }
    }
    return app;
}

Term* SygusRewriter::rewrite_array_basic(ApplicationTerm* app) {
    std::string_view name = app->function()->name();
    auto ps = app->parameters();
    if (name == smtlib::SELECT && ps.size() == 2 && ps[0]->is_application()) {
        auto* arr_app = ps[0]->as_app();
        std::string_view afn = arr_app->function()->name();
        if (afn == smtlib::CONST_SYM && arr_app->num_params() == 1) {
            return arr_app->param(0);
        }
        if (afn == smtlib::STORE && arr_app->num_params() == 3) {
            if (arr_app->param(1) == ps[1]) return arr_app->param(2);
            Term* idx_eq = rewrite_eq(arr_app->param(1), ps[1]);
            if (idx_eq == th_.true_term()) return arr_app->param(2);
            if (idx_eq == th_.false_term()) {
                return th_.term(app->function(), arr_app->param(0), ps[1]);
            }
        }
    }
    if (name == smtlib::STORE && ps.size() == 3) {
        if (ps[0]->is_application() && ps[0]->as_app()->function()->is_intern() &&
            ps[0]->as_app()->function()->name() == smtlib::STORE &&
            ps[0]->as_app()->num_params() == 3 &&
            ps[0]->as_app()->param(1) == ps[1]) {
            return th_.term(app->function(), ps[0]->as_app()->param(0), ps[1], ps[2]);
        }
        if (ps[2]->is_application() && ps[2]->as_app()->function()->is_intern() &&
            ps[2]->as_app()->function()->name() == smtlib::SELECT &&
            ps[2]->as_app()->num_params() == 2 &&
            ps[2]->as_app()->param(0) == ps[0] && ps[2]->as_app()->param(1) == ps[1]) {
            return ps[0];
        }
    }
    return app;
}

Term* SygusRewriter::rewrite_string_basic(ApplicationTerm* app) {
    Term* norm = str_rewriter_.normalize_legacy_alias(app);
    if (!norm->is_application()) return norm;
    app = norm->as_app();

    if (Term* folded = str_rewriter_.eval_ground(app)) {
        return folded;
    }

    std::string_view op = app->function()->name();
    auto ps = app->parameters();
    if (op == smtlib::STR_CONCAT && ps.size() >= 2) {
        std::vector<Term*> non_empty;
        non_empty.reserve(ps.size());
        for (Term* p : ps) {
            if (!strings::StringRewriter::is_empty_string(p)) non_empty.push_back(p);
        }
        if (non_empty.empty()) return th_.string_lit("");
        if (non_empty.size() == 1) return non_empty[0];
        if (non_empty.size() != ps.size()) return th_.term(app->function(), non_empty);
    }
    return app;
}

Term* SygusRewriter::rewrite_ff_app(ApplicationTerm* app) {
    bool all_const = true;
    for (Term* p : app->parameters()) {
        if (!p->is_constant()) { all_const = false; break; }
    }
    if (all_const) {
        if (Term* folded = ModelBuilder::eval_ff_app(th_, app, [](Term* p) { return p; })) {
            return folded;
        }
    }

    std::string_view name = app->function()->name();
    auto ps = app->parameters();
    Sort* rs = app->sort()->real_sort();
    if (!rs->is_finite_field_sort()) return app;
    const BigInt p = rs->ff_order();

    auto is_ff_c = [](const Term* t, uint64_t val) {
        return t->is_constant() && t->as_const()->is_finite_field() &&
               t->as_const()->as_bigint() == BigInt(val);
    };

    if (name == smtlib::FF_NEG && ps.size() == 1 && ps[0]->is_application() &&
        ps[0]->as_app()->function()->is_intern() &&
        ps[0]->as_app()->function()->name() == smtlib::FF_NEG && ps[0]->as_app()->num_params() == 1) {
        return ps[0]->as_app()->param(0);
    }
    if (name == smtlib::FF_SUB && ps.size() == 2) {
        if (ps[0] == ps[1]) return th_.ff_const(BigInt::zero(), p);
        if (is_ff_c(ps[1], 0)) return ps[0];
    }
    if (name == smtlib::FF_ADD && ps.size() >= 2) {
        BigInt csum = BigInt::zero();
        std::vector<Term*> rem;
        for (Term* arg : ps) {
            if (arg->is_constant() && arg->as_const()->is_finite_field()) {
                csum = BigInt::smt_mod(csum + arg->as_const()->as_bigint(), p);
            } else {
                rem.push_back(arg);
            }
        }
        if (rem.empty()) return th_.ff_const(csum, p);
        if (level_ == RewriteLevel::EXTENDED) {
            std::sort(rem.begin(), rem.end(),
                      [](const Term* a, const Term* b) { return a->id() < b->id(); });
        }
        if (!csum.is_zero()) rem.push_back(th_.ff_const(csum, p));
        if (rem.size() == 1) return rem[0];
        return th_.term(app->function(), rem);
    }
    if (name == smtlib::FF_MUL && ps.size() >= 2) {
        BigInt cprod = BigInt::one();
        std::vector<Term*> rem;
        for (Term* arg : ps) {
            if (arg->is_constant() && arg->as_const()->is_finite_field()) {
                cprod = BigInt::smt_mod(cprod * arg->as_const()->as_bigint(), p);
            } else {
                rem.push_back(arg);
            }
        }
        if (cprod.is_zero()) return th_.ff_const(BigInt::zero(), p);
        if (rem.empty()) return th_.ff_const(cprod, p);
        if (level_ == RewriteLevel::EXTENDED) {
            std::sort(rem.begin(), rem.end(),
                      [](const Term* a, const Term* b) { return a->id() < b->id(); });
        }
        if (!cprod.is_one()) rem.insert(rem.begin(), th_.ff_const(cprod, p));
        if (rem.size() == 1) return rem[0];
        return th_.term(app->function(), rem);
    }
    return app;
}

Term* SygusRewriter::rewrite_dt_app(ApplicationTerm* app) {
    FunctionSymbol* fn = app->function();
    auto ps = app->parameters();

    // (sel_k (ctor a_0 ... a_k ...)) -> a_k
    if (fn->is_selector() && ps.size() == 1 && is_dt_constructor_app(ps[0])) {
        Sort* dt_sort = ps[0]->sort()->real_sort();
        if (dt_sort->is_datatype_sort()) {
            auto* ctor_app = ps[0]->as_app();
            std::string_view cname = ctor_app->function()->name();
            std::string_view sname = fn->name();
            for (const auto& c : dt_sort->symbol()->dt_constructors()) {
                if (c.name == cname) {
                    for (size_t si = 0; si < c.selectors.size() && si < ctor_app->num_params(); ++si) {
                        if (c.selectors[si] == sname) return ctor_app->param(si);
                    }
                }
            }
        }
    }

    // ((_ is C1) (C2 ...)) -> true / false
    if (fn->is_tester() && ps.size() == 1 && is_dt_constructor_app(ps[0]) &&
        fn->indices().size() == 1) {
        return (fn->indices()[0] == ps[0]->as_app()->function()->name())
                   ? th_.true_term() : th_.false_term();
    }

    // Single-constructor datatype (record/tuple) eta-collapse:
    // (C (sel_0 x) ... (sel_{k-1} x)) -> x
    if (level_ == RewriteLevel::EXTENDED && fn->is_constructor() && !ps.empty()) {
        Sort* dt_sort = app->sort()->real_sort();
        if (dt_sort->is_datatype_sort() && dt_sort->symbol()->dt_constructors().size() == 1) {
            const auto& ctor = dt_sort->symbol()->dt_constructors()[0];
            if (ctor.name == fn->name() && ctor.selectors.size() == ps.size()) {
                Term* base = nullptr;
                bool match = true;
                for (size_t i = 0; i < ps.size(); ++i) {
                    if (!ps[i]->is_application() || !ps[i]->as_app()->function()->is_selector() ||
                        ps[i]->as_app()->num_params() != 1 ||
                        ps[i]->as_app()->function()->name() != ctor.selectors[i]) {
                        match = false;
                        break;
                    }
                    Term* arg = ps[i]->as_app()->param(0);
                    if (i == 0) base = arg;
                    else if (base != arg) { match = false; break; }
                }
                if (match && base && base->sort()->equals_sort(dt_sort)) {
                    return base;
                }
            }
        }
    }

    return app;
}

} // namespace helix::sygus

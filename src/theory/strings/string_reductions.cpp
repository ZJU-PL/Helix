#include "theory/strings/string_reductions.hpp"
#include "logic/smtlib_constants.hpp"
#include "theory/strings/string_rewriter.hpp"
#include "theory/strings/unicode_string.hpp"

namespace helix::strings {

StringReductions::StringReductions(Theory& th, SkolemProviderFn skolem_fn)
    : th_(th), skolem_fn_(std::move(skolem_fn)) {}

bool StringReductions::is_reducible_op(std::string_view fn_name) noexcept {
    std::string_view op = StringRewriter::canonical_op_name(fn_name);
    return op == smtlib::STR_SUBSTR || op == smtlib::STR_AT ||
           op == smtlib::STR_CONTAINS || op == smtlib::STR_PREFIXOF ||
           op == smtlib::STR_SUFFIXOF || op == smtlib::STR_INDEXOF ||
           op == smtlib::STR_REPLACE || op == smtlib::STR_REPLACE_ALL ||
           op == smtlib::STR_REPLACE_RE || op == smtlib::STR_REPLACE_RE_ALL ||
           op == smtlib::STR_LT || op == smtlib::STR_LEQ ||
           op == smtlib::STR_TO_CODE || op == smtlib::STR_FROM_CODE ||
           op == smtlib::STR_IS_DIGIT || op == smtlib::STR_TO_INT ||
           op == smtlib::STR_FROM_INT;
}

Term* StringReductions::mk_skolem(std::string_view tag, std::span<Term* const> key_args, Sort* sort) {
    if (skolem_fn_) {
        return skolem_fn_(tag, key_args, sort);
    }
    LocalSkolemKey key{std::string(tag), std::vector<Term*>(key_args.begin(), key_args.end()), sort->real_sort()};
    if (auto it = local_skolems_.find(key); it != local_skolems_.end()) {
        return it->second;
    }
    std::string prefix = "@str_sk_" + std::string(tag);
    FunctionSymbol* fs = th_.get_or_create_fresh_aux_fun(prefix, {}, sort->real_sort());
    Term* sk = th_.term(fs);
    local_skolems_.emplace(std::move(key), sk);
    return sk;
}

Term* StringReductions::mk_empty() const { return th_.string_lit(""); }
Term* StringReductions::mk_int(int64_t v) const {
    if (!th_.int_sort()) {
        (void)mk_len(mk_empty());
    }
    return th_.numeral(v, th_.int_sort());
}

Term* StringReductions::mk_len(Term* s) const {
    Term* p[1] = {s};
    return th_.term(smtlib::STR_LEN, p);
}

Term* StringReductions::mk_concat(std::span<Term* const> parts) const {
    if (parts.empty()) return mk_empty();
    if (parts.size() == 1) return parts[0];
    return th_.term(smtlib::STR_CONCAT, parts);
}

Term* StringReductions::mk_concat(Term* a, Term* b) const {
    Term* p[2] = {a, b};
    return th_.term(smtlib::STR_CONCAT, p);
}

Term* StringReductions::mk_concat(Term* a, Term* b, Term* c) const {
    Term* p[3] = {a, b, c};
    return th_.term(smtlib::STR_CONCAT, p);
}

Term* StringReductions::mk_substr(Term* s, Term* i, Term* n) const {
    Term* p[3] = {s, i, n};
    return th_.term(smtlib::STR_SUBSTR, p);
}

Term* StringReductions::mk_contains(Term* s, Term* sub) const {
    Term* p[2] = {s, sub};
    return th_.term(smtlib::STR_CONTAINS, p);
}

Term* StringReductions::mk_prefixof(Term* p, Term* s) const {
    Term* args[2] = {p, s};
    return th_.term(smtlib::STR_PREFIXOF, args);
}

Term* StringReductions::mk_to_code(Term* s) const {
    Term* p[1] = {s};
    return th_.term(smtlib::STR_TO_CODE, p);
}

Term* StringReductions::mk_from_code(Term* n) const {
    Term* p[1] = {n};
    return th_.term(smtlib::STR_FROM_CODE, p);
}

Term* StringReductions::mk_to_int(Term* s) const {
    Term* p[1] = {s};
    return th_.term(smtlib::STR_TO_INT, p);
}

Term* StringReductions::mk_from_int(Term* n) const {
    Term* p[1] = {n};
    return th_.term(smtlib::STR_FROM_INT, p);
}

Term* StringReductions::mk_in_re(Term* s, Term* r) const {
    Term* p[2] = {s, r};
    return th_.term(smtlib::STR_IN_RE, p);
}

Term* StringReductions::mk_to_re(Term* s) const {
    Term* p[1] = {s};
    return th_.term(smtlib::STR_TO_RE, p);
}

Term* StringReductions::mk_add(Term* a, Term* b) const {
    Term* p[2] = {a, b};
    return th_.term(smtlib::PLUS, p);
}

Term* StringReductions::mk_sub(Term* a, Term* b) const {
    Term* p[2] = {a, b};
    return th_.term(smtlib::MINUS, p);
}

Term* StringReductions::mk_mul(Term* a, Term* b) const {
    Term* p[2] = {a, b};
    return th_.term(smtlib::MUL, p);
}

Term* StringReductions::mk_le(Term* a, Term* b) const {
    Term* p[2] = {a, b};
    return th_.term(smtlib::LEQ, p);
}

Term* StringReductions::mk_lt(Term* a, Term* b) const {
    Term* p[2] = {a, b};
    return th_.term(smtlib::LT, p);
}

Term* StringReductions::mk_ge(Term* a, Term* b) const {
    Term* p[2] = {a, b};
    return th_.term(smtlib::GEQ, p);
}

Term* StringReductions::mk_gt(Term* a, Term* b) const {
    Term* p[2] = {a, b};
    return th_.term(smtlib::GT, p);
}

// ============================================================================
// Dispatch
// ============================================================================

ReductionResult StringReductions::reduce(ApplicationTerm* t, std::optional<bool> polarity) {
    if (!t || !t->function()->is_intern()) return {};
    std::string_view op = StringRewriter::canonical_op_name(t->function()->name());
    if (op == smtlib::STR_SUBSTR) return reduce_substr(t);
    if (op == smtlib::STR_AT) return reduce_at(t);
    if (op == smtlib::STR_CONTAINS) return reduce_contains(t, polarity);
    if (op == smtlib::STR_PREFIXOF) return reduce_prefixof(t, polarity);
    if (op == smtlib::STR_SUFFIXOF) return reduce_suffixof(t, polarity);
    if (op == smtlib::STR_INDEXOF) return reduce_indexof(t);
    if (op == smtlib::STR_REPLACE) return reduce_replace(t);
    if (op == smtlib::STR_REPLACE_ALL) return reduce_replace_all(t);
    if (op == smtlib::STR_REPLACE_RE) return reduce_replace_re(t);
    if (op == smtlib::STR_REPLACE_RE_ALL) return reduce_replace_re_all(t);
    if (op == smtlib::STR_LT) return reduce_str_lt(t);
    if (op == smtlib::STR_LEQ) return reduce_str_leq(t);
    if (op == smtlib::STR_TO_CODE) return reduce_to_code(t);
    if (op == smtlib::STR_FROM_CODE) return reduce_from_code(t);
    if (op == smtlib::STR_IS_DIGIT) return reduce_is_digit(t);
    if (op == smtlib::STR_TO_INT) return reduce_to_int(t);
    if (op == smtlib::STR_FROM_INT) return reduce_from_int(t);
    return {};
}

bool StringReductions::is_recursive_op(std::string_view fn_name) noexcept {
    std::string_view op = StringRewriter::canonical_op_name(fn_name);
    return op == smtlib::STR_FROM_INT || op == smtlib::STR_TO_INT ||
           op == smtlib::STR_REPLACE_ALL || op == smtlib::STR_REPLACE_RE ||
           op == smtlib::STR_REPLACE_RE_ALL;
}

StagedReduction StringReductions::reduce_base(ApplicationTerm* t) {
    StagedReduction sr;
    if (!t || !t->function()->is_intern()) return sr;
    std::string_view op = StringRewriter::canonical_op_name(t->function()->name());
    if (!is_recursive_op(op)) return sr;

    sr.is_staged = true;
    sr.target = t;

    if (op == smtlib::STR_FROM_INT && t->num_params() == 1) {
        Term* n = t->param(0);
        Term* zero = mk_int(0);
        Term* one = mk_int(1);
        Term* two = mk_int(2);
        Term* ten = mk_int(10);
        Term* c48 = mk_int(48);
        Term* len_t = mk_len(t);

        Term* n_ge_10 = mk_ge(n, ten);
        sr.step_guard = n_ge_10;
        // n < 0 => t = ""
        sr.base_axioms.push_back(th_.mk_implies(mk_lt(n, zero), th_.mk_eq(t, mk_empty())));
        // 0 <= n < 10 => len(t) = 1 /\ to_code(t) = n + 48
        sr.base_axioms.push_back(th_.mk_implies(
            th_.mk_and(mk_ge(n, zero), mk_lt(n, ten)),
            th_.mk_and(th_.mk_eq(len_t, one), th_.mk_eq(mk_to_code(t), mk_add(n, c48)))));
        // Sound LIA length-magnitude bounds (no recursive from_int term!)
        sr.base_axioms.push_back(th_.mk_implies(n_ge_10, mk_ge(len_t, two)));
        sr.base_axioms.push_back(th_.mk_implies(
            th_.mk_and(n_ge_10, mk_lt(n, mk_int(100))), th_.mk_eq(len_t, two)));
        sr.base_axioms.push_back(th_.mk_implies(
            th_.mk_and(mk_ge(n, mk_int(100)), mk_lt(n, mk_int(1000))), th_.mk_eq(len_t, mk_int(3))));
        sr.base_axioms.push_back(th_.mk_implies(mk_ge(n, mk_int(1000)), mk_ge(len_t, mk_int(4))));
        return sr;
    }

    if (op == smtlib::STR_TO_INT && t->num_params() == 1) {
        Term* s = t->param(0);
        Term* zero = mk_int(0);
        Term* one = mk_int(1);
        Term* neg_one = mk_int(-1);
        Term* c48 = mk_int(48);
        Term* c57 = mk_int(57);
        Term* len_s = mk_len(s);
        Term* code_s = mk_to_code(s);

        // If `s` is syntactically bounded to length <= 1 (str.at or str.substr(..., k <= 1)),
        // str.to_int(s) is completely non-recursive: 48 <= to_code(s) <= 57 <=> t = to_code(s) - 48!
        bool max_len_1 = false;
        if (s->is_application() && s->as_app()->function()->is_intern()) {
            std::string_view sn = s->as_app()->function()->name();
            if (sn == smtlib::STR_AT) {
                max_len_1 = true;
            } else if (sn == smtlib::STR_SUBSTR && s->as_app()->num_params() == 3) {
                BigInt lv;
                if (StringRewriter::extract_int_const(s->as_app()->param(2), lv) && lv <= BigInt(1)) {
                    max_len_1 = true;
                }
            }
        }
        if (max_len_1) {
            sr.step_guard = th_.false_term();
            Term* is_dig = th_.mk_and(mk_ge(code_s, c48), mk_le(code_s, c57));
            sr.base_axioms.push_back(th_.mk_ite(
                is_dig, th_.mk_eq(t, mk_sub(code_s, c48)), th_.mk_eq(t, neg_one)));
            sr.base_axioms.push_back(th_.mk_implies(is_dig, th_.mk_eq(len_s, one)));
            return sr;
        }

        Term* range_args[2] = {th_.string_lit("0"), th_.string_lit("9")};
        Term* digit_re = th_.term(smtlib::RE_RANGE, range_args);
        Term* plus_p[1] = {digit_re};
        Term* digits_plus = th_.term(smtlib::RE_PLUS, plus_p);
        Term* is_valid = mk_in_re(s, digits_plus);

        Term* guard = th_.mk_and(is_valid, mk_gt(len_s, one));
        sr.step_guard = guard;

        Term* len1_args[3] = {
            mk_ge(code_s, c48),
            mk_le(code_s, c57),
            th_.mk_eq(t, mk_sub(code_s, c48))
        };
        sr.base_axioms.push_back(th_.mk_implies(th_.mk_not(is_valid), th_.mk_eq(t, neg_one)));
        sr.base_axioms.push_back(th_.mk_implies(is_valid, th_.mk_and(mk_ge(t, zero), mk_ge(len_s, one))));
        sr.base_axioms.push_back(th_.mk_implies(
            th_.mk_and(is_valid, th_.mk_eq(len_s, one)), th_.mk_and(len1_args)));
        // Sound LIA upper-bound lemmas by string length (even with leading zeros or invalid => -1).
        sr.base_axioms.push_back(th_.mk_implies(mk_le(len_s, one), mk_le(t, mk_int(9))));
        sr.base_axioms.push_back(th_.mk_implies(mk_le(len_s, mk_int(2)), mk_le(t, mk_int(99))));
        sr.base_axioms.push_back(th_.mk_implies(mk_le(len_s, mk_int(3)), mk_le(t, mk_int(999))));
        // Ensure guard atoms exist in DPLL so ExtfSolver can inspect step_guard cleanly
        sr.base_axioms.push_back(th_.mk_implies(guard, mk_ge(t, zero)));
        return sr;
    }

    if (op == smtlib::STR_REPLACE_ALL && t->num_params() == 3) {
        Term* s = t->param(0);
        Term* from = t->param(1);
        Term* ctn = mk_contains(s, from);
        if (StringRewriter::is_string_const(from) && !StringRewriter::is_empty_string(from)) {
            sr.step_guard = ctn;
            sr.base_axioms.push_back(th_.mk_implies(th_.mk_not(ctn), th_.mk_eq(t, s)));
        } else {
            Term* from_ne = th_.mk_not(th_.mk_eq(from, mk_empty()));
            sr.step_guard = th_.mk_and(from_ne, ctn);
            sr.base_axioms.push_back(th_.mk_implies(
                th_.mk_or(th_.mk_eq(from, mk_empty()), th_.mk_not(ctn)),
                th_.mk_eq(t, s)));
        }
        return sr;
    }

    if (op == smtlib::STR_REPLACE_RE && t->num_params() == 3) {
        Term* s = t->param(0);
        Term* r = t->param(1);
        Term* to = t->param(2);
        Sort* s_sort = th_.get_string_sort();
        Term* re_all = th_.term(smtlib::RE_ALL);
        Term* re_allchar = th_.term(smtlib::RE_ALLCHAR);

        Term* any_p[3] = {re_all, r, re_all};
        Term* r_any = th_.term(smtlib::RE_CONCAT, any_p);
        Term* pfx_p[2] = {r, re_all};
        Term* r_pfx = th_.term(smtlib::RE_CONCAT, pfx_p);
        Term* ext_p[3] = {r, re_allchar, re_all};
        Term* r_ext = th_.term(smtlib::RE_CONCAT, ext_p);
        Term* min_p[2] = {r, r_ext};
        Term* r_min = th_.term(smtlib::RE_DIFF, min_p);

        Term* mkey[2] = {s, r};
        Term* k_match = mk_skolem("rpre_m", mkey, s_sort);
        Term* k_rest = mk_skolem("rpre_r", mkey, s_sort);

        Term* eps_in_r = mk_in_re(mk_empty(), r);
        Term* s_in_any = mk_in_re(s, r_any);
        Term* s_in_pfx = mk_in_re(s, r_pfx);

        Term* g_args[3] = {th_.mk_not(eps_in_r), s_in_any, th_.mk_not(s_in_pfx)};
        sr.step_guard = th_.mk_and(g_args);

        Term* at0_args[3] = {
            th_.mk_eq(s, mk_concat(k_match, k_rest)),
            mk_in_re(k_match, r_min),
            th_.mk_eq(t, mk_concat(to, k_rest))
        };
        sr.base_axioms.push_back(th_.mk_implies(eps_in_r, th_.mk_eq(t, mk_concat(to, s))));
        sr.base_axioms.push_back(th_.mk_implies(
            th_.mk_and(th_.mk_not(eps_in_r), th_.mk_not(s_in_any)), th_.mk_eq(t, s)));
        sr.base_axioms.push_back(th_.mk_implies(
            th_.mk_and(th_.mk_not(eps_in_r), s_in_pfx), th_.mk_and(at0_args)));
        return sr;
    }

    if (op == smtlib::STR_REPLACE_RE_ALL && t->num_params() == 3) {
        Term* s = t->param(0);
        Term* r = t->param(1);
        Term* re_all = th_.term(smtlib::RE_ALL);
        Term* ne_p[2] = {r, mk_to_re(mk_empty())};
        Term* r_ne = th_.term(smtlib::RE_DIFF, ne_p);
        Term* any_p[3] = {re_all, r_ne, re_all};
        Term* r_any = th_.term(smtlib::RE_CONCAT, any_p);
        Term* s_in_any = mk_in_re(s, r_any);

        sr.step_guard = s_in_any;
        sr.base_axioms.push_back(th_.mk_implies(th_.mk_not(s_in_any), th_.mk_eq(t, s)));
        return sr;
    }

    sr.is_staged = false;
    return sr;
}

ReductionResult StringReductions::reduce_recursive_step(ApplicationTerm* t) {
    ReductionResult res;
    if (!t || !t->function()->is_intern()) return res;
    std::string_view op = StringRewriter::canonical_op_name(t->function()->name());

    if (op == smtlib::STR_FROM_INT && t->num_params() == 1) {
        Term* n = t->param(0);
        Sort* i_sort = th_.int_sort();
        Term* zero = mk_int(0);
        Term* one = mk_int(1);
        Term* nine = mk_int(9);
        Term* ten = mk_int(10);
        Term* c48 = mk_int(48);

        Term* key[1] = {n};
        Term* q = mk_skolem("itos_q", key, i_sort);
        Term* r = mk_skolem("itos_r", key, i_sort);

        Term* step_args[5] = {
            mk_ge(q, one),
            mk_ge(r, zero),
            mk_le(r, nine),
            th_.mk_eq(n, mk_add(mk_mul(ten, q), r)),
            th_.mk_eq(t, mk_concat(mk_from_int(q), mk_from_code(mk_add(r, c48))))
        };
        res.reduced = true;
        res.target = t;
        res.axioms.push_back(th_.mk_implies(mk_ge(n, ten), th_.mk_and(step_args)));
        return res;
    }

    if (op == smtlib::STR_TO_INT && t->num_params() == 1) {
        Term* s = t->param(0);
        Sort* s_sort = th_.get_string_sort();
        Term* zero = mk_int(0);
        Term* one = mk_int(1);
        Term* c48 = mk_int(48);
        Term* c57 = mk_int(57);
        Term* ten = mk_int(10);

        Term* range_args[2] = {th_.string_lit("0"), th_.string_lit("9")};
        Term* digit_re = th_.term(smtlib::RE_RANGE, range_args);
        Term* plus_p[1] = {digit_re};
        Term* digits_plus = th_.term(smtlib::RE_PLUS, plus_p);
        Term* is_valid = mk_in_re(s, digits_plus);
        Term* guard = th_.mk_and(is_valid, mk_gt(mk_len(s), one));

        Term* key[1] = {s};
        Term* k_init = mk_skolem("stoi_init", key, s_sort);
        Term* k_last = mk_skolem("stoi_last", key, s_sort);
        Term* code_last = mk_to_code(k_last);
        Term* ti_init = mk_to_int(k_init);

        Term* step_args[6] = {
            th_.mk_eq(s, mk_concat(k_init, k_last)),
            th_.mk_eq(mk_len(k_last), one),
            mk_ge(code_last, c48),
            mk_le(code_last, c57),
            mk_ge(ti_init, zero),
            th_.mk_eq(t, mk_add(mk_mul(ten, ti_init), mk_sub(code_last, c48)))
        };
        res.reduced = true;
        res.target = t;
        res.axioms.push_back(th_.mk_implies(guard, th_.mk_and(step_args)));
        return res;
    }

    if (op == smtlib::STR_REPLACE_ALL && t->num_params() == 3) {
        Term* s = t->param(0);
        Term* from = t->param(1);
        Term* to = t->param(2);
        Sort* s_sort = th_.get_string_sort();
        Term* key[2] = {s, from};
        Term* rp_pre = mk_skolem("rpa_pre", key, s_sort);
        Term* rp_post = mk_skolem("rpa_post", key, s_sort);

        const bool from_nonempty_const =
            StringRewriter::is_string_const(from) && !StringRewriter::is_empty_string(from);
        Term* guard = from_nonempty_const
            ? mk_contains(s, from)
            : th_.mk_and(th_.mk_not(th_.mk_eq(from, mk_empty())), mk_contains(s, from));
        Term* leftmost_haystack = nullptr;
        if (from_nonempty_const) {
            UString uf = from_utf8(from->as_const()->raw_string());
            if (uf.size() <= 1) {
                leftmost_haystack = rp_pre;
            } else {
                leftmost_haystack = mk_concat(rp_pre, th_.string_lit(to_utf8(uf.prefix(uf.size() - 1))));
            }
        } else {
            Term* from_pfx = mk_substr(from, mk_int(0), mk_sub(mk_len(from), mk_int(1)));
            leftmost_haystack = mk_concat(rp_pre, from_pfx);
        }
        Term* rec_args[3] = {rp_post, from, to};
        Term* rec_call = th_.term(smtlib::STR_REPLACE_ALL, rec_args);
        Term* rhs_cat = StringRewriter::is_empty_string(to)
            ? mk_concat(rp_pre, rec_call)
            : mk_concat(rp_pre, to, rec_call);
        Term* step_args[3] = {
            th_.mk_eq(s, mk_concat(rp_pre, from, rp_post)),
            th_.mk_not(mk_contains(leftmost_haystack, from)),
            th_.mk_eq(t, rhs_cat)
        };
        res.reduced = true;
        res.target = t;
        res.axioms.push_back(th_.mk_implies(guard, th_.mk_and(step_args)));
        return res;
    }

    if (op == smtlib::STR_REPLACE_RE && t->num_params() == 3) {
        Term* s = t->param(0);
        Term* r = t->param(1);
        Term* to = t->param(2);
        Sort* s_sort = th_.get_string_sort();
        Term* re_all = th_.term(smtlib::RE_ALL);
        Term* any_p[3] = {re_all, r, re_all};
        Term* r_any = th_.term(smtlib::RE_CONCAT, any_p);
        Term* pfx_p[2] = {r, re_all};
        Term* r_pfx = th_.term(smtlib::RE_CONCAT, pfx_p);

        Term* g_args[3] = {
            th_.mk_not(mk_in_re(mk_empty(), r)),
            mk_in_re(s, r_any),
            th_.mk_not(mk_in_re(s, r_pfx))
        };
        Term* guard = th_.mk_and(g_args);

        Term* skey[1] = {s};
        Term* k_head = mk_skolem("rpre_hd", skey, s_sort);
        Term* k_tail = mk_skolem("rpre_tl", skey, s_sort);
        Term* rec_p[3] = {k_tail, r, to};
        Term* rec_call = th_.term(smtlib::STR_REPLACE_RE, rec_p);
        Term* peel_args[3] = {
            th_.mk_eq(s, mk_concat(k_head, k_tail)),
            th_.mk_eq(mk_len(k_head), mk_int(1)),
            th_.mk_eq(t, mk_concat(k_head, rec_call))
        };
        res.reduced = true;
        res.target = t;
        res.axioms.push_back(th_.mk_implies(guard, th_.mk_and(peel_args)));
        return res;
    }

    if (op == smtlib::STR_REPLACE_RE_ALL && t->num_params() == 3) {
        return reduce_replace_re_all(t);
    }

    return res;
}

// ============================================================================
// Individual SMT-LIB 2.6 reductions (quantifier-free & pure LIA)
// ============================================================================

ReductionResult StringReductions::reduce_substr(ApplicationTerm* t) {
    ReductionResult res;
    if (!t || t->num_params() != 3) return res;
    Term* s = t->param(0);
    Term* i = t->param(1);
    Term* n = t->param(2);
    Sort* s_sort = th_.get_string_sort();
    Term* zero = mk_int(0);
    Term* len_s = mk_len(s);
    Term* i_plus_n = mk_add(i, n);

    Term* key_pre[2] = {s, i};
    Term* key_suf[3] = {s, i, n};
    Term* k1 = mk_skolem("ss_pre", key_pre, s_sort);
    Term* k2 = mk_skolem("ss_suf", key_suf, s_sort);

    // cond: i >= 0 /\ i < len(s) /\ n > 0
    Term* cond_args[3] = {mk_ge(i, zero), mk_lt(i, len_s), mk_gt(n, zero)};
    Term* cond = th_.mk_and(cond_args);

    // Within bounds:
    //   s = k1 ++ t ++ k2 /\ len(k1) = i /\
    //   ite(i + n <= len(s),
    //       len(t) = n /\ len(k2) = len(s) - (i + n),
    //       len(t) = len(s) - i /\ k2 = "")
    Term* full_branch = th_.mk_and(
        th_.mk_eq(mk_len(t), n),
        th_.mk_eq(mk_len(k2), mk_sub(len_s, i_plus_n)));
    Term* trunc_branch = th_.mk_and(
        th_.mk_eq(mk_len(t), mk_sub(len_s, i)),
        th_.mk_eq(k2, mk_empty()));
    Term* len_split = th_.mk_ite(mk_le(i_plus_n, len_s), full_branch, trunc_branch);

    Term* in_bounds_args[3] = {
        th_.mk_eq(s, mk_concat(k1, t, k2)),
        th_.mk_eq(mk_len(k1), i),
        len_split
    };
    Term* in_bounds = th_.mk_and(in_bounds_args);
    Term* out_bounds = th_.mk_eq(t, mk_empty());

    res.reduced = true;
    res.target = t;
    res.axioms.push_back(th_.mk_ite(cond, in_bounds, out_bounds));
    return res;
}

ReductionResult StringReductions::reduce_at(ApplicationTerm* t) {
    ReductionResult res;
    if (!t || t->num_params() != 2) return res;
    Term* s = t->param(0);
    Term* i = t->param(1);
    Sort* s_sort = th_.get_string_sort();
    Term* zero = mk_int(0);
    Term* one = mk_int(1);
    Term* len_s = mk_len(s);

    Term* key_pre[2] = {s, i};
    Term* k1 = mk_skolem("ss_pre", key_pre, s_sort);
    Term* k2 = mk_skolem("at_suf", key_pre, s_sort);

    Term* cond = th_.mk_and(mk_ge(i, zero), mk_lt(i, len_s));
    Term* in_bounds_args[3] = {
        th_.mk_eq(s, mk_concat(k1, t, k2)),
        th_.mk_eq(mk_len(k1), i),
        th_.mk_eq(mk_len(t), one)
    };
    Term* in_bounds = th_.mk_and(in_bounds_args);
    Term* out_bounds = th_.mk_eq(t, mk_empty());

    res.reduced = true;
    res.target = t;
    res.axioms.push_back(th_.mk_ite(cond, in_bounds, out_bounds));
    return res;
}

ReductionResult StringReductions::reduce_prefixof(ApplicationTerm* t, std::optional<bool> polarity) {
    ReductionResult res;
    if (!t || t->num_params() != 2) return res;
    Term* p = t->param(0);
    Term* s = t->param(1);
    Sort* s_sort = th_.get_string_sort();

    if (StringRewriter::is_string_const(p)) {
        UString up = from_utf8(p->as_const()->raw_string());
        if (up.empty()) {
            res.reduced = true;
            res.target = t;
            res.axioms.push_back(th_.mk_eq(t, th_.true_term()));
            return res;
        }
        if (polarity.has_value() && *polarity) {
            Term* key[2] = {p, s};
            Term* k_suf = mk_skolem("pfx_csuf", key, s_sort);
            res.reduced = true;
            res.target = t;
            res.axioms.push_back(th_.mk_implies(t, th_.mk_eq(s, mk_concat(p, k_suf))));
            // Pin fresh Skolem to "" when `t` is false so backtracking never leaves a dead
            // symbolic concat disequality `s != p ++ k_suf` for check_normal_forms_deq!
            res.axioms.push_back(th_.mk_implies(th_.mk_not(t), th_.mk_eq(k_suf, mk_empty())));
            return res;
        }
        if (polarity.has_value() && !*polarity) {
            Term* re_all = th_.term(smtlib::RE_ALL);
            Term* re_parts[2] = {mk_to_re(p), re_all};
            Term* re_pfx = th_.term(smtlib::RE_CONCAT, re_parts);
            res.reduced = true;
            res.target = t;
            res.axioms.push_back(th_.mk_eq(t, mk_in_re(s, re_pfx)));
            return res;
        }
    }

    Term* len_p = StringRewriter::is_string_const(p)
        ? mk_int(static_cast<int64_t>(from_utf8(p->as_const()->raw_string()).size()))
        : mk_len(p);
    Term* len_s = mk_len(s);
    Term* len_ok = mk_le(len_p, len_s);

    Term* key[2] = {p, s};
    Term* k_pre = mk_skolem("pfx_pre", key, s_sort);
    Term* k_suf = mk_skolem("pfx_suf", key, s_sort);

    // (len(p) <= len(s)) => (s = k_pre ++ k_suf /\ len(k_pre) = len(p))
    Term* def_ax = th_.mk_implies(
        len_ok,
        th_.mk_and(th_.mk_eq(s, mk_concat(k_pre, k_suf)),
                   th_.mk_eq(mk_len(k_pre), len_p)));
    // prefixof(p, s) <=> (len(p) <= len(s) /\ k_pre = p)
    Term* equiv_ax = th_.mk_eq(t, th_.mk_and(len_ok, th_.mk_eq(k_pre, p)));

    res.reduced = true;
    res.target = t;
    res.axioms.push_back(def_ax);
    res.axioms.push_back(equiv_ax);
    return res;
}

ReductionResult StringReductions::reduce_suffixof(ApplicationTerm* t, std::optional<bool> polarity) {
    ReductionResult res;
    if (!t || t->num_params() != 2) return res;
    Term* p = t->param(0);
    Term* s = t->param(1);
    Sort* s_sort = th_.get_string_sort();

    if (StringRewriter::is_string_const(p)) {
        UString up = from_utf8(p->as_const()->raw_string());
        if (up.empty()) {
            res.reduced = true;
            res.target = t;
            res.axioms.push_back(th_.mk_eq(t, th_.true_term()));
            return res;
        }
        if (polarity.has_value() && *polarity) {
            Term* key[2] = {p, s};
            Term* k_pre = mk_skolem("sfx_cpre", key, s_sort);
            res.reduced = true;
            res.target = t;
            res.axioms.push_back(th_.mk_implies(t, th_.mk_eq(s, mk_concat(k_pre, p))));
            // Pin fresh Skolem to "" when `t` is false so backtracking never leaves a dead
            // symbolic concat disequality `s != k_pre ++ p` for check_normal_forms_deq!
            res.axioms.push_back(th_.mk_implies(th_.mk_not(t), th_.mk_eq(k_pre, mk_empty())));
            return res;
        }
        if (polarity.has_value() && !*polarity) {
            Term* re_all = th_.term(smtlib::RE_ALL);
            Term* re_parts[2] = {re_all, mk_to_re(p)};
            Term* re_sfx = th_.term(smtlib::RE_CONCAT, re_parts);
            res.reduced = true;
            res.target = t;
            res.axioms.push_back(th_.mk_eq(t, mk_in_re(s, re_sfx)));
            return res;
        }
    }

    Term* len_p = StringRewriter::is_string_const(p)
        ? mk_int(static_cast<int64_t>(from_utf8(p->as_const()->raw_string()).size()))
        : mk_len(p);
    Term* len_s = mk_len(s);
    Term* len_ok = mk_le(len_p, len_s);

    Term* key[2] = {p, s};
    Term* k_pre = mk_skolem("sfx_pre", key, s_sort);
    Term* k_suf = mk_skolem("sfx_suf", key, s_sort);

    // (len(p) <= len(s)) => (s = k_pre ++ k_suf /\ len(k_suf) = len(p))
    Term* def_ax = th_.mk_implies(
        len_ok,
        th_.mk_and(th_.mk_eq(s, mk_concat(k_pre, k_suf)),
                   th_.mk_eq(mk_len(k_suf), len_p)));
    // suffixof(p, s) <=> (len(p) <= len(s) /\ k_suf = p)
    Term* equiv_ax = th_.mk_eq(t, th_.mk_and(len_ok, th_.mk_eq(k_suf, p)));

    res.reduced = true;
    res.target = t;
    res.axioms.push_back(def_ax);
    res.axioms.push_back(equiv_ax);
    return res;
}

ReductionResult StringReductions::reduce_contains(ApplicationTerm* t, std::optional<bool> polarity) {
    ReductionResult res;
    if (!t || t->num_params() != 2) return res;
    Term* s = t->param(0);
    Term* sub = t->param(1);
    Sort* s_sort = th_.get_string_sort();

    res.reduced = true;
    res.target = t;

    if (StringRewriter::is_empty_string(sub)) {
        res.axioms.push_back(th_.mk_eq(t, th_.true_term()));
        return res;
    }

    // Constant needle: use direct positive split if polarity == true, or exact regex
    // equivalence `contains(s, c) <=> s in (re.++ re.all (str.to_re c) re.all)` otherwise
    // (lets SymbolicDerive solve negative constant contains cleanly without peeling!).
    if (StringRewriter::is_string_const(sub)) {
        if (polarity.has_value() && *polarity) {
            Term* key[2] = {s, sub};
            Term* k_pre = mk_skolem("ctn_pre", key, s_sort);
            Term* k_suf = mk_skolem("ctn_suf", key, s_sort);
            res.axioms.push_back(th_.mk_implies(t, th_.mk_eq(s, mk_concat(k_pre, sub, k_suf))));
            return res;
        }
        Term* re_all = th_.term(smtlib::RE_ALL);
        Term* re_parts[3] = {re_all, mk_to_re(sub), re_all};
        Term* re_ctn = th_.term(smtlib::RE_CONCAT, re_parts);
        res.axioms.push_back(th_.mk_eq(t, mk_in_re(s, re_ctn)));
        return res;
    }

    // Symbolic needle
    if (!polarity.has_value() || *polarity) {
        Term* key[2] = {s, sub};
        Term* k_pre = mk_skolem("ctn_pre", key, s_sort);
        Term* k_suf = mk_skolem("ctn_suf", key, s_sort);
        res.axioms.push_back(th_.mk_implies(t, th_.mk_eq(s, mk_concat(k_pre, sub, k_suf))));
    }
    if (!polarity.has_value() || !*polarity) {
        // Sound quantifier-free inductive unfolding for ~contains(s, sub):
        //   (len(s) > len(sub)) => (s = k_head ++ k_tail /\ len(k_head) = 1)
        //   ~contains(s, sub) =>
        //     sub != "" /\
        //     (len(s) < len(sub) \/
        //      (~prefixof(sub, s) /\ (len(s) > len(sub) => ~contains(k_tail, sub))))
        Term* len_s = mk_len(s);
        Term* len_sub = mk_len(sub);
        Term* s_gt_sub = mk_gt(len_s, len_sub);
        Term* sk_key[1] = {s};
        Term* k_head = mk_skolem("ctn_hd", sk_key, s_sort);
        Term* k_tail = mk_skolem("ctn_tl", sk_key, s_sort);

        Term* def_ht = th_.mk_implies(
            s_gt_sub,
            th_.mk_and(th_.mk_eq(s, mk_concat(k_head, k_tail)),
                       th_.mk_eq(mk_len(k_head), mk_int(1))));

        Term* neg_body = th_.mk_and(
            th_.mk_not(th_.mk_eq(sub, mk_empty())),
            th_.mk_or(
                mk_lt(len_s, len_sub),
                th_.mk_and(
                    th_.mk_not(mk_prefixof(sub, s)),
                    th_.mk_implies(s_gt_sub, th_.mk_not(mk_contains(k_tail, sub))))));
        Term* neg_ax = th_.mk_implies(th_.mk_not(t), neg_body);

        res.axioms.push_back(def_ht);
        res.axioms.push_back(neg_ax);
    }
    return res;
}

ReductionResult StringReductions::reduce_indexof(ApplicationTerm* t) {
    ReductionResult res;
    if (!t || t->num_params() != 3) return res;
    Term* s = t->param(0);
    Term* sub = t->param(1);
    Term* idx = t->param(2);
    Sort* s_sort = th_.get_string_sort();
    Term* zero = mk_int(0);
    Term* one = mk_int(1);
    Term* neg_one = mk_int(-1);
    Term* len_s = mk_len(s);

    BigInt iv;
    bool idx_is_zero = StringRewriter::extract_int_const(idx, iv) && iv.is_zero();
    Term* st = idx_is_zero ? s : mk_substr(s, idx, mk_sub(len_s, idx));

    Term* key[2] = {st, sub};
    Term* io_pre = mk_skolem("io_pre", key, s_sort);
    Term* io_post = mk_skolem("io_post", key, s_sort);

    // Branch 1: out of bounds or not contained -> t = -1
    Term* not_found = th_.mk_not(mk_contains(st, sub));
    Term* cond1 = not_found;
    if (!idx_is_zero) {
        Term* c1_args[3] = {mk_lt(idx, zero), mk_gt(idx, len_s), not_found};
        cond1 = th_.mk_or(c1_args);
    }
    Term* br1 = th_.mk_eq(t, neg_one);

    // Branch 2: sub = "" -> t = idx
    Term* cond2 = th_.mk_eq(sub, mk_empty());
    Term* br2 = th_.mk_eq(t, idx);

    // Branch 3: leftmost occurrence split
    //   st = io_pre ++ sub ++ io_post /\
    //   ~contains(io_pre ++ substr(sub, 0, len(sub) - 1), sub) /\
    //   t = idx + len(io_pre)
    const bool sub_nonempty_const =
        StringRewriter::is_string_const(sub) && !StringRewriter::is_empty_string(sub);
    Term* leftmost_haystack = nullptr;
    if (sub_nonempty_const &&
        from_utf8(sub->as_const()->raw_string()).size() == 1) {
        leftmost_haystack = io_pre;
    } else {
        Term* sub_proper_pfx = mk_substr(sub, zero, mk_sub(mk_len(sub), one));
        leftmost_haystack = mk_concat(io_pre, sub_proper_pfx);
    }
    Term* leftmost = th_.mk_not(mk_contains(leftmost_haystack, sub));
    Term* pos_eq = th_.mk_eq(t, idx_is_zero ? mk_len(io_pre) : mk_add(idx, mk_len(io_pre)));
    Term* br3_args[3] = {
        th_.mk_eq(st, mk_concat(io_pre, sub, io_post)),
        leftmost,
        pos_eq
    };
    Term* br3 = th_.mk_and(br3_args);

    res.reduced = true;
    res.target = t;
    if (sub_nonempty_const) {
        res.axioms.push_back(th_.mk_ite(cond1, br1, br3));
    } else {
        res.axioms.push_back(th_.mk_ite(cond1, br1, th_.mk_ite(cond2, br2, br3)));
    }
    return res;
}

ReductionResult StringReductions::reduce_replace(ApplicationTerm* t) {
    ReductionResult res;
    if (!t || t->num_params() != 3) return res;
    Term* s = t->param(0);
    Term* from = t->param(1);
    Term* to = t->param(2);
    Sort* s_sort = th_.get_string_sort();
    Term* zero = mk_int(0);
    Term* one = mk_int(1);

    Term* key[2] = {s, from};
    Term* rp_pre = mk_skolem("rp_pre", key, s_sort);
    Term* rp_post = mk_skolem("rp_post", key, s_sort);

    const bool from_nonempty_const =
        StringRewriter::is_string_const(from) && !StringRewriter::is_empty_string(from);
    Term* cond1 = th_.mk_eq(from, mk_empty());
    Term* br1 = th_.mk_eq(t, mk_concat(to, s));

    Term* cond2 = mk_contains(s, from);
    Term* leftmost_haystack = nullptr;
    if (from_nonempty_const) {
        UString uf = from_utf8(from->as_const()->raw_string());
        leftmost_haystack = (uf.size() <= 1)
            ? rp_pre
            : mk_concat(rp_pre, th_.string_lit(to_utf8(uf.prefix(uf.size() - 1))));
    } else {
        Term* from_pfx = mk_substr(from, zero, mk_sub(mk_len(from), one));
        leftmost_haystack = mk_concat(rp_pre, from_pfx);
    }
    Term* rhs_cat = StringRewriter::is_empty_string(to)
        ? mk_concat(rp_pre, rp_post)
        : mk_concat(rp_pre, to, rp_post);
    Term* br2_args[3] = {
        th_.mk_eq(s, mk_concat(rp_pre, from, rp_post)),
        th_.mk_eq(t, rhs_cat),
        th_.mk_not(mk_contains(leftmost_haystack, from))
    };
    Term* br2 = th_.mk_and(br2_args);
    Term* br3 = th_.mk_eq(t, s);

    res.reduced = true;
    res.target = t;
    if (from_nonempty_const) {
        res.axioms.push_back(th_.mk_ite(cond2, br2, br3));
    } else {
        res.axioms.push_back(th_.mk_ite(cond1, br1, th_.mk_ite(cond2, br2, br3)));
    }
    return res;
}

ReductionResult StringReductions::reduce_replace_all(ApplicationTerm* t) {
    ReductionResult res;
    if (!t || t->num_params() != 3) return res;
    Term* s = t->param(0);
    Term* from = t->param(1);
    Term* to = t->param(2);
    Sort* s_sort = th_.get_string_sort();
    Term* zero = mk_int(0);
    Term* one = mk_int(1);

    Term* key[2] = {s, from};
    Term* rp_pre = mk_skolem("rpa_pre", key, s_sort);
    Term* rp_post = mk_skolem("rpa_post", key, s_sort);

    const bool from_nonempty_const =
        StringRewriter::is_string_const(from) && !StringRewriter::is_empty_string(from);
    Term* base_cond = from_nonempty_const
        ? th_.mk_not(mk_contains(s, from))
        : th_.mk_or(th_.mk_eq(from, mk_empty()), th_.mk_not(mk_contains(s, from)));
    Term* base_br = th_.mk_eq(t, s);

    Term* leftmost_haystack = nullptr;
    if (from_nonempty_const) {
        UString uf = from_utf8(from->as_const()->raw_string());
        leftmost_haystack = (uf.size() <= 1)
            ? rp_pre
            : mk_concat(rp_pre, th_.string_lit(to_utf8(uf.prefix(uf.size() - 1))));
    } else {
        Term* from_pfx = mk_substr(from, zero, mk_sub(mk_len(from), one));
        leftmost_haystack = mk_concat(rp_pre, from_pfx);
    }
    Term* rec_args[3] = {rp_post, from, to};
    Term* rec_call = th_.term(smtlib::STR_REPLACE_ALL, rec_args);
    Term* rhs_cat = StringRewriter::is_empty_string(to)
        ? mk_concat(rp_pre, rec_call)
        : mk_concat(rp_pre, to, rec_call);
    Term* step_args[3] = {
        th_.mk_eq(s, mk_concat(rp_pre, from, rp_post)),
        th_.mk_not(mk_contains(leftmost_haystack, from)),
        th_.mk_eq(t, rhs_cat)
    };
    Term* step_br = th_.mk_and(step_args);

    res.reduced = true;
    res.target = t;
    res.axioms.push_back(th_.mk_ite(base_cond, base_br, step_br));
    return res;
}

ReductionResult StringReductions::reduce_replace_re(ApplicationTerm* t) {
    ReductionResult res;
    if (!t || t->num_params() != 3) return res;
    Term* s = t->param(0);
    Term* r = t->param(1);
    Term* to = t->param(2);
    Sort* s_sort = th_.get_string_sort();

    Term* re_all = th_.term(smtlib::RE_ALL);
    Term* re_allchar = th_.term(smtlib::RE_ALLCHAR);

    // r_any = Σ* r Σ*, r_pfx = r Σ*, r_min = r \ (r Σ Σ*)
    Term* any_p[3] = {re_all, r, re_all};
    Term* r_any = th_.term(smtlib::RE_CONCAT, any_p);
    Term* pfx_p[2] = {r, re_all};
    Term* r_pfx = th_.term(smtlib::RE_CONCAT, pfx_p);
    Term* ext_p[3] = {r, re_allchar, re_all};
    Term* r_ext = th_.term(smtlib::RE_CONCAT, ext_p);
    Term* min_p[2] = {r, r_ext};
    Term* r_min = th_.term(smtlib::RE_DIFF, min_p);

    Term* mkey[2] = {s, r};
    Term* k_match = mk_skolem("rpre_m", mkey, s_sort);
    Term* k_rest = mk_skolem("rpre_r", mkey, s_sort);
    Term* skey[1] = {s};
    Term* k_head = mk_skolem("rpre_hd", skey, s_sort);
    Term* k_tail = mk_skolem("rpre_tl", skey, s_sort);

    // Match starts at position 0 (shortest match k_match in r_min)
    Term* at0_args[3] = {
        th_.mk_eq(s, mk_concat(k_match, k_rest)),
        mk_in_re(k_match, r_min),
        th_.mk_eq(t, mk_concat(to, k_rest))
    };
    Term* at0_br = th_.mk_and(at0_args);

    // Match starts at position >= 1: peel 1 char and recurse
    Term* rec_p[3] = {k_tail, r, to};
    Term* rec_call = th_.term(smtlib::STR_REPLACE_RE, rec_p);
    Term* peel_args[3] = {
        th_.mk_eq(s, mk_concat(k_head, k_tail)),
        th_.mk_eq(mk_len(k_head), mk_int(1)),
        th_.mk_eq(t, mk_concat(k_head, rec_call))
    };
    Term* peel_br = th_.mk_and(peel_args);

    Term* ax = th_.mk_ite(
        mk_in_re(mk_empty(), r),
        th_.mk_eq(t, mk_concat(to, s)),
        th_.mk_ite(
            th_.mk_not(mk_in_re(s, r_any)),
            th_.mk_eq(t, s),
            th_.mk_ite(mk_in_re(s, r_pfx), at0_br, peel_br)));

    res.reduced = true;
    res.target = t;
    res.axioms.push_back(ax);
    return res;
}

ReductionResult StringReductions::reduce_replace_re_all(ApplicationTerm* t) {
    ReductionResult res;
    if (!t || t->num_params() != 3) return res;
    Term* s = t->param(0);
    Term* r = t->param(1);
    Term* to = t->param(2);
    Sort* s_sort = th_.get_string_sort();

    Term* re_all = th_.term(smtlib::RE_ALL);
    Term* re_allchar = th_.term(smtlib::RE_ALLCHAR);

    // SMT-LIB 2.6: replace_re_all matches only non-empty shortest matches: r_ne = r \ {""}
    Term* ne_p[2] = {r, mk_to_re(mk_empty())};
    Term* r_ne = th_.term(smtlib::RE_DIFF, ne_p);
    Term* any_p[3] = {re_all, r_ne, re_all};
    Term* r_any = th_.term(smtlib::RE_CONCAT, any_p);
    Term* pfx_p[2] = {r_ne, re_all};
    Term* r_pfx = th_.term(smtlib::RE_CONCAT, pfx_p);
    Term* ext_p[3] = {r_ne, re_allchar, re_all};
    Term* r_ext = th_.term(smtlib::RE_CONCAT, ext_p);
    Term* min_p[2] = {r_ne, r_ext};
    Term* r_min = th_.term(smtlib::RE_DIFF, min_p);

    Term* mkey[2] = {s, r};
    Term* k_match = mk_skolem("rprea_m", mkey, s_sort);
    Term* k_rest = mk_skolem("rprea_r", mkey, s_sort);
    Term* skey[1] = {s};
    Term* k_head = mk_skolem("rprea_hd", skey, s_sort);
    Term* k_tail = mk_skolem("rprea_tl", skey, s_sort);

    Term* rec_rest_p[3] = {k_rest, r, to};
    Term* rec_rest = th_.term(smtlib::STR_REPLACE_RE_ALL, rec_rest_p);
    Term* at0_args[3] = {
        th_.mk_eq(s, mk_concat(k_match, k_rest)),
        mk_in_re(k_match, r_min),
        th_.mk_eq(t, mk_concat(to, rec_rest))
    };
    Term* at0_br = th_.mk_and(at0_args);

    Term* rec_tail_p[3] = {k_tail, r, to};
    Term* rec_tail = th_.term(smtlib::STR_REPLACE_RE_ALL, rec_tail_p);
    Term* peel_args[3] = {
        th_.mk_eq(s, mk_concat(k_head, k_tail)),
        th_.mk_eq(mk_len(k_head), mk_int(1)),
        th_.mk_eq(t, mk_concat(k_head, rec_tail))
    };
    Term* peel_br = th_.mk_and(peel_args);

    Term* ax = th_.mk_ite(
        th_.mk_not(mk_in_re(s, r_any)),
        th_.mk_eq(t, s),
        th_.mk_ite(mk_in_re(s, r_pfx), at0_br, peel_br));

    res.reduced = true;
    res.target = t;
    res.axioms.push_back(ax);
    return res;
}

ReductionResult StringReductions::reduce_str_cmp_impl(ApplicationTerm* t, bool strict) {
    ReductionResult res;
    if (!t || t->num_params() < 2) return res;
    res.reduced = true;
    res.target = t;

    // Chainable n > 2: desugar to conjunction of adjacent pairs
    if (t->num_params() > 2) {
        std::vector<Term*> pairs;
        pairs.reserve(t->num_params() - 1);
        for (uint32_t i = 0; i + 1 < t->num_params(); ++i) {
            Term* p2[2] = {t->param(i), t->param(i + 1)};
            pairs.push_back(th_.term(strict ? smtlib::STR_LT : smtlib::STR_LEQ, p2));
        }
        res.axioms.push_back(th_.mk_eq(t, th_.mk_and(pairs)));
        return res;
    }

    Term* s1 = t->param(0);
    Term* s2 = t->param(1);
    Sort* s_sort = th_.get_string_sort();
    Term* one = mk_int(1);
    Term* emp = mk_empty();

    // Shared Skolems for unique first-difference decomposition of (s1, s2):
    //   s1 != s2 =>
    //     s1 = p ++ c1 ++ r1 /\ s2 = p ++ c2 ++ r2 /\
    //     len(c1) <= 1 /\ len(c2) <= 1 /\
    //     (c1 = "" => r1 = "") /\ (c2 = "" => r2 = "") /\
    //     c1 != c2
    Term* key[2] = {s1, s2};
    Term* p  = mk_skolem("cmp_p",  key, s_sort);
    Term* c1 = mk_skolem("cmp_c1", key, s_sort);
    Term* r1 = mk_skolem("cmp_r1", key, s_sort);
    Term* c2 = mk_skolem("cmp_c2", key, s_sort);
    Term* r2 = mk_skolem("cmp_r2", key, s_sort);

    Term* s1_eq_s2 = th_.mk_eq(s1, s2);
    Term* split_args[7] = {
        th_.mk_eq(s1, mk_concat(p, c1, r1)),
        th_.mk_eq(s2, mk_concat(p, c2, r2)),
        mk_le(mk_len(c1), one),
        mk_le(mk_len(c2), one),
        th_.mk_implies(th_.mk_eq(c1, emp), th_.mk_eq(r1, emp)),
        th_.mk_implies(th_.mk_eq(c2, emp), th_.mk_eq(r2, emp)),
        th_.mk_not(th_.mk_eq(c1, c2))
    };
    Term* split_ax = th_.mk_implies(th_.mk_not(s1_eq_s2), th_.mk_and(split_args));

    // Note: to_code("") = -1 < [0..0x2FFFF] = to_code(any 1-char string),
    // so to_code(c1) < to_code(c2) handles BOTH proper-prefix and char-diff cases!
    Term* code_lt = mk_lt(mk_to_code(c1), mk_to_code(c2));
    Term* equiv_ax = strict
        ? th_.mk_eq(t, th_.mk_and(th_.mk_not(s1_eq_s2), code_lt))
        : th_.mk_eq(t, th_.mk_or(s1_eq_s2, code_lt));

    res.axioms.push_back(split_ax);
    res.axioms.push_back(equiv_ax);
    return res;
}

ReductionResult StringReductions::reduce_str_lt(ApplicationTerm* t) {
    return reduce_str_cmp_impl(t, true);
}

ReductionResult StringReductions::reduce_str_leq(ApplicationTerm* t) {
    return reduce_str_cmp_impl(t, false);
}

ReductionResult StringReductions::reduce_to_code(ApplicationTerm* t) {
    ReductionResult res;
    if (!t || t->num_params() != 1) return res;
    Term* s = t->param(0);
    // ite(len(s) = 1, 0 <= t <= kMaxCodePoint, t = -1)
    Term* ax = th_.mk_ite(
        th_.mk_eq(mk_len(s), mk_int(1)),
        th_.mk_and(mk_ge(t, mk_int(0)), mk_le(t, mk_int(static_cast<int64_t>(kMaxCodePoint)))),
        th_.mk_eq(t, mk_int(-1)));
    res.reduced = true;
    res.target = t;
    res.axioms.push_back(ax);
    return res;
}

ReductionResult StringReductions::reduce_from_code(ApplicationTerm* t) {
    ReductionResult res;
    if (!t || t->num_params() != 1) return res;
    Term* n = t->param(0);
    // ite(0 <= n <= kMaxCodePoint, len(t) = 1 /\ to_code(t) = n, t = "")
    Term* in_range = th_.mk_and(mk_ge(n, mk_int(0)), mk_le(n, mk_int(static_cast<int64_t>(kMaxCodePoint))));
    Term* valid_br = th_.mk_and(th_.mk_eq(mk_len(t), mk_int(1)), th_.mk_eq(mk_to_code(t), n));
    Term* ax = th_.mk_ite(in_range, valid_br, th_.mk_eq(t, mk_empty()));
    res.reduced = true;
    res.target = t;
    res.axioms.push_back(ax);
    return res;
}

ReductionResult StringReductions::reduce_is_digit(ApplicationTerm* t) {
    ReductionResult res;
    if (!t || t->num_params() != 1) return res;
    Term* s = t->param(0);
    Term* code_s = mk_to_code(s);
    // t <=> (48 <= to_code(s) <= 57), plus t => len(s) = 1 for immediate LIA propagation
    Term* in_digits = th_.mk_and(mk_ge(code_s, mk_int(48)), mk_le(code_s, mk_int(57)));
    res.reduced = true;
    res.target = t;
    res.axioms.push_back(th_.mk_eq(t, in_digits));
    res.axioms.push_back(th_.mk_implies(t, th_.mk_eq(mk_len(s), mk_int(1))));
    return res;
}

ReductionResult StringReductions::reduce_to_int(ApplicationTerm* t) {
    ReductionResult res;
    if (!t || t->num_params() != 1) return res;
    Term* s = t->param(0);
    Sort* s_sort = th_.get_string_sort();
    Term* zero = mk_int(0);
    Term* one = mk_int(1);
    Term* neg_one = mk_int(-1);
    Term* c48 = mk_int(48);
    Term* c57 = mk_int(57);
    Term* ten = mk_int(10);

    // Regex for valid non-empty ASCII decimal strings (leading zeros allowed): [0-9] ++ [0-9]*
    // (canonical form matching StringRewriter::rewrite_regex so terms hash-cons cleanly)
    Term* range_args[2] = {th_.string_lit("0"), th_.string_lit("9")};
    Term* digit_re = th_.term(smtlib::RE_RANGE, range_args);
    Term* star_p[1] = {digit_re};
    Term* digit_star = th_.term(smtlib::RE_STAR, star_p);
    Term* cat_p[2] = {digit_re, digit_star};
    Term* digits_plus = th_.term(smtlib::RE_CONCAT, cat_p);
    Term* is_valid = mk_in_re(s, digits_plus);

    Term* key[1] = {s};
    Term* k_init = mk_skolem("stoi_init", key, s_sort);
    Term* k_last = mk_skolem("stoi_last", key, s_sort);

    // Base case (len(s) = 1): 48 <= to_code(s) <= 57 /\ t = to_code(s) - 48
    Term* code_s = mk_to_code(s);
    Term* len1_args[3] = {
        mk_ge(code_s, c48),
        mk_le(code_s, c57),
        th_.mk_eq(t, mk_sub(code_s, c48))
    };
    Term* len1_br = th_.mk_and(len1_args);

    // Inductive step (len(s) > 1), right-peeling for pure LIA:
    //   s = k_init ++ k_last /\ len(k_last) = 1 /\
    //   48 <= to_code(k_last) <= 57 /\ to_int(k_init) >= 0 /\
    //   t = 10 * to_int(k_init) + (to_code(k_last) - 48)
    Term* code_last = mk_to_code(k_last);
    Term* ti_init = mk_to_int(k_init);
    Term* step_args[7] = {
        mk_gt(mk_len(s), one),
        th_.mk_eq(s, mk_concat(k_init, k_last)),
        th_.mk_eq(mk_len(k_last), one),
        mk_ge(code_last, c48),
        mk_le(code_last, c57),
        mk_ge(ti_init, zero),
        th_.mk_eq(t, mk_add(mk_mul(ten, ti_init), mk_sub(code_last, c48)))
    };
    Term* step_br = th_.mk_and(step_args);

    Term* ax = th_.mk_ite(
        th_.mk_not(is_valid),
        th_.mk_eq(t, neg_one),
        th_.mk_ite(th_.mk_eq(mk_len(s), one), len1_br, step_br));

    res.reduced = true;
    res.target = t;
    res.axioms.push_back(ax);
    return res;
}

ReductionResult StringReductions::reduce_from_int(ApplicationTerm* t) {
    ReductionResult res;
    if (!t || t->num_params() != 1) return res;
    Term* n = t->param(0);
    Sort* i_sort = th_.int_sort();
    Term* zero = mk_int(0);
    Term* one = mk_int(1);
    Term* two = mk_int(2);
    Term* nine = mk_int(9);
    Term* ten = mk_int(10);
    Term* c48 = mk_int(48);

    Term* key[1] = {n};
    Term* q = mk_skolem("itos_q", key, i_sort);
    Term* r = mk_skolem("itos_r", key, i_sort);

    // Base case 0 <= n < 10: len(t) = 1 /\ to_code(t) = n + 48
    Term* single_br = th_.mk_and(
        th_.mk_eq(mk_len(t), one),
        th_.mk_eq(mk_to_code(t), mk_add(n, c48)));

    // Inductive step n >= 10 (pure LIA, no div/mod, forbids leading zeros since q >= 1):
    //   q >= 1 /\ 0 <= r <= 9 /\ n = 10 * q + r /\
    //   len(t) >= 2 /\ t = from_int(q) ++ from_code(r + 48)
    Term* multi_args[6] = {
        mk_ge(q, one),
        mk_ge(r, zero),
        mk_le(r, nine),
        th_.mk_eq(n, mk_add(mk_mul(ten, q), r)),
        mk_ge(mk_len(t), two),
        th_.mk_eq(t, mk_concat(mk_from_int(q), mk_from_code(mk_add(r, c48))))
    };
    Term* multi_br = th_.mk_and(multi_args);

    Term* ax = th_.mk_ite(
        mk_lt(n, zero),
        th_.mk_eq(t, mk_empty()),
        th_.mk_ite(mk_lt(n, ten), single_br, multi_br));

    // Sound decimal length-magnitude bounds (pure LIA) to prune early in QF_SLIA:
    //   10 <= n < 100 => len(t) = 2; 100 <= n < 1000 => len(t) = 3; n >= 1000 => len(t) >= 4
    Term* len_t = mk_len(t);
    Term* b2 = th_.mk_implies(th_.mk_and(mk_ge(n, ten), mk_lt(n, mk_int(100))), th_.mk_eq(len_t, two));
    Term* b3 = th_.mk_implies(th_.mk_and(mk_ge(n, mk_int(100)), mk_lt(n, mk_int(1000))), th_.mk_eq(len_t, mk_int(3)));
    Term* b4 = th_.mk_implies(mk_ge(n, mk_int(1000)), mk_ge(len_t, mk_int(4)));

    res.reduced = true;
    res.target = t;
    res.axioms.push_back(ax);
    res.axioms.push_back(b2);
    res.axioms.push_back(b3);
    res.axioms.push_back(b4);
    return res;
}

} // namespace helix::strings

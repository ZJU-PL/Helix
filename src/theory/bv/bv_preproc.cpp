#include "theory/bv/bv_preproc.hpp"
#include "logic/bigint.hpp"
#include "logic/smtlib_constants.hpp"
#include "sat/sat_solver_factory.hpp"
#include "theory/bv/aig.hpp"
#include "theory/bv/bv_rewriter.hpp"
#include "util/logger.hpp"

#include <algorithm>
#include <array>
#include <bit>
#include <map>
#include <tuple>
#include <unordered_map>
#include <unordered_set>

namespace helix::bv {

namespace {

bool is_bool_skeleton_op(std::string_view name, size_t nparams) noexcept {
    if (name == smtlib::NOT) return nparams == 1;
    if (name == smtlib::AND || name == smtlib::OR) return nparams >= 1;
    if (name == smtlib::IMPLIES || name == smtlib::XOR) return nparams >= 2;
    if (name == smtlib::ITE) return nparams == 3;
    return false;
}

bool is_bv_zero(const Term* t) noexcept {
    return t && t->is_constant() && t->sort()->is_bitvec_sort() &&
           t->as_const()->as_bigint().is_zero();
}

bool is_const_var_p(const Term* t) noexcept {
    if (!t || !t->is_application()) return false;
    const auto* app = t->as_app();
    const FunctionSymbol* fn = app->function();
    return app->num_params() == 0 && fn->is_uninterpreted() && !fn->is_defined();
}

bool is_skipped(size_t i, const std::vector<bool>& skip_assert, const std::vector<bool>* is_subst_def) noexcept {
    if (i < skip_assert.size() && skip_assert[i]) return true;
    if (is_subst_def && i < is_subst_def->size() && (*is_subst_def)[i]) return true;
    return false;
}

uint32_t parse_u32_idx(std::string_view s) noexcept {
    uint32_t v = 0;
    for (char c : s) {
        if (c >= '0' && c <= '9') v = v * 10u + static_cast<uint32_t>(c - '0');
    }
    return v;
}

BigInt bv_mask_p(const BigInt& v, uint32_t w) {
    if (w == 0) return BigInt(0);
    BigInt r;
    mpz_fdiv_r_2exp(r.raw(), v.raw(), static_cast<mp_bitcnt_t>(w));
    return r;
}

BigInt bv_slice_const(const BigInt& v, uint32_t w, uint32_t hi, uint32_t lo) {
    BigInt mv = bv_mask_p(v, w);
    BigInt shifted;
    mpz_fdiv_q_2exp(shifted.raw(), mv.raw(), static_cast<mp_bitcnt_t>(lo));
    return bv_mask_p(shifted, hi - lo + 1);
}

Term* mk_extract_or_const(Theory& th, Term* rhs, uint32_t hi, uint32_t lo) {
    Sort* rs = rhs->sort()->real_sort();
    uint32_t rw = rs->bitvec_width();
    if (lo == 0 && hi + 1 == rw) return rhs;
    if (rhs->is_constant()) {
        BigInt sv = bv_slice_const(rhs->as_const()->rational().numerator(), rw, hi, lo);
        return th.bitvec_const(sv, hi - lo + 1);
    }
    std::string hs = std::to_string(hi);
    std::string ls = std::to_string(lo);
    std::string_view idxs[2] = {hs, ls};
    Sort* ps[1] = {rs};
    return th.term(th.get_function_with_result(smtlib::EXTRACT, idxs, nullptr, ps), rhs);
}

void flatten_concat(Term* t, std::vector<Term*>& out, size_t& budget) {
    if (budget == 0) {
        out.push_back(t);
        return;
    }
    while (t && t->is_annotated()) t = t->as_annot()->subterm();
    if (t && t->is_application() && t->as_app()->function()->name() == smtlib::CONCAT &&
        t->as_app()->num_params() >= 2) {
        --budget;
        for (Term* p : t->as_app()->parameters()) {
            flatten_concat(p, out, budget);
        }
        return;
    }
    out.push_back(t);
}

Term* substitute_vars(Theory& th,
                      Term* body,
                      const std::unordered_map<TermVariable*, Term*>& vmap) {
    if (vmap.empty() || !body) return body;
    std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> memo;
    auto rec = [&](auto& self, Term* t, const std::unordered_set<TermVariable*>& shadowed) -> Term* {
        if (!t) return t;
        if (t->is_variable()) {
            TermVariable* tv = t->as_var();
            if (shadowed.count(tv)) return t;
            if (auto it = vmap.find(tv); it != vmap.end()) return it->second;
            return t;
        }
        if (t->is_constant()) return t;
        if (shadowed.empty()) {
            if (auto it = memo.find(t); it != memo.end()) return it->second;
        }
        Term* res = t;
        if (t->is_annotated()) {
            Term* ns = self(self, t->as_annot()->subterm(), shadowed);
            if (ns != t->as_annot()->subterm()) {
                res = th.annotated_term(t->as_annot()->annotations(), ns);
            }
        } else if (t->is_let()) {
            auto* lt = t->as_let();
            std::vector<Term*> nvals;
            bool ch = false;
            nvals.reserve(lt->values().size());
            for (Term* v : lt->values()) {
                Term* nv = self(self, v, shadowed);
                if (nv != v) ch = true;
                nvals.push_back(nv);
            }
            std::unordered_set<TermVariable*> nshad = shadowed;
            for (TermVariable* lv : lt->variables()) nshad.insert(lv);
            Term* nsub = self(self, lt->subterm(), nshad);
            if (nsub != lt->subterm()) ch = true;
            if (ch) res = th.let(lt->variables(), nvals, nsub);
        } else if (t->is_lambda()) {
            auto* lm = t->as_lambda();
            std::unordered_set<TermVariable*> nshad = shadowed;
            for (TermVariable* lv : lm->variables()) nshad.insert(lv);
            Term* nsub = self(self, lm->subterm(), nshad);
            if (nsub != lm->subterm()) res = th.lambda(lm->variables(), nsub);
        } else if (t->is_quantified()) {
            auto* q = t->as_quant();
            std::unordered_set<TermVariable*> nshad = shadowed;
            for (TermVariable* qv : q->variables()) nshad.insert(qv);
            Term* nsub = self(self, q->subformula(), nshad);
            if (nsub != q->subformula()) {
                res = q->is_forall() ? th.forall(q->variables(), nsub)
                                     : th.exists(q->variables(), nsub);
            }
        } else if (t->is_application()) {
            auto* app = t->as_app();
            size_t n = app->num_params();
            if (n > 0) {
                std::vector<Term*> nps;
                nps.reserve(n);
                bool ch = false;
                for (Term* p : app->parameters()) {
                    Term* np = self(self, p, shadowed);
                    if (np != p) ch = true;
                    nps.push_back(np);
                }
                if (ch) res = th.term(app->function(), nps);
            }
        }
        if (shadowed.empty()) memo.emplace(t, res);
        return res;
    };
    std::unordered_set<TermVariable*> empty;
    return rec(rec, body, empty);
}

struct TermPairKeyP {
    Term* a;
    Term* b;
    bool operator==(const TermPairKeyP& o) const noexcept { return a == o.a && b == o.b; }
};
struct TermPairKeyPHash {
    size_t operator()(const TermPairKeyP& k) const noexcept {
        size_t h1 = std::hash<Term*>{}(k.a);
        size_t h2 = std::hash<Term*>{}(k.b);
        return h1 ^ (h2 + 0x9e3779b97f4a7c15ULL + (h1 << 6) + (h1 >> 2));
    }
};

} // namespace

bool BvPreproc::apply_intro_pow2(Theory& th,
                                 BvRewriter& rewriter,
                                 std::vector<Term*>& assertions,
                                 const std::vector<bool>& skip_assert,
                                 const std::vector<bool>* is_subst_def,
                                 TerminationRequest* term_req) {
    if (assertions.empty()) return false;

    std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> cache;
    uint64_t steps = 0;
    bool any_changed = false;

    auto rewrite_eq = [&](Term* node) -> Term* {
        auto* app = node->as_app();
        if (app->num_params() != 2) return node;
        Term* lhs = app->param(0);
        Term* rhs = app->param(1);
        while (lhs && lhs->is_annotated()) lhs = lhs->as_annot()->subterm();
        while (rhs && rhs->is_annotated()) rhs = rhs->as_annot()->subterm();
        if (!lhs || !rhs) return node;
        Sort* rs = lhs->sort()->real_sort();
        if (!rs->is_bitvec_sort()) return node;
        uint32_t w = rs->bitvec_width();
        if (w < 2) return node;

        Term* bv_and = nullptr;
        if (is_bv_zero(lhs)) bv_and = rhs;
        else if (is_bv_zero(rhs)) bv_and = lhs;
        else return node;

        if (!bv_and->is_application()) return node;
        auto* aand = bv_and->as_app();
        if (aand->function()->name() != smtlib::BVAND || aand->num_params() != 2) return node;
        Term* a = aand->param(0);
        Term* b = aand->param(1);
        if (a == b) return node;

        Sort* s2[2] = {rs, rs};
        FunctionSymbol* bvadd_f = th.get_function(smtlib::BVADD, s2);
        BigInt one(1);
        Term* one_t = th.bitvec_const(one, w);
        Term* x = nullptr;
        if (rewriter.rewrite(th.mk_eq(a, th.term(bvadd_f, b, one_t)), {}, term_req) == th.true_term()) {
            x = a;
        } else if (rewriter.rewrite(th.mk_eq(b, th.term(bvadd_f, a, one_t)), {}, term_req) == th.true_term()) {
            x = b;
        } else {
            return node;
        }

        FunctionSymbol* bvshl_f = th.get_function(smtlib::BVSHL, s2);
        Term* sk = th.term(th.get_or_create_fresh_aux_fun("@bvpow2", {}, rs));
        Term* sh = th.term(bvshl_f, one_t, sk);
        return th.mk_eq(x, sh);
    };

    auto pow2_rec = [&](auto& self, Term* node) -> Term* {
        if (term_req && (++steps & 4095u) == 0 && term_req->is_termination_requested()) {
            throw BvTimeout{};
        }
        while (node && node->is_annotated()) node = node->as_annot()->subterm();
        if (!node || !node->is_application()) return node;
        if (auto it = cache.find(node); it != cache.end()) return it->second;

        Term* res = node;
        auto* app = node->as_app();
        std::string_view fn = app->function()->name();
        if (fn == smtlib::AND && app->num_params() >= 1) {
            bool ch = false;
            std::vector<Term*> children;
            children.reserve(app->num_params());
            for (Term* c : app->parameters()) {
                Term* nc = self(self, c);
                if (nc != c) ch = true;
                children.push_back(nc);
            }
            if (ch) res = th.mk_and(children);
        } else if (fn == smtlib::EQUALS && app->num_params() == 2) {
            res = rewrite_eq(node);
        }
        cache.emplace(node, res);
        return res;
    };

    for (size_t i = 0; i < assertions.size(); ++i) {
        if (is_skipped(i, skip_assert, is_subst_def)) continue;
        Term* cur = assertions[i];
        if (!cur || cur == th.true_term() || cur == th.false_term()) continue;
        Term* nxt = pow2_rec(pow2_rec, cur);
        if (nxt != cur) {
            assertions[i] = nxt;
            any_changed = true;
        }
    }
    return any_changed;
}

bool BvPreproc::apply_elim_lambda(Theory& th,
                                  std::vector<Term*>& assertions,
                                  const std::vector<bool>& skip_assert,
                                  const std::vector<bool>* is_subst_def,
                                  TerminationRequest* term_req) {
    if (assertions.empty()) return false;
    std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> memo;
    uint64_t steps = 0;
    bool any_changed = false;

    auto reduce = [&](auto& self, Term* t) -> Term* {
        if (term_req && (++steps & 4095u) == 0 && term_req->is_termination_requested()) {
            throw BvTimeout{};
        }
        if (!t || t->is_constant() || t->is_variable()) return t;
        if (auto it = memo.find(t); it != memo.end()) return it->second;

        Term* res = t;
        if (t->is_annotated()) {
            Term* ns = self(self, t->as_annot()->subterm());
            if (ns != t->as_annot()->subterm()) {
                res = th.annotated_term(t->as_annot()->annotations(), ns);
            }
        } else if (t->is_lambda()) {
            auto* lm = t->as_lambda();
            Term* ns = self(self, lm->subterm());
            if (ns != lm->subterm()) res = th.lambda(lm->variables(), ns);
        } else if (t->is_application()) {
            auto* app = t->as_app();
            size_t n = app->num_params();
            if (n > 0) {
                std::vector<Term*> nps;
                nps.reserve(n);
                bool ch = false;
                for (Term* p : app->parameters()) {
                    Term* np = self(self, p);
                    if (np != p) ch = true;
                    nps.push_back(np);
                }
                if (app->function()->name() == smtlib::SELECT && n == 2) {
                    Term* arr = nps[0];
                    while (arr && arr->is_annotated()) arr = arr->as_annot()->subterm();
                    auto has_lam_head = [](auto&& self_h, Term* x, int d) -> bool {
                        if (!x || d > 16) return false;
                        while (x && x->is_annotated()) x = x->as_annot()->subterm();
                        if (!x) return false;
                        if (x->is_lambda()) return x->as_lambda()->variables().size() == 1;
                        if (!x->is_application()) return false;
                        auto* xa = x->as_app();
                        std::string_view xn = xa->function()->name();
                        if (xn == smtlib::STORE && xa->num_params() == 3) return self_h(self_h, xa->param(0), d + 1);
                        if (xn == smtlib::ITE && xa->num_params() == 3) {
                            return self_h(self_h, xa->param(1), d + 1) || self_h(self_h, xa->param(2), d + 1);
                        }
                        return false;
                    };
                    if (arr && arr->is_lambda()) {
                        auto* lm = arr->as_lambda();
                        if (lm->variables().size() == 1) {
                            std::unordered_map<TermVariable*, Term*> vmap;
                            vmap.emplace(lm->variables()[0], nps[1]);
                            Term* beta = substitute_vars(th, lm->subterm(), vmap);
                            res = self(self, beta);
                            memo.emplace(t, res);
                            return res;
                        }
                    } else if (arr && arr->is_application() &&
                               arr->as_app()->function()->name() == smtlib::STORE &&
                               arr->as_app()->num_params() == 3 &&
                               has_lam_head(has_lam_head, arr->as_app()->param(0), 0)) {
                        auto* sa = arr->as_app();
                        Term* sel_base = th.term(app->function(), sa->param(0), nps[1]);
                        Term* expanded = th.mk_ite(th.mk_eq(nps[1], sa->param(1)), sa->param(2), sel_base);
                        res = self(self, expanded);
                        memo.emplace(t, res);
                        return res;
                    } else if (arr && arr->is_application() &&
                               arr->as_app()->function()->name() == smtlib::ITE &&
                               arr->as_app()->num_params() == 3 &&
                               (has_lam_head(has_lam_head, arr->as_app()->param(1), 0) ||
                                has_lam_head(has_lam_head, arr->as_app()->param(2), 0))) {
                        auto* ia = arr->as_app();
                        Term* s1 = th.term(app->function(), ia->param(1), nps[1]);
                        Term* s2 = th.term(app->function(), ia->param(2), nps[1]);
                        res = self(self, th.mk_ite(ia->param(0), s1, s2));
                        memo.emplace(t, res);
                        return res;
                    }
                }
                if (ch) res = th.term(app->function(), nps);
            }
        }
        memo.emplace(t, res);
        return res;
    };

    for (size_t i = 0; i < assertions.size(); ++i) {
        if (is_skipped(i, skip_assert, is_subst_def)) continue;
        Term* a = assertions[i];
        if (!a || a == th.true_term() || a == th.false_term()) continue;
        Term* na = reduce(reduce, a);
        if (na != a) {
            assertions[i] = na;
            any_changed = true;
        }
    }
    return any_changed;
}

bool BvPreproc::apply_elim_udiv(Theory& th,
                                std::vector<Term*>& assertions,
                                const std::vector<bool>& skip_assert,
                                const std::vector<bool>* is_subst_def,
                                TerminationRequest* term_req) {
    if (assertions.empty()) return false;
    std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> memo;
    std::unordered_map<TermPairKeyP, std::pair<Term*, Term*>, TermPairKeyPHash> qr_cache;
    std::vector<Term*> new_axioms;
    uint64_t steps = 0;
    bool any_changed = false;

    auto get_qr = [&](Term* a, Term* b) -> std::pair<Term*, Term*> {
        TermPairKeyP key{a, b};
        if (auto it = qr_cache.find(key); it != qr_cache.end()) return it->second;
        Sort* rs = a->sort()->real_sort();
        uint32_t w = rs->bitvec_width();
        Term* q = th.term(th.get_or_create_fresh_aux_fun("@udiv_q", {}, rs));
        Term* r = th.term(th.get_or_create_fresh_aux_fun("@udiv_r", {}, rs));
        Term* zero = th.bitvec_const(BigInt(0), w);
        Term* ones = th.bitvec_const(BigInt::pow2(w) - BigInt(1), w);
        Sort* s2[2] = {rs, rs};
        Term* b_eq_0 = th.mk_eq(b, zero);
        Term* b_ne_0 = th.mk_not(b_eq_0);
        Term* qb = th.term(th.get_function(smtlib::BVMUL, s2), q, b);
        Term* qbr = th.term(th.get_function(smtlib::BVADD, s2), qb, r);
        Term* r_lt_b = th.term(th.get_function(smtlib::BVULT, s2), r, b);
        Term* umulo = th.term(th.get_function(smtlib::BVUMULO, s2), q, b);
        Term* uaddo = th.term(th.get_function(smtlib::BVUADDO, s2), qb, r);
        new_axioms.push_back(th.mk_implies(b_ne_0, th.mk_eq(qbr, a)));
        new_axioms.push_back(th.mk_implies(b_ne_0, r_lt_b));
        new_axioms.push_back(th.mk_implies(b_eq_0, th.mk_eq(q, ones)));
        new_axioms.push_back(th.mk_implies(b_eq_0, th.mk_eq(r, a)));
        new_axioms.push_back(th.mk_not(umulo));
        new_axioms.push_back(th.mk_not(uaddo));
        qr_cache.emplace(key, std::make_pair(q, r));
        return {q, r};
    };

    auto rewrite_dag = [&](Term* root) -> Term* {
        struct Frame { Term* t; bool post; };
        std::vector<Frame> st{{root, false}};
        std::vector<Term*> rstack;
        while (!st.empty()) {
            if (term_req && (++steps & 4095u) == 0 && term_req->is_termination_requested()) {
                throw BvTimeout{};
            }
            Frame fr = st.back();
            st.pop_back();
            Term* t = fr.t;
            while (t && t->is_annotated()) t = t->as_annot()->subterm();
            if (!fr.post) {
                if (!t || !t->is_application()) {
                    rstack.push_back(t);
                    continue;
                }
                if (auto it = memo.find(t); it != memo.end()) {
                    rstack.push_back(it->second);
                    continue;
                }
                auto* app = t->as_app();
                size_t n = app->num_params();
                if (n == 0) {
                    memo.emplace(t, t);
                    rstack.push_back(t);
                    continue;
                }
                st.push_back({t, true});
                for (size_t i = n; i > 0; --i) st.push_back({app->param(i - 1), false});
            } else {
                auto* app = t->as_app();
                size_t n = app->num_params();
                size_t base = rstack.size() - n;
                std::string_view fn = app->function()->name();
                Term* res = nullptr;
                if ((fn == smtlib::BVUDIV || fn == smtlib::BVUREM) && n == 2 &&
                    rstack[base]->sort()->real_sort()->is_bitvec_sort() &&
                    rstack[base]->sort()->real_sort()->bitvec_width() > 0) {
                    auto [q, r] = get_qr(rstack[base], rstack[base + 1]);
                    res = (fn == smtlib::BVUDIV) ? q : r;
                } else {
                    bool ch = false;
                    for (size_t i = 0; i < n; ++i) {
                        if (rstack[base + i] != app->param(i)) { ch = true; break; }
                    }
                    res = ch ? th.term(app->function(),
                                       std::span<Term* const>(rstack.data() + base, n))
                             : t;
                }
                rstack.resize(base);
                memo.emplace(t, res);
                rstack.push_back(res);
            }
        }
        return rstack.back();
    };

    const size_t orig_n = assertions.size();
    for (size_t i = 0; i < orig_n; ++i) {
        if (is_skipped(i, skip_assert, is_subst_def)) continue;
        Term* a = assertions[i];
        if (!a || a == th.true_term() || a == th.false_term()) continue;
        Term* na = rewrite_dag(a);
        if (na != a) {
            assertions[i] = na;
            any_changed = true;
        }
    }
    if (!new_axioms.empty()) {
        assertions.insert(assertions.end(), new_axioms.begin(), new_axioms.end());
        any_changed = true;
    }
    return any_changed;
}

PreprocResult BvPreproc::apply_concat_slice_subst(Theory& th,
                                                  BvRewriter& rewriter,
                                                  std::vector<Term*>& assertions,
                                                  const std::vector<bool>& skip_assert,
                                                  const std::vector<bool>& is_subst_def,
                                                  SubstMap& subst_map,
                                                  std::vector<Term*>& subst_undo,
                                                  TermSet& declared_consts,
                                                  TerminationRequest* term_req) {
    struct SliceEq {
        uint32_t hi;
        uint32_t lo;
        Term* rhs;
    };
    std::map<uint32_t, std::pair<Term*, std::vector<SliceEq>>> slice_groups;
    bool changed = false;
    uint64_t steps = 0;

    auto commit_subst = [&](Term* var, Term* rhs) -> bool {
        if (!var || !rhs || subst_map.count(var)) return false;
        rhs = rewriter.rewrite(rhs, subst_map, term_req);
        if (BvRewriter::occurs_in_with_subst(var, rhs, subst_map)) return false;
        subst_map.emplace(var, rhs);
        subst_undo.push_back(var);
        declared_consts.insert(var);
        changed = true;
        return true;
    };

    auto try_concat_side = [&](Term* cat, Term* rhs) -> PreprocResult {
        while (cat && cat->is_annotated()) cat = cat->as_annot()->subterm();
        if (!cat || !cat->is_application()) return PreprocResult::NO_CHANGE;
        auto* ca = cat->as_app();
        std::string_view cn = ca->function()->name();

        // zero_extend / sign_extend equated to a constant.
        if ((cn == smtlib::ZERO_EXTEND || cn == smtlib::SIGN_EXTEND) &&
            ca->num_params() == 1 && ca->function()->indices().size() == 1 &&
            rhs->is_constant()) {
            Term* v = ca->param(0);
            uint32_t vw = v->sort()->real_sort()->bitvec_width();
            uint32_t ext = parse_u32_idx(ca->function()->indices()[0]);
            uint32_t rw = vw + ext;
            BigInt rv = bv_mask_p(rhs->as_const()->rational().numerator(), rw);
            if (cn == smtlib::ZERO_EXTEND) {
                BigInt hi_bits = (ext > 0) ? bv_slice_const(rv, rw, rw - 1, vw) : BigInt(0);
                if (!hi_bits.is_zero()) return PreprocResult::UNSAT;
            } else if (ext > 0) {
                BigInt upper = bv_slice_const(rv, rw, rw - 1, vw - 1);
                BigInt all_u = BigInt::pow2(ext + 1) - BigInt(1);
                if (!upper.is_zero() && upper != all_u) return PreprocResult::UNSAT;
            }
            if (is_const_var_p(v) && !subst_map.count(v)) {
                BigInt lo_val = bv_slice_const(rv, rw, vw - 1, 0);
                if (commit_subst(v, th.bitvec_const(lo_val, vw))) return PreprocResult::CHANGED;
            }
            return PreprocResult::NO_CHANGE;
        }

        if (cn != smtlib::CONCAT || ca->num_params() < 2) return PreprocResult::NO_CHANGE;
        std::vector<Term*> parts;
        size_t budget = 32;
        flatten_concat(cat, parts, budget);
        if (parts.size() < 2 || parts.size() > 32) return PreprocResult::NO_CHANGE;

        uint32_t total_w = cat->sort()->real_sort()->bitvec_width();
        uint32_t cur_hi = total_w;
        if (rhs->is_constant()) {
            BigInt rv = bv_mask_p(rhs->as_const()->rational().numerator(), total_w);
            std::unordered_map<Term*, BigInt, TermPtrHash, TermPtrEq> assigned;
            bool any_var = false;
            bool ok = true;
            for (Term* p : parts) {
                uint32_t pw = p->sort()->real_sort()->bitvec_width();
                uint32_t hi = cur_hi - 1;
                uint32_t lo = cur_hi - pw;
                cur_hi = lo;
                BigInt sv = bv_slice_const(rv, total_w, hi, lo);
                if (p->is_constant()) {
                    if (bv_mask_p(p->as_const()->rational().numerator(), pw) != sv) {
                        return PreprocResult::UNSAT;
                    }
                } else if (is_const_var_p(p) && !subst_map.count(p)) {
                    auto [it, ins] = assigned.emplace(p, sv);
                    if (!ins && it->second != sv) return PreprocResult::UNSAT;
                    any_var = true;
                } else {
                    ok = false;
                }
            }
            if (any_var && ok) {
                bool local_ch = false;
                for (const auto& [v, sv] : assigned) {
                    uint32_t vw = v->sort()->real_sort()->bitvec_width();
                    if (commit_subst(v, th.bitvec_const(sv, vw))) local_ch = true;
                }
                return local_ch ? PreprocResult::CHANGED : PreprocResult::NO_CHANGE;
            }
            // Even when some slices are complex terms, still commit any unambiguous 0-arity vars.
            if (any_var) {
                bool local_ch = false;
                for (const auto& [v, sv] : assigned) {
                    uint32_t vw = v->sort()->real_sort()->bitvec_width();
                    if (commit_subst(v, th.bitvec_const(sv, vw))) local_ch = true;
                }
                if (local_ch) return PreprocResult::CHANGED;
            }
            return PreprocResult::NO_CHANGE;
        }

        // General `(= (concat ... v ...) rhs)`: any unsubstituted 0-arity BV var in `parts`
        // that does not occur in `rhs` is uniquely determined by its slice of `rhs`
        // (and the original equality assertion remains asserted to enforce all other parts).
        TermSet seen_vars;
        std::vector<std::tuple<Term*, uint32_t, uint32_t>> bindings;
        bindings.reserve(parts.size());
        cur_hi = total_w;
        for (Term* p : parts) {
            uint32_t pw = p->sort()->real_sort()->bitvec_width();
            uint32_t hi = cur_hi - 1;
            uint32_t lo = cur_hi - pw;
            cur_hi = lo;
            if (!is_const_var_p(p) || subst_map.count(p)) continue;
            if (!seen_vars.insert(p).second) continue;
            if (BvRewriter::occurs_in_with_subst(p, rhs, subst_map)) continue;
            bindings.emplace_back(p, hi, lo);
        }
        bool local_ch = false;
        for (const auto& [v, hi, lo] : bindings) {
            if (commit_subst(v, mk_extract_or_const(th, rhs, hi, lo))) local_ch = true;
        }
        return local_ch ? PreprocResult::CHANGED : PreprocResult::NO_CHANGE;
    };

    for (size_t i = 0; i < assertions.size(); ++i) {
        if (term_req && (++steps & 1023u) == 0 && term_req->is_termination_requested()) {
            throw BvTimeout{};
        }
        if (is_skipped(i, skip_assert, &is_subst_def)) continue;
        Term* a = assertions[i];
        while (a && a->is_annotated()) a = a->as_annot()->subterm();
        if (!a || !a->is_application()) continue;
        auto* app = a->as_app();
        if (app->function()->name() != smtlib::EQUALS || app->num_params() != 2) continue;
        Term* lhs = app->param(0);
        Term* rhs = app->param(1);
        if (!lhs->sort()->real_sort()->is_bitvec_sort()) continue;

        PreprocResult r = try_concat_side(lhs, rhs);
        if (r == PreprocResult::UNSAT) return PreprocResult::UNSAT;
        if (r == PreprocResult::NO_CHANGE) {
            r = try_concat_side(rhs, lhs);
            if (r == PreprocResult::UNSAT) return PreprocResult::UNSAT;
        }

        // Collect slice equalities `(= ((_ extract hi lo) v) rhs)` for full reconstruction.
        auto collect_slice = [&](Term* s_side, Term* val) {
            while (s_side && s_side->is_annotated()) s_side = s_side->as_annot()->subterm();
            if (!s_side || !s_side->is_application()) return;
            auto* sa = s_side->as_app();
            if (sa->function()->name() != smtlib::EXTRACT || sa->num_params() != 1 ||
                sa->function()->indices().size() != 2) {
                return;
            }
            Term* v = sa->param(0);
            if (!is_const_var_p(v) || subst_map.count(v)) return;
            if (BvRewriter::occurs_in_with_subst(v, val, subst_map)) return;
            uint32_t hi = parse_u32_idx(sa->function()->indices()[0]);
            uint32_t lo = parse_u32_idx(sa->function()->indices()[1]);
            auto& entry = slice_groups[v->id()];
            entry.first = v;
            entry.second.push_back({hi, lo, val});
        };
        collect_slice(lhs, rhs);
        collect_slice(rhs, lhs);
    }

    // Reconstruct variables whose disjoint slices cover the full width [0, w-1].
    for (auto& [vid, pair] : slice_groups) {
        (void)vid;
        Term* v = pair.first;
        if (subst_map.count(v)) continue;
        uint32_t w = v->sort()->real_sort()->bitvec_width();
        auto& slices = pair.second;
        if (slices.size() < 2) continue;

        // Detect conflicting overlapping constant slices immediately.
        for (size_t i = 0; i < slices.size(); ++i) {
            if (!slices[i].rhs->is_constant()) continue;
            uint32_t wi = slices[i].hi - slices[i].lo + 1;
            BigInt vi = bv_mask_p(slices[i].rhs->as_const()->rational().numerator(), wi);
            for (size_t j = i + 1; j < slices.size(); ++j) {
                if (!slices[j].rhs->is_constant()) continue;
                uint32_t ov_lo = std::max(slices[i].lo, slices[j].lo);
                uint32_t ov_hi = std::min(slices[i].hi, slices[j].hi);
                if (ov_lo > ov_hi) continue;
                uint32_t wj = slices[j].hi - slices[j].lo + 1;
                BigInt vj = bv_mask_p(slices[j].rhs->as_const()->rational().numerator(), wj);
                BigInt ci = bv_slice_const(vi, wi, ov_hi - slices[i].lo, ov_lo - slices[i].lo);
                BigInt cj = bv_slice_const(vj, wj, ov_hi - slices[j].lo, ov_lo - slices[j].lo);
                if (ci != cj) return PreprocResult::UNSAT;
            }
        }

        // Build exact disjoint cover from LSB (0) to MSB (w-1), preferring constant slices.
        std::sort(slices.begin(), slices.end(), [](const SliceEq& a, const SliceEq& b) {
            if (a.lo != b.lo) return a.lo < b.lo;
            if (a.rhs->is_constant() != b.rhs->is_constant()) return a.rhs->is_constant();
            return a.hi > b.hi;
        });
        std::vector<SliceEq> cover;
        uint32_t pos = 0;
        for (const auto& s : slices) {
            if (s.lo == pos) {
                cover.push_back(s);
                pos = s.hi + 1;
                if (pos == w) break;
            }
        }
        if (pos != w || cover.empty()) continue;

        // Fold consecutive constant slices cleanly when building (concat msb ... lsb).
        std::vector<Term*> parts;
        parts.reserve(cover.size());
        for (const auto& s : cover) {
            if (!parts.empty() && parts.back()->is_constant() && s.rhs->is_constant()) {
                uint32_t lw = parts.back()->sort()->real_sort()->bitvec_width();
                uint32_t hw = s.rhs->sort()->real_sort()->bitvec_width();
                BigInt lv = bv_mask_p(parts.back()->as_const()->rational().numerator(), lw);
                BigInt hv = bv_mask_p(s.rhs->as_const()->rational().numerator(), hw);
                parts.back() = th.bitvec_const(hv * BigInt::pow2(lw) + lv, lw + hw);
            } else {
                parts.push_back(s.rhs);
            }
        }
        Term* acc = parts[0];
        for (size_t k = 1; k < parts.size(); ++k) {
            Sort* sc[2] = {parts[k]->sort()->real_sort(), acc->sort()->real_sort()};
            acc = th.term(th.get_function(smtlib::CONCAT, sc), parts[k], acc);
        }
        commit_subst(v, acc);
    }

    return changed ? PreprocResult::CHANGED : PreprocResult::NO_CHANGE;
}

bool BvPreproc::apply_embedded_constraints(Theory& th,
                                           std::vector<Term*>& assertions,
                                           const std::vector<bool>& skip_assert,
                                           const std::vector<bool>* is_subst_def,
                                           TerminationRequest* term_req) {
    std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> subst;
    std::unordered_map<Term*, size_t, TermPtrHash, TermPtrEq> source_idx;
    uint32_t min_id = UINT32_MAX;

    for (size_t i = 0; i < assertions.size(); ++i) {
        if (is_skipped(i, skip_assert, is_subst_def)) continue;
        Term* a = assertions[i];
        if (!a) continue;
        while (a->is_annotated()) a = a->as_annot()->subterm();
        if (a == th.true_term() || a == th.false_term()) continue;
        bool neg = false;
        Term* key = a;
        if (a->is_application() && a->as_app()->function()->name() == smtlib::NOT &&
            a->as_app()->num_params() == 1) {
            neg = true;
            key = a->as_app()->param(0);
            while (key->is_annotated()) key = key->as_annot()->subterm();
        }
        if (key == th.true_term() || key == th.false_term()) continue;
        if (key->is_application() && key->as_app()->function()->name() == smtlib::AND && !neg) continue;
        if (subst.try_emplace(key, neg ? th.false_term() : th.true_term()).second) {
            source_idx[key] = i;
            if (key->id() < min_id) min_id = key->id();
        }
    }
    if (subst.empty()) return false;

    bool any_changed = false;
    uint64_t steps = 0;
    // Shared DAG memo across all assertions for strict subterms (!at_root):
    // In a finite term DAG, assertion i cannot contain itself as a proper subterm,
    // so strict subterm substitutions are independent of `my_idx`.
    std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> shared_memo;

    auto subst_term = [&](Term* root, size_t my_idx) -> Term* {
        struct Frame { Term* t; bool post; bool at_root; };
        std::vector<Frame> st;
        std::vector<Term*> rstack;
        st.push_back({root, false, true});

        while (!st.empty()) {
            if (term_req && (++steps & 4095u) == 0 && term_req->is_termination_requested()) {
                throw BvTimeout{};
            }
            Frame fr = st.back();
            st.pop_back();
            Term* t = fr.t;
            if (!fr.post) {
                while (t->is_annotated()) t = t->as_annot()->subterm();
                if (!fr.at_root) {
                    if (auto sit = subst.find(t); sit != subst.end()) {
                        auto src_it = source_idx.find(t);
                        if (src_it != source_idx.end() && src_it->second != my_idx) {
                            rstack.push_back(sit->second);
                            continue;
                        }
                    }
                    if (auto mit = shared_memo.find(t); mit != shared_memo.end()) {
                        rstack.push_back(mit->second);
                        continue;
                    }
                }
                if (t->id() < min_id || !t->is_application()) {
                    rstack.push_back(t);
                    continue;
                }
                auto* app = t->as_app();
                std::string_view fn = app->function()->name();
                size_t n = app->num_params();
                if (n == 0) {
                    rstack.push_back(t);
                    continue;
                }
                st.push_back({t, true, fr.at_root});
                for (size_t k = n; k > 0; --k) {
                    bool child_root = fr.at_root && (fn == smtlib::NOT && n == 1);
                    st.push_back({app->param(k - 1), false, child_root});
                }
            } else {
                auto* app = t->as_app();
                size_t n = app->num_params();
                size_t base = rstack.size() - n;
                bool ch = false;
                for (size_t k = 0; k < n; ++k) {
                    if (rstack[base + k] != app->param(k)) { ch = true; break; }
                }
                Term* res = ch ? th.term(app->function(), std::span<Term* const>(rstack.data() + base, n)) : t;
                rstack.resize(base);
                if (!fr.at_root) shared_memo[t] = res;
                rstack.push_back(res);
            }
        }
        return rstack.back();
    };

    for (size_t i = 0; i < assertions.size(); ++i) {
        if (is_skipped(i, skip_assert, is_subst_def)) continue;
        Term* a = assertions[i];
        if (!a || a == th.true_term() || a == th.false_term()) continue;
        Term* raw = a;
        while (raw->is_annotated()) raw = raw->as_annot()->subterm();
        bool is_neg = raw->is_application() && raw->as_app()->function()->name() == smtlib::NOT &&
                      raw->as_app()->num_params() == 1;
        Term* core = is_neg ? raw->as_app()->param(0) : raw;
        while (core->is_annotated()) core = core->as_annot()->subterm();
        if (!core->is_application() || core->as_app()->num_params() == 0) continue;
        Term* na = subst_term(raw, i);
        if (na != raw) {
            assertions[i] = na;
            any_changed = true;
        }
    }
    return any_changed;
}

bool BvPreproc::apply_skeleton_preproc(Theory& th,
                                       std::vector<Term*>& assertions,
                                       const std::vector<bool>& skip_assert,
                                       std::string_view backend,
                                       const std::vector<bool>* is_subst_def,
                                       TermSet* out_seen_backbone,
                                       TerminationRequest* term_req) {
    if ((backend != "cadical" && backend != "auto" && !backend.empty()) || !has_cadical_backend()) {
        return false;
    }
    size_t active_cnt = 0;
    for (size_t i = 0; i < assertions.size(); ++i) {
        if (is_skipped(i, skip_assert, is_subst_def)) continue;
        if (assertions[i] && assertions[i] != th.true_term()) ++active_cnt;
    }
    if (active_cnt < 2 || active_cnt > 4000) return false;
    bool saw_bool_connective = false;
    for (size_t i = 0; i < assertions.size() && !saw_bool_connective; ++i) {
        if (is_skipped(i, skip_assert, is_subst_def)) continue;
        Term* a = assertions[i];
        if (!a || a == th.true_term()) continue;
        while (a->is_annotated()) a = a->as_annot()->subterm();
        if (!a->is_application()) continue;
        auto* app = a->as_app();
        std::string_view fn = app->function()->name();
        if (fn == smtlib::OR || fn == smtlib::IMPLIES || fn == smtlib::XOR ||
            (fn == smtlib::ITE && app->num_params() == 3 && a->sort()->is_bool_sort()) ||
            (fn == smtlib::EQUALS && app->num_params() == 2 && app->param(0)->sort()->is_bool_sort()) ||
            (fn == smtlib::DISTINCT && app->num_params() == 2 && app->param(0)->sort()->is_bool_sort())) {
            saw_bool_connective = true;
        }
    }
    if (!saw_bool_connective) return false;

    struct SilentLogProxy final : LogProxy {
        SilentLogProxy() { level_ = LOGLEVEL_OFF; }
        void log(int, const std::string&) override {}
    } null_log;
    auto sat = make_sat_solver("cadical", th, null_log, term_req);
    if (term_req) {
        sat->set_terminate(term_req, [](void* s) -> int {
            auto* tr = static_cast<TerminationRequest*>(s);
            return (tr && tr->is_termination_requested()) ? 1 : 0;
        });
    }
    AigMgr aig;
    AigCnfEncoder enc(aig, *sat);
    enc.set_term_req(term_req);

    std::unordered_map<Term*, AigLit, TermPtrHash, TermPtrEq> cache;
    std::vector<std::pair<AigLit, Term*>> leaf_terms;
    TermSet existing_asserts;
    if (out_seen_backbone) existing_asserts = *out_seen_backbone;
    const size_t max_nodes = 150000;
    uint64_t steps = 0;

    auto build_skel = [&](Term* root) -> AigLit {
        struct Frame { Term* t; bool post; };
        std::vector<Frame> st{{root, false}};
        std::vector<AigLit> rstack;
        while (!st.empty()) {
            if (term_req && (++steps & 4095u) == 0 && term_req->is_termination_requested()) {
                throw BvTimeout{};
            }
            if (aig.num_nodes() > max_nodes) return AIG_NULL;
            Frame fr = st.back();
            st.pop_back();
            Term* t = fr.t;
            while (t->is_annotated()) t = t->as_annot()->subterm();
            if (!fr.post) {
                if (t == th.true_term()) { rstack.push_back(AIG_TRUE); continue; }
                if (t == th.false_term()) { rstack.push_back(AIG_FALSE); continue; }
                if (auto it = cache.find(t); it != cache.end()) { rstack.push_back(it->second); continue; }
                if (!t->is_application()) {
                    AigLit v = aig.mk_var();
                    cache[t] = v;
                    leaf_terms.emplace_back(v, t);
                    rstack.push_back(v);
                    continue;
                }
                auto* app = t->as_app();
                std::string_view fn = app->function()->name();
                size_t n = app->num_params();
                bool is_bool_eq = (fn == smtlib::EQUALS && n == 2 && app->param(0)->sort()->is_bool_sort());
                bool is_bool_dist = (fn == smtlib::DISTINCT && n == 2 && app->param(0)->sort()->is_bool_sort());
                bool is_bool_ite = (fn == smtlib::ITE && n == 3 && t->sort()->is_bool_sort());
                if (is_bool_skeleton_op(fn, n) || is_bool_eq || is_bool_dist || is_bool_ite) {
                    st.push_back({t, true});
                    for (size_t k = n; k > 0; --k) st.push_back({app->param(k - 1), false});
                } else {
                    AigLit v = aig.mk_var();
                    cache[t] = v;
                    leaf_terms.emplace_back(v, t);
                    rstack.push_back(v);
                }
            } else {
                auto* app = t->as_app();
                std::string_view fn = app->function()->name();
                size_t n = app->num_params();
                size_t base = rstack.size() - n;
                AigLit res = AIG_TRUE;
                if (fn == smtlib::NOT) {
                    res = aig.mk_not(rstack[base]);
                } else if (fn == smtlib::AND) {
                    res = AIG_TRUE;
                    for (size_t k = 0; k < n; ++k) res = aig.mk_and(res, rstack[base + k]);
                } else if (fn == smtlib::OR) {
                    res = AIG_FALSE;
                    for (size_t k = 0; k < n; ++k) res = aig.mk_or(res, rstack[base + k]);
                } else if (fn == smtlib::IMPLIES) {
                    res = rstack[base + n - 1];
                    for (int k = static_cast<int>(n) - 2; k >= 0; --k) {
                        res = aig.mk_implies(rstack[base + static_cast<size_t>(k)], res);
                    }
                } else if (fn == smtlib::XOR) {
                    res = rstack[base];
                    for (size_t k = 1; k < n; ++k) res = aig.mk_xor(res, rstack[base + k]);
                } else if (fn == smtlib::ITE) {
                    res = aig.mk_ite(rstack[base], rstack[base + 1], rstack[base + 2]);
                } else if (fn == smtlib::EQUALS) {
                    res = aig.mk_iff(rstack[base], rstack[base + 1]);
                } else if (fn == smtlib::DISTINCT) {
                    res = aig.mk_xor(rstack[base], rstack[base + 1]);
                }
                rstack.resize(base);
                cache[t] = res;
                rstack.push_back(res);
            }
        }
        return rstack.back();
    };

    for (size_t i = 0; i < assertions.size(); ++i) {
        if (is_skipped(i, skip_assert, is_subst_def)) continue;
        Term* a = assertions[i];
        if (!a || a == th.true_term()) continue;
        while (a->is_annotated()) a = a->as_annot()->subterm();
        existing_asserts.insert(a);
        AigLit lit = build_skel(a);
        if (lit == AIG_NULL) return false;
        if (lit == AIG_FALSE) return true;
        enc.assert_aig(lit, 0);
    }

    int sres = sat->simplify();
    if (sres == SatSolver::UNSAT) {
        return true;
    }
    if (term_req && term_req->is_termination_requested()) {
        throw BvTimeout{};
    }

    for (const auto& [al, term] : leaf_terms) {
        int32_t sl = enc.encode(al);
        int fx = sat->fixed(sl);
        if (fx == 0) continue;
        Term* implied = (fx > 0) ? term : th.mk_not(term);
        if (existing_asserts.insert(implied).second) {
            if (out_seen_backbone) out_seen_backbone->insert(implied);
            assertions.push_back(implied);
        }
    }
    return false;
}

namespace {

BigInt bv_signed_val(const BigInt& v, uint32_t w) {
    BigInt mv = bv_mask_p(v, w);
    if (w == 0) return BigInt(0);
    BigInt half(1);
    mpz_mul_2exp(half.raw(), half.raw(), static_cast<mp_bitcnt_t>(w - 1));
    if (mv >= half) {
        BigInt mod(1);
        mpz_mul_2exp(mod.raw(), mod.raw(), static_cast<mp_bitcnt_t>(w));
        return mv - mod;
    }
    return mv;
}

bool match_bv_cmp_op(Term* c, bool signed_mode, bool& strict, bool& neg_pol, Term*& lhs, Term*& rhs) {
    neg_pol = false;
    while (c && c->is_application() && c->as_app()->function()->name() == smtlib::NOT &&
           c->as_app()->num_params() == 1) {
        neg_pol = !neg_pol;
        c = c->as_app()->param(0);
    }
    if (!c || !c->is_application() || c->as_app()->num_params() != 2) return false;
    auto* app = c->as_app();
    std::string_view fn = app->function()->name();
    Term* a = app->param(0);
    Term* b = app->param(1);
    if (!a->sort()->real_sort()->is_bitvec_sort() ||
        !b->sort()->real_sort()->is_bitvec_sort() ||
        a->sort()->real_sort()->bitvec_width() != b->sort()->real_sort()->bitvec_width()) {
        return false;
    }
    if (!signed_mode) {
        if (fn == smtlib::BVULT) { strict = true;  lhs = a; rhs = b; return true; }
        if (fn == smtlib::BVULE) { strict = false; lhs = a; rhs = b; return true; }
        if (fn == smtlib::BVUGT) { strict = true;  lhs = b; rhs = a; return true; }
        if (fn == smtlib::BVUGE) { strict = false; lhs = b; rhs = a; return true; }
    } else {
        if (fn == smtlib::BVSLT) { strict = true;  lhs = a; rhs = b; return true; }
        if (fn == smtlib::BVSLE) { strict = false; lhs = a; rhs = b; return true; }
        if (fn == smtlib::BVSGT) { strict = true;  lhs = b; rhs = a; return true; }
        if (fn == smtlib::BVSGE) { strict = false; lhs = b; rhs = a; return true; }
    }
    return false;
}

bool match_minmax_ite(Term* t, bool signed_mode, bool& is_min, Term*& x, Term*& y) {
    if (!t || !t->is_application() || t->as_app()->function()->name() != smtlib::ITE ||
        t->as_app()->num_params() != 3) {
        return false;
    }
    auto* app = t->as_app();
    Term* cond = app->param(0);
    Term* thn = app->param(1);
    Term* els = app->param(2);
    bool strict = false, neg = false;
    Term *a = nullptr, *b = nullptr;
    if (!match_bv_cmp_op(cond, signed_mode, strict, neg, a, b)) return false;
    // After match_bv_cmp_op: cond (ignoring neg) means (a < b) or (a <= b).
    if (neg) std::swap(thn, els);
    if (thn == a && els == b) { is_min = true;  x = a; y = b; return true; }
    if (thn == b && els == a) { is_min = false; x = a; y = b; return true; }
    return false;
}

struct OrderGraph {
    static constexpr size_t kMaxNodes = 4096;
    uint32_t width = 0;
    bool signed_mode = false;
    std::unordered_map<Term*, uint32_t, TermPtrHash, TermPtrEq> ids;
    std::vector<Term*> nodes;
    size_t words = 0;
    std::vector<uint64_t> ub; // ub[a*words + w] bit b: a <= b
    std::vector<uint64_t> lb; // lb[b*words + w] bit a: a <= b

    struct MinMax { bool is_min; uint32_t m, x, y; };
    struct GenIte { uint32_t i, t, e; };
    struct SelStore { uint32_t i; Term* arr; Term* idx; };
    std::vector<MinMax> minmax;
    std::vector<GenIte> gen_ite;
    std::vector<SelStore> sel_st;
    std::unordered_map<std::pair<Term*, Term*>, uint32_t,
                       decltype([](const std::pair<Term*, Term*>& p) {
                           size_t h1 = std::hash<Term*>{}(p.first);
                           size_t h2 = std::hash<Term*>{}(p.second);
                           return h1 ^ (h2 + 0x9e3779b97f4a7c15ULL + (h1 << 6) + (h1 >> 2));
                       })> sel_node_id;

    int32_t get_or_add(Term* t) {
        if (auto it = ids.find(t); it != ids.end()) return static_cast<int32_t>(it->second);
        if (nodes.size() >= kMaxNodes) return -1;
        uint32_t id = static_cast<uint32_t>(nodes.size());
        ids.emplace(t, id);
        nodes.push_back(t);
        if (t->is_application() && t->as_app()->function()->name() == smtlib::SELECT &&
            t->as_app()->num_params() == 2) {
            sel_node_id.emplace(std::pair{t->as_app()->param(0), t->as_app()->param(1)}, id);
        }
        return static_cast<int32_t>(id);
    }

    int32_t lookup(Term* t) const {
        auto it = ids.find(t);
        return (it == ids.end()) ? -1 : static_cast<int32_t>(it->second);
    }

    bool has_le(uint32_t a, uint32_t b) const noexcept {
        return ((ub[static_cast<size_t>(a) * words + (b >> 6)] >> (b & 63)) & 1ULL) != 0ULL;
    }

    bool add_le(uint32_t a, uint32_t b) {
        if (has_le(a, b)) return false;
        const size_t aw = static_cast<size_t>(a) * words;
        const size_t bw = static_cast<size_t>(b) * words;
        // Snapshot lb[a] and ub[b] via temporary indices to avoid aliasing mutation during loop.
        std::vector<uint32_t> xs;
        for (size_t wi = 0; wi < words; ++wi) {
            uint64_t m = lb[aw + wi];
            while (m) {
                uint32_t bit = static_cast<uint32_t>(std::countr_zero(m));
                m &= m - 1;
                xs.push_back(static_cast<uint32_t>(wi * 64 + bit));
            }
        }
        std::vector<uint32_t> ys;
        for (size_t wi = 0; wi < words; ++wi) {
            uint64_t m = ub[bw + wi];
            while (m) {
                uint32_t bit = static_cast<uint32_t>(std::countr_zero(m));
                m &= m - 1;
                ys.push_back(static_cast<uint32_t>(wi * 64 + bit));
            }
        }
        for (uint32_t x : xs) {
            uint64_t* ux = &ub[static_cast<size_t>(x) * words];
            for (size_t wi = 0; wi < words; ++wi) ux[wi] |= ub[bw + wi];
        }
        for (uint32_t y : ys) {
            uint64_t* ly = &lb[static_cast<size_t>(y) * words];
            for (size_t wi = 0; wi < words; ++wi) ly[wi] |= lb[aw + wi];
        }
        return true;
    }

    void sel_bounds(Term* arr, Term* idx, std::vector<uint64_t>& out_l,
                    std::vector<uint64_t>& out_u, int depth) const {
        out_l.assign(words, 0ULL);
        out_u.assign(words, 0ULL);
        if (depth > 48 || !arr || !idx) return;
        if (auto it = sel_node_id.find({arr, idx}); it != sel_node_id.end()) {
            const size_t base = static_cast<size_t>(it->second) * words;
            for (size_t wi = 0; wi < words; ++wi) {
                out_l[wi] |= lb[base + wi];
                out_u[wi] |= ub[base + wi];
            }
        }
        if (arr->is_application() && arr->as_app()->function()->name() == smtlib::STORE &&
            arr->as_app()->num_params() == 3) {
            auto* sa = arr->as_app();
            Term* sbase = sa->param(0);
            Term* si = sa->param(1);
            Term* sv = sa->param(2);
            if (si == idx) {
                int32_t vid = lookup(sv);
                if (vid >= 0) {
                    const size_t vbase = static_cast<size_t>(vid) * words;
                    for (size_t wi = 0; wi < words; ++wi) {
                        out_l[wi] |= lb[vbase + wi];
                        out_u[wi] |= ub[vbase + wi];
                    }
                }
                return;
            }
            if (BvRewriter::are_bv_provably_distinct(idx, si)) {
                std::vector<uint64_t> bl, bu;
                sel_bounds(sbase, idx, bl, bu, depth + 1);
                for (size_t wi = 0; wi < words; ++wi) {
                    out_l[wi] |= bl[wi];
                    out_u[wi] |= bu[wi];
                }
                return;
            }
            int32_t vid = lookup(sv);
            if (vid >= 0) {
                std::vector<uint64_t> bl, bu;
                sel_bounds(sbase, idx, bl, bu, depth + 1);
                const size_t vbase = static_cast<size_t>(vid) * words;
                for (size_t wi = 0; wi < words; ++wi) {
                    out_l[wi] |= bl[wi] & lb[vbase + wi];
                    out_u[wi] |= bu[wi] & ub[vbase + wi];
                }
            }
        }
    }

    void close(TerminationRequest* term_req) {
        const size_t n = nodes.size();
        if (n == 0) return;
        words = (n + 63) / 64;
        ub.assign(n * words, 0ULL);
        lb.assign(n * words, 0ULL);
        for (size_t i = 0; i < n; ++i) {
            ub[i * words + (i >> 6)] |= (1ULL << (i & 63));
            lb[i * words + (i >> 6)] |= (1ULL << (i & 63));
        }

        // 1. Concrete constant order within this width.
        std::vector<std::pair<BigInt, uint32_t>> consts;
        for (uint32_t i = 0; i < n; ++i) {
            if (nodes[i]->is_constant()) {
                BigInt v = nodes[i]->as_const()->rational().numerator();
                consts.emplace_back(signed_mode ? bv_signed_val(v, width) : bv_mask_p(v, width), i);
            }
        }
        std::sort(consts.begin(), consts.end(),
                  [](const auto& a, const auto& b) { return a.first < b.first; });
        for (size_t ci = 1; ci < consts.size(); ++ci) {
            add_le(consts[ci - 1].second, consts[ci].second);
            if (consts[ci - 1].first == consts[ci].first) {
                add_le(consts[ci].second, consts[ci - 1].second);
            }
        }

        // 2. Direct min/max edges.
        for (const auto& mm : minmax) {
            if (mm.is_min) {
                add_le(mm.m, mm.x);
                add_le(mm.m, mm.y);
            } else {
                add_le(mm.x, mm.m);
                add_le(mm.y, mm.m);
            }
        }

        // 3. Monotone fixpoint propagation (bounded iterations).
        std::vector<uint64_t> tmp_l(words), tmp_u(words);
        auto flush_mask_lb = [&](uint32_t dst, const uint64_t* mask) -> bool {
            bool ch = false;
            const size_t db = static_cast<size_t>(dst) * words;
            for (size_t wi = 0; wi < words; ++wi) {
                uint64_t nm = mask[wi] & ~lb[db + wi];
                while (nm) {
                    uint32_t bit = static_cast<uint32_t>(std::countr_zero(nm));
                    nm &= nm - 1;
                    uint32_t z = static_cast<uint32_t>(wi * 64 + bit);
                    ch |= add_le(z, dst);
                }
            }
            return ch;
        };
        auto flush_mask_ub = [&](uint32_t src, const uint64_t* mask) -> bool {
            bool ch = false;
            const size_t sb = static_cast<size_t>(src) * words;
            for (size_t wi = 0; wi < words; ++wi) {
                uint64_t nm = mask[wi] & ~ub[sb + wi];
                while (nm) {
                    uint32_t bit = static_cast<uint32_t>(std::countr_zero(nm));
                    nm &= nm - 1;
                    uint32_t z = static_cast<uint32_t>(wi * 64 + bit);
                    ch |= add_le(src, z);
                }
            }
            return ch;
        };

        for (int iter = 0; iter < 128; ++iter) {
            if (term_req && term_req->is_termination_requested()) throw BvTimeout{};
            bool ch = false;
            for (const auto& mm : minmax) {
                const size_t xb = static_cast<size_t>(mm.x) * words;
                const size_t yb = static_cast<size_t>(mm.y) * words;
                if (mm.is_min) {
                    for (size_t wi = 0; wi < words; ++wi) tmp_l[wi] = lb[xb + wi] & lb[yb + wi];
                    ch |= flush_mask_lb(mm.m, tmp_l.data());
                    for (size_t wi = 0; wi < words; ++wi) tmp_u[wi] = ub[xb + wi] | ub[yb + wi];
                    ch |= flush_mask_ub(mm.m, tmp_u.data());
                } else {
                    for (size_t wi = 0; wi < words; ++wi) tmp_u[wi] = ub[xb + wi] & ub[yb + wi];
                    ch |= flush_mask_ub(mm.m, tmp_u.data());
                    for (size_t wi = 0; wi < words; ++wi) tmp_l[wi] = lb[xb + wi] | lb[yb + wi];
                    ch |= flush_mask_lb(mm.m, tmp_l.data());
                }
            }
            for (const auto& gi : gen_ite) {
                const size_t tb = static_cast<size_t>(gi.t) * words;
                const size_t eb = static_cast<size_t>(gi.e) * words;
                for (size_t wi = 0; wi < words; ++wi) tmp_l[wi] = lb[tb + wi] & lb[eb + wi];
                ch |= flush_mask_lb(gi.i, tmp_l.data());
                for (size_t wi = 0; wi < words; ++wi) tmp_u[wi] = ub[tb + wi] & ub[eb + wi];
                ch |= flush_mask_ub(gi.i, tmp_u.data());
            }
            for (const auto& ss : sel_st) {
                sel_bounds(ss.arr, ss.idx, tmp_l, tmp_u, 0);
                ch |= flush_mask_lb(ss.i, tmp_l.data());
                ch |= flush_mask_ub(ss.i, tmp_u.data());
            }
            if (!ch) break;
        }
    }
};

} // namespace

bool BvPreproc::apply_bv_order_prop(Theory& th,
                                    std::vector<Term*>& assertions,
                                    const std::vector<bool>& skip_assert,
                                    const std::vector<bool>* is_subst_def,
                                    TerminationRequest* term_req) {
    // Gather reachable BV comparison operands and check which (signed, width) buckets exist.
    static constexpr size_t kMaxVisit = 65536;
    std::unordered_set<Term*, TermPtrHash, TermPtrEq> visited;
    std::vector<Term*> st;
    for (size_t i = 0; i < assertions.size(); ++i) {
        if (is_skipped(i, skip_assert, is_subst_def)) continue;
        if (assertions[i]) st.push_back(assertions[i]);
    }

    std::unordered_set<uint64_t> active_buckets; // (signed << 32) | width
    std::vector<Term*> order_terms;
    while (!st.empty() && visited.size() < kMaxVisit) {
        if (term_req && term_req->is_termination_requested()) throw BvTimeout{};
        Term* t = st.back();
        st.pop_back();
        if (!t || !visited.insert(t).second) continue;
        order_terms.push_back(t);
        if (t->is_annotated()) {
            st.push_back(t->as_annot()->subterm());
        } else if (t->is_let()) {
            for (Term* v : t->as_let()->values()) st.push_back(v);
            st.push_back(t->as_let()->subterm());
        } else if (t->is_application()) {
            auto* app = t->as_app();
            std::string_view fn = app->function()->name();
            if (app->num_params() == 2 &&
                (fn == smtlib::BVULT || fn == smtlib::BVULE || fn == smtlib::BVUGT || fn == smtlib::BVUGE)) {
                Sort* s = app->param(0)->sort()->real_sort();
                if (s->is_bitvec_sort()) active_buckets.insert(s->bitvec_width());
            } else if (app->num_params() == 2 &&
                       (fn == smtlib::BVSLT || fn == smtlib::BVSLE || fn == smtlib::BVSGT || fn == smtlib::BVSGE)) {
                Sort* s = app->param(0)->sort()->real_sort();
                if (s->is_bitvec_sort()) active_buckets.insert((1ULL << 32) | s->bitvec_width());
            }
            for (Term* p : app->parameters()) st.push_back(p);
        }
    }
    if (active_buckets.empty() || visited.size() >= kMaxVisit) return false;

    // Build OrderGraph only for buckets that actually contain at least one ITE or select-over-store.
    std::unordered_map<uint64_t, OrderGraph> graphs;
    for (uint64_t bk : active_buckets) {
        uint32_t w = static_cast<uint32_t>(bk & 0xffffffffULL);
        bool sm = (bk >> 32) != 0;
        bool has_struct = false;
        OrderGraph g;
        g.width = w;
        g.signed_mode = sm;
        std::vector<Term*> seed;
        for (Term* t : order_terms) {
            if (!t->is_application()) continue;
            auto* app = t->as_app();
            std::string_view fn = app->function()->name();
            if (app->num_params() == 2) {
                bool st_cmp = false, neg = false;
                Term *a = nullptr, *b = nullptr;
                if (match_bv_cmp_op(t, sm, st_cmp, neg, a, b) &&
                    a->sort()->real_sort()->bitvec_width() == w) {
                    seed.push_back(a);
                    seed.push_back(b);
                }
            } else if (app->num_params() == 3 && fn == smtlib::ITE &&
                       t->sort()->real_sort()->is_bitvec_sort() &&
                       t->sort()->real_sort()->bitvec_width() == w) {
                bool is_mm = false;
                Term *x = nullptr, *y = nullptr;
                if (match_minmax_ite(t, sm, is_mm, x, y)) {
                    has_struct = true;
                    seed.push_back(t);
                }
            }
        }
        if (!has_struct) continue;
        // Expand backward through ITEs and select-over-store chains within width w.
        bool overflow = false;
        std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen_g;
        while (!seed.empty()) {
            Term* cur = seed.back();
            seed.pop_back();
            if (!cur || !seen_g.insert(cur).second) continue;
            if (!cur->sort()->real_sort()->is_bitvec_sort() ||
                cur->sort()->real_sort()->bitvec_width() != w) {
                continue;
            }
            int32_t cid = g.get_or_add(cur);
            if (cid < 0) { overflow = true; break; }
            if (!cur->is_application()) continue;
            auto* app = cur->as_app();
            std::string_view fn = app->function()->name();
            if (fn == smtlib::ITE && app->num_params() == 3) {
                bool is_mm = false;
                Term *x = nullptr, *y = nullptr;
                if (match_minmax_ite(cur, sm, is_mm, x, y)) {
                    int32_t xid = g.get_or_add(x);
                    int32_t yid = g.get_or_add(y);
                    if (xid < 0 || yid < 0) { overflow = true; break; }
                    g.minmax.push_back({is_mm, static_cast<uint32_t>(cid),
                                        static_cast<uint32_t>(xid), static_cast<uint32_t>(yid)});
                    seed.push_back(x);
                    seed.push_back(y);
                } else {
                    int32_t tid = g.get_or_add(app->param(1));
                    int32_t eid = g.get_or_add(app->param(2));
                    if (tid < 0 || eid < 0) { overflow = true; break; }
                    g.gen_ite.push_back({static_cast<uint32_t>(cid),
                                         static_cast<uint32_t>(tid), static_cast<uint32_t>(eid)});
                    seed.push_back(app->param(1));
                    seed.push_back(app->param(2));
                }
            } else if (fn == smtlib::SELECT && app->num_params() == 2) {
                Term* arr = app->param(0);
                Term* idx = app->param(1);
                if (arr->is_application() && arr->as_app()->function()->name() == smtlib::STORE &&
                    arr->as_app()->num_params() == 3) {
                    g.sel_st.push_back({static_cast<uint32_t>(cid), arr, idx});
                    // Seed stored values and base reads along the store chain.
                    Term* sc = arr;
                    int hops = 0;
                    while (hops++ < 64 && sc->is_application() &&
                           sc->as_app()->function()->name() == smtlib::STORE &&
                           sc->as_app()->num_params() == 3) {
                        auto* sa = sc->as_app();
                        seed.push_back(sa->param(2));
                        if (sa->param(1) == idx) break;
                        sc = sa->param(0);
                    }
                    // Also seed any already-registered select(base, idx) inside order_terms.
                }
            }
        }
        if (overflow || (g.minmax.empty() && g.sel_st.empty())) continue;
        g.close(term_req);
        graphs.emplace(bk, std::move(g));
    }
    if (graphs.empty()) return false;

    // Rewrite unconditionally valid/invalid comparisons in active assertions.
    std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> rw_memo;
    bool any_changed = false;
    auto rw_cmp = [&](auto&& self, Term* t) -> Term* {
        if (!t || t->is_constant() || t->is_variable()) return t;
        if (auto it = rw_memo.find(t); it != rw_memo.end()) return it->second;
        Term* res = t;
        if (t->is_annotated()) {
            Term* ns = self(self, t->as_annot()->subterm());
            if (ns != t->as_annot()->subterm()) res = th.annotated_term(t->as_annot()->annotations(), ns);
        } else if (t->is_let()) {
            auto* lt = t->as_let();
            std::vector<Term*> nvals;
            nvals.reserve(lt->values().size());
            bool ch = false;
            for (Term* v : lt->values()) {
                Term* nv = self(self, v);
                if (nv != v) ch = true;
                nvals.push_back(nv);
            }
            Term* nsub = self(self, lt->subterm());
            if (nsub != lt->subterm()) ch = true;
            if (ch) res = th.let(lt->variables(), nvals, nsub);
        } else if (t->is_application()) {
            auto* app = t->as_app();
            std::string_view fn = app->function()->name();
            if (app->num_params() == 2 &&
                (fn == smtlib::BVULT || fn == smtlib::BVULE || fn == smtlib::BVUGT || fn == smtlib::BVUGE ||
                 fn == smtlib::BVSLT || fn == smtlib::BVSLE || fn == smtlib::BVSGT || fn == smtlib::BVSGE)) {
                bool sm = (fn == smtlib::BVSLT || fn == smtlib::BVSLE || fn == smtlib::BVSGT || fn == smtlib::BVSGE);
                Sort* s = app->param(0)->sort()->real_sort();
                if (s->is_bitvec_sort()) {
                    uint64_t bk = (sm ? (1ULL << 32) : 0ULL) | s->bitvec_width();
                    if (auto git = graphs.find(bk); git != graphs.end()) {
                        const OrderGraph& g = git->second;
                        bool strict = false, neg = false;
                        Term *a = nullptr, *b = nullptr;
                        if (match_bv_cmp_op(t, sm, strict, neg, a, b)) {
                            int32_t aid = g.lookup(a);
                            int32_t bid = g.lookup(b);
                            if (aid >= 0 && bid >= 0) {
                                if (!strict && g.has_le(static_cast<uint32_t>(aid), static_cast<uint32_t>(bid))) {
                                    res = th.true_term();
                                    any_changed = true;
                                    rw_memo.emplace(t, res);
                                    return res;
                                }
                                if (strict && g.has_le(static_cast<uint32_t>(bid), static_cast<uint32_t>(aid))) {
                                    res = th.false_term();
                                    any_changed = true;
                                    rw_memo.emplace(t, res);
                                    return res;
                                }
                            }
                        }
                    }
                }
            }
            if (app->num_params() > 0) {
                std::vector<Term*> nps;
                nps.reserve(app->num_params());
                bool ch = false;
                for (Term* p : app->parameters()) {
                    Term* np = self(self, p);
                    if (np != p) ch = true;
                    nps.push_back(np);
                }
                if (ch) res = th.term(app->function(), nps);
            }
        }
        rw_memo.emplace(t, res);
        return res;
    };

    for (size_t i = 0; i < assertions.size(); ++i) {
        if (is_skipped(i, skip_assert, is_subst_def) || !assertions[i]) continue;
        Term* nr = rw_cmp(rw_cmp, assertions[i]);
        if (nr != assertions[i]) assertions[i] = nr;
    }
    return any_changed;
}

namespace {

bool is_bv1_const(Term* t, uint64_t expected) {
    return t && t->is_constant() && t->sort()->real_sort()->is_bitvec_sort() &&
           t->sort()->real_sort()->bitvec_width() == 1 &&
           t->as_const()->as_bigint().to_u64() == expected;
}

// Match (not (= a b)), (distinct a b), (bvnot (ite (= a b) 1 0)), (bvnot (bvcomp a b)), etc.
bool match_eq_or_neq_lit(Term* t, bool want_neq, Term*& a, Term*& b) {
    if (!t || !t->is_application()) return false;
    auto* app = t->as_app();
    std::string_view fn = app->function()->name();
    size_t n = app->num_params();
    if (want_neq) {
        if (fn == smtlib::NOT && n == 1) {
            Term* sub = app->param(0);
            if (sub->is_application() && sub->as_app()->function()->name() == smtlib::EQUALS &&
                sub->as_app()->num_params() == 2) {
                a = sub->as_app()->param(0);
                b = sub->as_app()->param(1);
                return true;
            }
        }
        if (fn == smtlib::DISTINCT && n == 2) {
            a = app->param(0);
            b = app->param(1);
            return true;
        }
        if (fn == smtlib::BVNOT && n == 1) {
            Term* sub = app->param(0);
            if (sub->is_application()) {
                auto* sa = sub->as_app();
                if (sa->function()->name() == smtlib::BVCOMP && sa->num_params() == 2) {
                    a = sa->param(0);
                    b = sa->param(1);
                    return true;
                }
                if (sa->function()->name() == smtlib::ITE && sa->num_params() == 3 &&
                    is_bv1_const(sa->param(1), 1) && is_bv1_const(sa->param(2), 0)) {
                    Term* c = sa->param(0);
                    if (c->is_application() && c->as_app()->function()->name() == smtlib::EQUALS &&
                        c->as_app()->num_params() == 2) {
                        a = c->as_app()->param(0);
                        b = c->as_app()->param(1);
                        return true;
                    }
                }
            }
        }
        return false;
    } else {
        if (fn == smtlib::EQUALS && n == 2) {
            a = app->param(0);
            b = app->param(1);
            return true;
        }
        if (fn == smtlib::BVCOMP && n == 2) {
            a = app->param(0);
            b = app->param(1);
            return true;
        }
        if (fn == smtlib::ITE && n == 3 &&
            is_bv1_const(app->param(1), 1) && is_bv1_const(app->param(2), 0)) {
            Term* c = app->param(0);
            if (c->is_application() && c->as_app()->function()->name() == smtlib::EQUALS &&
                c->as_app()->num_params() == 2) {
                a = c->as_app()->param(0);
                b = c->as_app()->param(1);
                return true;
            }
        }
        return false;
    }
}

bool is_cond_swap_pair(Term* x, Term* y, Term*& out_u, Term*& out_v) {
    if (!x || !y || !x->is_application() || !y->is_application()) return false;
    auto* xa = x->as_app();
    auto* ya = y->as_app();
    if (xa->function()->name() != smtlib::ITE || ya->function()->name() != smtlib::ITE ||
        xa->num_params() != 3 || ya->num_params() != 3) {
        return false;
    }
    Term* cx = xa->param(0);
    Term* tx = xa->param(1);
    Term* ex = xa->param(2);
    Term* cy = ya->param(0);
    Term* ty = ya->param(1);
    Term* ey = ya->param(2);
    if (cx == cy && tx == ey && ex == ty) {
        out_u = tx;
        out_v = ex;
        return true;
    }
    auto is_not_of = [](Term* a, Term* b) {
        return a->is_application() && a->as_app()->function()->name() == smtlib::NOT &&
               a->as_app()->num_params() == 1 && a->as_app()->param(0) == b;
    };
    if ((is_not_of(cx, cy) || is_not_of(cy, cx)) && tx == ty && ex == ey) {
        out_u = tx;
        out_v = ex;
        return true;
    }
    return false;
}

} // namespace

bool BvPreproc::apply_cond_swap_elim(Theory& th,
                                     std::vector<Term*>& assertions,
                                     const std::vector<bool>& skip_assert,
                                     const std::vector<bool>* is_subst_def,
                                     TerminationRequest* term_req) {
    bool any_changed = false;
    std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> memo;

    auto make_eq_or_neq_lit = [&](bool want_neq, bool is_bv1, Term* t, Term* x) -> Term* {
        Term* eq = th.mk_eq(t, x);
        if (!is_bv1) return want_neq ? th.mk_not(eq) : eq;
        Term* b1 = th.bitvec_const(BigInt(1), 1);
        Term* b0 = th.bitvec_const(BigInt(0), 1);
        Term* it = th.mk_ite(eq, b1, b0);
        if (!want_neq) return it;
        Sort* s1[1] = {it->sort()};
        return th.term(th.get_function(smtlib::BVNOT, s1), it);
    };

    // Apply (t != ite(c,u,v)) /\ (t != ite(c,v,u)) <=> (t != u) /\ (t != v)
    // (and dual equality disjunction) to a flat list of literals to fixpoint.
    auto run_cond_swap_pairs = [&](bool is_conj, bool is_bv1,
                                   std::vector<Term*>& cur_items,
                                   std::vector<uint8_t>& alive) -> bool {
        bool local_changed = false;
        for (int pass = 0; pass < 256; ++pass) {
            if (term_req && term_req->is_termination_requested()) throw BvTimeout{};
            std::unordered_map<Term*, std::vector<std::pair<Term*, size_t>>, TermPtrHash, TermPtrEq> groups;
            for (size_t idx = 0; idx < cur_items.size(); ++idx) {
                if (!alive[idx]) continue;
                Term *a = nullptr, *b = nullptr;
                if (match_eq_or_neq_lit(cur_items[idx], is_conj, a, b)) {
                    groups[a].emplace_back(b, idx);
                    if (b != a) groups[b].emplace_back(a, idx);
                }
            }
            bool pass_changed = false;
            for (const auto& [tgt, vec] : groups) {
                if (vec.size() < 2) continue;
                for (size_t i = 0; i < vec.size() && !pass_changed; ++i) {
                    if (!alive[vec[i].second]) continue;
                    Term* xi = vec[i].first;
                    if (!xi->is_application() || xi->as_app()->function()->name() != smtlib::ITE) continue;
                    for (size_t j = i + 1; j < vec.size(); ++j) {
                        if (!alive[vec[j].second] || vec[i].second == vec[j].second) continue;
                        Term *u = nullptr, *v = nullptr;
                        if (is_cond_swap_pair(xi, vec[j].first, u, v)) {
                            alive[vec[i].second] = 0;
                            alive[vec[j].second] = 0;
                            cur_items.push_back(make_eq_or_neq_lit(is_conj, is_bv1, tgt, u));
                            alive.push_back(1);
                            cur_items.push_back(make_eq_or_neq_lit(is_conj, is_bv1, tgt, v));
                            alive.push_back(1);
                            pass_changed = true;
                            local_changed = true;
                            break;
                        }
                    }
                }
                if (pass_changed) break;
            }
            if (!pass_changed) break;
        }
        return local_changed;
    };

    auto rewrite_chain = [&](Term* root, bool is_conj, bool is_bv1,
                             const std::vector<Term*>& items) -> Term* {
        std::vector<Term*> cur_items = items;
        std::vector<uint8_t> alive(cur_items.size(), 1);
        if (!run_cond_swap_pairs(is_conj, is_bv1, cur_items, alive)) return root;
        any_changed = true;
        std::vector<Term*> kept;
        std::unordered_set<Term*, TermPtrHash, TermPtrEq> dedup;
        for (size_t i = 0; i < cur_items.size(); ++i) {
            if (alive[i] && dedup.insert(cur_items[i]).second) kept.push_back(cur_items[i]);
        }
        if (kept.empty()) {
            if (is_conj) return is_bv1 ? static_cast<Term*>(th.bitvec_const(BigInt(1), 1)) : th.true_term();
            return is_bv1 ? static_cast<Term*>(th.bitvec_const(BigInt(0), 1)) : th.false_term();
        }
        if (kept.size() == 1) return kept[0];
        if (!is_bv1) return is_conj ? th.mk_and(kept) : th.mk_or(kept);
        Sort* s2[2] = {kept[0]->sort(), kept[0]->sort()};
        FunctionSymbol* bf = th.get_function(is_conj ? smtlib::BVAND : smtlib::BVOR, s2);
        Term* acc = kept[0];
        for (size_t i = 1; i < kept.size(); ++i) acc = th.term(bf, acc, kept[i]);
        return acc;
    };

    auto visit = [&](auto&& self, Term* t) -> Term* {
        if (!t || t->is_constant() || t->is_variable()) return t;
        if (auto it = memo.find(t); it != memo.end()) return it->second;
        Term* res = t;
        if (t->is_annotated()) {
            Term* ns = self(self, t->as_annot()->subterm());
            if (ns != t->as_annot()->subterm()) res = th.annotated_term(t->as_annot()->annotations(), ns);
        } else if (t->is_let()) {
            auto* lt = t->as_let();
            std::vector<Term*> nvals;
            nvals.reserve(lt->values().size());
            bool ch = false;
            for (Term* v : lt->values()) {
                Term* nv = self(self, v);
                if (nv != v) ch = true;
                nvals.push_back(nv);
            }
            Term* nsub = self(self, lt->subterm());
            if (nsub != lt->subterm()) ch = true;
            if (ch) res = th.let(lt->variables(), nvals, nsub);
        } else if (t->is_application()) {
            auto* app = t->as_app();
            std::string_view fn = app->function()->name();
            bool is_bv1 = t->sort()->real_sort()->is_bitvec_sort() &&
                          t->sort()->real_sort()->bitvec_width() == 1;
            bool is_and_op = (fn == smtlib::AND) || (is_bv1 && fn == smtlib::BVAND);
            bool is_or_op = (fn == smtlib::OR) || (is_bv1 && fn == smtlib::BVOR);
            if ((is_and_op || is_or_op) && app->num_params() >= 2) {
                std::vector<Term*> flat;
                std::vector<Term*> stack{t};
                while (!stack.empty() && flat.size() <= 256) {
                    Term* cur = stack.back();
                    stack.pop_back();
                    if (cur->is_application() && cur->as_app()->function()->name() == fn &&
                        cur->as_app()->num_params() >= 2 &&
                        cur->sort()->real_sort()->equals_sort(t->sort()->real_sort())) {
                        auto cps = cur->as_app()->parameters();
                        for (size_t k = cps.size(); k > 0; --k) stack.push_back(cps[k - 1]);
                    } else {
                        flat.push_back(cur);
                    }
                }
                if (stack.empty() && flat.size() >= 2 && flat.size() <= 256) {
                    Term* nr = rewrite_chain(t, is_and_op, is_bv1, flat);
                    if (nr != t) {
                        memo.emplace(t, nr);
                        return nr;
                    }
                }
            }
            if (app->num_params() > 0) {
                std::vector<Term*> nps;
                nps.reserve(app->num_params());
                bool ch = false;
                for (Term* p : app->parameters()) {
                    Term* np = self(self, p);
                    if (np != p) ch = true;
                    nps.push_back(np);
                }
                if (ch) res = th.term(app->function(), nps);
            }
        }
        memo.emplace(t, res);
        return res;
    };

    // 1. Run across top-level active disequalities (since `reflatten_and_at` splits ANDs into assertions[]).
    {
        std::vector<size_t> top_idxs;
        std::vector<Term*> cur_items;
        for (size_t i = 0; i < assertions.size(); ++i) {
            if (is_skipped(i, skip_assert, is_subst_def) || !assertions[i]) continue;
            Term *a = nullptr, *b = nullptr;
            if (match_eq_or_neq_lit(assertions[i], true, a, b)) {
                top_idxs.push_back(i);
                cur_items.push_back(assertions[i]);
            }
        }
        if (cur_items.size() >= 2 && cur_items.size() <= 512) {
            std::vector<uint8_t> alive(cur_items.size(), 1);
            if (run_cond_swap_pairs(true, false, cur_items, alive)) {
                any_changed = true;
                for (size_t k = 0; k < top_idxs.size(); ++k) {
                    if (!alive[k]) assertions[top_idxs[k]] = th.true_term();
                }
                std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen_out;
                for (size_t k = 0; k < top_idxs.size(); ++k) {
                    if (alive[k]) seen_out.insert(cur_items[k]);
                }
                for (size_t k = top_idxs.size(); k < cur_items.size(); ++k) {
                    if (alive[k] && seen_out.insert(cur_items[k]).second) {
                        assertions.push_back(cur_items[k]);
                    }
                }
            }
        }
    }

    // 2. Also run inside nested conjunctions / disjunctions within each assertion.
    for (size_t i = 0; i < assertions.size(); ++i) {
        if (is_skipped(i, skip_assert, is_subst_def) || !assertions[i]) continue;
        Term* nr = visit(visit, assertions[i]);
        if (nr != assertions[i]) assertions[i] = nr;
    }
    return any_changed;
}

bool BvPreproc::apply_ripple_carry_elim(Theory& th,
                                        std::vector<Term*>& assertions,
                                        std::vector<bool>& skip_assert,
                                        const std::vector<bool>* is_subst_def,
                                        SubstMap& subst_map,
                                        std::vector<Term*>& subst_undo,
                                        TermSet& declared_consts,
                                        TerminationRequest* term_req) {
    if (assertions.size() < 2) return false;
    if (skip_assert.size() < assertions.size()) skip_assert.resize(assertions.size(), false);

    auto strip_annot = [](Term* t) noexcept {
        while (t && t->is_annotated()) t = t->as_annot()->subterm();
        return t;
    };
    auto is_bv_var_w = [](Term* t, uint32_t& out_w) noexcept {
        if (!t || !t->is_application()) return false;
        auto* app = t->as_app();
        FunctionSymbol* fn = app->function();
        Sort* rs = t->sort()->real_sort();
        if (app->num_params() != 0 || !fn->is_uninterpreted() || fn->is_defined() ||
            !rs->is_bitvec_sort()) {
            return false;
        }
        out_w = rs->bitvec_width();
        return out_w >= 2;
    };
    auto parse_idx = [](std::string_view s, uint32_t& out) noexcept {
        uint64_t v = 0;
        if (s.empty()) return false;
        for (char c : s) {
            if (c < '0' || c > '9') return false;
            v = v * 10u + static_cast<uint64_t>(c - '0');
            if (v > UINT32_MAX) return false;
        }
        out = static_cast<uint32_t>(v);
        return true;
    };
    auto match_extract = [&](Term* t, Term*& out_arg, uint32_t& out_hi, uint32_t& out_lo) noexcept {
        t = strip_annot(t);
        if (!t || !t->is_application()) return false;
        auto* app = t->as_app();
        FunctionSymbol* fn = app->function();
        if (fn->name() != smtlib::EXTRACT || app->num_params() != 1 || fn->indices().size() != 2) {
            return false;
        }
        if (!parse_idx(fn->indices()[0], out_hi) || !parse_idx(fn->indices()[1], out_lo)) return false;
        out_arg = strip_annot(app->param(0));
        return out_arg != nullptr;
    };
    auto flatten_op = [&](Term* root, std::string_view op_name, std::vector<Term*>& out, size_t max_terms) {
        out.clear();
        std::vector<Term*> st{strip_annot(root)};
        while (!st.empty()) {
            Term* cur = strip_annot(st.back());
            st.pop_back();
            if (!cur) return false;
            if (cur->is_application() && cur->as_app()->function()->name() == op_name &&
                cur->as_app()->num_params() >= 1) {
                auto ps = cur->as_app()->parameters();
                if (out.size() + st.size() + ps.size() > max_terms) return false;
                for (size_t i = ps.size(); i > 0; --i) st.push_back(ps[i - 1]);
            } else {
                out.push_back(cur);
                if (out.size() > max_terms) return false;
            }
        }
        return true;
    };
    auto sort3 = [](std::array<Term*, 3>& arr) noexcept {
        std::sort(arr.begin(), arr.end(), [](Term* a, Term* b) { return a->id() < b->id(); });
    };
    auto match_xor3 = [&](Term* t, std::array<Term*, 3>& out) {
        std::vector<Term*> flat;
        if (!flatten_op(t, smtlib::BVXOR, flat, 3) || flat.size() != 3) return false;
        out = {flat[0], flat[1], flat[2]};
        sort3(out);
        return true;
    };
    auto match_maj3 = [&](Term* t, std::array<Term*, 3>& out) {
        std::vector<Term*> ors;
        if (!flatten_op(t, smtlib::BVOR, ors, 3)) return false;
        if (ors.size() == 3) {
            std::array<std::pair<Term*, Term*>, 3> pairs;
            for (size_t i = 0; i < 3; ++i) {
                Term* oi = ors[i];
                if (!oi->is_application() || oi->as_app()->function()->name() != smtlib::BVAND ||
                    oi->as_app()->num_params() != 2) {
                    return false;
                }
                Term* x = strip_annot(oi->as_app()->param(0));
                Term* y = strip_annot(oi->as_app()->param(1));
                if (x->id() > y->id()) std::swap(x, y);
                pairs[i] = {x, y};
            }
            // Collect multiset of 6 endpoints: must be 3 distinct terms, each appearing twice,
            // and all 3 pairs distinct (i.e. {(a,b), (a,c), (b,c)}).
            std::array<Term*, 6> all{pairs[0].first, pairs[0].second,
                                     pairs[1].first, pairs[1].second,
                                     pairs[2].first, pairs[2].second};
            std::sort(all.begin(), all.end(), [](Term* x, Term* y) { return x->id() < y->id(); });
            if (all[0] != all[1] || all[2] != all[3] || all[4] != all[5]) return false;
            if (all[0] == all[2] || all[2] == all[4]) return false;
            if (pairs[0] == pairs[1] || pairs[0] == pairs[2] || pairs[1] == pairs[2]) return false;
            out = {all[0], all[2], all[4]};
            return true;
        }
        if (ors.size() == 2) {
            for (size_t k = 0; k < 2; ++k) {
                Term* p_ab = ors[k];
                Term* p_cx = ors[1 - k];
                if (!p_ab->is_application() || p_ab->as_app()->function()->name() != smtlib::BVAND ||
                    p_ab->as_app()->num_params() != 2 ||
                    !p_cx->is_application() || p_cx->as_app()->function()->name() != smtlib::BVAND ||
                    p_cx->as_app()->num_params() != 2) {
                    continue;
                }
                Term* a = strip_annot(p_ab->as_app()->param(0));
                Term* b = strip_annot(p_ab->as_app()->param(1));
                if (a == b) continue;
                for (size_t j = 0; j < 2; ++j) {
                    Term* c = strip_annot(p_cx->as_app()->param(j));
                    Term* x = strip_annot(p_cx->as_app()->param(1 - j));
                    if (!x->is_application() || x->as_app()->function()->name() != smtlib::BVXOR ||
                        x->as_app()->num_params() != 2) {
                        continue;
                    }
                    Term* x0 = strip_annot(x->as_app()->param(0));
                    Term* x1 = strip_annot(x->as_app()->param(1));
                    if (((x0 == a && x1 == b) || (x0 == b && x1 == a)) && c != a && c != b) {
                        out = {a, b, c};
                        sort3(out);
                        return true;
                    }
                }
            }
        }
        return false;
    };
    auto match_concat_shifted = [&](Term* t, uint32_t w, Term*& out_cout, Term*& out_c0) {
        t = strip_annot(t);
        if (!t || !t->is_application() || t->as_app()->function()->name() != smtlib::CONCAT ||
            t->as_app()->num_params() != 2) {
            return false;
        }
        Term* hi_t = strip_annot(t->as_app()->param(0));
        Term* lo_t = strip_annot(t->as_app()->param(1));
        if (!lo_t || !lo_t->sort()->real_sort()->is_bitvec_sort() ||
            lo_t->sort()->real_sort()->bitvec_width() != 1) {
            return false;
        }
        Term* ex_arg = nullptr;
        uint32_t ehi = 0, elo = 0;
        if (!match_extract(hi_t, ex_arg, ehi, elo) || ehi != w - 2 || elo != 0) return false;
        uint32_t uw = 0;
        if (!is_bv_var_w(ex_arg, uw) || uw != w) return false;
        out_cout = ex_arg;
        out_c0 = lo_t;
        return true;
    };
    auto occurs_any = [&](Term* root, const std::unordered_set<Term*, TermPtrHash, TermPtrEq>& banned) {
        std::unordered_set<Term*, TermPtrHash, TermPtrEq> vis;
        std::vector<Term*> st{strip_annot(root)};
        while (!st.empty()) {
            Term* cur = strip_annot(st.back());
            st.pop_back();
            if (!cur || !vis.insert(cur).second) continue;
            if (banned.count(cur)) return true;
            if (cur->is_application()) {
                for (Term* p : cur->as_app()->parameters()) st.push_back(p);
            }
        }
        return false;
    };

    struct MajCand {
        size_t idx = 0;
        Term* cout = nullptr;
        uint32_t width = 0;
        std::array<Term*, 3> args{};
    };
    struct XorKey {
        Term* a;
        Term* b;
        Term* c;
        bool operator==(const XorKey& o) const noexcept { return a == o.a && b == o.b && c == o.c; }
    };
    struct XorKeyHash {
        size_t operator()(const XorKey& k) const noexcept {
            size_t h = TermPtrHash{}(k.a);
            h ^= TermPtrHash{}(k.b) + 0x9e3779b97f4a7c15ULL + (h << 6) + (h >> 2);
            h ^= TermPtrHash{}(k.c) + 0x9e3779b97f4a7c15ULL + (h << 6) + (h >> 2);
            return h;
        }
    };
    struct XorCand {
        size_t idx = 0;
        Term* sum = nullptr;
    };
    struct PairKey {
        Term* v;
        Term* u;
        bool operator==(const PairKey& o) const noexcept { return v == o.v && u == o.u; }
    };
    struct PairKeyHash {
        size_t operator()(const PairKey& k) const noexcept {
            size_t h = TermPtrHash{}(k.v);
            h ^= TermPtrHash{}(k.u) + 0x9e3779b97f4a7c15ULL + (h << 6) + (h >> 2);
            return h;
        }
    };

    // Pass 1: Quick scan for majority-of-3 equalities.
    std::vector<MajCand> maj_cands;
    for (size_t i = 0; i < assertions.size(); ++i) {
        if (term_req && (i & 4095u) == 0 && term_req->is_termination_requested()) throw BvTimeout{};
        if (is_skipped(i, skip_assert, is_subst_def) || !assertions[i]) continue;
        Term* a = strip_annot(assertions[i]);
        if (!a->is_application() || a->as_app()->function()->name() != smtlib::EQUALS ||
            a->as_app()->num_params() != 2) {
            continue;
        }
        Term* lhs = strip_annot(a->as_app()->param(0));
        Term* rhs = strip_annot(a->as_app()->param(1));
        uint32_t w = 0;
        std::array<Term*, 3> args{};
        if (is_bv_var_w(lhs, w) && match_maj3(rhs, args)) {
            maj_cands.push_back({i, lhs, w, args});
        } else if (is_bv_var_w(rhs, w) && match_maj3(lhs, args)) {
            maj_cands.push_back({i, rhs, w, args});
        }
    }
    if (maj_cands.empty()) return false;

    // Pass 2: Index xor3, hi/lo carry slices, shifted concat defs, and pure var aliases.
    std::unordered_map<XorKey, std::vector<XorCand>, XorKeyHash> xor_map;
    std::unordered_map<PairKey, size_t, PairKeyHash> hi_eqs;
    std::unordered_map<Term*, std::pair<Term*, size_t>, TermPtrHash, TermPtrEq> lo_eqs;
    std::unordered_map<Term*, std::tuple<Term*, Term*, size_t>, TermPtrHash, TermPtrEq> cat_eqs;
    std::unordered_map<Term*, std::vector<std::pair<Term*, size_t>>, TermPtrHash, TermPtrEq> alias_adj;

    for (size_t i = 0; i < assertions.size(); ++i) {
        if (is_skipped(i, skip_assert, is_subst_def) || !assertions[i]) continue;
        Term* a = strip_annot(assertions[i]);
        if (!a->is_application() || a->as_app()->function()->name() != smtlib::EQUALS ||
            a->as_app()->num_params() != 2) {
            continue;
        }
        Term* lhs = strip_annot(a->as_app()->param(0));
        Term* rhs = strip_annot(a->as_app()->param(1));
        if (!lhs->sort()->real_sort()->is_bitvec_sort()) continue;
        uint32_t ew = lhs->sort()->real_sort()->bitvec_width();
        if (ew >= 2) {
            uint32_t wl = 0, wr = 0;
            bool vl = is_bv_var_w(lhs, wl);
            bool vr = is_bv_var_w(rhs, wr);
            if (vl && vr && lhs != rhs && wl == wr) {
                alias_adj[lhs].push_back({rhs, i});
                alias_adj[rhs].push_back({lhs, i});
                continue;
            }
            std::array<Term*, 3> xargs{};
            if (match_xor3(rhs, xargs)) {
                xor_map[{xargs[0], xargs[1], xargs[2]}].push_back({i, lhs});
            }
            if (match_xor3(lhs, xargs)) {
                xor_map[{xargs[0], xargs[1], xargs[2]}].push_back({i, rhs});
            }
            Term *cout_t = nullptr, *c0_t = nullptr;
            if (vl && match_concat_shifted(rhs, ew, cout_t, c0_t)) {
                cat_eqs.try_emplace(lhs, cout_t, c0_t, i);
            } else if (vr && match_concat_shifted(lhs, ew, cout_t, c0_t)) {
                cat_eqs.try_emplace(rhs, cout_t, c0_t, i);
            }
            continue;
        }
        // 1-bit slice equalities
        Term *la = nullptr, *ra = nullptr;
        uint32_t lhi = 0, llo = 0, rhi = 0, rlo = 0;
        bool l_ex = match_extract(lhs, la, lhi, llo);
        bool r_ex = match_extract(rhs, ra, rhi, rlo);
        if (l_ex && lhi == 0 && llo == 0) {
            uint32_t lw = 0;
            if (is_bv_var_w(la, lw)) lo_eqs.try_emplace(la, rhs, i);
        }
        if (r_ex && rhi == 0 && rlo == 0) {
            uint32_t rw = 0;
            if (is_bv_var_w(ra, rw)) lo_eqs.try_emplace(ra, lhs, i);
        }
    }
    // Separate pass for (w-1)-bit hi slice equalities (= extract(w-1,1,v) extract(w-2,0,u)).
    for (size_t i = 0; i < assertions.size(); ++i) {
        if (is_skipped(i, skip_assert, is_subst_def) || !assertions[i]) continue;
        Term* a = strip_annot(assertions[i]);
        if (!a->is_application() || a->as_app()->function()->name() != smtlib::EQUALS ||
            a->as_app()->num_params() != 2) {
            continue;
        }
        Term* lhs = strip_annot(a->as_app()->param(0));
        Term* rhs = strip_annot(a->as_app()->param(1));
        Term *la = nullptr, *ra = nullptr;
        uint32_t lhi = 0, llo = 0, rhi = 0, rlo = 0;
        if (match_extract(lhs, la, lhi, llo) && match_extract(rhs, ra, rhi, rlo)) {
            uint32_t lw = 0, rw = 0;
            if (is_bv_var_w(la, lw) && is_bv_var_w(ra, rw) && lw == rw && lw >= 2) {
                if (lhi == lw - 1 && llo == 1 && rhi == rw - 2 && rlo == 0) {
                    hi_eqs.try_emplace({la, ra}, i);
                } else if (rhi == rw - 1 && rlo == 1 && lhi == lw - 2 && llo == 0) {
                    hi_eqs.try_emplace({ra, la}, i);
                }
            }
        }
    }

    bool any_changed = false;
    for (const auto& mc : maj_cands) {
        if (is_skipped(mc.idx, skip_assert, is_subst_def)) continue;
        if (subst_map.count(mc.cout)) continue;
        auto xit = xor_map.find({mc.args[0], mc.args[1], mc.args[2]});
        if (xit == xor_map.end()) continue;

        bool matched = false;
        for (size_t ci = 0; ci < 3 && !matched; ++ci) {
            Term* c_term = mc.args[ci];
            Term* a_term = mc.args[(ci + 1) % 3];
            Term* b_term = mc.args[(ci + 2) % 3];
            Term* c0_term = nullptr;
            std::vector<size_t> elide_idxs{mc.idx};
            std::vector<Term*> alias_vars;

            Term* direct_cout = nullptr;
            if (match_concat_shifted(c_term, mc.width, direct_cout, c0_term) && direct_cout == mc.cout) {
                // Directly embedded concat(extract(w-2, 0, cout), c0).
            } else {
                uint32_t cw = 0;
                if (!is_bv_var_w(c_term, cw) || cw != mc.width || c_term == mc.cout) continue;
                // BFS over pure equality aliases from c_term to find the carry recurrence def.
                struct BfsNode {
                    Term* v;
                    int parent;
                    size_t edge_idx;
                };
                std::vector<BfsNode> q{{c_term, -1, 0}};
                std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen{c_term};
                int found_q = -1;
                size_t extra_hi = 0, extra_lo = 0, extra_cat = 0;
                bool use_cat = false;
                for (size_t qi = 0; qi < q.size() && qi < 32; ++qi) {
                    Term* v = q[qi].v;
                    if (v == mc.cout || subst_map.count(v)) continue;
                    if (auto cit = cat_eqs.find(v); cit != cat_eqs.end()) {
                        auto [cu, cc0, cidx] = cit->second;
                        if (cu == mc.cout && !is_skipped(cidx, skip_assert, is_subst_def)) {
                            found_q = static_cast<int>(qi);
                            c0_term = cc0;
                            extra_cat = cidx;
                            use_cat = true;
                            break;
                        }
                    }
                    auto hit = hi_eqs.find({v, mc.cout});
                    auto lit = lo_eqs.find(v);
                    if (hit != hi_eqs.end() && lit != lo_eqs.end() &&
                        !is_skipped(hit->second, skip_assert, is_subst_def) &&
                        !is_skipped(lit->second.second, skip_assert, is_subst_def)) {
                        found_q = static_cast<int>(qi);
                        c0_term = lit->second.first;
                        extra_hi = hit->second;
                        extra_lo = lit->second.second;
                        break;
                    }
                    if (auto ait = alias_adj.find(v); ait != alias_adj.end()) {
                        for (auto [nv, eidx] : ait->second) {
                            if (is_skipped(eidx, skip_assert, is_subst_def) || nv == mc.cout ||
                                subst_map.count(nv)) {
                                continue;
                            }
                            if (seen.insert(nv).second) {
                                q.push_back({nv, static_cast<int>(qi), eidx});
                            }
                        }
                    }
                }
                if (found_q < 0 || !c0_term) continue;
                for (int cur = found_q; cur >= 0; cur = q[static_cast<size_t>(cur)].parent) {
                    alias_vars.push_back(q[static_cast<size_t>(cur)].v);
                    if (q[static_cast<size_t>(cur)].parent >= 0) {
                        elide_idxs.push_back(q[static_cast<size_t>(cur)].edge_idx);
                    }
                }
                if (use_cat) {
                    elide_idxs.push_back(extra_cat);
                } else {
                    elide_idxs.push_back(extra_hi);
                    elide_idxs.push_back(extra_lo);
                }
            }

            std::unordered_set<Term*, TermPtrHash, TermPtrEq> banned;
            banned.insert(mc.cout);
            for (Term* av : alias_vars) banned.insert(av);
            if (occurs_any(a_term, banned) || occurs_any(b_term, banned) || occurs_any(c0_term, banned)) {
                continue;
            }

            for (const auto& xc : xit->second) {
                if (is_skipped(xc.idx, skip_assert, is_subst_def)) continue;
                if (banned.count(xc.sum)) continue;

                Sort* ws = a_term->sort()->real_sort();
                Sort* s2[2] = {ws, ws};
                FunctionSymbol* addf = th.get_function(smtlib::BVADD, s2);
                Term* sum_expr = th.term(addf, a_term, b_term);
                bool c0_zero = c0_term->is_constant() &&
                               c0_term->as_const()->rational().numerator().is_zero();
                if (!c0_zero) {
                    Term* cin_ext = nullptr;
                    if (c0_term->is_constant()) {
                        cin_ext = th.bitvec_const(c0_term->as_const()->rational().numerator(), mc.width);
                    } else {
                        std::string ext_s = std::to_string(mc.width - 1);
                        std::array<std::string_view, 1> svs{ext_s};
                        std::array<Sort*, 1> s1{c0_term->sort()->real_sort()};
                        cin_ext = th.term(
                            th.get_function_with_result(smtlib::ZERO_EXTEND, svs, nullptr, s1),
                            c0_term);
                    }
                    sum_expr = th.term(addf, sum_expr, cin_ext);
                }

                // Exact closed-form model reconstruction for carry vars:
                //   c    = (a ^ b) ^ sum_expr
                //   cout = maj(a, b, c)
                FunctionSymbol* xorf = th.get_function(smtlib::BVXOR, s2);
                FunctionSymbol* andf = th.get_function(smtlib::BVAND, s2);
                FunctionSymbol* orf = th.get_function(smtlib::BVOR, s2);
                Term* c_expr = th.term(xorf, th.term(xorf, a_term, b_term), sum_expr);
                Term* cout_expr = th.term(
                    orf,
                    th.term(andf, a_term, b_term),
                    th.term(orf, th.term(andf, a_term, c_expr), th.term(andf, b_term, c_expr)));

                assertions[xc.idx] = th.mk_eq(xc.sum, sum_expr);
                for (size_t eidx : elide_idxs) {
                    skip_assert[eidx] = true;
                    assertions[eidx] = th.true_term();
                }
                for (Term* av : alias_vars) {
                    subst_map.emplace(av, c_expr);
                    subst_undo.push_back(av);
                    declared_consts.insert(av);
                }
                subst_map.emplace(mc.cout, cout_expr);
                subst_undo.push_back(mc.cout);
                declared_consts.insert(mc.cout);

                any_changed = true;
                matched = true;
                break;
            }
        }
    }
    return any_changed;
}

PreprocResult BvPreproc::apply_shifted_interval_prop(Theory& th,
                                                     std::vector<Term*>& assertions,
                                                     const std::vector<bool>& skip_assert,
                                                     const std::vector<bool>* is_subst_def,
                                                     TerminationRequest* term_req) {
    if (assertions.empty()) return PreprocResult::NO_CHANGE;

    auto pow2_p = [](uint32_t w) -> BigInt {
        BigInt r;
        mpz_ui_pow_ui(r.raw(), 2, static_cast<unsigned long>(w));
        return r;
    };
    auto all1_p = [&](uint32_t w) -> BigInt {
        return pow2_p(w) - BigInt(1);
    };
    auto is_bv_const = [](const Term* t) noexcept {
        return t && t->is_constant() && t->sort()->real_sort()->is_bitvec_sort();
    };
    auto const_val = [&](const Term* t, uint32_t w) -> BigInt {
        return bv_mask_p(t->as_const()->rational().numerator(), w);
    };

    // Sound unsigned upper bound in [0, 2^w - 1].
    std::unordered_map<Term*, BigInt, TermPtrHash, TermPtrEq> umax_memo;
    auto bv_max_u = [&](auto&& self, Term* t, int depth) -> BigInt {
        while (t && t->is_annotated()) t = t->as_annot()->subterm();
        Sort* s = t->sort()->real_sort();
        uint32_t w = s->bitvec_width();
        if (w == 0 || w > 512) return BigInt(0);
        if (is_bv_const(t)) return const_val(t, w);
        BigInt max_w = all1_p(w);
        if (depth > 12 || !t->is_application()) return max_w;
        if (auto it = umax_memo.find(t); it != umax_memo.end()) return it->second;
        BigInt res = max_w;
        auto* app = t->as_app();
        std::string_view fn = app->function()->name();
        size_t n = app->num_params();
        if (fn == smtlib::ZERO_EXTEND && n == 1) {
            res = self(self, app->param(0), depth + 1);
        } else if (fn == smtlib::SIGN_EXTEND && n == 1) {
            uint32_t iw = app->param(0)->sort()->real_sort()->bitvec_width();
            BigInt im = self(self, app->param(0), depth + 1);
            if (iw >= 1 && im < pow2_p(iw - 1)) res = im;
        } else if (fn == smtlib::EXTRACT && n == 1 && app->function()->indices().size() == 2) {
            uint32_t hi = parse_u32_idx(app->function()->indices()[0]);
            uint32_t lo = parse_u32_idx(app->function()->indices()[1]);
            uint32_t iw = app->param(0)->sort()->real_sort()->bitvec_width();
            if (hi + 1 == iw) {
                BigInt im = self(self, app->param(0), depth + 1);
                BigInt sh;
                mpz_fdiv_q_2exp(sh.raw(), im.raw(), static_cast<mp_bitcnt_t>(lo));
                res = sh < max_w ? sh : max_w;
            }
        } else if (fn == smtlib::BVAND && n >= 2) {
            for (Term* p : app->parameters()) {
                BigInt pm = self(self, p, depth + 1);
                if (pm < res) res = pm;
            }
        } else if (fn == smtlib::BVADD && n >= 2) {
            BigInt sum(0);
            bool ok = true;
            for (Term* p : app->parameters()) {
                sum = sum + self(self, p, depth + 1);
                if (sum > max_w) { ok = false; break; }
            }
            if (ok) res = sum;
        } else if (fn == smtlib::BVMUL && n == 2) {
            BigInt m0 = self(self, app->param(0), depth + 1);
            BigInt m1 = self(self, app->param(1), depth + 1);
            BigInt prod = m0 * m1;
            if (prod <= max_w) res = prod;
        } else if (fn == smtlib::BVLSHR && n == 2 && is_bv_const(app->param(1))) {
            BigInt sh_v = const_val(app->param(1), w);
            if (sh_v >= BigInt(w)) {
                res = BigInt(0);
            } else {
                uint32_t sh_u = static_cast<uint32_t>(mpz_get_ui(sh_v.raw()));
                BigInt im = self(self, app->param(0), depth + 1);
                mpz_fdiv_q_2exp(res.raw(), im.raw(), static_cast<mp_bitcnt_t>(sh_u));
            }
        } else if (fn == smtlib::BVSHL && n == 2 && is_bv_const(app->param(1))) {
            BigInt sh_v = const_val(app->param(1), w);
            if (sh_v >= BigInt(w)) {
                res = BigInt(0);
            } else {
                uint32_t sh_u = static_cast<uint32_t>(mpz_get_ui(sh_v.raw()));
                BigInt im = self(self, app->param(0), depth + 1);
                BigInt shifted;
                mpz_mul_2exp(shifted.raw(), im.raw(), static_cast<mp_bitcnt_t>(sh_u));
                if (shifted <= max_w) res = shifted;
            }
        } else if (fn == smtlib::ITE && n == 3) {
            BigInt mt = self(self, app->param(1), depth + 1);
            BigInt me = self(self, app->param(2), depth + 1);
            res = mt > me ? mt : me;
        } else if (fn == smtlib::CONCAT && n >= 2) {
            BigInt acc(0);
            for (Term* p : app->parameters()) {
                uint32_t pw = p->sort()->real_sort()->bitvec_width();
                BigInt shifted;
                mpz_mul_2exp(shifted.raw(), acc.raw(), static_cast<mp_bitcnt_t>(pw));
                acc = shifted + self(self, p, depth + 1);
            }
            if (acc <= max_w) res = acc;
        }
        umax_memo.emplace(t, res);
        return res;
    };

    // Decompose `t` as `(c0 + base) mod 2^w` if `t` is a BVADD tree with exactly one
    // non-constant summand and nonzero constant sum `c0`.
    auto decompose_add_const = [&](Term* t, uint32_t w, BigInt& out_c0, Term*& out_base) -> bool {
        while (t && t->is_annotated()) t = t->as_annot()->subterm();
        if (!t || !t->is_application() || t->as_app()->function()->name() != smtlib::BVADD ||
            t->as_app()->num_params() < 2) {
            return false;
        }
        BigInt csum(0);
        Term* base = nullptr;
        size_t budget = 32;
        std::vector<Term*> st{t};
        while (!st.empty()) {
            if (budget == 0) return false;
            --budget;
            Term* cur = st.back();
            st.pop_back();
            while (cur && cur->is_annotated()) cur = cur->as_annot()->subterm();
            if (is_bv_const(cur)) {
                csum = bv_mask_p(csum + const_val(cur, w), w);
            } else if (cur && cur->is_application() &&
                       cur->as_app()->function()->name() == smtlib::BVADD &&
                       cur->as_app()->num_params() >= 2) {
                for (Term* p : cur->as_app()->parameters()) st.push_back(p);
            } else {
                if (base != nullptr) return false;
                base = cur;
            }
        }
        if (!base || csum.is_zero()) return false;
        out_c0 = std::move(csum);
        out_base = base;
        return true;
    };

    struct ExprKey {
        Term* base = nullptr;
        std::string c0_hex;
        uint32_t width = 0;
        bool operator==(const ExprKey& o) const noexcept {
            return base == o.base && width == o.width && c0_hex == o.c0_hex;
        }
    };
    struct ExprKeyHash {
        size_t operator()(const ExprKey& k) const noexcept {
            size_t h1 = std::hash<Term*>{}(k.base);
            size_t h2 = std::hash<std::string>{}(k.c0_hex);
            size_t h3 = std::hash<uint32_t>{}(k.width);
            size_t h = h1 ^ (h2 + 0x9e3779b97f4a7c15ULL + (h1 << 6) + (h1 >> 2));
            return h ^ (h3 + 0x9e3779b97f4a7c15ULL + (h << 6) + (h >> 2));
        }
    };
    auto make_key = [&](Term* e, uint32_t w, BigInt& out_c0, Term*& out_base) -> ExprKey {
        if (decompose_add_const(e, w, out_c0, out_base)) {
            return ExprKey{out_base, out_c0.to_string(16), w};
        }
        out_c0 = BigInt(0);
        out_base = e;
        return ExprKey{e, {}, w};
    };

    enum class CmpKind : uint8_t { EQ, ULT, ULE };
    auto parse_cmp = [&](Term* t, Term*& lhs, Term*& rhs, CmpKind& kind) -> bool {
        while (t && t->is_annotated()) t = t->as_annot()->subterm();
        if (!t || !t->is_application()) return false;
        bool neg = false;
        if (t->as_app()->function()->name() == smtlib::NOT && t->as_app()->num_params() == 1) {
            neg = true;
            t = t->as_app()->param(0);
            while (t && t->is_annotated()) t = t->as_annot()->subterm();
            if (!t || !t->is_application()) return false;
        }
        auto* app = t->as_app();
        if (app->num_params() != 2) return false;
        Term* a = app->param(0);
        Term* b = app->param(1);
        if (!a->sort()->real_sort()->is_bitvec_sort() ||
            !b->sort()->real_sort()->is_bitvec_sort()) {
            return false;
        }
        std::string_view fn = app->function()->name();
        if (!neg && fn == smtlib::EQUALS) { lhs = a; rhs = b; kind = CmpKind::EQ; return true; }
        if (fn == smtlib::BVULT) {
            if (!neg) { lhs = a; rhs = b; kind = CmpKind::ULT; }
            else      { lhs = b; rhs = a; kind = CmpKind::ULE; }
            return true;
        }
        if (fn == smtlib::BVULE) {
            if (!neg) { lhs = a; rhs = b; kind = CmpKind::ULE; }
            else      { lhs = b; rhs = a; kind = CmpKind::ULT; }
            return true;
        }
        if (fn == smtlib::BVUGT) {
            if (!neg) { lhs = b; rhs = a; kind = CmpKind::ULT; }
            else      { lhs = a; rhs = b; kind = CmpKind::ULE; }
            return true;
        }
        if (fn == smtlib::BVUGE) {
            if (!neg) { lhs = b; rhs = a; kind = CmpKind::ULE; }
            else      { lhs = a; rhs = b; kind = CmpKind::ULT; }
            return true;
        }
        return false;
    };

    struct IntervalInfo {
        Term* base = nullptr;
        BigInt c0{0};
        uint32_t width = 0;
        bool has_lo = false;
        bool has_hi = false;
        BigInt lo{0};
        BigInt hi{0};
        size_t lo_src = static_cast<size_t>(-1);
        size_t hi_src = static_cast<size_t>(-1);
        bool can_shift = false;
        BigInt eff_lo{0};
        BigInt eff_hi{0};
    };

    std::unordered_map<ExprKey, IntervalInfo, ExprKeyHash> intervals;
    std::vector<uint8_t> is_def_assert(assertions.size(), 0);

    for (size_t i = 0; i < assertions.size(); ++i) {
        if (term_req && term_req->is_termination_requested()) return PreprocResult::NO_CHANGE;
        if (is_skipped(i, skip_assert, is_subst_def)) continue;
        Term *a = nullptr, *b = nullptr;
        CmpKind kind = CmpKind::EQ;
        if (!parse_cmp(assertions[i], a, b, kind)) continue;
        bool a_c = is_bv_const(a);
        bool b_c = is_bv_const(b);
        if (a_c == b_c) continue;
        Term* expr = a_c ? b : a;
        Term* c_term = a_c ? a : b;
        uint32_t w = expr->sort()->real_sort()->bitvec_width();
        if (w == 0 || w > 512) continue;
        BigInt k = const_val(c_term, w);
        BigInt all1 = all1_p(w);
        BigInt c0;
        Term* base = nullptr;
        ExprKey key = make_key(expr, w, c0, base);
        auto& info = intervals[key];
        if (!info.base) {
            info.base = base;
            info.c0 = c0;
            info.width = w;
        }
        auto update_lo = [&](const BigInt& nlo) {
            if (!info.has_lo || nlo > info.lo) {
                info.has_lo = true;
                info.lo = nlo;
                info.lo_src = i;
            }
        };
        auto update_hi = [&](const BigInt& nhi) {
            if (!info.has_hi || nhi < info.hi) {
                info.has_hi = true;
                info.hi = nhi;
                info.hi_src = i;
            }
        };
        if (kind == CmpKind::EQ) {
            update_lo(k);
            update_hi(k);
        } else if (!a_c) {
            // expr < k  or  expr <= k
            if (kind == CmpKind::ULT) {
                if (k.is_zero()) return PreprocResult::UNSAT;
                update_hi(k - BigInt(1));
            } else {
                update_hi(k);
            }
        } else {
            // k < expr  or  k <= expr
            if (kind == CmpKind::ULT) {
                if (k == all1) return PreprocResult::UNSAT;
                update_lo(k + BigInt(1));
            } else {
                update_lo(k);
            }
        }
    }

    if (intervals.empty()) return PreprocResult::NO_CHANGE;

    // Finalize effective intervals & check non-wrapping proof for shifted expressions.
    std::vector<ExprKey> useless_keys;
    for (auto& [key, info] : intervals) {
        BigInt all1 = all1_p(info.width);
        BigInt p2 = pow2_p(info.width);
        if (info.has_lo && info.has_hi && info.lo > info.hi) {
            return PreprocResult::UNSAT;
        }
        info.eff_lo = info.has_lo ? info.lo : BigInt(0);
        info.eff_hi = info.has_hi ? info.hi : all1;
        if (!info.c0.is_zero()) {
            // Case 1: top-level bounds prove c0 <= lo <= hi < 2^w (no wraparound possible).
            if (info.has_lo && info.has_hi && info.lo >= info.c0) {
                info.can_shift = true;
            } else {
                // Case 2: intrinsic upper bound on base proves c0 + max_u(base) < 2^w.
                BigInt bmax = bv_max_u(bv_max_u, info.base, 0);
                if (info.c0 + bmax < p2) {
                    info.can_shift = true;
                    if (info.c0 > info.eff_lo) info.eff_lo = info.c0;
                    BigInt ihi = info.c0 + bmax;
                    if (ihi < info.eff_hi) info.eff_hi = ihi;
                    if (info.eff_lo > info.eff_hi) return PreprocResult::UNSAT;
                }
            }
        }
        if (!info.can_shift && !info.has_lo && !info.has_hi) {
            useless_keys.push_back(key);
        } else {
            if (info.has_lo && info.lo_src < is_def_assert.size()) is_def_assert[info.lo_src] = 1;
            if (info.has_hi && info.hi_src < is_def_assert.size()) is_def_assert[info.hi_src] = 1;
        }
    }
    for (const auto& k : useless_keys) intervals.erase(k);
    if (intervals.empty()) return PreprocResult::NO_CHANGE;

    // Helper to rewrite a single BV comparison node against an active interval.
    auto rewrite_cmp = [&](Term* node, bool is_def_root) -> Term* {
        while (node && node->is_annotated()) node = node->as_annot()->subterm();
        if (!node || !node->is_application()) return nullptr;
        auto* app = node->as_app();
        if (app->num_params() != 2) return nullptr;
        std::string_view fn = app->function()->name();
        bool is_eq = (fn == smtlib::EQUALS);
        bool is_ult = (fn == smtlib::BVULT);
        bool is_ule = (fn == smtlib::BVULE);
        bool is_ugt = (fn == smtlib::BVUGT);
        bool is_uge = (fn == smtlib::BVUGE);
        if (!is_eq && !is_ult && !is_ule && !is_ugt && !is_uge) return nullptr;
        Term* a = app->param(0);
        Term* b = app->param(1);
        if (!a->sort()->real_sort()->is_bitvec_sort() ||
            !b->sort()->real_sort()->is_bitvec_sort()) {
            return nullptr;
        }
        bool a_c = is_bv_const(a);
        bool b_c = is_bv_const(b);
        if (a_c == b_c) return nullptr;
        Term* expr = a_c ? b : a;
        Term* c_term = a_c ? a : b;
        uint32_t w = expr->sort()->real_sort()->bitvec_width();
        if (w == 0 || w > 512) return nullptr;
        BigInt c0;
        Term* base = nullptr;
        ExprKey key = make_key(expr, w, c0, base);
        auto it = intervals.find(key);
        if (it == intervals.end()) return nullptr;
        const IntervalInfo& info = it->second;
        BigInt k = const_val(c_term, w);

        // Normalize relation to expr < k, expr <= k, k < expr, k <= expr, or expr = k.
        enum class Rel : uint8_t { EQ, E_LT_K, E_LE_K, K_LT_E, K_LE_E };
        Rel rel = Rel::EQ;
        if (is_eq) rel = Rel::EQ;
        else if (is_ult) rel = a_c ? Rel::K_LT_E : Rel::E_LT_K;
        else if (is_ule) rel = a_c ? Rel::K_LE_E : Rel::E_LE_K;
        else if (is_ugt) rel = a_c ? Rel::E_LT_K : Rel::K_LT_E;
        else if (is_uge) rel = a_c ? Rel::E_LE_K : Rel::K_LE_E;

        if (!is_def_root) {
            if (rel == Rel::EQ) {
                if (k < info.eff_lo || k > info.eff_hi) return th.false_term();
                if (info.eff_lo == info.eff_hi) return th.true_term();
            } else if (rel == Rel::E_LT_K) {
                if (k <= info.eff_lo) return th.false_term();
                if (k > info.eff_hi) return th.true_term();
            } else if (rel == Rel::E_LE_K) {
                if (k < info.eff_lo) return th.false_term();
                if (k >= info.eff_hi) return th.true_term();
            } else if (rel == Rel::K_LT_E) {
                if (k >= info.eff_hi) return th.false_term();
                if (k < info.eff_lo) return th.true_term();
            } else if (rel == Rel::K_LE_E) {
                if (k > info.eff_hi) return th.false_term();
                if (k <= info.eff_lo) return th.true_term();
            }
        }
        if (info.can_shift && k >= info.c0) {
            BigInt dk = k - info.c0;
            Term* dkt = th.bitvec_const(dk, w);
            Sort* ws = base->sort()->real_sort();
            Sort* s2[2] = {ws, ws};
            switch (rel) {
                case Rel::EQ:     return th.mk_eq(base, dkt);
                case Rel::E_LT_K: return th.term(th.get_function(smtlib::BVULT, s2), base, dkt);
                case Rel::E_LE_K: return th.term(th.get_function(smtlib::BVULE, s2), base, dkt);
                case Rel::K_LT_E: return th.term(th.get_function(smtlib::BVULT, s2), dkt, base);
                case Rel::K_LE_E: return th.term(th.get_function(smtlib::BVULE, s2), dkt, base);
            }
        }
        return nullptr;
    };

    bool any_changed = false;
    std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> memo;
    std::vector<Term*> st;
    std::vector<uint8_t> expanded;
    for (size_t i = 0; i < assertions.size(); ++i) {
        if (term_req && term_req->is_termination_requested()) {
            return any_changed ? PreprocResult::CHANGED : PreprocResult::NO_CHANGE;
        }
        if (is_skipped(i, skip_assert, is_subst_def)) continue;
        Term* root = assertions[i];
        if (is_def_assert[i]) {
            Term* cur = root;
            while (cur && cur->is_annotated()) cur = cur->as_annot()->subterm();
            if (cur && cur->is_application() && cur->as_app()->function()->name() == smtlib::NOT &&
                cur->as_app()->num_params() == 1) {
                if (Term* nr = rewrite_cmp(cur->as_app()->param(0), true)) {
                    assertions[i] = th.mk_not(nr);
                    any_changed = true;
                }
            } else if (Term* nr = rewrite_cmp(cur, true)) {
                assertions[i] = nr;
                any_changed = true;
            }
            continue;
        }
        // Iterative DAG rewrite for interior subterms.
        st.clear();
        expanded.clear();
        st.push_back(root);
        expanded.push_back(0);
        while (!st.empty()) {
            if (term_req && term_req->is_termination_requested()) {
                return any_changed ? PreprocResult::CHANGED : PreprocResult::NO_CHANGE;
            }
            Term* cur = st.back();
            uint8_t done = expanded.back();
            if (!cur || cur->is_constant() || cur->is_variable() || cur->is_quantified() ||
                cur->is_lambda() || cur->is_let()) {
                memo.emplace(cur, cur);
                st.pop_back();
                expanded.pop_back();
                continue;
            }
            if (auto it = memo.find(cur); it != memo.end()) {
                st.pop_back();
                expanded.pop_back();
                continue;
            }
            if (!done) {
                expanded.back() = 1;
                if (cur->is_annotated()) {
                    Term* sub = cur->as_annot()->subterm();
                    if (!memo.count(sub)) { st.push_back(sub); expanded.push_back(0); }
                } else if (cur->is_application()) {
                    for (Term* p : cur->as_app()->parameters()) {
                        if (!memo.count(p)) { st.push_back(p); expanded.push_back(0); }
                    }
                }
                continue;
            }
            st.pop_back();
            expanded.pop_back();
            Term* res = cur;
            if (cur->is_annotated()) {
                Term* sub = cur->as_annot()->subterm();
                Term* nsub = memo[sub];
                if (nsub != sub) res = th.annotated_term(cur->as_annot()->annotations(), nsub);
            } else if (cur->is_application()) {
                auto* app = cur->as_app();
                size_t n = app->num_params();
                if (n > 0) {
                    bool ch = false;
                    std::vector<Term*> nps;
                    nps.reserve(n);
                    for (Term* p : app->parameters()) {
                        Term* np = memo[p];
                        if (np != p) ch = true;
                        nps.push_back(np);
                    }
                    Term* rebuilt = ch ? th.term(app->function(), nps) : cur;
                    if (Term* nr = rewrite_cmp(rebuilt, false)) {
                        res = nr;
                    } else {
                        res = rebuilt;
                    }
                }
            }
            memo.emplace(cur, res);
        }
        Term* nroot = memo[root];
        if (nroot != root) {
            assertions[i] = nroot;
            any_changed = true;
        }
    }
    return any_changed ? PreprocResult::CHANGED : PreprocResult::NO_CHANGE;
}

} // namespace helix::bv

#include "theory/bv/bv_preproc.hpp"
#include "logic/bigint.hpp"
#include "logic/smtlib_constants.hpp"
#include "sat/sat_solver_factory.hpp"
#include "theory/bv/aig.hpp"
#include "theory/bv/bv_rewriter.hpp"
#include "util/logger.hpp"

#include <algorithm>
#include <map>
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
                bool recurse = is_bool_skeleton_op(fn, app->num_params()) ||
                               fn == smtlib::EQUALS || fn == smtlib::DISTINCT ||
                               (fn == smtlib::ITE && app->num_params() == 3);
                if (!recurse) {
                    rstack.push_back(t);
                    continue;
                }
                st.push_back({t, true, fr.at_root});
                size_t n = app->num_params();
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
        if (!core->is_application()) continue;
        std::string_view fn = core->as_app()->function()->name();
        if (fn != smtlib::AND && fn != smtlib::OR && fn != smtlib::IMPLIES &&
            fn != smtlib::XOR && fn != smtlib::ITE && fn != smtlib::EQUALS &&
            fn != smtlib::DISTINCT) {
            continue;
        }
        if (auto it = source_idx.find(core); it != source_idx.end() && it->second == i) {
            if (!is_bool_skeleton_op(fn, core->as_app()->num_params())) continue;
        }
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
    if (backend != "cadical" || !has_cadical_backend()) return false;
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

} // namespace helix::bv

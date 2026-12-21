#include "theory/bv/bv_preproc.hpp"
#include "logic/smtlib_constants.hpp"
#include "sat/sat_solver_factory.hpp"
#include "theory/bv/aig.hpp"
#include "theory/bv/bv_rewriter.hpp"
#include "util/logger.hpp"

#include <unordered_map>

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

} // namespace

bool BvPreproc::apply_intro_pow2(Theory& th,
                                 BvRewriter& rewriter,
                                 std::vector<Term*>& assertions,
                                 const std::vector<bool>& skip_assert,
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
        if (i < skip_assert.size() && skip_assert[i]) continue;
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

bool BvPreproc::apply_embedded_constraints(Theory& th,
                                           std::vector<Term*>& assertions,
                                           const std::vector<bool>& skip_assert,
                                           TerminationRequest* term_req) {
    std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> subst;
    std::unordered_map<Term*, size_t, TermPtrHash, TermPtrEq> source_idx;
    uint32_t min_id = UINT32_MAX;

    for (size_t i = 0; i < assertions.size(); ++i) {
        if (i < skip_assert.size() && skip_assert[i]) continue;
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
        // Skip trivial top-level ANDs; only substitute individual constraints / atoms / formulas.
        if (key->is_application() && key->as_app()->function()->name() == smtlib::AND && !neg) continue;
        if (subst.try_emplace(key, neg ? th.false_term() : th.true_term()).second) {
            source_idx[key] = i;
            if (key->id() < min_id) min_id = key->id();
        }
    }
    if (subst.empty()) return false;

    bool any_changed = false;
    uint64_t steps = 0;

    auto subst_term = [&](Term* root, size_t my_idx) -> Term* {
        // Iterative post-order substitution guarding against replacing an assertion with itself
        // or introducing cycles (using source_idx + strictly lower Term::id() check when inside `root`).
        std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> memo;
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
                        // Guard against substituting a later constraint into its own defining assertion
                        auto src_it = source_idx.find(t);
                        if (src_it != source_idx.end() && src_it->second != my_idx) {
                            rstack.push_back(sit->second);
                            continue;
                        }
                    }
                }
                if (t->id() < min_id || !t->is_application()) {
                    rstack.push_back(t);
                    continue;
                }
                if (auto mit = memo.find(t); mit != memo.end()) {
                    rstack.push_back(mit->second);
                    continue;
                }
                auto* app = t->as_app();
                std::string_view fn = app->function()->name();
                // Do not destroy UF/Array congruence structure by substituting inside BV-only
                // or opaque terms blindly — substitute across Boolean connectives and ITE/=/distinct!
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
                memo[t] = res;
                rstack.push_back(res);
            }
        }
        return rstack.back();
    };

    for (size_t i = 0; i < assertions.size(); ++i) {
        if (i < skip_assert.size() && skip_assert[i]) continue;
        Term* a = assertions[i];
        if (!a || a == th.true_term() || a == th.false_term()) continue;
        // Skip trivial unit assertions (their root is the defining constraint itself)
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
        // Protect direct top-level assertions `(assert (f a))` / `(assert (not (f a)))` / `(assert (= a b))`
        // only when they are the defining entry of `subst` for `i`!
        if (auto it = source_idx.find(core); it != source_idx.end() && it->second == i) {
            // Still substitute inside children of core (e.g., `(= a b)` can substitute inside `a`/`b`? no, only Bool connectives).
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
                                       TerminationRequest* term_req) {
    if (backend != "cadical" || !has_cadical_backend()) return false;
    size_t active_cnt = 0;
    for (size_t i = 0; i < assertions.size(); ++i) {
        if (i < skip_assert.size() && skip_assert[i]) continue;
        if (assertions[i] && assertions[i] != th.true_term()) ++active_cnt;
    }
    if (active_cnt < 2 || active_cnt > 4000) return false;
    // Skip skeleton preprocessing when no non-trivial multi-atom Boolean connective exists at top level.
    bool saw_bool_connective = false;
    for (size_t i = 0; i < assertions.size() && !saw_bool_connective; ++i) {
        if (i < skip_assert.size() && skip_assert[i]) continue;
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
    std::unordered_set<Term*, TermPtrHash, TermPtrEq> existing_asserts;
    const size_t max_nodes = 150000;
    uint64_t steps = 0;

    // Iterative Boolean skeleton builder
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
        if (i < skip_assert.size() && skip_assert[i]) continue;
        Term* a = assertions[i];
        if (!a || a == th.true_term()) continue;
        while (a->is_annotated()) a = a->as_annot()->subterm();
        existing_asserts.insert(a);
        AigLit lit = build_skel(a);
        if (lit == AIG_NULL) return false; // Skeleton too large, bail cleanly
        if (lit == AIG_FALSE) return true; // Trivial UNSAT
        enc.assert_aig(lit, 0);
    }

    int sres = sat->simplify();
    if (sres == SatSolver::UNSAT) {
        return true;
    }
    if (term_req && term_req->is_termination_requested()) {
        throw BvTimeout{};
    }

    // Harvest fixed backbone unit literals from Boolean skeleton leaves!
    for (const auto& [al, term] : leaf_terms) {
        int32_t sl = enc.encode(al);
        int fx = sat->fixed(sl);
        if (fx == 0) continue;
        Term* implied = (fx > 0) ? term : th.mk_not(term);
        if (!existing_asserts.count(implied)) {
            existing_asserts.insert(implied);
            assertions.push_back(implied);
        }
    }
    return false;
}

} // namespace helix::bv

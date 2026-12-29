#include "theory/bv/bv_theory.hpp"
#include "theory/bv/bv_theory_internal.hpp"
#include "logic/exceptions.hpp"
#include "logic/pb_utils.hpp"
#include "logic/smtlib_constants.hpp"
#include "logic/term_utils.hpp"
#include "theory/fp/fp_rewriter.hpp"
#include "theory/fp/fp_value.hpp"

#include <algorithm>
#include <array>
#include <cassert>

namespace helix::bv {

using bv_detail::is_opaque_sort;
using bv_detail::is_supported_array_lambda;
using bv_detail::parse_index_u32;

void BvTheory::register_opaque_term(Term* t) {
    if (!opaque_id_.count(t)) {
        uint32_t id = static_cast<uint32_t>(opaque_terms_.size());
        opaque_id_[t] = id;
        opaque_terms_.push_back(t);
    }
}

void BvTheory::register_uf_app(Term* t, FunctionSymbol* fn) {
    fun_solver_.register_app(t, fn);
}

void BvTheory::register_select(Term* sel_t, Term* arr_t, Term* idx_t) {
    array_solver_.register_select(sel_t, arr_t, idx_t);
}

AigLit BvTheory::mk_opaque_eq(Term* a, Term* b) {
    if (a == b) return AIG_TRUE;
    register_opaque_term(a);
    register_opaque_term(b);
    if (a->id() > b->id()) std::swap(a, b);
    TermPairKey key{a, b};
    if (auto it = opaque_eq_cache_.find(key); it != opaque_eq_cache_.end()) {
        return it->second;
    }
    AigLit v = aig_->mk_var();
    opaque_eq_cache_.emplace(key, v);
    opaque_eq_list_.push_back(key);
    return v;
}

AigLit BvTheory::mk_term_eq(Term* a, Term* b, const LetEnv& env) {
    if (a == b && env.empty()) return AIG_TRUE;
    Sort* rs = a->sort()->real_sort();
    if (rs->is_bool_sort()) {
        return aig_->mk_iff(encode_bool(a, env), encode_bool(b, env));
    }
    if (rs->is_bitvec_sort()) {
        return bb_->bv_eq(encode_bv(a, env), encode_bv(b, env));
    }
    if (rs->is_fp_sort() || rs->is_rm_sort()) {
        Term* sa = expand_let_env(a, env);
        Term* sb = expand_let_env(b, env);
        if (sa == sb) return AIG_TRUE;
        Term* eq_bool = word_blaster_.word_blast_eq(sa, sb);
        flush_fp_valid_lemmas();
        struct DepthGuard { uint32_t& d; explicit DepthGuard(uint32_t& x) noexcept : d(x) { ++d; } ~DepthGuard() { --d; } } fg(fp_wb_depth_);
        preencode_closed_dag(eq_bool);
        LetEnv empty;
        return encode_bool(eq_bool, empty);
    }
    Term* ca = canonicalize_opaque(a, env);
    Term* cb = canonicalize_opaque(b, env);
    return mk_opaque_eq(ca, cb);
}

Term* BvTheory::expand_let_env(Term* p, const LetEnv& env) {
    while (p && p->is_annotated()) p = p->as_annot()->subterm();
    if (!p || p->is_constant()) return p;
    if (p->is_application() && p->as_app()->num_params() == 0) return p;

    const bool root_closed = env.empty() || p->free_vars().empty();
    if (root_closed) {
        if (auto it = expanded_closed_cache_.find(p); it != expanded_closed_cache_.end()) {
            return it->second;
        }
    }

    // Iterative DAG expansion with strict SMT-LIB lexical scoping, persistent closed-term
    // memoization across calls (O(|DAG|) amortized), and per-scope memoization for open terms.
    enum class Phase : uint8_t { Enter, AppExit, LetBind, LetExit };
    struct Frame {
        Term* t;
        Phase phase;
        bool outer_closed;
    };
    std::vector<Frame> st;
    std::vector<Term*> rstack;
    std::vector<uint8_t> dstack; // 1 if result depended on an enclosing active binding
    std::unordered_map<TermVariable*, std::vector<Term*>> let_bindings;
    std::vector<std::vector<TermVariable*>> scope_vars;
    std::vector<uint32_t> env_stack;
    std::unordered_map<Term*, std::pair<uint32_t, Term*>, TermPtrHash, TermPtrEq> let_cache;
    uint32_t cur_env_id = 0;
    uint32_t next_env_id = 0;
    size_t active_bindings = 0;

    if (!env.empty()) {
        cur_env_id = ++next_env_id;
        for (const auto& [v, val] : env) {
            let_bindings[v].push_back(val);
            ++active_bindings;
        }
    }

    st.push_back({p, Phase::Enter, active_bindings == 0});
    while (!st.empty()) {
        check_timeout();
        Frame fr = st.back();
        st.pop_back();
        Term* t = fr.t;

        if (fr.phase == Phase::Enter) {
            while (t && t->is_annotated()) t = t->as_annot()->subterm();
            if (!t || t->is_constant()) {
                rstack.push_back(t);
                dstack.push_back(0);
                continue;
            }
            if (t->is_variable()) {
                auto it = let_bindings.find(t->as_var());
                if (it != let_bindings.end() && !it->second.empty()) {
                    rstack.push_back(it->second.back());
                    dstack.push_back(1);
                } else {
                    rstack.push_back(t);
                    dstack.push_back(0);
                }
                continue;
            }
            if (t->is_application() && t->as_app()->num_params() == 0) {
                rstack.push_back(t);
                dstack.push_back(0);
                continue;
            }
            if (active_bindings == 0) {
                if (auto cit = expanded_closed_cache_.find(t); cit != expanded_closed_cache_.end()) {
                    rstack.push_back(cit->second);
                    dstack.push_back(0);
                    continue;
                }
            } else {
                if (auto lit = let_cache.find(t); lit != let_cache.end() && lit->second.first == cur_env_id) {
                    rstack.push_back(lit->second.second);
                    dstack.push_back(1);
                    continue;
                }
                if (t->free_vars().empty()) {
                    if (auto cit = expanded_closed_cache_.find(t); cit != expanded_closed_cache_.end()) {
                        rstack.push_back(cit->second);
                        dstack.push_back(0);
                        continue;
                    }
                }
            }
            if (t->is_let()) {
                auto* lt = t->as_let();
                bool outer_closed = t->free_vars().empty();
                st.push_back({t, Phase::LetBind, outer_closed});
                const auto& vals = lt->values();
                for (size_t i = vals.size(); i > 0; --i) {
                    st.push_back({vals[i - 1], Phase::Enter, false});
                }
                continue;
            }
            if (!t->is_application()) {
                if (t->free_vars().empty()) {
                    expanded_closed_cache_[t] = t;
                }
                rstack.push_back(t);
                dstack.push_back(0);
                continue;
            }
            auto* app = t->as_app();
            size_t n = app->num_params();
            st.push_back({t, Phase::AppExit, false});
            for (size_t i = n; i > 0; --i) {
                st.push_back({app->param(i - 1), Phase::Enter, false});
            }
        } else if (fr.phase == Phase::LetBind) {
            auto* lt = t->as_let();
            size_t n = lt->variables().size();
            size_t base = rstack.size() - n;
            scope_vars.emplace_back();
            scope_vars.back().reserve(n);
            for (size_t i = 0; i < n; ++i) {
                TermVariable* v = lt->variables()[i];
                let_bindings[v].push_back(rstack[base + i]);
                scope_vars.back().push_back(v);
                ++active_bindings;
            }
            env_stack.push_back(cur_env_id);
            cur_env_id = ++next_env_id;
            rstack.resize(base);
            dstack.resize(base);
            st.push_back({t, Phase::LetExit, fr.outer_closed});
            st.push_back({lt->subterm(), Phase::Enter, false});
        } else if (fr.phase == Phase::LetExit) {
            auto& vars = scope_vars.back();
            for (auto it = vars.rbegin(); it != vars.rend(); ++it) {
                auto bit = let_bindings.find(*it);
                if (bit != let_bindings.end()) {
                    bit->second.pop_back();
                    if (bit->second.empty()) let_bindings.erase(bit);
                }
                --active_bindings;
            }
            scope_vars.pop_back();
            cur_env_id = env_stack.back();
            env_stack.pop_back();
            Term* res = rstack.back();
            if (fr.outer_closed) {
                expanded_closed_cache_[t] = res;
                if (res && res != t && res->free_vars().empty()) {
                    expanded_closed_cache_[res] = res;
                }
                dstack.back() = 0;
            } else {
                let_cache[t] = {cur_env_id, res};
                dstack.back() = 1;
            }
        } else { // Phase::AppExit
            auto* app = t->as_app();
            size_t n = app->num_params();
            size_t base = rstack.size() - n;
            bool changed = false;
            uint8_t any_dep = 0;
            for (size_t i = 0; i < n; ++i) {
                if (rstack[base + i] != app->param(i)) changed = true;
                any_dep |= dstack[base + i];
            }
            Term* res = changed
                ? th_.term(app->function(), std::span<Term* const>(rstack.data() + base, n))
                : t;
            rstack.resize(base);
            dstack.resize(base);
            if (!any_dep && t->free_vars().empty()) {
                expanded_closed_cache_[t] = res;
                if (res != t && res->free_vars().empty()) {
                    expanded_closed_cache_[res] = res;
                }
            } else if (active_bindings > 0) {
                let_cache[t] = {cur_env_id, res};
            }
            rstack.push_back(res);
            dstack.push_back(any_dep);
        }
    }
    return rstack.back();
}

void BvTheory::preencode_closed_dag(Term* root) {
    if (!root) return;
    std::vector<std::pair<Term*, bool>> stk;
    std::unordered_set<Term*, TermPtrHash, TermPtrEq> vis;
    stk.emplace_back(root, false);
    LetEnv empty;

    while (!stk.empty()) {
        check_timeout();
        auto [cur, post] = stk.back();
        stk.pop_back();
        while (cur && cur->is_annotated()) cur = cur->as_annot()->subterm();
        if (!cur || cur->is_constant() || cur->is_variable() ||
            cur->is_let() || cur->is_quantified() || cur->is_lambda()) continue;
        if (!cur->free_vars().empty()) continue;

        Sort* rs = cur->sort()->real_sort();
        const bool is_bv = rs->is_bitvec_sort();
        const bool is_bool = rs->is_bool_sort();
        if (!is_bv && !is_bool) continue;

        if (Term* rep = bv_merge_.find(cur); rep && rep != cur) {
            if (!vis.count(rep)) stk.emplace_back(rep, false);
            continue;
        }
        if (is_bv && bv_cache_.count(cur)) continue;
        if (is_bool && bool_cache_.count(cur)) continue;

        if (!post) {
            if (!vis.insert(cur).second) continue;
            stk.emplace_back(cur, true);
            if (cur->is_application()) {
                auto* app = cur->as_app();
                auto ps = app->parameters();
                for (size_t i = ps.size(); i > 0; --i) {
                    Term* ch = ps[i - 1];
                    while (ch && ch->is_annotated()) ch = ch->as_annot()->subterm();
                    if (!ch || ch->is_constant() || ch->is_variable() ||
                        ch->is_let() || ch->is_quantified() || ch->is_lambda()) continue;
                    if (!ch->free_vars().empty()) continue;
                    Sort* crs = ch->sort()->real_sort();
                    if (crs->is_bitvec_sort()) {
                        if (!bv_cache_.count(ch) && !vis.count(ch)) stk.emplace_back(ch, false);
                    } else if (crs->is_bool_sort()) {
                        if (!bool_cache_.count(ch) && !vis.count(ch)) stk.emplace_back(ch, false);
                    }
                }
            }
        } else {
            if (is_bv) (void)encode_bv(cur, empty);
            else (void)encode_bool(cur, empty);
        }
    }
}

void BvTheory::flush_fp_valid_lemmas() {
    auto lemmas = word_blaster_.drain_pending_valid_lemmas();
    if (lemmas.empty()) return;
    struct DepthGuard { uint32_t& d; explicit DepthGuard(uint32_t& x) noexcept : d(x) { ++d; } ~DepthGuard() { --d; } } fg(fp_wb_depth_);
    LetEnv empty;
    for (Term* lem : lemmas) {
        preencode_closed_dag(lem);
        AigLit lit = encode_bool(lem, empty);
        if (lit == AIG_TRUE) continue;
        if (in_model_query_) {
            deferred_fp_valid_lits_.push_back(lit);
        } else {
            enc_->assert_aig(lit, 0);
        }
    }
}

void BvTheory::assert_deferred_fp_valid_lits() {
    if (deferred_fp_valid_lits_.empty()) return;
    for (AigLit lit : deferred_fp_valid_lits_) {
        enc_->assert_aig(lit, 0);
    }
    deferred_fp_valid_lits_.clear();
}

void BvTheory::encode_fp_term(Term* t, const LetEnv& env) {
    Term* st = expand_let_env(t, env);
    const auto& u = word_blaster_.word_blast_fp(st);
    flush_fp_valid_lemmas();
    struct DepthGuard { uint32_t& d; explicit DepthGuard(uint32_t& x) noexcept : d(x) { ++d; } ~DepthGuard() { --d; } } fg(fp_wb_depth_);
    LetEnv empty;
    for (Term* f : {u.nan, u.inf, u.zero, u.sign, u.exp, u.sig}) {
        preencode_closed_dag(f);
        (void)encode_bv(f, empty);
    }
}

void BvTheory::encode_rm_term(Term* t, const LetEnv& env) {
    Term* st = expand_let_env(t, env);
    Term* rbv = word_blaster_.word_blast_rm(st);
    flush_fp_valid_lemmas();
    struct DepthGuard { uint32_t& d; explicit DepthGuard(uint32_t& x) noexcept : d(x) { ++d; } ~DepthGuard() { --d; } } fg(fp_wb_depth_);
    preencode_closed_dag(rbv);
    LetEnv empty;
    (void)encode_bv(rbv, empty);
}

void BvTheory::on_fp_leaf(Term* leaf) {
    if (!leaf || !leaf->is_application()) return;
    auto* app = leaf->as_app();
    FunctionSymbol* fn = app->function();
    auto ps = app->parameters();
    if (ps.empty() && fn->is_uninterpreted()) {
        declared_consts_.insert(leaf);
        return;
    }
    LetEnv empty;
    if (fn->is_intern() && fn->name() == smtlib::SELECT && ps.size() == 2) {
        Term* arr = canonicalize_opaque(ps[0], empty);
        Term* idx = ps[1];
        Sort* is = idx->sort()->real_sort();
        if (is_opaque_sort(is)) idx = canonicalize_opaque(idx, empty);
        else if (is->is_fp_sort()) encode_fp_term(idx, empty);
        else if (is->is_rm_sort()) encode_rm_term(idx, empty);
        else if (is->is_bitvec_sort()) (void)encode_bv(idx, empty);
        else (void)encode_bool(idx, empty);
        if (arr != ps[0] || idx != ps[1]) {
            Term* can = th_.term(fn, arr, idx);
            register_select(can, arr, idx);
            if (can != leaf) {
                AigLit eq = mk_term_eq_encoded(leaf, can);
                if (eq != AIG_TRUE) {
                    if (in_model_query_) deferred_fp_valid_lits_.push_back(eq);
                    else enc_->assert_aig(eq, 0);
                }
            }
        } else {
            register_select(leaf, arr, idx);
        }
        return;
    }
    if (fn->is_uninterpreted() && !ps.empty()) {
        std::vector<Term*> cargs;
        cargs.reserve(ps.size());
        bool ch = false;
        for (Term* p : ps) {
            Sort* psort = p->sort()->real_sort();
            Term* np = p;
            if (is_opaque_sort(psort)) {
                np = canonicalize_opaque(p, empty);
            } else if (psort->is_fp_sort()) {
                encode_fp_term(p, empty);
            } else if (psort->is_rm_sort()) {
                encode_rm_term(p, empty);
            } else if (psort->is_bitvec_sort()) {
                (void)encode_bv(p, empty);
            } else {
                (void)encode_bool(p, empty);
            }
            if (np != p) ch = true;
            cargs.push_back(np);
        }
        if (ch) {
            Term* can = th_.term(fn, cargs);
            register_uf_app(can, fn);
            if (can != leaf) {
                AigLit eq = mk_term_eq_encoded(leaf, can);
                if (eq != AIG_TRUE) {
                    if (in_model_query_) deferred_fp_valid_lits_.push_back(eq);
                    else enc_->assert_aig(eq, 0);
                }
            }
        } else {
            register_uf_app(leaf, fn);
        }
    }
}

Term* BvTheory::eval_fp_from_sat(Term* t) {
    if (!t) return nullptr;
    if (t->is_constant()) return t;
    const Sort* rs = t->sort()->real_sort();
    const auto* u = word_blaster_.try_get_unpacked(t);
    if (!u) return default_value(t->sort());
    auto eval_bv_field = [&](Term* f) -> BigInt {
        if (f->is_constant()) return f->as_const()->as_bigint();
        Term* rep = bv_merge_.find(f);
        if (!rep) rep = f;
        if (rep->is_constant()) return rep->as_const()->as_bigint();
        if (auto it = bv_cache_.find(rep); it != bv_cache_.end()) {
            return bb_->eval_bits(it->second, *enc_);
        }
        return BigInt::zero();
    };
    bool nan = !eval_bv_field(u->nan).is_zero();
    bool inf = !eval_bv_field(u->inf).is_zero();
    bool zero = !eval_bv_field(u->zero).is_zero();
    bool sign = !eval_bv_field(u->sign).is_zero();
    BigInt exp = eval_bv_field(u->exp);
    BigInt sig = eval_bv_field(u->sig);
    fp::FpValue fv = fp::FpWordBlaster::pack_concrete_unpacked(
        rs->fp_exp_width(), rs->fp_sig_width(), nan, inf, zero, sign, exp, sig);
    return fp::mk_fp_constant(th_, fv);
}

Term* BvTheory::eval_rm_from_sat(Term* t) {
    if (!t) return nullptr;
    if (Theory::is_rm_const(t)) return t;
    Term* rbv = word_blaster_.try_get_rm(t);
    if (!rbv) return default_value(t->sort());
    BigInt v;
    if (rbv->is_constant()) {
        v = rbv->as_const()->as_bigint();
    } else {
        Term* rep = bv_merge_.find(rbv);
        if (!rep) rep = rbv;
        if (auto it = bv_cache_.find(rep); it != bv_cache_.end()) {
            v = bb_->eval_bits(it->second, *enc_);
        } else {
            v = BigInt(static_cast<uint64_t>(fp::RoundingMode::RNE));
        }
    }
    uint64_t r = v.fits_u64() ? v.to_u64() : 1ULL;
    if (r >= static_cast<uint64_t>(fp::RoundingMode::NUM_RM)) r = 1ULL;
    return th_.rm_const(static_cast<fp::RoundingMode>(r));
}

Term* BvTheory::make_nth_finite_val(uint64_t idx, Sort* s) {
    Sort* rs = s->real_sort();
    if (rs->is_bool_sort()) {
        return idx == 0 ? th_.false_term() : (idx == 1 ? th_.true_term() : nullptr);
    }
    if (rs->is_rm_sort()) {
        if (idx >= static_cast<uint64_t>(fp::RoundingMode::NUM_RM)) return nullptr;
        return th_.rm_const(static_cast<fp::RoundingMode>(idx));
    }
    if (rs->is_bitvec_sort()) {
        uint32_t w = rs->bitvec_width();
        if (w < 63 && idx >= (1ULL << w)) return nullptr;
        return mk_bv_const(BigInt(idx), w);
    }
    if (rs->is_fp_sort()) {
        uint32_t eb = rs->fp_exp_width();
        uint32_t sb = rs->fp_sig_width();
        if (idx == 0) return th_.fp_pos_zero(eb, sb);
        if (idx == 1) return th_.fp_neg_zero(eb, sb);
        if (idx == 2) return th_.fp_pos_inf(eb, sb);
        if (idx == 3) return th_.fp_neg_inf(eb, sb);
        if (idx == 4) return th_.fp_nan(eb, sb);
        // Remaining finite non-zero values: iterate over magnitude patterns (sign=0 then sign=1),
        // skipping exp=all-ones (Inf/NaN) and mag=0 (Zero).
        uint32_t tot = eb + sb;
        uint64_t half_non_special = (tot < 63)
            ? ((1ULL << (tot - 1)) - (1ULL << (sb - 1)) - 1ULL)
            : UINT64_MAX;
        uint64_t rem = idx - 5;
        if (tot < 63 && rem >= 2ULL * half_non_special) return nullptr;
        bool neg = (rem >= half_non_special);
        uint64_t mag = (neg ? (rem - half_non_special) : rem) + 1ULL; // 1 .. (2^(tot-1) - 2^(sb-1) - 1)
        BigInt bv(mag);
        if (neg) bv = bv | BigInt::pow2(tot - 1);
        return th_.fp_const(bv, eb, sb);
    }
    return nullptr;
}

Term* BvTheory::canonicalize_opaque(Term* t, const LetEnv& env) {
    check_timeout();
    while (t->is_annotated()) t = t->as_annot()->subterm();
    const bool closed = env.empty() || t->free_vars().empty();
    if (closed) {
        if (auto it = opaque_cache_.find(t); it != opaque_cache_.end()) {
            return it->second;
        }
    }
    if (t->is_variable()) {
        auto it = env.find(t->as_var());
        if (it != env.end()) return canonicalize_opaque(it->second, env);
        register_opaque_term(t);
        if (closed) cache_opaque(t, t);
        return t;
    }
    if (t->is_let()) {
        Term* unlet = expand_let_env(t, env);
        Term* res = canonicalize_opaque(unlet, LetEnv{});
        if (closed) cache_opaque(t, res);
        return res;
    }
    if (t->is_lambda()) {
        Term* unlet = expand_let_env(t, env);
        register_opaque_term(unlet);
        if (is_supported_array_lambda(unlet)) {
            auto* lm = unlet->as_lambda();
            array_solver_.register_lambda(unlet, lm->variables()[0], lm->subterm());
        }
        if (closed) cache_opaque(t, unlet);
        return unlet;
    }
    if (!t->is_application()) {
        register_opaque_term(t);
        if (closed) cache_opaque(t, t);
        return t;
    }
    auto* app = t->as_app();
    FunctionSymbol* fn = app->function();
    std::string_view name = fn->name();

    if (app->num_params() == 0 && fn->is_uninterpreted()) {
        declared_consts_.insert(t);
        register_opaque_term(t);
        if (closed) cache_opaque(t, t);
        return t;
    }
    auto sub_if_env = [&](Term* p) -> Term* {
        return expand_let_env(p, env);
    };
    auto resolve_arg = [&](Term* p) -> Term* {
        Sort* ps = p->sort()->real_sort();
        if (is_opaque_sort(ps)) return canonicalize_opaque(p, env);
        Term* sp = sub_if_env(p);
        if (ps->is_fp_sort()) encode_fp_term(sp, LetEnv{});
        else if (ps->is_rm_sort()) encode_rm_term(sp, LetEnv{});
        else if (ps->is_bitvec_sort()) (void)encode_bv(p, env);
        else (void)encode_bool(p, env);
        return sp;
    };

    Term* res = t;
    if (name == smtlib::ITE && app->num_params() == 3) {
        AigLit c = encode_bool(app->param(0), env);
        if (c == AIG_TRUE) {
            res = canonicalize_opaque(app->param(1), env);
        } else if (c == AIG_FALSE) {
            res = canonicalize_opaque(app->param(2), env);
        } else {
            Term* t1 = canonicalize_opaque(app->param(1), env);
            Term* t2 = canonicalize_opaque(app->param(2), env);
            if (t1 == t2) {
                res = t1;
            } else {
                Term* c_term = sub_if_env(app->param(0));
                Term* can = (c_term != app->param(0) || t1 != app->param(1) || t2 != app->param(2))
                                ? th_.term(fn, std::array<Term*, 3>{c_term, t1, t2})
                                : t;
                register_opaque_term(can);
                if (ite_opaque_seen_.insert(can).second) {
                    ite_opaque_apps_.push_back({can, c, t1, t2});
                    if (can->sort()->is_array_sort()) {
                        array_solver_.register_ite(can, c, t1, t2);
                    }
                }
                res = can;
            }
        }
    } else if (name == smtlib::STORE && app->num_params() == 3) {
        Term* base = canonicalize_opaque(app->param(0), env);
        auto defer_store_arg = [&](Term* p) -> Term* {
            Sort* ps = p->sort()->real_sort();
            if (is_opaque_sort(ps)) return canonicalize_opaque(p, env);
            Term* sp = sub_if_env(p);
            // Defer bit-blasting of constants and 0-arity BV/Bool symbols in STORE payloads
            // until referenced by an assertion or array conflict lemma (avoids eagerly blasting
            // thousands of unused wide store indices/values).
            if (sp->is_constant() || sp == th_.true_term() || sp == th_.false_term() ||
                Theory::is_rm_const(sp)) return sp;
            if (ps->is_fp_sort()) {
                encode_fp_term(sp, LetEnv{});
                return sp;
            }
            if (ps->is_rm_sort()) {
                encode_rm_term(sp, LetEnv{});
                return sp;
            }
            if (sp->is_application() && sp->as_app()->num_params() == 0 &&
                sp->as_app()->function()->is_uninterpreted()) {
                declared_consts_.insert(sp);
                return sp;
            }
            if (ps->is_bitvec_sort()) (void)encode_bv(p, env);
            else (void)encode_bool(p, env);
            return sp;
        };
        Term* idx = defer_store_arg(app->param(1));
        Term* val = defer_store_arg(app->param(2));
        Term* can = (base != app->param(0) || idx != app->param(1) || val != app->param(2))
                        ? th_.term(fn, std::array<Term*, 3>{base, idx, val})
                        : t;
        register_opaque_term(can);
        array_solver_.register_store(can, base, idx, val);
        res = can;
    } else if (name == smtlib::CONST_SYM && app->num_params() == 1 && t->sort()->is_array_sort()) {
        Term* val = resolve_arg(app->param(0));
        Term* can = (val != app->param(0)) ? th_.term(fn, val) : t;
        register_opaque_term(can);
        array_solver_.register_const(can, val);
        res = can;
    } else if (name == smtlib::SELECT && app->num_params() == 2) {
        Term* arr = canonicalize_opaque(app->param(0), env);
        Term* idx = resolve_arg(app->param(1));
        Term* can = (arr != app->param(0) || idx != app->param(1)) ? th_.term(fn, arr, idx) : t;
        register_opaque_term(can);
        register_select(can, arr, idx);
        res = can;
    } else if (fn->is_uninterpreted()) {
        std::vector<Term*> cargs;
        cargs.reserve(app->num_params());
        bool ch = false;
        for (Term* p : app->parameters()) {
            Term* np = resolve_arg(p);
            if (np != p) ch = true;
            cargs.push_back(np);
        }
        Term* can = ch ? th_.term(fn, cargs) : t;
        register_opaque_term(can);
        register_uf_app(can, fn);
        res = can;
    } else {
        std::vector<Term*> cargs;
        cargs.reserve(app->num_params());
        bool ch = false;
        for (Term* p : app->parameters()) {
            Term* np = resolve_arg(p);
            if (np != p) ch = true;
            cargs.push_back(np);
        }
        Term* can = ch ? th_.term(fn, cargs) : t;
        register_opaque_term(can);
        res = can;
    }
    if (closed) cache_opaque(t, res);
    return res;
}

void BvTheory::cache_bool(Term* t, AigLit lit) {
    auto [it, inserted] = bool_cache_.emplace(t, lit);
    if (inserted) {
        if (has_scoped_bv_merge()) bool_cache_undo_.push_back(t);
    } else {
        it->second = lit;
    }
}

void BvTheory::cache_bv(Term* t, const Bits& bits) {
    auto [it, inserted] = bv_cache_.emplace(t, bits);
    if (inserted) {
        if (has_scoped_bv_merge()) bv_cache_undo_.push_back(t);
    } else {
        it->second = bits;
    }
}

void BvTheory::cache_opaque(Term* t, Term* can) {
    auto [it, inserted] = opaque_cache_.emplace(t, can);
    if (inserted) {
        if (has_scoped_bv_merge()) opaque_cache_undo_.push_back(t);
    } else {
        it->second = can;
    }
}

AigLit BvTheory::encode_bool(Term* t, const LetEnv& env) {
    check_timeout();
    while (t->is_annotated()) t = t->as_annot()->subterm();
    if (t == th_.true_term()) return AIG_TRUE;
    if (t == th_.false_term()) return AIG_FALSE;
    const bool closed = env.empty() || t->free_vars().empty();
    if (closed) {
        if (auto it = bool_cache_.find(t); it != bool_cache_.end()) return it->second;
    }
    if (t->is_variable()) {
        if (auto it = env.find(t->as_var()); it != env.end()) return encode_bool(it->second, env);
        AigLit v = aig_->mk_var();
        if (env.empty()) cache_bool(t, v);
        return v;
    }
    if (t->is_let()) {
        Term* unlet = expand_let_env(t, env);
        AigLit res = encode_bool(unlet, LetEnv{});
        if (closed) cache_bool(t, res);
        return res;
    }
    if (!t->is_application()) {
        AigLit v = aig_->mk_var();
        if (closed) cache_bool(t, v);
        return v;
    }

    auto* app = t->as_app();
    FunctionSymbol* fn = app->function();
    std::string_view name = fn->name();
    auto ps = app->parameters();
    AigLit res = AIG_NULL;

    auto sub_if_env = [&](Term* p) -> Term* {
        return expand_let_env(p, env);
    };

    if (fn->is_uninterpreted()) {
        if (ps.empty()) declared_consts_.insert(t);
        std::vector<Term*> cargs;
        cargs.reserve(ps.size());
        bool ch = false;
        for (Term* p : ps) {
            Term* np;
            Sort* prs = p->sort()->real_sort();
            if (is_opaque_sort(prs)) np = canonicalize_opaque(p, env);
            else if (prs->is_fp_sort()) {
                np = sub_if_env(p);
                encode_fp_term(np, LetEnv{});
            } else if (prs->is_rm_sort()) {
                np = sub_if_env(p);
                encode_rm_term(np, LetEnv{});
            } else {
                if (prs->is_bitvec_sort()) (void)encode_bv(p, env);
                else (void)encode_bool(p, env);
                np = sub_if_env(p);
            }
            if (np != p) ch = true;
            cargs.push_back(np);
        }
        Term* can = ch ? th_.term(fn, cargs) : t;
        if (auto it = bool_cache_.find(can); it != bool_cache_.end()) {
            if (env.empty() && can != t) cache_bool(t, it->second);
            return it->second;
        }
        res = aig_->mk_var();
        cache_bool(can, res);
        if (env.empty() && can != t) cache_bool(t, res);
        if (!cargs.empty()) register_uf_app(can, fn);
        return res;
    }

    if (name == smtlib::NOT && ps.size() == 1) {
        res = aig_->mk_not(encode_bool(ps[0], env));
    } else if (name == smtlib::AND) {
        res = AIG_TRUE;
        for (Term* p : ps) { res = aig_->mk_and(res, encode_bool(p, env)); if (res == AIG_FALSE) break; }
    } else if (name == smtlib::OR) {
        res = AIG_FALSE;
        for (Term* p : ps) { res = aig_->mk_or(res, encode_bool(p, env)); if (res == AIG_TRUE) break; }
    } else if (name == smtlib::IMPLIES && ps.size() >= 2) {
        res = encode_bool(ps.back(), env);
        for (int i = static_cast<int>(ps.size()) - 2; i >= 0; --i) res = aig_->mk_implies(encode_bool(ps[i], env), res);
    } else if (name == smtlib::XOR && ps.size() >= 2) {
        res = encode_bool(ps[0], env);
        for (size_t i = 1; i < ps.size(); ++i) res = aig_->mk_xor(res, encode_bool(ps[i], env));
    } else if (name == smtlib::ITE && ps.size() == 3) {
        AigLit c = encode_bool(ps[0], env);
        if (c == AIG_TRUE) res = encode_bool(ps[1], env);
        else if (c == AIG_FALSE) res = encode_bool(ps[2], env);
        else res = aig_->mk_ite(c, encode_bool(ps[1], env), encode_bool(ps[2], env));
    } else if (name == smtlib::EQUALS && ps.size() >= 2) {
        res = AIG_TRUE;
        for (size_t i = 0; i + 1 < ps.size(); ++i) {
            res = aig_->mk_and(res, mk_term_eq(ps[i], ps[i + 1], env));
            if (res == AIG_FALSE) break;
        }
    } else if (name == smtlib::DISTINCT && ps.size() >= 2) {
        res = AIG_TRUE;
        for (size_t i = 0; i < ps.size() && res != AIG_FALSE; ++i) {
            for (size_t j = i + 1; j < ps.size() && res != AIG_FALSE; ++j) {
                res = aig_->mk_and(res, aig_->mk_not(mk_term_eq(ps[i], ps[j], env)));
            }
        }
    } else if (pb::is_pb_op(name)) {
        std::vector<pb::NormalizedPbLe> ineqs;
        if (!pb::normalize_pb_to_le(name, fn->indices(), ps, ineqs)) {
            throw SMTLIBException("Invalid pseudo-Boolean constraint signature");
        }
        res = AIG_TRUE;
        for (const auto& le : ineqs) {
            if (le.rhs.is_negative()) { res = AIG_FALSE; break; }
            if (le.total_weight <= le.rhs) continue;
            uint32_t wbits = static_cast<uint32_t>(std::max<size_t>(1, le.total_weight.bit_length()));
            Bits acc(wbits, AIG_FALSE);
            for (size_t i = 0; i < le.lits.size(); ++i) {
                AigLit li = encode_bool(le.lits[i].first, env);
                if (le.lits[i].second) li = aig_->mk_not(li);
                Bits term_bits(wbits, AIG_FALSE);
                for (uint32_t b = 0; b < wbits; ++b) {
                    if (le.weights[i].test_bit(b)) term_bits[b] = li;
                }
                acc = bb_->bv_add(acc, term_bits);
            }
            Bits rhs_bits = bb_->bv_const(le.rhs, wbits);
            res = aig_->mk_and(res, bb_->bv_ule(acc, rhs_bits));
            if (res == AIG_FALSE) break;
        }
    } else if (name == smtlib::BVULT && ps.size() == 2) {
        res = bb_->bv_ult(encode_bv(ps[0], env), encode_bv(ps[1], env));
    } else if (name == smtlib::BVULE && ps.size() == 2) {
        res = bb_->bv_ule(encode_bv(ps[0], env), encode_bv(ps[1], env));
    } else if (name == smtlib::BVUGT && ps.size() == 2) {
        res = bb_->bv_ugt(encode_bv(ps[0], env), encode_bv(ps[1], env));
    } else if (name == smtlib::BVUGE && ps.size() == 2) {
        res = bb_->bv_uge(encode_bv(ps[0], env), encode_bv(ps[1], env));
    } else if (name == smtlib::BVSLT && ps.size() == 2) {
        res = bb_->bv_slt(encode_bv(ps[0], env), encode_bv(ps[1], env));
    } else if (name == smtlib::BVSLE && ps.size() == 2) {
        res = bb_->bv_sle(encode_bv(ps[0], env), encode_bv(ps[1], env));
    } else if (name == smtlib::BVSGT && ps.size() == 2) {
        res = bb_->bv_sgt(encode_bv(ps[0], env), encode_bv(ps[1], env));
    } else if (name == smtlib::BVSGE && ps.size() == 2) {
        res = bb_->bv_sge(encode_bv(ps[0], env), encode_bv(ps[1], env));
    } else if (name == smtlib::BVNEGO && ps.size() == 1) {
        res = bb_->bv_nego(encode_bv(ps[0], env));
    } else if (name == smtlib::BVUADDO && ps.size() == 2) {
        res = bb_->bv_uaddo(encode_bv(ps[0], env), encode_bv(ps[1], env));
    } else if (name == smtlib::BVSADDO && ps.size() == 2) {
        res = bb_->bv_saddo(encode_bv(ps[0], env), encode_bv(ps[1], env));
    } else if (name == smtlib::BVUSUBO && ps.size() == 2) {
        res = bb_->bv_usubo(encode_bv(ps[0], env), encode_bv(ps[1], env));
    } else if (name == smtlib::BVSSUBO && ps.size() == 2) {
        res = bb_->bv_ssubo(encode_bv(ps[0], env), encode_bv(ps[1], env));
    } else if (name == smtlib::BVUMULO && ps.size() == 2) {
        uint32_t pw = ps[0]->sort()->bitvec_width();
        Bits a = encode_bv(ps[0], env);
        Bits b = encode_bv(ps[1], env);
        res = (pw >= 33) ? encode_lazy_bv_op(LazyBvOp::UMULO, pw, std::move(a), std::move(b))[0]
                         : bb_->bv_umulo(a, b);
    } else if (name == smtlib::BVSMULO && ps.size() == 2) {
        uint32_t pw = ps[0]->sort()->bitvec_width();
        Bits a = encode_bv(ps[0], env);
        Bits b = encode_bv(ps[1], env);
        res = (pw >= 33) ? encode_lazy_bv_op(LazyBvOp::SMULO, pw, std::move(a), std::move(b))[0]
                         : bb_->bv_smulo(a, b);
    } else if (name == smtlib::BVSDIVO && ps.size() == 2) {
        Bits a = encode_bv(ps[0], env);
        Bits b = encode_bv(ps[1], env);
        res = (a.size() >= 2 && a == b) ? AIG_FALSE : bb_->bv_sdivo(a, b);
    } else if (name == smtlib::SELECT && ps.size() == 2) {
        Term* arr = canonicalize_opaque(ps[0], env);
        Term* idx = ps[1];
        Sort* irs = idx->sort()->real_sort();
        if (is_opaque_sort(irs)) idx = canonicalize_opaque(idx, env);
        else if (irs->is_fp_sort()) {
            idx = sub_if_env(idx);
            encode_fp_term(idx, LetEnv{});
        } else if (irs->is_rm_sort()) {
            idx = sub_if_env(idx);
            encode_rm_term(idx, LetEnv{});
        } else {
            if (irs->is_bitvec_sort()) (void)encode_bv(idx, env);
            else (void)encode_bool(idx, env);
            idx = sub_if_env(idx);
        }
        Term* can = (arr != ps[0] || idx != ps[1]) ? th_.term(fn, arr, idx) : t;
        if (auto it = bool_cache_.find(can); it != bool_cache_.end()) {
            if (env.empty() && can != t) cache_bool(t, it->second);
            return it->second;
        }
        res = aig_->mk_var();
        cache_bool(can, res);
        if (env.empty() && can != t) cache_bool(t, res);
        register_select(can, arr, idx);
        return res;
    } else if (fn->is_intern() && fp::is_fp_operator_name(name)) {
        Term* st = expand_let_env(t, env);
        Term* wb = word_blaster_.word_blast_bool(st);
        flush_fp_valid_lemmas();
        struct DepthGuard { uint32_t& d; explicit DepthGuard(uint32_t& x) noexcept : d(x) { ++d; } ~DepthGuard() { --d; } } fg(fp_wb_depth_);
        preencode_closed_dag(wb);
        res = encode_bool(wb, LetEnv{});
    } else {
        res = aig_->mk_var();
    }

    if (env.empty()) cache_bool(t, res);
    return res;
}

Bits BvTheory::encode_bv(Term* t, const LetEnv& env) {
    check_timeout();
    while (t->is_annotated()) t = t->as_annot()->subterm();
    uint32_t w = t->sort()->bitvec_width();
    if (t->is_constant()) return bb_->bv_const(t->as_const()->rational().numerator(), w);
    const bool closed = env.empty() || t->free_vars().empty();
    if (closed) {
        Term* rep = bv_merge_.find(t);
        if (rep && rep != t) return encode_bv(rep, env);
        if (auto it = bv_cache_.find(t); it != bv_cache_.end()) return it->second;
    }
    if (t->is_variable()) {
        if (auto it = env.find(t->as_var()); it != env.end()) return encode_bv(it->second, env);
        Bits v = bb_->bv_var(w);
        if (env.empty()) cache_bv(t, v);
        return v;
    }
    if (t->is_let()) {
        Term* unlet = expand_let_env(t, env);
        Bits res = encode_bv(unlet, LetEnv{});
        if (closed) cache_bv(t, res);
        return res;
    }
    if (!t->is_application()) {
        Bits v = bb_->bv_var(w);
        if (closed) cache_bv(t, v);
        return v;
    }

    auto* app = t->as_app();
    FunctionSymbol* fn = app->function();
    std::string_view name = fn->name();
    auto ps = app->parameters();
    Bits res;

    auto sub_if_env = [&](Term* p) -> Term* {
        return expand_let_env(p, env);
    };

    if (fn->is_uninterpreted()) {
        if (ps.empty()) declared_consts_.insert(t);
        std::vector<Term*> cargs;
        cargs.reserve(ps.size());
        bool ch = false;
        for (Term* p : ps) {
            Term* np;
            Sort* prs = p->sort()->real_sort();
            if (is_opaque_sort(prs)) np = canonicalize_opaque(p, env);
            else if (prs->is_fp_sort()) {
                np = sub_if_env(p);
                encode_fp_term(np, LetEnv{});
            } else if (prs->is_rm_sort()) {
                np = sub_if_env(p);
                encode_rm_term(np, LetEnv{});
            } else {
                if (prs->is_bitvec_sort()) (void)encode_bv(p, env);
                else (void)encode_bool(p, env);
                np = sub_if_env(p);
            }
            if (np != p) ch = true;
            cargs.push_back(np);
        }
        Term* can = ch ? th_.term(fn, cargs) : t;
        if (auto it = bv_cache_.find(can); it != bv_cache_.end()) {
            if (env.empty() && can != t) cache_bv(t, it->second);
            return it->second;
        }
        res = bb_->bv_var(w);
        cache_bv(can, res);
        if (env.empty() && can != t) cache_bv(t, res);
        if (!cargs.empty()) register_uf_app(can, fn);
        return res;
    }

    if (name == smtlib::BVNOT && ps.size() == 1) res = bb_->bv_not(encode_bv(ps[0], env));
    else if (name == smtlib::BVNEG && ps.size() == 1) res = bb_->bv_neg(encode_bv(ps[0], env));
    else if (name == smtlib::BVAND) { res = encode_bv(ps[0], env); for (size_t i = 1; i < ps.size(); ++i) res = bb_->bv_and(res, encode_bv(ps[i], env)); }
    else if (name == smtlib::BVOR)  { res = encode_bv(ps[0], env); for (size_t i = 1; i < ps.size(); ++i) res = bb_->bv_or(res, encode_bv(ps[i], env)); }
    else if (name == smtlib::BVXOR) { res = encode_bv(ps[0], env); for (size_t i = 1; i < ps.size(); ++i) res = bb_->bv_xor(res, encode_bv(ps[i], env)); }
    else if (name == smtlib::BVNAND && ps.size() == 2) res = bb_->bv_nand(encode_bv(ps[0], env), encode_bv(ps[1], env));
    else if (name == smtlib::BVNOR && ps.size() == 2) res = bb_->bv_nor(encode_bv(ps[0], env), encode_bv(ps[1], env));
    else if (name == smtlib::BVXNOR && ps.size() == 2) res = bb_->bv_xnor(encode_bv(ps[0], env), encode_bv(ps[1], env));
    else if (name == smtlib::BVCOMP && ps.size() == 2) res = bb_->bv_comp(encode_bv(ps[0], env), encode_bv(ps[1], env));
    else if (name == smtlib::BVADD) {
        // BV_ADD_SHL at bitblast time: (bvadd a (bvshl b a)) == (bvor a (bvshl b a))
        // because bits >= a of a are 0 (a < 2^a). Lowering here preserves ring algebra during rewriting.
        if (ps.size() == 2) {
            auto is_shl_by = [](Term* x, Term* y) noexcept {
                return y->is_application() && y->as_app()->function()->name() == smtlib::BVSHL &&
                       y->as_app()->num_params() == 2 && y->as_app()->param(1) == x;
            };
            if (is_shl_by(ps[0], ps[1]) || is_shl_by(ps[1], ps[0])) {
                res = bb_->bv_or(encode_bv(ps[0], env), encode_bv(ps[1], env));
            } else {
                res = bb_->bv_add(encode_bv(ps[0], env), encode_bv(ps[1], env));
            }
        } else {
            res = encode_bv(ps[0], env);
            for (size_t i = 1; i < ps.size(); ++i) res = bb_->bv_add(res, encode_bv(ps[i], env));
        }
    }
    else if (name == smtlib::BVSUB && ps.size() == 2) res = bb_->bv_sub(encode_bv(ps[0], env), encode_bv(ps[1], env));
    else if (name == smtlib::BVMUL) {
        const bool eager_mul = (w < 33) ||
            (eager_fp_probe_ && fp_wb_depth_ > 0 && w <= 128 && eager_fp_wide_cnt_ < 400);
        res = encode_bv(ps[0], env);
        for (size_t i = 1; i < ps.size(); ++i) {
            Bits rhs = encode_bv(ps[i], env);
            if (!eager_mul) {
                res = encode_lazy_bv_op(LazyBvOp::MUL, w, std::move(res), std::move(rhs));
            } else {
                if (eager_fp_probe_ && fp_wb_depth_ > 0 && w >= 33) ++eager_fp_wide_cnt_;
                res = (res == rhs) ? bb_->bv_mul_square(res) : bb_->bv_mul(res, rhs);
            }
        }
    } else if ((name == smtlib::BVUDIV || name == smtlib::BVUREM) && ps.size() == 2) {
        Bits a = encode_bv(ps[0], env);
        Bits b = encode_bv(ps[1], env);
        const bool eager_udiv = (w < 33) ||
            (eager_fp_probe_ && fp_wb_depth_ > 0 && w <= 128 && eager_fp_wide_cnt_ < 400);
        if (!eager_udiv) {
            res = encode_lazy_bv_op(name == smtlib::BVUDIV ? LazyBvOp::UDIV : LazyBvOp::UREM,
                                    w, std::move(a), std::move(b));
        } else {
            if (eager_fp_probe_ && fp_wb_depth_ > 0 && w >= 33) ++eager_fp_wide_cnt_;
            auto get_udiv_rem = [&]() -> std::pair<Bits, Bits> {
                if (env.empty()) {
                    TermPairKey key{ps[0], ps[1]};
                    if (auto it = udiv_rem_cache_.find(key); it != udiv_rem_cache_.end()) return it->second;
                    Bits q, r;
                    bb_->bv_udiv_urem(a, b, q, r);
                    auto [it2, ins2] = udiv_rem_cache_.emplace(key, std::make_pair(std::move(q), std::move(r)));
                    if (ins2 && has_scoped_bv_merge()) udiv_rem_undo_.push_back(key);
                    return it2->second;
                }
                Bits q, r;
                bb_->bv_udiv_urem(a, b, q, r);
                return {std::move(q), std::move(r)};
            };
            auto [q, r] = get_udiv_rem();
            res = (name == smtlib::BVUDIV) ? std::move(q) : std::move(r);
        }
    } else if ((name == smtlib::BVSDIV || name == smtlib::BVSREM || name == smtlib::BVSMOD) && ps.size() == 2) {
        if (w >= 33) {
            Bits a = encode_bv(ps[0], env);
            Bits b = encode_bv(ps[1], env);
            LazyBvOp op = (name == smtlib::BVSDIV) ? LazyBvOp::SDIV
                        : (name == smtlib::BVSREM) ? LazyBvOp::SREM
                                                   : LazyBvOp::SMOD;
            res = encode_lazy_bv_op(op, w, std::move(a), std::move(b));
        } else {
            auto get_sdiv_rem = [&]() -> SignedDivCacheEntry {
                if (env.empty()) {
                    TermPairKey key{ps[0], ps[1]};
                    if (auto it = sdiv_rem_cache_.find(key); it != sdiv_rem_cache_.end()) return it->second;
                }
                Bits a = encode_bv(ps[0], env);
                Bits b = encode_bv(ps[1], env);
                AigLit sa = a.back(), sb = b.back();
                Bits abs_a = bb_->bv_ite(sa, bb_->bv_neg(a), a);
                Bits abs_b = bb_->bv_ite(sb, bb_->bv_neg(b), b);
                SignedDivCacheEntry entry;
                entry.sa = sa;
                entry.sb = sb;
                bb_->bv_udiv_urem(abs_a, abs_b, entry.uq, entry.ur);
                if (env.empty()) {
                    TermPairKey key{ps[0], ps[1]};
                    auto [it2, ins2] = sdiv_rem_cache_.emplace(key, entry);
                    if (ins2 && has_scoped_bv_merge()) sdiv_rem_undo_.push_back(key);
                }
                return entry;
            };
            SignedDivCacheEntry e = get_sdiv_rem();
            if (name == smtlib::BVSDIV) {
                res = bb_->bv_ite(aig_->mk_iff(e.sa, e.sb), e.uq, bb_->bv_neg(e.uq));
            } else if (name == smtlib::BVSREM) {
                res = bb_->bv_ite(e.sa, bb_->bv_neg(e.ur), e.ur);
            } else {
                Bits b = encode_bv(ps[1], env);
                Bits r2 = bb_->bv_ite(e.sa, bb_->bv_neg(e.ur), e.ur);
                Bits zero(w, AIG_FALSE);
                AigLit keep_r2 = aig_->mk_or(aig_->mk_iff(e.sa, e.sb), bb_->bv_eq(e.ur, zero));
                res = (keep_r2 == AIG_TRUE) ? std::move(r2)
                                            : bb_->bv_ite(keep_r2, r2, bb_->bv_add(r2, b));
            }
        }
    }
    else if (name == smtlib::BVSHL && ps.size() == 2) res = bb_->bv_shl(encode_bv(ps[0], env), encode_bv(ps[1], env));
    else if (name == smtlib::BVLSHR && ps.size() == 2) res = bb_->bv_lshr(encode_bv(ps[0], env), encode_bv(ps[1], env));
    else if (name == smtlib::BVASHR && ps.size() == 2) res = bb_->bv_ashr(encode_bv(ps[0], env), encode_bv(ps[1], env));
    else if (name == smtlib::CONCAT && ps.size() >= 2) { res = encode_bv(ps[0], env); for (size_t i = 1; i < ps.size(); ++i) res = bb_->bv_concat(res, encode_bv(ps[i], env)); }
    else if (name == smtlib::EXTRACT && ps.size() == 1) res = bb_->bv_extract(encode_bv(ps[0], env), parse_index_u32(fn->indices()[0]), parse_index_u32(fn->indices()[1]));
    else if (name == smtlib::ZERO_EXTEND && ps.size() == 1) res = bb_->bv_zero_extend(encode_bv(ps[0], env), parse_index_u32(fn->indices()[0]));
    else if (name == smtlib::SIGN_EXTEND && ps.size() == 1) res = bb_->bv_sign_extend(encode_bv(ps[0], env), parse_index_u32(fn->indices()[0]));
    else if (name == smtlib::REPEAT && ps.size() == 1) res = bb_->bv_repeat(encode_bv(ps[0], env), parse_index_u32(fn->indices()[0]));
    else if (name == smtlib::ROTATE_LEFT && ps.size() == 1) res = bb_->bv_rotate_left(encode_bv(ps[0], env), parse_index_u32(fn->indices()[0]));
    else if (name == smtlib::ROTATE_RIGHT && ps.size() == 1) res = bb_->bv_rotate_right(encode_bv(ps[0], env), parse_index_u32(fn->indices()[0]));
    else if (name == smtlib::ITE && ps.size() == 3) {
        if (env.empty() && ps[2]->is_application() &&
            ps[2]->as_app()->function()->name() == smtlib::ITE &&
            ps[2]->as_app()->num_params() == 3) {
            struct Frame { Term* node; AigLit c; Bits thn; };
            std::vector<Frame> chain;
            Term* cur = t;
            Bits tail;
            bool hit = false;
            while (cur->is_application() &&
                   cur->as_app()->function()->name() == smtlib::ITE &&
                   cur->as_app()->num_params() == 3) {
                if (auto it = bv_cache_.find(cur); it != bv_cache_.end()) {
                    tail = it->second;
                    hit = true;
                    break;
                }
                auto cps = cur->as_app()->parameters();
                AigLit c = encode_bool(cps[0], env);
                if (c == AIG_TRUE) {
                    tail = encode_bv(cps[1], env);
                    cache_bv(cur, tail);
                    hit = true;
                    break;
                }
                if (c == AIG_FALSE) {
                    chain.push_back({cur, AIG_FALSE, {}});
                    cur = cps[2];
                } else {
                    chain.push_back({cur, c, encode_bv(cps[1], env)});
                    cur = cps[2];
                }
            }
            if (!hit) tail = encode_bv(cur, env);
            for (size_t i = chain.size(); i > 0; --i) {
                const auto& f = chain[i - 1];
                if (f.c != AIG_FALSE) tail = bb_->bv_ite(f.c, f.thn, tail);
                cache_bv(f.node, tail);
            }
            return tail;
        }
        AigLit c = encode_bool(ps[0], env);
        if (c == AIG_TRUE) res = encode_bv(ps[1], env);
        else if (c == AIG_FALSE) res = encode_bv(ps[2], env);
        else res = bb_->bv_ite(c, encode_bv(ps[1], env), encode_bv(ps[2], env));
    } else if ((name == smtlib::FP_TO_SBV || name == smtlib::FP_TO_UBV) && ps.size() == 2) {
        Term* st = expand_let_env(t, env);
        Term* wb = word_blaster_.word_blast_bv(st);
        flush_fp_valid_lemmas();
        struct DepthGuard { uint32_t& d; explicit DepthGuard(uint32_t& x) noexcept : d(x) { ++d; } ~DepthGuard() { --d; } } fg(fp_wb_depth_);
        preencode_closed_dag(wb);
        res = encode_bv(wb, LetEnv{});
    } else if (name == smtlib::SELECT && ps.size() == 2) {
        Term* arr = canonicalize_opaque(ps[0], env);
        Term* idx = ps[1];
        Sort* irs = idx->sort()->real_sort();
        if (is_opaque_sort(irs)) idx = canonicalize_opaque(idx, env);
        else if (irs->is_fp_sort()) {
            idx = sub_if_env(idx);
            encode_fp_term(idx, LetEnv{});
        } else if (irs->is_rm_sort()) {
            idx = sub_if_env(idx);
            encode_rm_term(idx, LetEnv{});
        } else {
            if (irs->is_bitvec_sort()) (void)encode_bv(idx, env);
            else (void)encode_bool(idx, env);
            idx = sub_if_env(idx);
        }
        Term* can = (arr != ps[0] || idx != ps[1]) ? th_.term(fn, arr, idx) : t;
        if (auto it = bv_cache_.find(can); it != bv_cache_.end()) {
            if (env.empty() && can != t) cache_bv(t, it->second);
            return it->second;
        }
        res = bb_->bv_var(w);
        cache_bv(can, res);
        if (env.empty() && can != t) cache_bv(t, res);
        register_select(can, arr, idx);
        return res;
    } else {
        res = bb_->bv_var(w);
    }

    if (env.empty()) cache_bv(t, res);
    return res;
}

AigLit BvTheory::mk_term_eq_encoded(Term* a, Term* b) {
    if (a == b) return AIG_TRUE;
    Sort* rs = a->sort()->real_sort();
    LetEnv empty;
    if (rs->is_bool_sort()) return aig_->mk_iff(encode_bool(a, empty), encode_bool(b, empty));
    if (rs->is_bitvec_sort()) return bb_->bv_eq(encode_bv(a, empty), encode_bv(b, empty));
    if (rs->is_fp_sort() || rs->is_rm_sort()) {
        Term* eq_bool = word_blaster_.word_blast_eq(a, b);
        flush_fp_valid_lemmas();
        struct DepthGuard { uint32_t& d; explicit DepthGuard(uint32_t& x) noexcept : d(x) { ++d; } ~DepthGuard() { --d; } } fg(fp_wb_depth_);
        preencode_closed_dag(eq_bool);
        return encode_bool(eq_bool, empty);
    }
    return mk_opaque_eq(a, b);
}

AigLit BvTheory::mk_term_neq_encoded(Term* a, Term* b) {
    return aig_->mk_not(mk_term_eq_encoded(a, b));
}

Term* BvTheory::get_or_create_select_term(Term* arr_t, Term* idx_t) {
    if (arr_t && arr_t->is_lambda() && arr_t->as_lambda()->variables().size() == 1) {
        auto* lm = arr_t->as_lambda();
        std::unordered_map<TermVariable*, Term*> vmap;
        vmap.emplace(lm->variables()[0], idx_t);
        Term* sub = substitute_term(th_, lm->subterm(), vmap);
        Term* rw = rewriter_.rewrite(sub, subst_map_, term_req_);
        Sort* es = rw->sort()->real_sort();
        LetEnv empty;
        if (es->is_bool_sort()) (void)encode_bool(rw, empty);
        else if (es->is_bitvec_sort()) (void)encode_bv(rw, empty);
        else if (es->is_fp_sort()) encode_fp_term(rw, empty);
        else if (es->is_rm_sort()) encode_rm_term(rw, empty);
        else rw = canonicalize_opaque(rw, empty);
        return rw;
    }
    Sort* ars = arr_t->sort()->real_sort();
    Term* st = th_.term(th_.get_select_fun(ars), arr_t, idx_t);
    Sort* es = st->sort()->real_sort();
    LetEnv empty;
    if (es->is_bool_sort()) (void)encode_bool(st, empty);
    else if (es->is_bitvec_sort()) (void)encode_bv(st, empty);
    else if (es->is_fp_sort()) encode_fp_term(st, empty);
    else if (es->is_rm_sort()) encode_rm_term(st, empty);
    else (void)canonicalize_opaque(st, empty);
    return st;
}

} // namespace helix::bv

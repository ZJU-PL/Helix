#include "chc/engines/bit_ic3/chc_bit_ic3_internal.hpp"

#include "chc/chc_verifier.hpp"
#include "logic/bigint.hpp"
#include "logic/smtlib_constants.hpp"
#include "logic/term_utils.hpp"

#include <algorithm>
#include <array>
#include <cassert>
#include <charconv>
#include <chrono>
#include <cstdint>
#include <functional>
#include <memory>
#include <queue>
#include <string>
#include <tuple>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

namespace helix::chc::bit_ic3_detail {

// =========================================================================
// Pure BV/Bool Term Validation
// =========================================================================

namespace {

bool parse_u32_index(std::string_view sv, uint32_t& out) noexcept {
    if (sv.empty()) return false;
    uint32_t val = 0;
    const char* begin = sv.data();
    const char* end = sv.data() + sv.size();
    auto [ptr, ec] = std::from_chars(begin, end, val);
    if (ec != std::errc{} || ptr != end) return false;
    out = val;
    return true;
}

} // namespace

bool is_pure_bv_bool_sort(const Sort* s) noexcept {
    if (!s) return false;
    const Sort* rs = s->real_sort();
    if (rs->is_bool_sort()) return true;
    if (rs->is_bitvec_sort() && rs->bitvec_width() >= 1) return true;
    return false;
}

namespace {

bool is_supported_builtin_op(const FunctionSymbol* fn,
                             std::span<Term* const> ps) noexcept {
    std::string_view name = fn->name();
    if (name == smtlib::TRUE_SYM || name == smtlib::FALSE_SYM) return ps.empty();
    if (name == smtlib::NOT) return ps.size() == 1;
    if (name == smtlib::AND || name == smtlib::OR) return true;
    if (name == smtlib::IMPLIES || name == smtlib::XOR ||
        name == smtlib::EQUALS || name == smtlib::DISTINCT) {
        return ps.size() >= 2;
    }
    if (name == smtlib::ITE) return ps.size() == 3;

    // BitVec operations
    if (name == smtlib::BVNOT || name == smtlib::BVNEG || name == smtlib::BVNEGO) {
        return ps.size() == 1;
    }
    if (name == smtlib::BVAND || name == smtlib::BVOR || name == smtlib::BVXOR ||
        name == smtlib::BVADD || name == smtlib::BVMUL) {
        return !ps.empty();
    }
    if (name == smtlib::CONCAT) return ps.size() >= 2;
    if (name == smtlib::BVNAND || name == smtlib::BVNOR || name == smtlib::BVXNOR ||
        name == smtlib::BVCOMP || name == smtlib::BVSUB ||
        name == smtlib::BVUDIV || name == smtlib::BVUREM ||
        name == smtlib::BVSDIV || name == smtlib::BVSREM || name == smtlib::BVSMOD ||
        name == smtlib::BVSHL || name == smtlib::BVLSHR || name == smtlib::BVASHR ||
        name == smtlib::BVULT || name == smtlib::BVULE ||
        name == smtlib::BVUGT || name == smtlib::BVUGE ||
        name == smtlib::BVSLT || name == smtlib::BVSLE ||
        name == smtlib::BVSGT || name == smtlib::BVSGE ||
        name == smtlib::BVUADDO || name == smtlib::BVSADDO ||
        name == smtlib::BVUSUBO || name == smtlib::BVSSUBO ||
        name == smtlib::BVUMULO || name == smtlib::BVSMULO ||
        name == smtlib::BVSDIVO) {
        return ps.size() == 2;
    }
    if (name == smtlib::EXTRACT) {
        if (ps.size() != 1 || fn->indices().size() != 2) return false;
        uint32_t hi = 0;
        uint32_t lo = 0;
        if (!parse_u32_index(fn->indices()[0], hi) || !parse_u32_index(fn->indices()[1], lo)) {
            return false;
        }
        const Sort* arg_s = ps[0]->sort()->real_sort();
        return arg_s->is_bitvec_sort() && lo <= hi && hi < arg_s->bitvec_width();
    }
    if (name == smtlib::ZERO_EXTEND || name == smtlib::SIGN_EXTEND ||
        name == smtlib::REPEAT || name == smtlib::ROTATE_LEFT || name == smtlib::ROTATE_RIGHT) {
        if (ps.size() != 1 || fn->indices().size() != 1) return false;
        uint32_t idx = 0;
        if (!parse_u32_index(fn->indices()[0], idx)) return false;
        if (name == smtlib::REPEAT && idx == 0) return false;
        return ps[0]->sort()->real_sort()->is_bitvec_sort();
    }
    return false;
}

} // namespace

bool validate_pure_bv_bool_term(const Term* root,
                                std::unordered_set<const Term*>& visited,
                                std::unordered_set<const FunctionSymbol*>& visited_defs,
                                std::string* reason) {
    if (!root) return true;
    std::vector<const Term*> stk{root};
    while (!stk.empty()) {
        const Term* t = stk.back();
        stk.pop_back();
        if (!t || !visited.insert(t).second) continue;

        if (!is_pure_bv_bool_sort(t->sort())) {
            if (reason) *reason = "non-bv-bool-sort";
            return false;
        }
        if (t->is_annotated()) {
            stk.push_back(t->as_annot()->subterm());
        } else if (t->is_variable()) {
            continue;
        } else if (t->is_constant()) {
            if (!t->as_const()->is_bitvec()) {
                if (reason) *reason = "non-bv-constant";
                return false;
            }
        } else if (t->is_let()) {
            const auto* lt = t->as_let();
            for (Term* v : lt->values()) stk.push_back(v);
            stk.push_back(lt->subterm());
        } else if (t->is_application()) {
            const auto* app = t->as_app();
            FunctionSymbol* fn = app->function();
            auto ps = app->parameters();
            if (fn->is_defined()) {
                for (Term* p : ps) stk.push_back(p);
                if (visited_defs.insert(fn).second) {
                    stk.push_back(fn->definition());
                }
            } else if (fn->is_uninterpreted()) {
                if (reason) *reason = "uninterpreted-bg-symbol:" + std::string(fn->name());
                return false;
            } else {
                if (!is_supported_builtin_op(fn, ps)) {
                    if (reason) *reason = "unsupported-op:" + std::string(fn->name());
                    return false;
                }
                for (Term* p : ps) stk.push_back(p);
            }
        } else {
            if (reason) *reason = "unsupported-term-kind";
            return false;
        }
    }
    return true;
}

// =========================================================================
// Scoped Term & Disjunctive Branch / Equality Substitution Pre-Pass
// =========================================================================

struct LetEnvMap;
struct ScopedTerm {
    Term* term = nullptr;
    std::shared_ptr<const LetEnvMap> env;
};

struct LetEnvMap {
    std::unordered_map<TermVariable*, ScopedTerm> map;
};


namespace {

ScopedTerm unwrap_let_and_annot(ScopedTerm st) {
    while (st.term) {
        if (st.term->is_annotated()) {
            st.term = st.term->as_annot()->subterm();
            continue;
        }
        if (st.term->is_variable() && st.env) {
            auto it = st.env->map.find(st.term->as_var());
            if (it != st.env->map.end()) {
                st = it->second;
                continue;
            }
        }
        if (st.term->is_let()) {
            const auto* lt = st.term->as_let();
            auto next = std::make_shared<LetEnvMap>();
            if (st.env) next->map = st.env->map;
            auto vs = lt->variables();
            auto vals = lt->values();
            for (size_t i = 0; i < vs.size(); ++i) {
                next->map[vs[i]] = ScopedTerm{vals[i], st.env};
            }
            st.term = lt->subterm();
            st.env = std::move(next);
            continue;
        }
        break;
    }
    return st;
}

bool collect_top_or_branches(ScopedTerm root,
                             uint32_t max_branches,
                             std::vector<ScopedTerm>& out) {
    out.clear();
    std::vector<ScopedTerm> stk{root};
    while (!stk.empty()) {
        ScopedTerm cur = unwrap_let_and_annot(stk.back());
        stk.pop_back();
        if (!cur.term) continue;
        if (cur.term->is_application() &&
            cur.term->as_app()->function()->name() == smtlib::OR) {
            auto ps = cur.term->as_app()->parameters();
            if (out.size() + stk.size() + ps.size() > max_branches) {
                out.clear();
                out.push_back(root);
                return false;
            }
            for (size_t i = ps.size(); i-- > 0;) {
                stk.push_back(ScopedTerm{ps[i], cur.env});
            }
        } else {
            out.push_back(std::move(cur));
            if (out.size() > max_branches) {
                out.clear();
                out.push_back(root);
                return false;
            }
        }
    }
    return true;
}

void collect_top_and_conjuncts(ScopedTerm root, std::vector<ScopedTerm>& out) {
    out.clear();
    std::vector<ScopedTerm> stk{root};
    while (!stk.empty()) {
        ScopedTerm cur = unwrap_let_and_annot(stk.back());
        stk.pop_back();
        if (!cur.term) continue;
        if (cur.term->is_application() &&
            cur.term->as_app()->function()->name() == smtlib::AND) {
            auto ps = cur.term->as_app()->parameters();
            for (size_t i = ps.size(); i-- > 0;) {
                stk.push_back(ScopedTerm{ps[i], cur.env});
            }
        } else {
            out.push_back(std::move(cur));
        }
    }
}

using SubstMap = std::unordered_map<TermVariable*, ScopedTerm>;

bool scoped_term_mentions_var_transitively(const ScopedTerm& root,
                                           TermVariable* target,
                                           const SubstMap& subst) {
    std::vector<ScopedTerm> stk{root};
    std::unordered_set<TermVariable*> seen_subst;
    std::unordered_set<const Term*> seen_terms_in_root;
    size_t steps = 0;
    constexpr size_t kMaxSteps = 8192;

    while (!stk.empty()) {
        if (++steps > kMaxSteps) return true; // Conservative bailout prevents cycles
        ScopedTerm cur = stk.back();
        stk.pop_back();
        if (!cur.term) continue;
        while (cur.term->is_annotated()) cur.term = cur.term->as_annot()->subterm();

        if (cur.term->is_variable()) {
            TermVariable* v = cur.term->as_var();
            if (cur.env) {
                if (auto it = cur.env->map.find(v); it != cur.env->map.end()) {
                    stk.push_back(it->second);
                    continue;
                }
            }
            if (v == target) return true;
            if (auto it = subst.find(v); it != subst.end()) {
                if (seen_subst.insert(v).second) {
                    stk.push_back(it->second);
                }
            }
            continue;
        }
        if (cur.term->is_let()) {
            const auto* lt = cur.term->as_let();
            auto next = std::make_shared<LetEnvMap>();
            if (cur.env) next->map = cur.env->map;
            auto vs = lt->variables();
            auto vals = lt->values();
            for (size_t i = 0; i < vs.size(); ++i) {
                next->map[vs[i]] = ScopedTerm{vals[i], cur.env};
            }
            stk.push_back(ScopedTerm{lt->subterm(), std::move(next)});
            continue;
        }
        if (cur.term->is_application()) {
            if (!cur.env && !seen_terms_in_root.insert(cur.term).second) continue;
            auto* app = cur.term->as_app();
            for (Term* p : app->parameters()) {
                stk.push_back(ScopedTerm{p, cur.env});
            }
        }
    }
    return false;
}

} // namespace

// =========================================================================
// Memoized Term -> AIG Bit-Blaster for Pure BV/Bool Terms
// =========================================================================

class ClauseBitBlaster {
public:
    ClauseBitBlaster(Theory& th,
                     AigMgr& aig,
                     BitBlaster& bb,
                     uint32_t max_aig_nodes,
                     const TimeoutHandler* timeout)
        : th_(th), aig_(aig), bb_(bb), max_aig_nodes_(max_aig_nodes), timeout_(timeout) {}

    void bind_bool_var(TermVariable* v, AigLit lit) { var_bool_[v] = lit; }
    void bind_bv_var(TermVariable* v, Bits bits) { var_bv_[v] = std::move(bits); }
    void set_subst(const SubstMap* subst) { subst_ = subst; }

    AigLit encode_bool(const ScopedTerm& st) {
        check_limits();
        Term* t = st.term;
        while (t->is_annotated()) t = t->as_annot()->subterm();
        if (t == th_.true_term()) return AIG_TRUE;
        if (t == th_.false_term()) return AIG_FALSE;

        if (t->is_variable()) {
            TermVariable* v = t->as_var();
            if (st.env) {
                if (auto it = st.env->map.find(v); it != st.env->map.end()) {
                    EnvTermKey key{st.env.get(), t};
                    if (auto cit = scoped_bool_cache_.find(key); cit != scoped_bool_cache_.end()) {
                        return cit->second;
                    }
                    AigLit lit = encode_bool(it->second);
                    scoped_bool_cache_[key] = lit;
                    return lit;
                }
            }
            if (auto it = var_bool_.find(v); it != var_bool_.end()) {
                return it->second;
            }
            if (subst_) {
                if (auto it = subst_->find(v); it != subst_->end()) {
                    AigLit lit = encode_bool(it->second);
                    var_bool_[v] = lit;
                    return lit;
                }
            }
            AigLit fresh = aig_.mk_var();
            var_bool_[v] = fresh;
            return fresh;
        }

        if (t->is_let()) {
            const auto* lt = t->as_let();
            auto next = std::make_shared<LetEnvMap>();
            owned_envs_.push_back(next);
            if (st.env) next->map = st.env->map;
            auto vs = lt->variables();
            auto vals = lt->values();
            // Pre-evaluate let bindings once and store in scoped cache under `next`
            for (size_t i = 0; i < vs.size(); ++i) {
                ScopedTerm rhs{vals[i], st.env};
                next->map[vs[i]] = rhs;
                EnvTermKey key{next.get(), vs[i]};
                if (vs[i]->sort()->real_sort()->is_bool_sort()) {
                    scoped_bool_cache_[key] = encode_bool(rhs);
                } else {
                    scoped_bv_cache_[key] = encode_bv(rhs);
                }
            }
            return encode_bool(ScopedTerm{lt->subterm(), next});
        }

        const bool use_base = !depends_on_env(t, st.env);
        if (use_base) {
            if (auto it = base_bool_cache_.find(t); it != base_bool_cache_.end()) {
                return it->second;
            }
        } else {
            EnvTermKey key{st.env.get(), t};
            if (auto it = scoped_bool_cache_.find(key); it != scoped_bool_cache_.end()) {
                return it->second;
            }
        }

        AigLit res = encode_bool_app(t->as_app(), st.env);
        if (use_base) {
            base_bool_cache_[t] = res;
        } else {
            scoped_bool_cache_[EnvTermKey{st.env.get(), t}] = res;
        }
        return res;
    }

    Bits encode_bv(const ScopedTerm& st) {
        check_limits();
        Term* t = st.term;
        while (t->is_annotated()) t = t->as_annot()->subterm();
        const uint32_t w = t->sort()->real_sort()->bitvec_width();

        if (t->is_constant()) {
            return bb_.bv_const(t->as_const()->as_bigint(), w);
        }

        if (t->is_variable()) {
            TermVariable* v = t->as_var();
            if (st.env) {
                if (auto it = st.env->map.find(v); it != st.env->map.end()) {
                    EnvTermKey key{st.env.get(), t};
                    if (auto cit = scoped_bv_cache_.find(key); cit != scoped_bv_cache_.end()) {
                        return cit->second;
                    }
                    Bits bits = encode_bv(it->second);
                    scoped_bv_cache_[key] = bits;
                    return bits;
                }
            }
            if (auto it = var_bv_.find(v); it != var_bv_.end()) {
                return it->second;
            }
            if (subst_) {
                if (auto it = subst_->find(v); it != subst_->end()) {
                    Bits bits = encode_bv(it->second);
                    var_bv_[v] = bits;
                    return bits;
                }
            }
            Bits fresh = bb_.bv_var(w);
            var_bv_[v] = fresh;
            return fresh;
        }

        if (t->is_let()) {
            const auto* lt = t->as_let();
            auto next = std::make_shared<LetEnvMap>();
            owned_envs_.push_back(next);
            if (st.env) next->map = st.env->map;
            auto vs = lt->variables();
            auto vals = lt->values();
            for (size_t i = 0; i < vs.size(); ++i) {
                ScopedTerm rhs{vals[i], st.env};
                next->map[vs[i]] = rhs;
                EnvTermKey key{next.get(), vs[i]};
                if (vs[i]->sort()->real_sort()->is_bool_sort()) {
                    scoped_bool_cache_[key] = encode_bool(rhs);
                } else {
                    scoped_bv_cache_[key] = encode_bv(rhs);
                }
            }
            return encode_bv(ScopedTerm{lt->subterm(), next});
        }

        const bool use_base = !depends_on_env(t, st.env);
        if (use_base) {
            if (auto it = base_bv_cache_.find(t); it != base_bv_cache_.end()) {
                return it->second;
            }
        } else {
            EnvTermKey key{st.env.get(), t};
            if (auto it = scoped_bv_cache_.find(key); it != scoped_bv_cache_.end()) {
                return it->second;
            }
        }

        Bits res = encode_bv_app(t->as_app(), st.env, w);
        if (use_base) {
            base_bv_cache_[t] = res;
        } else {
            scoped_bv_cache_[EnvTermKey{st.env.get(), t}] = res;
        }
        return res;
    }

private:
    struct EnvTermKey {
        const LetEnvMap* env = nullptr;
        const Term* term = nullptr;
        bool operator==(const EnvTermKey& o) const noexcept {
            return env == o.env && term == o.term;
        }
    };
    struct EnvTermKeyHash {
        size_t operator()(const EnvTermKey& k) const noexcept {
            size_t h1 = std::hash<const void*>{}(k.env);
            size_t h2 = k.term ? static_cast<size_t>(k.term->hash_code()) : 0;
            return h1 ^ (h2 + 0x9e3779b97f4a7c15ULL + (h1 << 6) + (h1 >> 2));
        }
    };

    void check_limits() {
        if ((++ops_ & 255u) == 0u) {
            if (timeout_ && timeout_->is_termination_requested()) {
                throw bv::BvTimeout{};
            }
            if (aig_.num_nodes() > max_aig_nodes_) {
                throw AigLimitExceeded{};
            }
        }
    }

    static bool depends_on_env(const Term* t, const std::shared_ptr<const LetEnvMap>& env) {
        if (!env || env->map.empty()) return false;
        for (TermVariable* fv : t->free_vars()) {
            if (env->map.count(fv)) return true;
        }
        return false;
    }

    AigLit encode_eq(Term* a, Term* b, const std::shared_ptr<const LetEnvMap>& env) {
        if (a == b) return AIG_TRUE;
        const Sort* rs = a->sort()->real_sort();
        if (rs->is_bool_sort()) {
            return aig_.mk_iff(encode_bool(ScopedTerm{a, env}), encode_bool(ScopedTerm{b, env}));
        }
        return bb_.bv_eq(encode_bv(ScopedTerm{a, env}), encode_bv(ScopedTerm{b, env}));
    }

    Bits encode_bv_mul_smart(const Bits& a, const Bits& b) {
        const size_t w = a.size();
        auto try_const_mul = [&](const Bits& cbits, const Bits& x, Bits& out) -> bool {
            uint32_t ones = 0;
            uint32_t first_one = 0;
            uint32_t last_zero = 0;
            bool saw_zero = false;
            for (size_t i = 0; i < w; ++i) {
                if (cbits[i] == AIG_TRUE) {
                    if (ones == 0) first_one = static_cast<uint32_t>(i);
                    ++ones;
                } else if (cbits[i] == AIG_FALSE) {
                    last_zero = static_cast<uint32_t>(i);
                    saw_zero = true;
                } else {
                    return false; // not constant
                }
            }
            if (ones == 0) {
                out.assign(w, AIG_FALSE);
                return true;
            }
            if (ones == 1) {
                if (first_one == 0) {
                    out = x;
                } else {
                    out.assign(w, AIG_FALSE);
                    for (size_t i = first_one; i < w; ++i) out[i] = x[i - first_one];
                }
                return true;
            }
            if (!saw_zero) {
                // All 1s == -1 (mod 2^w)
                out = bb_.bv_neg(x);
                return true;
            }
            // Check -2^k: bits [0..k-1] are 0 and bits [k..w-1] are 1
            if (first_one > last_zero && ones == w - first_one) {
                Bits neg_x = bb_.bv_neg(x);
                out.assign(w, AIG_FALSE);
                for (size_t i = first_one; i < w; ++i) out[i] = neg_x[i - first_one];
                return true;
            }
            return false;
        };

        Bits fast_out;
        if (try_const_mul(a, b, fast_out)) return fast_out;
        if (try_const_mul(b, a, fast_out)) return fast_out;
        if (a == b) return bb_.bv_mul_square(a);
        return bb_.bv_mul(a, b);
    }

    AigLit encode_bool_app(const ApplicationTerm* app, const std::shared_ptr<const LetEnvMap>& env) {
        FunctionSymbol* fn = app->function();
        auto ps = app->parameters();
        if (fn->is_defined()) {
            // Save/restore var bindings for define-fun parameters
            auto def_vars = fn->definition_vars();
            std::vector<std::pair<TermVariable*, AigLit>> saved_bool;
            std::vector<std::pair<TermVariable*, Bits>> saved_bv;
            std::vector<TermVariable*> added_bool;
            std::vector<TermVariable*> added_bv;
            std::vector<AigLit> arg_bools(ps.size(), AIG_NULL);
            std::vector<Bits> arg_bvs(ps.size());
            for (size_t i = 0; i < ps.size(); ++i) {
                if (ps[i]->sort()->real_sort()->is_bool_sort()) {
                    arg_bools[i] = encode_bool(ScopedTerm{ps[i], env});
                } else {
                    arg_bvs[i] = encode_bv(ScopedTerm{ps[i], env});
                }
            }
            for (size_t i = 0; i < def_vars.size(); ++i) {
                TermVariable* dv = def_vars[i];
                if (dv->sort()->real_sort()->is_bool_sort()) {
                    if (auto it = var_bool_.find(dv); it != var_bool_.end()) {
                        saved_bool.emplace_back(dv, it->second);
                    } else {
                        added_bool.push_back(dv);
                    }
                    var_bool_[dv] = arg_bools[i];
                } else {
                    if (auto it = var_bv_.find(dv); it != var_bv_.end()) {
                        saved_bv.emplace_back(dv, std::move(it->second));
                    } else {
                        added_bv.push_back(dv);
                    }
                    var_bv_[dv] = std::move(arg_bvs[i]);
                }
            }
            // Clear caches across def expansion only if needed; simplest is fresh empty env on definition
            // Since definition uses def_vars which are fresh, avoid stale base_cache hits by using a scoped env
            auto def_env = std::make_shared<LetEnvMap>();
            AigLit res = encode_bool_uncached_def(fn->definition(), def_env);
            for (TermVariable* dv : added_bool) var_bool_.erase(dv);
            for (TermVariable* dv : added_bv) var_bv_.erase(dv);
            for (auto& [dv, old] : saved_bool) var_bool_[dv] = old;
            for (auto& [dv, old] : saved_bv) var_bv_[dv] = std::move(old);
            return res;
        }

        std::string_view name = fn->name();
        if (name == smtlib::TRUE_SYM) return AIG_TRUE;
        if (name == smtlib::FALSE_SYM) return AIG_FALSE;
        if (name == smtlib::NOT && ps.size() == 1) {
            return aig_.mk_not(encode_bool(ScopedTerm{ps[0], env}));
        }
        if (name == smtlib::AND) {
            AigLit res = AIG_TRUE;
            for (Term* p : ps) {
                res = aig_.mk_and(res, encode_bool(ScopedTerm{p, env}));
                if (res == AIG_FALSE) return AIG_FALSE;
            }
            return res;
        }
        if (name == smtlib::OR) {
            AigLit res = AIG_FALSE;
            for (Term* p : ps) {
                res = aig_.mk_or(res, encode_bool(ScopedTerm{p, env}));
                if (res == AIG_TRUE) return AIG_TRUE;
            }
            return res;
        }
        if (name == smtlib::IMPLIES && ps.size() >= 2) {
            AigLit res = encode_bool(ScopedTerm{ps.back(), env});
            for (size_t i = ps.size() - 1; i-- > 0;) {
                res = aig_.mk_implies(encode_bool(ScopedTerm{ps[i], env}), res);
            }
            return res;
        }
        if (name == smtlib::XOR && ps.size() >= 2) {
            AigLit res = encode_bool(ScopedTerm{ps[0], env});
            for (size_t i = 1; i < ps.size(); ++i) {
                res = aig_.mk_xor(res, encode_bool(ScopedTerm{ps[i], env}));
            }
            return res;
        }
        if (name == smtlib::ITE && ps.size() == 3) {
            AigLit c = encode_bool(ScopedTerm{ps[0], env});
            if (c == AIG_TRUE) return encode_bool(ScopedTerm{ps[1], env});
            if (c == AIG_FALSE) return encode_bool(ScopedTerm{ps[2], env});
            return aig_.mk_ite(c, encode_bool(ScopedTerm{ps[1], env}),
                               encode_bool(ScopedTerm{ps[2], env}));
        }
        if (name == smtlib::EQUALS && ps.size() >= 2) {
            AigLit res = AIG_TRUE;
            for (size_t i = 0; i + 1 < ps.size(); ++i) {
                res = aig_.mk_and(res, encode_eq(ps[i], ps[i + 1], env));
                if (res == AIG_FALSE) return AIG_FALSE;
            }
            return res;
        }
        if (name == smtlib::DISTINCT && ps.size() >= 2) {
            AigLit res = AIG_TRUE;
            for (size_t i = 0; i < ps.size() && res != AIG_FALSE; ++i) {
                for (size_t j = i + 1; j < ps.size() && res != AIG_FALSE; ++j) {
                    res = aig_.mk_and(res, aig_.mk_not(encode_eq(ps[i], ps[j], env)));
                }
            }
            return res;
        }
        if (name == smtlib::BVULT) return bb_.bv_ult(encode_bv({ps[0], env}), encode_bv({ps[1], env}));
        if (name == smtlib::BVULE) return bb_.bv_ule(encode_bv({ps[0], env}), encode_bv({ps[1], env}));
        if (name == smtlib::BVUGT) return bb_.bv_ugt(encode_bv({ps[0], env}), encode_bv({ps[1], env}));
        if (name == smtlib::BVUGE) return bb_.bv_uge(encode_bv({ps[0], env}), encode_bv({ps[1], env}));
        if (name == smtlib::BVSLT) return bb_.bv_slt(encode_bv({ps[0], env}), encode_bv({ps[1], env}));
        if (name == smtlib::BVSLE) return bb_.bv_sle(encode_bv({ps[0], env}), encode_bv({ps[1], env}));
        if (name == smtlib::BVSGT) return bb_.bv_sgt(encode_bv({ps[0], env}), encode_bv({ps[1], env}));
        if (name == smtlib::BVSGE) return bb_.bv_sge(encode_bv({ps[0], env}), encode_bv({ps[1], env}));
        if (name == smtlib::BVNEGO) return bb_.bv_nego(encode_bv({ps[0], env}));
        if (name == smtlib::BVUADDO) return bb_.bv_uaddo(encode_bv({ps[0], env}), encode_bv({ps[1], env}));
        if (name == smtlib::BVSADDO) return bb_.bv_saddo(encode_bv({ps[0], env}), encode_bv({ps[1], env}));
        if (name == smtlib::BVUSUBO) return bb_.bv_usubo(encode_bv({ps[0], env}), encode_bv({ps[1], env}));
        if (name == smtlib::BVSSUBO) return bb_.bv_ssubo(encode_bv({ps[0], env}), encode_bv({ps[1], env}));
        if (name == smtlib::BVUMULO) return bb_.bv_umulo(encode_bv({ps[0], env}), encode_bv({ps[1], env}));
        if (name == smtlib::BVSMULO) return bb_.bv_smulo(encode_bv({ps[0], env}), encode_bv({ps[1], env}));
        if (name == smtlib::BVSDIVO) return bb_.bv_sdivo(encode_bv({ps[0], env}), encode_bv({ps[1], env}));

        assert(false && "Unreachable unsupported bool op in ClauseBitBlaster");
        return aig_.mk_var();
    }

    Bits encode_bv_app(const ApplicationTerm* app,
                       const std::shared_ptr<const LetEnvMap>& env,
                       uint32_t /*w*/) {
        FunctionSymbol* fn = app->function();
        auto ps = app->parameters();
        if (fn->is_defined()) {
            auto def_vars = fn->definition_vars();
            std::vector<std::pair<TermVariable*, AigLit>> saved_bool;
            std::vector<std::pair<TermVariable*, Bits>> saved_bv;
            std::vector<TermVariable*> added_bool;
            std::vector<TermVariable*> added_bv;
            std::vector<AigLit> arg_bools(ps.size(), AIG_NULL);
            std::vector<Bits> arg_bvs(ps.size());
            for (size_t i = 0; i < ps.size(); ++i) {
                if (ps[i]->sort()->real_sort()->is_bool_sort()) {
                    arg_bools[i] = encode_bool(ScopedTerm{ps[i], env});
                } else {
                    arg_bvs[i] = encode_bv(ScopedTerm{ps[i], env});
                }
            }
            for (size_t i = 0; i < def_vars.size(); ++i) {
                TermVariable* dv = def_vars[i];
                if (dv->sort()->real_sort()->is_bool_sort()) {
                    if (auto it = var_bool_.find(dv); it != var_bool_.end()) {
                        saved_bool.emplace_back(dv, it->second);
                    } else {
                        added_bool.push_back(dv);
                    }
                    var_bool_[dv] = arg_bools[i];
                } else {
                    if (auto it = var_bv_.find(dv); it != var_bv_.end()) {
                        saved_bv.emplace_back(dv, std::move(it->second));
                    } else {
                        added_bv.push_back(dv);
                    }
                    var_bv_[dv] = std::move(arg_bvs[i]);
                }
            }
            auto def_env = std::make_shared<LetEnvMap>();
            Bits res = encode_bv_uncached_def(fn->definition(), def_env);
            for (TermVariable* dv : added_bool) var_bool_.erase(dv);
            for (TermVariable* dv : added_bv) var_bv_.erase(dv);
            for (auto& [dv, old] : saved_bool) var_bool_[dv] = old;
            for (auto& [dv, old] : saved_bv) var_bv_[dv] = std::move(old);
            return res;
        }

        std::string_view name = fn->name();
        if (name == smtlib::BVNOT) return bb_.bv_not(encode_bv({ps[0], env}));
        if (name == smtlib::BVNEG) return bb_.bv_neg(encode_bv({ps[0], env}));
        if (name == smtlib::BVAND) {
            Bits res = encode_bv({ps[0], env});
            for (size_t i = 1; i < ps.size(); ++i) res = bb_.bv_and(res, encode_bv({ps[i], env}));
            return res;
        }
        if (name == smtlib::BVOR) {
            Bits res = encode_bv({ps[0], env});
            for (size_t i = 1; i < ps.size(); ++i) res = bb_.bv_or(res, encode_bv({ps[i], env}));
            return res;
        }
        if (name == smtlib::BVXOR) {
            Bits res = encode_bv({ps[0], env});
            for (size_t i = 1; i < ps.size(); ++i) res = bb_.bv_xor(res, encode_bv({ps[i], env}));
            return res;
        }
        if (name == smtlib::BVNAND) return bb_.bv_nand(encode_bv({ps[0], env}), encode_bv({ps[1], env}));
        if (name == smtlib::BVNOR) return bb_.bv_nor(encode_bv({ps[0], env}), encode_bv({ps[1], env}));
        if (name == smtlib::BVXNOR) return bb_.bv_xnor(encode_bv({ps[0], env}), encode_bv({ps[1], env}));
        if (name == smtlib::BVCOMP) return bb_.bv_comp(encode_bv({ps[0], env}), encode_bv({ps[1], env}));
        if (name == smtlib::BVADD) {
            Bits res = encode_bv({ps[0], env});
            for (size_t i = 1; i < ps.size(); ++i) res = bb_.bv_add(res, encode_bv({ps[i], env}));
            return res;
        }
        if (name == smtlib::BVSUB) return bb_.bv_sub(encode_bv({ps[0], env}), encode_bv({ps[1], env}));
        if (name == smtlib::BVMUL) {
            Bits res = encode_bv({ps[0], env});
            for (size_t i = 1; i < ps.size(); ++i) {
                res = encode_bv_mul_smart(res, encode_bv({ps[i], env}));
                check_limits();
            }
            return res;
        }
        if (name == smtlib::BVUDIV) return bb_.bv_udiv(encode_bv({ps[0], env}), encode_bv({ps[1], env}));
        if (name == smtlib::BVUREM) return bb_.bv_urem(encode_bv({ps[0], env}), encode_bv({ps[1], env}));
        if (name == smtlib::BVSDIV) return bb_.bv_sdiv(encode_bv({ps[0], env}), encode_bv({ps[1], env}));
        if (name == smtlib::BVSREM) return bb_.bv_srem(encode_bv({ps[0], env}), encode_bv({ps[1], env}));
        if (name == smtlib::BVSMOD) return bb_.bv_smod(encode_bv({ps[0], env}), encode_bv({ps[1], env}));
        if (name == smtlib::BVSHL) return bb_.bv_shl(encode_bv({ps[0], env}), encode_bv({ps[1], env}));
        if (name == smtlib::BVLSHR) return bb_.bv_lshr(encode_bv({ps[0], env}), encode_bv({ps[1], env}));
        if (name == smtlib::BVASHR) return bb_.bv_ashr(encode_bv({ps[0], env}), encode_bv({ps[1], env}));
        if (name == smtlib::CONCAT) {
            Bits res = encode_bv({ps[0], env});
            for (size_t i = 1; i < ps.size(); ++i) res = bb_.bv_concat(res, encode_bv({ps[i], env}));
            return res;
        }
        if (name == smtlib::EXTRACT) {
            uint32_t hi = 0;
            uint32_t lo = 0;
            parse_u32_index(fn->indices()[0], hi);
            parse_u32_index(fn->indices()[1], lo);
            return bb_.bv_extract(encode_bv({ps[0], env}), hi, lo);
        }
        if (name == smtlib::ZERO_EXTEND) {
            uint32_t n = 0;
            parse_u32_index(fn->indices()[0], n);
            return bb_.bv_zero_extend(encode_bv({ps[0], env}), n);
        }
        if (name == smtlib::SIGN_EXTEND) {
            uint32_t n = 0;
            parse_u32_index(fn->indices()[0], n);
            return bb_.bv_sign_extend(encode_bv({ps[0], env}), n);
        }
        if (name == smtlib::REPEAT) {
            uint32_t n = 0;
            parse_u32_index(fn->indices()[0], n);
            return bb_.bv_repeat(encode_bv({ps[0], env}), n);
        }
        if (name == smtlib::ROTATE_LEFT) {
            uint32_t n = 0;
            parse_u32_index(fn->indices()[0], n);
            return bb_.bv_rotate_left(encode_bv({ps[0], env}), n);
        }
        if (name == smtlib::ROTATE_RIGHT) {
            uint32_t n = 0;
            parse_u32_index(fn->indices()[0], n);
            return bb_.bv_rotate_right(encode_bv({ps[0], env}), n);
        }
        if (name == smtlib::ITE && ps.size() == 3) {
            AigLit c = encode_bool(ScopedTerm{ps[0], env});
            if (c == AIG_TRUE) return encode_bv(ScopedTerm{ps[1], env});
            if (c == AIG_FALSE) return encode_bv(ScopedTerm{ps[2], env});
            return bb_.bv_ite(c, encode_bv(ScopedTerm{ps[1], env}),
                              encode_bv(ScopedTerm{ps[2], env}));
        }

        assert(false && "Unreachable unsupported bv op in ClauseBitBlaster");
        return bb_.bv_var(app->sort()->real_sort()->bitvec_width());
    }

    // Separate helper so define-fun body does not collide with outer base_cache_ across distinct call sites.
    AigLit encode_bool_uncached_def(Term* body, const std::shared_ptr<const LetEnvMap>& env) {
        std::unordered_map<const Term*, AigLit> saved_b;
        std::unordered_map<const Term*, Bits> saved_v;
        base_bool_cache_.swap(saved_b);
        base_bv_cache_.swap(saved_v);
        AigLit r = encode_bool(ScopedTerm{body, env});
        base_bool_cache_.swap(saved_b);
        base_bv_cache_.swap(saved_v);
        return r;
    }

    Bits encode_bv_uncached_def(Term* body, const std::shared_ptr<const LetEnvMap>& env) {
        std::unordered_map<const Term*, AigLit> saved_b;
        std::unordered_map<const Term*, Bits> saved_v;
        base_bool_cache_.swap(saved_b);
        base_bv_cache_.swap(saved_v);
        Bits r = encode_bv(ScopedTerm{body, env});
        base_bool_cache_.swap(saved_b);
        base_bv_cache_.swap(saved_v);
        return r;
    }

    Theory& th_;
    AigMgr& aig_;
    BitBlaster& bb_;
    uint32_t max_aig_nodes_ = 2000000;
    const TimeoutHandler* timeout_ = nullptr;
    const SubstMap* subst_ = nullptr;
    uint64_t ops_ = 0;

    std::unordered_map<TermVariable*, AigLit> var_bool_;
    std::unordered_map<TermVariable*, Bits> var_bv_;
    std::vector<std::shared_ptr<const LetEnvMap>> owned_envs_;
    std::unordered_map<const Term*, AigLit> base_bool_cache_;
    std::unordered_map<const Term*, Bits> base_bv_cache_;
    std::unordered_map<EnvTermKey, AigLit, EnvTermKeyHash> scoped_bool_cache_;
    std::unordered_map<EnvTermKey, Bits, EnvTermKeyHash> scoped_bv_cache_;
};

// =========================================================================
// Acyclic Substitution & Term-Level Parameter COI
// =========================================================================

namespace {

void extract_acyclic_subst_free(Theory& th,
                                const std::vector<ScopedTerm>& conjuncts,
                                const std::unordered_set<TermVariable*>& body_bound_vars,
                                SubstMap& subst,
                                std::vector<ScopedTerm>& remaining) {
    remaining.clear();
    remaining.reserve(conjuncts.size());

    auto can_elim = [&](TermVariable* v) -> bool {
        return !body_bound_vars.count(v) && !subst.count(v);
    };

    auto as_free_var = [](const ScopedTerm& st) -> TermVariable* {
        Term* t = st.term;
        while (t && t->is_annotated()) t = t->as_annot()->subterm();
        if (!t || !t->is_variable()) return nullptr;
        TermVariable* v = t->as_var();
        if (st.env && st.env->map.count(v)) return nullptr;
        return v;
    };

    for (const ScopedTerm& raw_cj : conjuncts) {
        ScopedTerm cj = unwrap_let_and_annot(raw_cj);
        if (!cj.term) continue;

        // Positive Bool var `v` => v := true
        if (TermVariable* v = as_free_var(cj)) {
            if (v->sort()->real_sort()->is_bool_sort() && can_elim(v)) {
                subst[v] = ScopedTerm{th.true_term(), nullptr};
                continue;
            }
        }

        // Negated Bool var `(not v)` => v := false
        if (cj.term->is_application() &&
            cj.term->as_app()->function()->name() == smtlib::NOT &&
            cj.term->as_app()->num_params() == 1) {
            ScopedTerm inner = unwrap_let_and_annot(
                ScopedTerm{cj.term->as_app()->param(0), cj.env});
            if (TermVariable* v = as_free_var(inner)) {
                if (v->sort()->real_sort()->is_bool_sort() && can_elim(v)) {
                    subst[v] = ScopedTerm{th.false_term(), nullptr};
                    continue;
                }
            }
        }

        // Binary equality `(= lhs rhs)`
        if (cj.term->is_application() &&
            cj.term->as_app()->function()->name() == smtlib::EQUALS &&
            cj.term->as_app()->num_params() == 2) {
            ScopedTerm lhs = unwrap_let_and_annot(
                ScopedTerm{cj.term->as_app()->param(0), cj.env});
            ScopedTerm rhs = unwrap_let_and_annot(
                ScopedTerm{cj.term->as_app()->param(1), cj.env});
            TermVariable* lv = as_free_var(lhs);
            TermVariable* rv = as_free_var(rhs);

            if (lv && can_elim(lv) &&
                !scoped_term_mentions_var_transitively(rhs, lv, subst)) {
                subst[lv] = rhs;
                continue;
            }
            if (rv && can_elim(rv) &&
                !scoped_term_mentions_var_transitively(lhs, rv, subst)) {
                subst[rv] = lhs;
                continue;
            }
        }

        remaining.push_back(cj);
    }
}

void collect_body_vars_transitively(const ScopedTerm& root,
                                    const SubstMap& subst,
                                    const std::unordered_map<TermVariable*, std::pair<uint32_t, uint32_t>>& var_to_param,
                                    std::vector<std::pair<uint32_t, uint32_t>>& out_params,
                                    bool& hit_limit) {
    std::vector<ScopedTerm> stk{root};
    std::unordered_set<TermVariable*> seen_subst;
    std::unordered_set<const Term*> seen_terms_no_env;
    size_t steps = 0;
    constexpr size_t kMaxSteps = 16384;

    while (!stk.empty()) {
        if (++steps > kMaxSteps) {
            hit_limit = true;
            return;
        }
        ScopedTerm cur = stk.back();
        stk.pop_back();
        if (!cur.term) continue;
        while (cur.term->is_annotated()) cur.term = cur.term->as_annot()->subterm();

        if (cur.term->is_variable()) {
            TermVariable* v = cur.term->as_var();
            if (cur.env) {
                if (auto it = cur.env->map.find(v); it != cur.env->map.end()) {
                    stk.push_back(it->second);
                    continue;
                }
            }
            if (auto pit = var_to_param.find(v); pit != var_to_param.end()) {
                out_params.push_back(pit->second);
                continue;
            }
            if (auto sit = subst.find(v); sit != subst.end()) {
                if (seen_subst.insert(v).second) {
                    stk.push_back(sit->second);
                }
            }
            continue;
        }
        if (cur.term->is_let()) {
            const auto* lt = cur.term->as_let();
            auto next = std::make_shared<LetEnvMap>();
            if (cur.env) next->map = cur.env->map;
            auto vs = lt->variables();
            auto vals = lt->values();
            for (size_t i = 0; i < vs.size(); ++i) {
                next->map[vs[i]] = ScopedTerm{vals[i], cur.env};
            }
            stk.push_back(ScopedTerm{lt->subterm(), std::move(next)});
            continue;
        }
        if (cur.term->is_application()) {
            if (!cur.env && !seen_terms_no_env.insert(cur.term).second) continue;
            auto* app = cur.term->as_app();
            for (Term* p : app->parameters()) {
                stk.push_back(ScopedTerm{p, cur.env});
            }
        }
    }
}

// Fast conservative parameter-level Cone-of-Influence (COI) analysis:

} // namespace

std::vector<std::vector<bool>> compute_live_params(const ChcProblem& prob,
                                                   uint32_t max_or_branches) {
    const size_t nrels = prob.rels.size();
    std::vector<std::vector<bool>> live(nrels);
    std::vector<uint32_t> param_base(nrels + 1, 0);
    for (size_t r = 0; r < nrels; ++r) {
        live[r].assign(prob.rels[r].arg_sorts.size(), false);
        param_base[r + 1] = param_base[r] + static_cast<uint32_t>(prob.rels[r].arg_sorts.size());
    }
    const uint32_t total_params = param_base[nrels];
    if (total_params == 0) return live;

    auto flat_id = [&](uint32_t r, uint32_t p) -> uint32_t {
        return param_base[r] + p;
    };

    // Reverse dependency graph: rev_edges[head_flat] contains body_flat that flows into head_flat.
    std::vector<std::vector<uint32_t>> rev_edges(total_params);
    std::vector<uint32_t> worklist;
    auto mark_live = [&](uint32_t r, uint32_t p) {
        if (!live[r][p]) {
            live[r][p] = true;
            worklist.push_back(flat_id(r, p));
        }
    };

    Theory& th = *prob.th;
    for (const HornClause& c : prob.clauses) {
        if (c.body.empty()) continue;

        std::unordered_set<TermVariable*> body_bound_vars;
        std::unordered_map<TermVariable*, std::pair<uint32_t, uint32_t>> var_to_param;
        std::vector<std::pair<std::pair<uint32_t, uint32_t>, Term*>> extra_body_eqs;

        for (const RelApp& ba : c.body) {
            for (size_t p = 0; p < ba.args.size(); ++p) {
                Term* arg = strip_annotations(ba.args[p]);
                if (arg->is_variable() && !body_bound_vars.count(arg->as_var())) {
                    TermVariable* v = arg->as_var();
                    body_bound_vars.insert(v);
                    var_to_param[v] = {ba.rel_id, static_cast<uint32_t>(p)};
                } else {
                    mark_live(ba.rel_id, static_cast<uint32_t>(p));
                    extra_body_eqs.push_back({{ba.rel_id, static_cast<uint32_t>(p)}, arg});
                }
            }
        }

        Term* constr = c.constraint ? c.constraint : th.true_term();
        std::vector<ScopedTerm> branches;
        collect_top_or_branches(ScopedTerm{constr, nullptr}, max_or_branches, branches);

        std::vector<std::pair<uint32_t, uint32_t>> used;
        for (const ScopedTerm& br : branches) {
            std::vector<ScopedTerm> conjuncts;
            collect_top_and_conjuncts(br, conjuncts);

            SubstMap subst;
            std::vector<ScopedTerm> guard_conjuncts;
            extract_acyclic_subst_free(th, conjuncts, body_bound_vars, subst, guard_conjuncts);

            bool conservatively_all = false;
            for (const ScopedTerm& gcj : guard_conjuncts) {
                used.clear();
                collect_body_vars_transitively(gcj, subst, var_to_param, used, conservatively_all);
                if (conservatively_all) break;
                for (const auto& [rr, pp] : used) mark_live(rr, pp);
            }
            for (const auto& [rp, arg_t] : extra_body_eqs) {
                (void)rp;
                if (conservatively_all) break;
                used.clear();
                collect_body_vars_transitively(ScopedTerm{arg_t, nullptr}, subst,
                                               var_to_param, used, conservatively_all);
                for (const auto& [rr, pp] : used) mark_live(rr, pp);
            }
            if (conservatively_all) {
                for (const RelApp& ba : c.body) {
                    for (size_t p = 0; p < ba.args.size(); ++p) {
                        mark_live(ba.rel_id, static_cast<uint32_t>(p));
                    }
                }
                continue;
            }

            if (c.head.has_value()) {
                const uint32_t h = c.head->rel_id;
                for (size_t q = 0; q < c.head->args.size(); ++q) {
                    used.clear();
                    bool hit_lim = false;
                    collect_body_vars_transitively(ScopedTerm{c.head->args[q], nullptr}, subst,
                                                   var_to_param, used, hit_lim);
                    uint32_t hf = flat_id(h, static_cast<uint32_t>(q));
                    if (hit_lim) {
                        for (const RelApp& ba : c.body) {
                            for (size_t p = 0; p < ba.args.size(); ++p) {
                                rev_edges[hf].push_back(flat_id(ba.rel_id, static_cast<uint32_t>(p)));
                            }
                        }
                    } else {
                        for (const auto& [rr, pp] : used) {
                            uint32_t bf = flat_id(rr, pp);
                            if (bf != hf) rev_edges[hf].push_back(bf);
                        }
                    }
                }
            }
        }
    }

    // Backward BFS from root-live parameters.
    std::vector<std::pair<uint32_t, uint32_t>> flat_to_rp(total_params);
    for (size_t r = 0; r < nrels; ++r) {
        for (size_t p = 0; p < prob.rels[r].arg_sorts.size(); ++p) {
            flat_to_rp[flat_id(static_cast<uint32_t>(r), static_cast<uint32_t>(p))] =
                {static_cast<uint32_t>(r), static_cast<uint32_t>(p)};
        }
    }
    size_t head = 0;
    while (head < worklist.size()) {
        uint32_t cur = worklist[head++];
        for (uint32_t pred : rev_edges[cur]) {
            auto [pr, pp] = flat_to_rp[pred];
            mark_live(pr, pp);
        }
    }
    return live;
}

// =========================================================================
// BitIc3Engine: Problem Encoding, COI Pruning & AIG Sweeping
// =========================================================================

void BitIc3Engine::register_aig_owner(std::vector<AigBitOwner>& tbl,
                        AigLit pos_aig,
                        uint32_t r,
                        uint32_t s,
                        uint32_t bit_idx) {
    size_t idx = static_cast<size_t>(aig_var(pos_aig) - 2);
    if (idx >= tbl.size()) {
        tbl.resize(idx + 1);
    }
    tbl[idx] = {r, s, bit_idx};
}

void BitIc3Engine::encode_guarded_bit_eq(int32_t sel_lit, int32_t target_sat, AigLit aig_val) {
    if (aig_val == AIG_TRUE) {
        sat_->add_clause({-sel_lit, target_sat});
        return;
    }
    if (aig_val == AIG_FALSE) {
        sat_->add_clause({-sel_lit, -target_sat});
        return;
    }
    int32_t sv = enc_->encode(aig_val);
    if (sv == target_sat) return;
    if (sv == -target_sat) {
        sat_->add_clause({-sel_lit});
        return;
    }
    sat_->add_clause({-sel_lit, -target_sat, sv});
    sat_->add_clause({-sel_lit, target_sat, -sv});
}

// Bind body arguments of one body atom to its assigned slot's raw AIG bits.
void BitIc3Engine::bind_body_args_slot(const RelApp& body_app,
                         uint32_t slot,
                         const std::vector<std::vector<bool>>& live_params,
                         ClauseBitBlaster& cbb,
                         std::unordered_set<TermVariable*>& body_bound_vars,
                         std::vector<std::tuple<uint32_t, uint32_t, uint32_t, Term*>>& extra_body_eqs) {
    const uint32_t r = body_app.rel_id;
    const RelLayout& rl = rels_[r];
    const auto& raw_bits = rl.slot_aig[slot];
    for (size_t p = 0; p < body_app.args.size(); ++p) {
        if (!live_params[r][p]) continue;
        Term* arg = strip_annotations(body_app.args[p]);
        const ParamLayout& pl = rl.params[p];
        if (arg->is_variable() && !body_bound_vars.count(arg->as_var())) {
            TermVariable* v = arg->as_var();
            body_bound_vars.insert(v);
            if (pl.is_bool) {
                cbb.bind_bool_var(v, raw_bits[pl.orig_bit_offset]);
            } else {
                Bits bs(raw_bits.begin() + pl.orig_bit_offset,
                        raw_bits.begin() + pl.orig_bit_offset + pl.width);
                cbb.bind_bv_var(v, std::move(bs));
            }
        } else {
            extra_body_eqs.emplace_back(r, slot, static_cast<uint32_t>(p), arg);
        }
    }
}

// Clone an AIG subcircuit (containing only existential inputs, no state inputs) with fresh inputs.
AigLit BitIc3Engine::clone_aig_lit(AigLit root, std::unordered_map<AigLit, AigLit>& memo) {
    if (aig_is_const(root)) return root;
    AigLit pos = aig_var(root);
    auto it = memo.find(pos);
    if (it != memo.end()) {
        return aig_is_neg(root) ? aig_not(it->second) : it->second;
    }

    struct Frame {
        AigLit p;
        bool post;
    };
    std::vector<Frame> stk{{pos, false}};
    while (!stk.empty()) {
        auto [p, post] = stk.back();
        stk.pop_back();
        if (memo.count(p)) continue;
        const auto& nd = aig_.node(p);
        if (nd.is_input()) {
            memo[p] = aig_.mk_var();
            continue;
        }
        if (!post) {
            stk.push_back({p, true});
            if (!aig_is_const(nd.right) && !memo.count(aig_var(nd.right))) {
                stk.push_back({aig_var(nd.right), false});
            }
            if (!aig_is_const(nd.left) && !memo.count(aig_var(nd.left))) {
                stk.push_back({aig_var(nd.left), false});
            }
        } else {
            auto map_l = [&](AigLit a) -> AigLit {
                if (aig_is_const(a)) return a;
                AigLit m = memo[aig_var(a)];
                return aig_is_neg(a) ? aig_not(m) : m;
            };
            memo[p] = aig_.mk_and(map_l(nd.left), map_l(nd.right));
        }
    }
    AigLit res = memo[pos];
    return aig_is_neg(root) ? aig_not(res) : res;
}

void BitIc3Engine::prune_unreachable_relations() {
    const size_t nrels = rels_.size();
    // 1. Backward reachability from queries.
    std::vector<bool> reaches_q(nrels, false);
    for (const QuerySub& qs : query_subs_) {
        for (const BodySlotRef& bs : qs.body_slots) reaches_q[bs.rel_id] = true;
    }
    bool changed = true;
    while (changed) {
        changed = false;
        for (const TransSub& ts : trans_subs_) {
            if (!reaches_q[ts.head_rel]) continue;
            for (const BodySlotRef& bs : ts.body_slots) {
                if (!reaches_q[bs.rel_id]) {
                    reaches_q[bs.rel_id] = true;
                    changed = true;
                }
            }
        }
    }

    // Drop facts/transitions into relations that cannot reach any query.
    fact_subs_.erase(
        std::remove_if(fact_subs_.begin(), fact_subs_.end(),
                       [&](const FactSub& fs) { return !reaches_q[fs.head_rel]; }),
        fact_subs_.end());
    trans_subs_.erase(
        std::remove_if(trans_subs_.begin(), trans_subs_.end(),
                       [&](const TransSub& ts) { return !reaches_q[ts.head_rel]; }),
        trans_subs_.end());

    // 2. Syntactic forward reachability from facts.
    std::vector<bool> fwd(nrels, false);
    for (const FactSub& fs : fact_subs_) fwd[fs.head_rel] = true;
    changed = true;
    while (changed) {
        changed = false;
        for (const TransSub& ts : trans_subs_) {
            if (fwd[ts.head_rel]) continue;
            bool all_ok = true;
            for (const BodySlotRef& bs : ts.body_slots) {
                if (!fwd[bs.rel_id]) {
                    all_ok = false;
                    break;
                }
            }
            if (all_ok) {
                fwd[ts.head_rel] = true;
                changed = true;
            }
        }
    }

    auto any_unreach_body = [&](const std::vector<BodySlotRef>& bslots) -> bool {
        for (const BodySlotRef& bs : bslots) {
            if (!fwd[bs.rel_id]) return true;
        }
        return false;
    };
    trans_subs_.erase(
        std::remove_if(trans_subs_.begin(), trans_subs_.end(),
                       [&](const TransSub& ts) { return any_unreach_body(ts.body_slots); }),
        trans_subs_.end());
    query_subs_.erase(
        std::remove_if(query_subs_.begin(), query_subs_.end(),
                       [&](const QuerySub& qs) { return any_unreach_body(qs.body_slots); }),
        query_subs_.end());

    for (size_t r = 0; r < nrels; ++r) {
        rels_[r].reaches_query = rels_[r].reaches_query && reaches_q[r];
        rels_[r].fwd_reachable = rels_[r].fwd_reachable && fwd[r];
    }
}

bool BitIc3Engine::prune_dead_state_bits_coi(const std::vector<AigBitOwner>& raw_owner,
                               const std::vector<std::vector<bool>>& live_params,
                               BitIc3Result& res) {
    const size_t nrels = rels_.size();
    std::vector<std::vector<bool>> live_bit(nrels);
    for (size_t r = 0; r < nrels; ++r) {
        live_bit[r].assign(rels_[r].orig_num_bits, false);
    }

    if (!cfg_.use_coi_pruning) {
        for (size_t r = 0; r < nrels; ++r) {
            if (rels_[r].reaches_query && rels_[r].fwd_reachable) {
                std::fill(live_bit[r].begin(), live_bit[r].end(), true);
            }
        }
    } else {
        // Backward bit-level COI fixedpoint over clause AIGs!
        std::vector<uint8_t> visited_aig(aig_.num_nodes(), 0);
        std::vector<std::pair<uint32_t, uint32_t>> worklist;
        std::vector<AigLit> dfs_stk;

        auto scan_cone = [&](AigLit root) {
            if (aig_is_const(root) || root == AIG_NULL) return;
            AigLit rp = aig_var(root);
            size_t ridx = static_cast<size_t>(rp - 2);
            if (ridx >= visited_aig.size()) visited_aig.resize(aig_.num_nodes(), 0);
            if (visited_aig[ridx]) return;
            visited_aig[ridx] = 1;
            dfs_stk.push_back(rp);
            while (!dfs_stk.empty()) {
                AigLit p = dfs_stk.back();
                dfs_stk.pop_back();
                const auto& nd = aig_.node(p);
                if (nd.is_input()) {
                    size_t idx = static_cast<size_t>(p - 2);
                    if (idx < raw_owner.size() && raw_owner[idx].rel_id != UINT32_MAX) {
                        uint32_t rr = raw_owner[idx].rel_id;
                        uint32_t ob = raw_owner[idx].bit_idx;
                        if (!live_bit[rr][ob]) {
                            live_bit[rr][ob] = true;
                            worklist.emplace_back(rr, ob);
                        }
                    }
                } else {
                    if (!aig_is_const(nd.left)) {
                        AigLit lp = aig_var(nd.left);
                        size_t li = static_cast<size_t>(lp - 2);
                        if (!visited_aig[li]) {
                            visited_aig[li] = 1;
                            dfs_stk.push_back(lp);
                        }
                    }
                    if (!aig_is_const(nd.right)) {
                        AigLit rcp = aig_var(nd.right);
                        size_t ri = static_cast<size_t>(rcp - 2);
                        if (!visited_aig[ri]) {
                            visited_aig[ri] = 1;
                            dfs_stk.push_back(rcp);
                        }
                    }
                }
            }
        };

        // Index incoming transitions by head_rel for fast backward propagation.
        std::vector<std::vector<uint32_t>> head_trans(nrels);
        for (size_t ti = 0; ti < trans_subs_.size(); ++ti) {
            head_trans[trans_subs_[ti].head_rel].push_back(static_cast<uint32_t>(ti));
        }

        // Seed from all query and transition guards.
        for (const QuerySub& qs : query_subs_) scan_cone(qs.guard_aig);
        for (const TransSub& ts : trans_subs_) scan_cone(ts.guard_aig);

        // Propagate backward through live head bits of transitions.
        size_t head = 0;
        while (head < worklist.size()) {
            auto [hr, ob] = worklist[head++];
            for (uint32_t ti : head_trans[hr]) {
                scan_cone(trans_subs_[ti].head_bits[ob]);
            }
        }
    }

    // Compact state bit vectors per relation.
    total_state_bits_ = 0;
    pruned_state_bits_ = 0;
    aig_node_owner_.clear();

    for (size_t r = 0; r < nrels; ++r) {
        RelLayout& rl = rels_[r];
        rl.orig_to_live.assign(rl.orig_num_bits, UINT32_MAX);
        rl.live_to_orig.clear();

        for (uint32_t ob = 0; ob < rl.orig_num_bits; ++ob) {
            if (live_bit[r][ob] && live_params[r][rl.orig_bit_info[ob].param_idx]) {
                uint32_t cb = static_cast<uint32_t>(rl.live_to_orig.size());
                rl.orig_to_live[ob] = cb;
                rl.live_to_orig.push_back(ob);
            }
        }
        rl.num_bits = static_cast<uint32_t>(rl.live_to_orig.size());
        pruned_state_bits_ += (rl.orig_num_bits - rl.num_bits);

        if (rl.num_bits > cfg_.max_state_bits) {
            res.status = LBool::UNKNOWN;
            res.reason_unknown = "max-state-bits-exceeded";
            return false;
        }
        total_state_bits_ += rl.num_bits;
        if (total_state_bits_ > cfg_.max_total_state_bits) {
            res.status = LBool::UNKNOWN;
            res.reason_unknown = "max-total-state-bits-exceeded";
            return false;
        }

        // Compact slot_aig to live bits only and re-register aig_node_owner_.
        for (uint32_t s = 0; s < rl.max_body_mult; ++s) {
            std::vector<AigLit> compact(rl.num_bits, AIG_FALSE);
            for (uint32_t cb = 0; cb < rl.num_bits; ++cb) {
                AigLit lit = rl.slot_aig[s][rl.live_to_orig[cb]];
                compact[cb] = lit;
                register_aig_owner(aig_node_owner_, lit, static_cast<uint32_t>(r), s, cb);
            }
            rl.slot_aig[s] = std::move(compact);
        }
    }

    // Compact FactSub and TransSub head_bits to live bits only.
    for (FactSub& fs : fact_subs_) {
        const RelLayout& hrl = rels_[fs.head_rel];
        std::vector<AigLit> compact(hrl.num_bits, AIG_FALSE);
        for (uint32_t cb = 0; cb < hrl.num_bits; ++cb) {
            compact[cb] = fs.head_bits[hrl.live_to_orig[cb]];
        }
        fs.head_bits = std::move(compact);
    }
    for (TransSub& ts : trans_subs_) {
        const RelLayout& hrl = rels_[ts.head_rel];
        std::vector<AigLit> compact(hrl.num_bits, AIG_FALSE);
        for (uint32_t cb = 0; cb < hrl.num_bits; ++cb) {
            compact[cb] = ts.head_bits[hrl.live_to_orig[cb]];
        }
        ts.head_bits = std::move(compact);
    }

    return true;
}

void BitIc3Engine::sweep_aigs() {
    if (!cfg_.use_aig_sweep || cfg_.max_sweep_sat_calls == 0 || check_timed_out()) {
        return;
    }

    // 1. Collect all live roots.
    std::vector<AigLit> roots;
    roots.reserve(fact_subs_.size() * 4 + trans_subs_.size() * 8 + query_subs_.size());
    auto add_root = [&](AigLit a) {
        if (!aig_is_const(a) && a != AIG_NULL) roots.push_back(aig_var(a));
    };
    for (const FactSub& fs : fact_subs_) {
        add_root(fs.guard_aig);
        for (AigLit hb : fs.head_bits) add_root(hb);
    }
    for (const TransSub& ts : trans_subs_) {
        add_root(ts.guard_aig);
        for (AigLit hb : ts.head_bits) add_root(hb);
    }
    for (const QuerySub& qs : query_subs_) {
        add_root(qs.guard_aig);
    }
    if (roots.empty()) return;

    // 2. Collect reachable AIG nodes in topological order (inputs first, then gates).
    const size_t init_nodes = aig_.num_nodes();
    std::vector<uint8_t> mark(init_nodes, 0);
    std::vector<AigLit> topo_inputs;
    std::vector<AigLit> topo_gates;
    struct Walk {
        AigLit pos;
        bool post;
    };
    std::vector<Walk> stk;
    stk.reserve(roots.size() * 2);
    for (AigLit r : roots) {
        size_t idx = static_cast<size_t>(r - 2);
        if (!mark[idx]) stk.push_back({r, false});
    }
    while (!stk.empty()) {
        auto [p, post] = stk.back();
        stk.pop_back();
        size_t idx = static_cast<size_t>(p - 2);
        if (mark[idx] == 2) continue;
        const auto& nd = aig_.node(p);
        if (nd.is_input()) {
            mark[idx] = 2;
            topo_inputs.push_back(p);
        } else if (post) {
            mark[idx] = 2;
            topo_gates.push_back(p);
        } else {
            if (mark[idx] == 1) continue;
            mark[idx] = 1;
            stk.push_back({p, true});
            if (!aig_is_const(nd.right)) {
                AigLit rp = aig_var(nd.right);
                if (mark[static_cast<size_t>(rp - 2)] == 0) stk.push_back({rp, false});
            }
            if (!aig_is_const(nd.left)) {
                AigLit lp = aig_var(nd.left);
                if (mark[static_cast<size_t>(lp - 2)] == 0) stk.push_back({lp, false});
            }
        }
    }

    const size_t n_gates = topo_gates.size();
    if (n_gates < 48 || n_gates > 200000) return;

    // 3. Bit-parallel 256-pattern random simulation (4 x 64-bit words) + 1 CEX word.
    using SimVec = std::array<uint64_t, 4>;
    struct SimHash {
        size_t operator()(const SimVec& s) const noexcept {
            uint64_t h = s[0] ^ (s[1] * 0x9e3779b97f4a7c15ULL);
            h ^= (s[2] * 0xbf58476d1ce4e5b9ULL) ^ (s[3] * 0x94d049bb133111ebULL);
            h ^= h >> 33;
            return static_cast<size_t>(h);
        }
    };

    std::vector<SimVec> sim(init_nodes, {0, 0, 0, 0});
    std::vector<uint64_t> cex_sim(init_nodes, 0);
    uint32_t cex_bits = 0;

    uint64_t rng = 0x243f6a8885a308d3ULL;
    for (AigLit inp : topo_inputs) {
        size_t idx = static_cast<size_t>(inp - 2);
        for (size_t w = 0; w < 4; ++w) sim[idx][w] = splitmix64(rng);
    }

    auto eval_sim_lit = [&](AigLit a, size_t w) -> uint64_t {
        if (a == AIG_TRUE) return ~uint64_t{0};
        if (a == AIG_FALSE) return uint64_t{0};
        uint64_t v = sim[static_cast<size_t>(aig_var(a) - 2)][w];
        return aig_is_neg(a) ? ~v : v;
    };

    for (AigLit g : topo_gates) {
        const auto& nd = aig_.node(g);
        size_t idx = static_cast<size_t>(g - 2);
        for (size_t w = 0; w < 4; ++w) {
            sim[idx][w] = eval_sim_lit(nd.left, w) & eval_sim_lit(nd.right, w);
        }
    }

    auto canon_sim = [](const SimVec& v, bool& out_flipped) -> SimVec {
        out_flipped = (v[0] & 1ULL) != 0ULL;
        if (!out_flipped) return v;
        return {~v[0], ~v[1], ~v[2], ~v[3]};
    };

    // 4. Fresh lightweight SAT sweeper with strict per-query conflict limit.
    NullLogger null_logger;
    auto sweep_sat = make_sat_solver(cfg_.sat_solver, th_, null_logger,
                                     const_cast<TimeoutHandler*>(timeout_));
    if (!sweep_sat) return;
    if (timeout_) {
        sweep_sat->set_terminate(
            const_cast<TimeoutHandler*>(timeout_),
            [](void* st) -> int {
                const auto* thp = static_cast<const TimeoutHandler*>(st);
                return (thp && thp->is_termination_requested()) ? 1 : 0;
            });
    }
    AigCnfEncoder sweep_enc(aig_, *sweep_sat);
    sweep_enc.set_term_req(const_cast<TimeoutHandler*>(timeout_));

    auto record_cex_from_sweep = [&]() {
        if (cex_bits >= 16u) return;
        const uint64_t bit = uint64_t{1} << cex_bits;
        for (AigLit inp : topo_inputs) {
            int32_t sv = sweep_enc.encoded_sat_lit(inp);
            if (sv != 0 && sweep_sat->value(sv) > 0) {
                cex_sim[static_cast<size_t>(inp - 2)] |= bit;
            }
        }
        auto eval_cex = [&](AigLit a) -> uint64_t {
            if (a == AIG_TRUE) return bit;
            if (a == AIG_FALSE) return 0ULL;
            uint64_t v = cex_sim[static_cast<size_t>(aig_var(a) - 2)] & bit;
            return aig_is_neg(a) ? (v ^ bit) : v;
        };
        for (AigLit g : topo_gates) {
            const auto& nd = aig_.node(g);
            if ((eval_cex(nd.left) & eval_cex(nd.right)) != 0ULL) {
                cex_sim[static_cast<size_t>(g - 2)] |= bit;
            }
        }
        ++cex_bits;
    };

    // 5. Topological structural rewriting + bounded SAT sweeping (fraiging).
    std::vector<AigLit> remap(init_nodes, AIG_NULL);
    auto remap_lit = [&](AigLit a) -> AigLit {
        if (aig_is_const(a) || a == AIG_NULL) return a;
        size_t idx = static_cast<size_t>(aig_var(a) - 2);
        if (idx >= remap.size() || remap[idx] == AIG_NULL) return a;
        AigLit m = remap[idx];
        return aig_is_neg(a) ? aig_not(m) : m;
    };

    struct BucketEntry {
        AigLit orig_pos;   // original node id (for cex_sim lookup)
        AigLit remapped;   // remapped canonical literal
        bool flipped;      // polarity relative to canonical signature
    };
    std::unordered_map<SimVec, std::vector<BucketEntry>, SimHash> buckets;
    buckets.reserve(n_gates + topo_inputs.size());

    for (AigLit inp : topo_inputs) {
        size_t idx = static_cast<size_t>(inp - 2);
        remap[idx] = inp;
        bool fl = false;
        SimVec cs = canon_sim(sim[idx], fl);
        auto& b = buckets[cs];
        if (b.size() < 4) b.push_back({inp, inp, fl});
    }

    uint32_t sweep_calls = 0;
    uint32_t const_sweep_calls = 0;
    const uint32_t max_const_calls = std::max<uint32_t>(16u, cfg_.max_sweep_sat_calls / 4u);
    const auto sweep_start = std::chrono::steady_clock::now();
    bool sweep_time_over = false;
    const SimVec kZeroSim = {0, 0, 0, 0};

    for (size_t gi = 0; gi < n_gates; ++gi) {
        if ((gi & 255u) == 0u) {
            if (check_timed_out()) break;
            double elapsed_ms = std::chrono::duration<double, std::milli>(
                                    std::chrono::steady_clock::now() - sweep_start)
                                    .count();
            if (elapsed_ms > 35.0) sweep_time_over = true;
        }
        AigLit p = topo_gates[gi];
        size_t idx = static_cast<size_t>(p - 2);
        const auto& nd = aig_.node(p);
        AigLit nl = remap_lit(nd.left);
        AigLit nr = remap_lit(nd.right);
        AigLit cand = aig_.mk_and(nl, nr);

        // Free structural simplification (constant or existing smaller gate via 2-level rules)
        if (aig_is_const(cand) || (aig_var(cand) != p && static_cast<size_t>(aig_var(cand) - 2) < init_nodes)) {
            remap[idx] = cand;
            if (cand != p) ++aig_nodes_merged_;
            continue;
        }

        bool fl = false;
        SimVec cs = canon_sim(sim[idx], fl);
        const uint64_t cex_mask = (cex_bits == 0) ? 0ULL : ((uint64_t{1} << cex_bits) - 1ULL);
        const uint64_t my_cex = cex_sim[idx] & cex_mask;

        bool merged = false;
        if (!sweep_time_over && sweep_calls < cfg_.max_sweep_sat_calls && !check_timed_out()) {
            // Candidate constant check (capped so equivalence buckets get most of the budget)
            if (cs == kZeroSim) {
                const bool expect_true = fl;
                const uint64_t expected_cex = expect_true ? cex_mask : 0ULL;
                if (const_sweep_calls < max_const_calls && my_cex == expected_cex) {
                    int32_t sc = sweep_enc.encode(cand);
                    sweep_sat->set_conflict_limit(cfg_.max_sweep_conflicts);
                    sweep_sat->assume(expect_true ? -sc : sc);
                    int r = sweep_sat->solve();
                    ++sweep_calls;
                    ++const_sweep_calls;
                    if (r == SatSolver::UNSAT) {
                        AigLit cval = expect_true ? AIG_TRUE : AIG_FALSE;
                        sweep_sat->add_clause({expect_true ? sc : -sc});
                        remap[idx] = cval;
                        ++aig_nodes_merged_;
                        merged = true;
                    } else if (r == SatSolver::SAT) {
                        record_cex_from_sweep();
                        sweep_sat->release_model();
                    }
                }
            } else {
                auto bit = buckets.find(cs);
                if (bit != buckets.end()) {
                    for (const BucketEntry& rep : bit->second) {
                        if (sweep_calls >= cfg_.max_sweep_sat_calls || check_timed_out()) break;
                        const bool invert_rep = (fl != rep.flipped);
                        const uint64_t rep_cex =
                            (cex_sim[static_cast<size_t>(rep.orig_pos - 2)] & cex_mask);
                        const uint64_t want_cex = invert_rep ? (rep_cex ^ cex_mask) : rep_cex;
                        if (my_cex != want_cex) continue;

                        AigLit target = invert_rep ? aig_not(rep.remapped) : rep.remapped;
                        if (cand == target) {
                            remap[idx] = target;
                            merged = true;
                            break;
                        }
                        int32_t sc = sweep_enc.encode(cand);
                        int32_t st = sweep_enc.encode(target);
                        if (sc == st) {
                            remap[idx] = target;
                            ++aig_nodes_merged_;
                            merged = true;
                            break;
                        }

                        sweep_sat->set_conflict_limit(cfg_.max_sweep_conflicts);
                        sweep_sat->assume(sc);
                        sweep_sat->assume(-st);
                        int r1 = sweep_sat->solve();
                        ++sweep_calls;
                        if (r1 == SatSolver::SAT) {
                            record_cex_from_sweep();
                            sweep_sat->release_model();
                            continue;
                        }
                        if (r1 != SatSolver::UNSAT) continue;

                        sweep_sat->set_conflict_limit(cfg_.max_sweep_conflicts);
                        sweep_sat->assume(-sc);
                        sweep_sat->assume(st);
                        int r2 = sweep_sat->solve();
                        ++sweep_calls;
                        if (r2 == SatSolver::UNSAT) {
                            sweep_sat->add_clause({-sc, st});
                            sweep_sat->add_clause({sc, -st});
                            remap[idx] = target;
                            ++aig_nodes_merged_;
                            merged = true;
                            break;
                        } else if (r2 == SatSolver::SAT) {
                            record_cex_from_sweep();
                            sweep_sat->release_model();
                        }
                    }
                }
            }
        }

        if (!merged) {
            remap[idx] = cand;
            if (cs != kZeroSim) {
                auto& b = buckets[cs];
                if (b.size() < 4) b.push_back({p, cand, fl});
            }
        }
    }

    // 6. Remap all live clause roots and drop branches whose guard simplified to FALSE.
    for (FactSub& fs : fact_subs_) {
        fs.guard_aig = remap_lit(fs.guard_aig);
        for (AigLit& hb : fs.head_bits) hb = remap_lit(hb);
    }
    fact_subs_.erase(
        std::remove_if(fact_subs_.begin(), fact_subs_.end(),
                       [](const FactSub& fs) { return fs.guard_aig == AIG_FALSE; }),
        fact_subs_.end());

    for (TransSub& ts : trans_subs_) {
        ts.guard_aig = remap_lit(ts.guard_aig);
        for (AigLit& hb : ts.head_bits) hb = remap_lit(hb);
    }
    trans_subs_.erase(
        std::remove_if(trans_subs_.begin(), trans_subs_.end(),
                       [](const TransSub& ts) { return ts.guard_aig == AIG_FALSE; }),
        trans_subs_.end());

    for (QuerySub& qs : query_subs_) {
        qs.guard_aig = remap_lit(qs.guard_aig);
    }
    query_subs_.erase(
        std::remove_if(query_subs_.begin(), query_subs_.end(),
                       [](const QuerySub& qs) { return qs.guard_aig == AIG_FALSE; }),
        query_subs_.end());
}

bool BitIc3Engine::finish_trivially_safe(BitIc3Result& res) {
    ChcSolution sol;
    for (size_t r = 0; r < rels_.size(); ++r) {
        Term* body = (!rels_[r].fwd_reachable)
                         ? th_.false_term()
                         : th_.true_term();
        sol.set(prob_.rels[r].id, prob_.rels[r].fn, prob_.rels[r].canonical_params, body);
    }
    if (cfg_.verify_result) {
        std::string verr;
        if (!ChcVerifier::verify_solution(prob_, sol, verr, timeout_, cfg_.sat_solver)) {
            res.status = LBool::UNKNOWN;
            res.reason_unknown = "verify-failed: " + verr;
            return false;
        }
    }
    res.status = LBool::SAT;
    res.solution = std::move(sol);
    return true;
}

bool BitIc3Engine::encode_problem(BitIc3Result& res) {
    const size_t num_rels = prob_.rels.size();
    rels_.resize(num_rels);

    // Compute max multiplicity of each relation in any single clause body.
    std::vector<uint32_t> body_mult(num_rels, 1);
    for (const HornClause& c : prob_.clauses) {
        if (c.body.size() <= 1) continue;
        std::unordered_map<uint32_t, uint32_t> cnt;
        for (const RelApp& b : c.body) {
            uint32_t n = ++cnt[b.rel_id];
            if (n > body_mult[b.rel_id]) body_mult[b.rel_id] = n;
        }
    }

    // Fast parameter-level COI pre-pass so dead parameters are not even bit-blasted.
    std::vector<std::vector<bool>> live_params;
    if (cfg_.use_coi_pruning) {
        live_params = compute_live_params(prob_, cfg_.max_or_branches);
    } else {
        live_params.resize(num_rels);
        for (size_t r = 0; r < num_rels; ++r) {
            live_params[r].assign(prob_.rels[r].arg_sorts.size(), true);
        }
    }

    // 1. Allocate raw per-slot AIG inputs for parameter-live bits of each relation.
    std::vector<AigBitOwner> raw_owner;
    for (size_t r = 0; r < num_rels; ++r) {
        const RelSym& rs = prob_.rels[r];
        RelLayout& rl = rels_[r];
        rl.rel_id = static_cast<uint32_t>(r);
        rl.max_body_mult = body_mult[r];

        uint32_t offset = 0;
        rl.params.reserve(rs.arg_sorts.size());
        for (size_t p = 0; p < rs.arg_sorts.size(); ++p) {
            Sort* real_s = rs.arg_sorts[p]->real_sort();
            ParamLayout pl;
            pl.is_bool = real_s->is_bool_sort();
            pl.width = pl.is_bool ? 1u : real_s->bitvec_width();
            pl.orig_bit_offset = offset;
            for (uint32_t lb = 0; lb < pl.width; ++lb) {
                rl.orig_bit_info.push_back({static_cast<uint32_t>(p), lb});
            }
            offset += pl.width;
            rl.params.push_back(pl);
        }
        rl.orig_num_bits = offset;
        rl.slot_aig.resize(rl.max_body_mult);
        for (uint32_t s = 0; s < rl.max_body_mult; ++s) {
            rl.slot_aig[s].assign(offset, AIG_FALSE);
            for (size_t p = 0; p < rl.params.size(); ++p) {
                if (!live_params[r][p]) continue;
                const ParamLayout& pl = rl.params[p];
                for (uint32_t lb = 0; lb < pl.width; ++lb) {
                    uint32_t ob = pl.orig_bit_offset + lb;
                    AigLit v = aig_.mk_var();
                    rl.slot_aig[s][ob] = v;
                    register_aig_owner(raw_owner, v, static_cast<uint32_t>(r), s, ob);
                }
            }
        }
    }

    // 2. Bit-blast every Horn clause into raw AIGs (NO CNF encoding yet!).
    for (const HornClause& c : prob_.clauses) {
        if (check_timed_out()) {
            res.status = LBool::UNKNOWN;
            res.reason_unknown = timeout_reason();
            return false;
        }

        Term* constr = c.constraint ? c.constraint : th_.true_term();

        // 2a. Direct query (no body, no head): check immediately!
        if (c.body.empty() && !c.head.has_value()) {
            ClauseBitBlaster cbb(th_, aig_, bb_, cfg_.max_aig_nodes, timeout_);
            AigLit qa = cbb.encode_bool(ScopedTerm{constr, nullptr});
            if (qa == AIG_FALSE) continue;
            int32_t qsat = enc_->encode(qa);
            sat_->assume(qsat);
            int r = sat_solve();
            if (r == SatSolver::UNKNOWN) {
                res.status = LBool::UNKNOWN;
                res.reason_unknown = timeout_reason();
                return false;
            }
            if (r == SatSolver::SAT) {
                sat_->release_model();
                ChcCounterexample cex;
                CexNode n;
                n.id = 0;
                n.clause_id = c.id;
                cex.nodes.push_back(std::move(n));
                cex.root = 0;
                cex.valid = true;
                if (cfg_.verify_result) {
                    std::string verr;
                    if (!ChcVerifier::verify_counterexample(
                            prob_, cex, verr, timeout_, cfg_.sat_solver, &cex)) {
                        res.status = LBool::UNKNOWN;
                        res.reason_unknown = "cex-verify-failed: " + verr;
                        return false;
                    }
                }
                res.status = LBool::UNSAT;
                res.cex = std::move(cex);
                return true;
            }
            continue;
        }

        // Assign per-relation slot indices for this clause's body atoms.
        std::vector<BodySlotRef> clause_body_slots;
        clause_body_slots.reserve(c.body.size());
        {
            std::unordered_map<uint32_t, uint32_t> used_slots;
            for (const RelApp& ba : c.body) {
                uint32_t s = used_slots[ba.rel_id]++;
                clause_body_slots.push_back({ba.rel_id, s});
            }
        }

        // Split top-level OR into branches for cleaner functional transitions & ternary sim.
        std::vector<ScopedTerm> branches;
        collect_top_or_branches(ScopedTerm{constr, nullptr}, cfg_.max_or_branches, branches);

        for (const ScopedTerm& br : branches) {
            if (check_timed_out()) {
                res.status = LBool::UNKNOWN;
                res.reason_unknown = timeout_reason();
                return false;
            }

            std::vector<ScopedTerm> conjuncts;
            collect_top_and_conjuncts(br, conjuncts);

            ClauseBitBlaster cbb(th_, aig_, bb_, cfg_.max_aig_nodes, timeout_);
            std::unordered_set<TermVariable*> body_bound_vars;
            std::vector<std::tuple<uint32_t, uint32_t, uint32_t, Term*>> extra_body_eqs;

            for (size_t k = 0; k < c.body.size(); ++k) {
                bind_body_args_slot(c.body[k], clause_body_slots[k].slot, live_params,
                                    cbb, body_bound_vars, extra_body_eqs);
            }

            SubstMap subst;
            std::vector<ScopedTerm> guard_conjuncts;
            extract_acyclic_subst_free(th_, conjuncts, body_bound_vars, subst, guard_conjuncts);
            cbb.set_subst(&subst);

            AigLit guard_aig = AIG_TRUE;
            for (const ScopedTerm& gcj : guard_conjuncts) {
                guard_aig = aig_.mk_and(guard_aig, cbb.encode_bool(gcj));
                if (guard_aig == AIG_FALSE) break;
            }

            // Add extra equalities for non-variable / repeated body args.
            if (guard_aig != AIG_FALSE && !extra_body_eqs.empty()) {
                for (const auto& [br_id, slot_id, param_idx, arg_term] : extra_body_eqs) {
                    const RelLayout& brl = rels_[br_id];
                    const ParamLayout& pl = brl.params[param_idx];
                    const auto& raw_bits = brl.slot_aig[slot_id];
                    if (pl.is_bool) {
                        AigLit al = cbb.encode_bool(ScopedTerm{arg_term, nullptr});
                        guard_aig = aig_.mk_and(
                            guard_aig, aig_.mk_iff(raw_bits[pl.orig_bit_offset], al));
                    } else {
                        Bits ab = cbb.encode_bv(ScopedTerm{arg_term, nullptr});
                        Bits sb(raw_bits.begin() + pl.orig_bit_offset,
                                raw_bits.begin() + pl.orig_bit_offset + pl.width);
                        guard_aig = aig_.mk_and(guard_aig, bb_.bv_eq(sb, ab));
                    }
                    if (guard_aig == AIG_FALSE) break;
                }
            }

            if (guard_aig == AIG_FALSE) continue;

            auto encode_head_bits = [&](const RelApp& head_app) -> std::vector<AigLit> {
                const uint32_t h = head_app.rel_id;
                const RelLayout& hrl = rels_[h];
                std::vector<AigLit> hbits(hrl.orig_num_bits, AIG_FALSE);
                for (size_t p = 0; p < head_app.args.size(); ++p) {
                    if (!live_params[h][p]) continue;
                    const ParamLayout& pl = hrl.params[p];
                    if (pl.is_bool) {
                        hbits[pl.orig_bit_offset] =
                            cbb.encode_bool(ScopedTerm{head_app.args[p], nullptr});
                    } else {
                        Bits ab = cbb.encode_bv(ScopedTerm{head_app.args[p], nullptr});
                        for (uint32_t lb = 0; lb < pl.width; ++lb) {
                            hbits[pl.orig_bit_offset + lb] = ab[lb];
                        }
                    }
                }
                return hbits;
            };

            if (c.is_fact()) {
                FactSub fs;
                fs.orig_clause_id = c.id;
                fs.head_rel = c.head->rel_id;
                fs.guard_aig = guard_aig;
                fs.head_bits = encode_head_bits(*c.head);
                fact_subs_.push_back(std::move(fs));
            } else if (c.is_query()) {
                QuerySub qs;
                qs.orig_clause_id = c.id;
                qs.body_slots = clause_body_slots;
                qs.guard_aig = guard_aig;
                query_subs_.push_back(std::move(qs));
            } else {
                TransSub ts;
                ts.orig_clause_id = c.id;
                ts.body_slots = clause_body_slots;
                ts.head_rel = c.head->rel_id;
                ts.guard_aig = guard_aig;
                ts.head_bits = encode_head_bits(*c.head);
                trans_subs_.push_back(std::move(ts));
            }
        }
    }

    // 3. Relation backward/forward reachability pruning.
    prune_unreachable_relations();
    if (query_subs_.empty()) {
        return finish_trivially_safe(res);
    }

    // 4. Exact bit-level AIG COI dead state-bit pruning & compaction.
    if (!prune_dead_state_bits_coi(raw_owner, live_params, res)) {
        return false;
    }

    // 5. AIG structural optimization + random simulation + bounded SAT sweeping (fraiging).
    sweep_aigs();
    if (query_subs_.empty()) {
        return finish_trivially_safe(res);
    }

    // Re-prune relations if sweeping eliminated dead branches.
    prune_unreachable_relations();
    if (query_subs_.empty()) {
        return finish_trivially_safe(res);
    }

    // 6. Allocate SAT variables ONLY for compacted live bits, slots, and selectors.
    for (size_t r = 0; r < num_rels; ++r) {
        RelLayout& rl = rels_[r];
        rl.slot_sat.resize(rl.max_body_mult);
        rl.slot_active_lit.resize(rl.max_body_mult);
        rl.slot_init_any_lit.resize(rl.max_body_mult);
        rl.slot_facts.resize(rl.max_body_mult);
        for (uint32_t s = 0; s < rl.max_body_mult; ++s) {
            rl.slot_sat[s].resize(rl.num_bits);
            for (uint32_t b = 0; b < rl.num_bits; ++b) {
                rl.slot_sat[s][b] = enc_->encode(rl.slot_aig[s][b]);
            }
            rl.slot_active_lit[s] = sat_->new_var();
            rl.slot_init_any_lit[s] = sat_->new_var();
        }
        rl.nxt_aig.resize(rl.num_bits);
        rl.nxt_sat.resize(rl.num_bits);
        rl.bit_activity.assign(rl.num_bits, 0);
        for (uint32_t b = 0; b < rl.num_bits; ++b) {
            rl.nxt_aig[b] = aig_.mk_var();
            rl.nxt_sat[b] = enc_->encode(rl.nxt_aig[b]);
        }
        rl.trans_to_lit = sat_->new_var();
    }

    // 7. CNF-encode pruned & swept Facts, Transitions, and Queries!
    for (size_t fi = 0; fi < fact_subs_.size(); ++fi) {
        FactSub& fs = fact_subs_[fi];
        const uint32_t h = fs.head_rel;
        RelLayout& hrl = rels_[h];
        fs.sel_lit = sat_->new_var();
        enc_->assert_aig(fs.guard_aig, fs.sel_lit);
        for (uint32_t b = 0; b < hrl.num_bits; ++b) {
            encode_guarded_bit_eq(fs.sel_lit, hrl.slot_sat[0][b], fs.head_bits[b]);
        }
        const uint32_t fidx = static_cast<uint32_t>(fi);
        hrl.fact_subs.push_back(fidx);
        hrl.slot_facts[0].push_back({fidx, fs.sel_lit});

        // Clone fact onto extra body slots s >= 1 (for nonlinear clauses repeating `h` in body).
        for (uint32_t s = 1; s < hrl.max_body_mult; ++s) {
            std::unordered_map<AigLit, AigLit> clone_memo;
            AigLit cg = clone_aig_lit(fs.guard_aig, clone_memo);
            int32_t csel = sat_->new_var();
            enc_->assert_aig(cg, csel);
            for (uint32_t b = 0; b < hrl.num_bits; ++b) {
                AigLit chb = clone_aig_lit(fs.head_bits[b], clone_memo);
                encode_guarded_bit_eq(csel, hrl.slot_sat[s][b], chb);
            }
            hrl.slot_facts[s].push_back({fidx, csel});
        }
    }

    for (size_t ti = 0; ti < trans_subs_.size(); ++ti) {
        TransSub& ts = trans_subs_[ti];
        const uint32_t h = ts.head_rel;
        RelLayout& hrl = rels_[h];
        ts.sel_lit = sat_->new_var();
        for (const BodySlotRef& bs : ts.body_slots) {
            sat_->add_clause({-ts.sel_lit, rels_[bs.rel_id].slot_active_lit[bs.slot]});
            if (bs.rel_id == h) hrl.has_self_loop = true;
        }
        enc_->assert_aig(ts.guard_aig, ts.sel_lit);
        for (uint32_t b = 0; b < hrl.num_bits; ++b) {
            encode_guarded_bit_eq(ts.sel_lit, hrl.nxt_sat[b], ts.head_bits[b]);
        }
        hrl.incoming_trans.push_back(static_cast<uint32_t>(ti));
    }

    for (size_t qi = 0; qi < query_subs_.size(); ++qi) {
        QuerySub& qs = query_subs_[qi];
        qs.sel_lit = sat_->new_var();
        for (const BodySlotRef& bs : qs.body_slots) {
            sat_->add_clause({-qs.sel_lit, rels_[bs.rel_id].slot_active_lit[bs.slot]});
            rels_[bs.rel_id].query_subs.push_back(static_cast<uint32_t>(qi));
        }
        enc_->assert_aig(qs.guard_aig, qs.sel_lit);
    }

    // 8. Wire relation-level init_any (per slot), trans_to, and global bad_any selectors.
    for (RelLayout& rl : rels_) {
        for (uint32_t s = 0; s < rl.max_body_mult; ++s) {
            if (rl.slot_facts[s].empty()) {
                sat_->add_clause({-rl.slot_init_any_lit[s]});
            } else {
                std::vector<int32_t> cl;
                cl.reserve(rl.slot_facts[s].size() + 1);
                cl.push_back(-rl.slot_init_any_lit[s]);
                for (const SlotFactEntry& sf : rl.slot_facts[s]) cl.push_back(sf.sel_lit);
                sat_->add_clause(cl);
            }
        }

        if (rl.incoming_trans.empty()) {
            sat_->add_clause({-rl.trans_to_lit});
        } else {
            std::vector<int32_t> cl;
            cl.reserve(rl.incoming_trans.size() + 1);
            cl.push_back(-rl.trans_to_lit);
            for (uint32_t ti : rl.incoming_trans) cl.push_back(trans_subs_[ti].sel_lit);
            sat_->add_clause(cl);
        }
    }

    bad_any_lit_ = sat_->new_var();
    {
        std::vector<int32_t> cl;
        cl.reserve(query_subs_.size() + 1);
        cl.push_back(-bad_any_lit_);
        for (const QuerySub& qs : query_subs_) cl.push_back(qs.sel_lit);
        sat_->add_clause(cl);
    }

    // 9. Initialize frame 0 (F_0 = Init across all slots) and F_inf containers.
    act_f_.push_back(sat_->new_var());
    for (const RelLayout& rl : rels_) {
        for (uint32_t s = 0; s < rl.max_body_mult; ++s) {
            sat_->add_clause({-act_f_[0], -rl.slot_active_lit[s], rl.slot_init_any_lit[s]});
        }
    }
    frames_.emplace_back(num_rels);
    inf_clauses_.resize(num_rels);
    word_inf_lemmas_.resize(num_rels);
    pc_reach_modes_.resize(num_rels);
    rel_witnesses_.resize(num_rels);
    init_samples_.resize(num_rels);
    init_domain_.resize(num_rels);
    max_frame_ = 0;

    return true;
}


} // namespace helix::chc::bit_ic3_detail

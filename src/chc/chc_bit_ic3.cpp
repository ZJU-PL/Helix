#include "chc/chc_bit_ic3.hpp"

#include "chc/chc_verifier.hpp"
#include "logic/bigint.hpp"
#include "logic/smtlib_constants.hpp"
#include "logic/term_utils.hpp"
#include "sat/sat_solver_factory.hpp"
#include "theory/bv/aig.hpp"
#include "theory/bv/bitblaster.hpp"
#include "util/logger.hpp"

#include <algorithm>
#include <cassert>
#include <charconv>
#include <cstdint>
#include <limits>
#include <memory>
#include <queue>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

namespace helix::chc {

namespace {

using bv::AIG_FALSE;
using bv::AIG_NULL;
using bv::AIG_TRUE;
using bv::AigCnfEncoder;
using bv::AigLit;
using bv::AigMgr;
using bv::BitBlaster;
using bv::Bits;
using bv::aig_is_const;
using bv::aig_is_neg;
using bv::aig_not;
using bv::aig_var;

struct AigLimitExceeded {};

// =========================================================================
// Bit-level literal / cube / clause helpers
// =========================================================================

// BitLit encodes a state bit literal within one relation:
//   bit = lit >> 1
//   neg = (lit & 1u) != 0  (false: bit == 1, true: bit == 0)
using BitLit = uint32_t;
using Cube = std::vector<BitLit>;   // sorted conjunction of BitLits
using Clause = std::vector<BitLit>; // sorted disjunction of BitLits

inline constexpr BitLit mk_bit_lit(uint32_t bit, bool neg) noexcept {
    return (bit << 1u) | (neg ? 1u : 0u);
}
inline constexpr uint32_t bit_lit_var(BitLit l) noexcept { return l >> 1u; }
inline constexpr bool bit_lit_is_neg(BitLit l) noexcept { return (l & 1u) != 0u; }
inline constexpr BitLit bit_lit_neg(BitLit l) noexcept { return l ^ 1u; }

uint64_t compute_sig(const std::vector<BitLit>& lits) noexcept {
    uint64_t sig = 0;
    for (BitLit l : lits) {
        sig |= (uint64_t{1} << (l & 63u));
    }
    return sig;
}

Clause negate_cube(const Cube& c) {
    Clause out;
    out.reserve(c.size());
    for (BitLit l : c) out.push_back(bit_lit_neg(l));
    std::sort(out.begin(), out.end());
    return out;
}

Cube negate_clause(const Clause& cl) {
    Cube out;
    out.reserve(cl.size());
    for (BitLit l : cl) out.push_back(bit_lit_neg(l));
    std::sort(out.begin(), out.end());
    return out;
}

bool clause_subsumes(const Clause& a, uint64_t sig_a,
                     const Clause& b, uint64_t sig_b) noexcept {
    if (a.size() > b.size()) return false;
    if ((sig_a & ~sig_b) != 0) return false;
    if (a.empty()) return true;
    size_t i = 0;
    size_t j = 0;
    while (i < a.size() && j < b.size()) {
        if (a[i] == b[j]) {
            ++i;
            ++j;
        } else if (a[i] > b[j]) {
            ++j;
        } else {
            return false;
        }
    }
    return i == a.size();
}

// 3-valued Kleene logic: 0 = FALSE, 1 = TRUE, 2 = X (unknown)
inline constexpr uint8_t not3(uint8_t v) noexcept {
    return (v == 2u) ? 2u : static_cast<uint8_t>(v ^ 1u);
}

inline constexpr uint8_t and3(uint8_t a, uint8_t b) noexcept {
    if (a == 0u || b == 0u) return 0u;
    if (a == 1u && b == 1u) return 1u;
    return 2u;
}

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

bool is_pure_bv_bool_sort(const Sort* s) noexcept {
    if (!s) return false;
    const Sort* rs = s->real_sort();
    if (rs->is_bool_sort()) return true;
    if (rs->is_bitvec_sort() && rs->bitvec_width() >= 1) return true;
    return false;
}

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
// Native Bit-Level IC3 / PDR Engine Implementation
// =========================================================================

class BitIc3Engine {
public:
    BitIc3Engine(const ChcProblem& prob,
                 const BitIc3Config& cfg,
                 const TimeoutHandler* timeout)
        : prob_(prob),
          th_(*prob.th),
          cfg_(cfg),
          timeout_(timeout),
          bb_(aig_) {}

    BitIc3Result run() {
        BitIc3Result res;
        if (!prob_.has_queries()) {
            res.status = LBool::SAT;
            for (const RelSym& r : prob_.rels) {
                res.solution.set(r.id, r.fn, r.canonical_params, th_.true_term());
            }
            return res;
        }

        // Create persistent incremental SAT solver (CaDiCaL preferred).
        NullLogger null_logger;
        sat_ = make_sat_solver(cfg_.sat_solver, th_, null_logger,
                               const_cast<TimeoutHandler*>(timeout_));
        if (!sat_) {
            res.status = LBool::UNKNOWN;
            res.reason_unknown = "no-sat-backend";
            return res;
        }
        if (timeout_) {
            sat_->set_terminate(
                const_cast<TimeoutHandler*>(timeout_),
                [](void* st) -> int {
                    const auto* thp = static_cast<const TimeoutHandler*>(st);
                    return (thp && thp->is_termination_requested()) ? 1 : 0;
                });
        }
        enc_ = std::make_unique<AigCnfEncoder>(aig_, *sat_);
        enc_->set_term_req(const_cast<TimeoutHandler*>(timeout_));

        try {
            if (!encode_problem(res)) {
                res.aig_nodes = aig_.num_nodes();
                res.sat_calls = sat_calls_;
                return res;
            }
        } catch (const bv::BvTimeout&) {
            res.status = LBool::UNKNOWN;
            res.reason_unknown = timeout_reason();
            res.aig_nodes = aig_.num_nodes();
            res.sat_calls = sat_calls_;
            return res;
        } catch (const AigLimitExceeded&) {
            res.status = LBool::UNKNOWN;
            res.reason_unknown = "aig-limit";
            res.aig_nodes = aig_.num_nodes();
            res.sat_calls = sat_calls_;
            return res;
        }

        res.total_state_bits = total_state_bits_;
        res.aig_nodes = aig_.num_nodes();

        // Direct query already solved as UNSAT or all queries dead -> solved during encoding
        if (res.status != LBool::UNKNOWN) {
            res.sat_calls = sat_calls_;
            return res;
        }

        // Run bit-level IC3/PDR main loop
        run_ic3(res);
        res.max_level_reached = max_frame_;
        res.lemmas_learned = lemmas_learned_;
        res.sat_calls = sat_calls_;
        res.aig_nodes = aig_.num_nodes();
        return res;
    }

private:
    static constexpr uint32_t kInfLevel = std::numeric_limits<uint32_t>::max();

    struct ParamLayout {
        bool is_bool = false;
        uint32_t width = 1;
        uint32_t bit_offset = 0;
    };

    struct RelLayout {
        uint32_t rel_id = 0;
        uint32_t num_bits = 0;
        std::vector<ParamLayout> params;
        std::vector<AigLit> cur_aig;
        std::vector<AigLit> nxt_aig;
        std::vector<int32_t> cur_sat;
        std::vector<int32_t> nxt_sat;
        std::vector<uint32_t> bit_activity;
        bool has_self_loop = false;
        int32_t body_rel_lit = 0;
        int32_t init_any_lit = 0;
        int32_t trans_to_lit = 0;
        std::vector<uint32_t> fact_subs;
        std::vector<uint32_t> incoming_trans;
        std::vector<uint32_t> query_subs;
    };

    struct FactSub {
        uint32_t orig_clause_id = 0;
        uint32_t head_rel = 0;
        int32_t sel_lit = 0;
        AigLit guard_aig = AIG_TRUE;
        std::vector<AigLit> head_bits;
    };

    struct TransSub {
        uint32_t orig_clause_id = 0;
        uint32_t body_rel = 0;
        uint32_t head_rel = 0;
        int32_t sel_lit = 0;
        AigLit guard_aig = AIG_TRUE;
        std::vector<AigLit> head_bits;
    };

    struct QuerySub {
        uint32_t orig_clause_id = 0;
        uint32_t body_rel = 0;
        int32_t sel_lit = 0;
        AigLit guard_aig = AIG_TRUE;
    };

    struct ClauseEntry {
        Clause lits;
        uint64_t sig = 0;
    };

    struct Predecessor {
        uint32_t rel_id = 0;
        uint32_t orig_clause_id = 0;
        uint32_t trans_sub_idx = 0;
        Cube cube;
        std::vector<uint8_t> full_state; // concrete state bits of rel_id in model M
        // If level == 0, which fact fired:
        int32_t fired_fact_sub = -1;
    };

    struct PobNode {
        uint32_t level = 0;
        uint32_t rel_id = 0;
        Cube cube;
        uint32_t prio = 0;
        int32_t succ_pob = -1;      // -1 for root bad POB
        uint32_t via_clause_id = 0; // trans clause into succ_pob, or query clause if succ_pob == -1
        uint32_t via_sub_idx = 0;   // trans_sub index, or query_sub index if succ_pob == -1
    };

    struct PobQueueItem {
        uint32_t level = 0;
        uint32_t cube_size = 0;
        uint32_t prio = 0;
        uint32_t pob_idx = 0;
        bool operator>(const PobQueueItem& o) const noexcept {
            if (level != o.level) return level > o.level;
            if (cube_size != o.cube_size) return cube_size > o.cube_size;
            return prio > o.prio;
        }
    };

    std::string timeout_reason() const {
        if (timeout_ && timeout_->is_cancelled()) return "cancelled";
        return "timeout";
    }

    bool check_timed_out() {
        if (timed_out_) return true;
        if (timeout_ && timeout_->is_termination_requested()) {
            timed_out_ = true;
            return true;
        }
        return false;
    }

    int32_t to_cur_sat(uint32_t r, BitLit l) const noexcept {
        int32_t v = rels_[r].cur_sat[bit_lit_var(l)];
        return bit_lit_is_neg(l) ? -v : v;
    }

    int32_t to_nxt_sat(uint32_t r, BitLit l) const noexcept {
        int32_t v = rels_[r].nxt_sat[bit_lit_var(l)];
        return bit_lit_is_neg(l) ? -v : v;
    }

    int sat_solve() {
        ++sat_calls_;
        int r = sat_->solve();
        if (r == SatSolver::UNKNOWN) timed_out_ = true;
        return r;
    }

    void maybe_simplify_sat() {
        if (tmp_vars_since_simplify_ >= 4000) {
            tmp_vars_since_simplify_ = 0;
            (void)sat_->simplify();
        }
    }

    void register_cur_aig_owner(AigLit pos_aig, uint32_t r, uint32_t bit_idx) {
        size_t idx = static_cast<size_t>(aig_var(pos_aig) - 2);
        if (idx >= aig_node_owner_.size()) {
            aig_node_owner_.resize(idx + 1, {UINT32_MAX, 0});
        }
        aig_node_owner_[idx] = {r, bit_idx};
    }

    // Encode `sel_lit => (target_sat <-> aig_val)` directly in SAT without extra XOR Tseitin vars.
    void encode_guarded_bit_eq(int32_t sel_lit, int32_t target_sat, AigLit aig_val) {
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

    // Bind body arguments directly to current-state AIG bits where possible; return extra
    // equality constraints for non-variable / repeated body arguments.
    void bind_body_args(const RelApp& body_app,
                        ClauseBitBlaster& cbb,
                        std::unordered_set<TermVariable*>& body_bound_vars,
                        std::vector<std::pair<uint32_t, Term*>>& extra_body_eqs) {
        const RelLayout& rl = rels_[body_app.rel_id];
        for (size_t p = 0; p < body_app.args.size(); ++p) {
            Term* arg = strip_annotations(body_app.args[p]);
            const ParamLayout& pl = rl.params[p];
            if (arg->is_variable() && !body_bound_vars.count(arg->as_var())) {
                TermVariable* v = arg->as_var();
                body_bound_vars.insert(v);
                if (pl.is_bool) {
                    cbb.bind_bool_var(v, rl.cur_aig[pl.bit_offset]);
                } else {
                    Bits bs(rl.cur_aig.begin() + pl.bit_offset,
                            rl.cur_aig.begin() + pl.bit_offset + pl.width);
                    cbb.bind_bv_var(v, std::move(bs));
                }
            } else {
                extra_body_eqs.emplace_back(static_cast<uint32_t>(p), arg);
            }
        }
    }

    // Extract acyclic substitutions `v -> rhs` from top-level conjuncts of a branch
    // for variables NOT bound directly to the body relation.
    void extract_acyclic_subst(const std::vector<ScopedTerm>& conjuncts,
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
                    subst[v] = ScopedTerm{th_.true_term(), nullptr};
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
                        subst[v] = ScopedTerm{th_.false_term(), nullptr};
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

                // Prefer eliminating a non-body variable in favor of a body variable / expression.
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

    bool encode_problem(BitIc3Result& res) {
        const size_t num_rels = prob_.rels.size();
        rels_.resize(num_rels);
        total_state_bits_ = 0;

        // 1. Allocate current-state and next-state AIG & SAT bits for each relation.
        for (size_t r = 0; r < num_rels; ++r) {
            const RelSym& rs = prob_.rels[r];
            RelLayout& rl = rels_[r];
            rl.rel_id = static_cast<uint32_t>(r);
            uint32_t offset = 0;
            rl.params.reserve(rs.arg_sorts.size());
            for (Sort* s : rs.arg_sorts) {
                Sort* real_s = s->real_sort();
                ParamLayout pl;
                pl.is_bool = real_s->is_bool_sort();
                pl.width = pl.is_bool ? 1u : real_s->bitvec_width();
                pl.bit_offset = offset;
                offset += pl.width;
                rl.params.push_back(pl);
            }
            rl.num_bits = offset;
            total_state_bits_ += offset;

            rl.cur_aig.resize(offset);
            rl.nxt_aig.resize(offset);
            rl.cur_sat.resize(offset);
            rl.nxt_sat.resize(offset);
            rl.bit_activity.assign(offset, 0);
            for (uint32_t b = 0; b < offset; ++b) {
                rl.cur_aig[b] = aig_.mk_var();
                register_cur_aig_owner(rl.cur_aig[b], static_cast<uint32_t>(r), b);
                rl.nxt_aig[b] = aig_.mk_var();
                rl.cur_sat[b] = enc_->encode(rl.cur_aig[b]);
                rl.nxt_sat[b] = enc_->encode(rl.nxt_aig[b]);
            }
            rl.body_rel_lit = sat_->new_var();
            rl.init_any_lit = sat_->new_var();
            rl.trans_to_lit = sat_->new_var();
        }

        // Track self-loops per relation.
        for (const HornClause& c : prob_.clauses) {
            if (c.body.size() == 1 && c.head.has_value() &&
                c.body[0].rel_id == c.head->rel_id) {
                rels_[c.head->rel_id].has_self_loop = true;
            }
        }

        // 2. Bit-blast every Horn clause.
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
                                prob_, cex, verr, timeout_, cfg_.sat_solver)) {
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
                std::vector<std::pair<uint32_t, Term*>> extra_body_eqs;

                if (!c.body.empty()) {
                    bind_body_args(c.body[0], cbb, body_bound_vars, extra_body_eqs);
                }

                SubstMap subst;
                std::vector<ScopedTerm> guard_conjuncts;
                extract_acyclic_subst(conjuncts, body_bound_vars, subst, guard_conjuncts);
                cbb.set_subst(&subst);

                AigLit guard_aig = AIG_TRUE;
                for (const ScopedTerm& gcj : guard_conjuncts) {
                    guard_aig = aig_.mk_and(guard_aig, cbb.encode_bool(gcj));
                    if (guard_aig == AIG_FALSE) break;
                }

                // Add extra equalities for non-variable / repeated body args
                if (guard_aig != AIG_FALSE && !extra_body_eqs.empty()) {
                    const RelLayout& brl = rels_[c.body[0].rel_id];
                    for (const auto& [param_idx, arg_term] : extra_body_eqs) {
                        const ParamLayout& pl = brl.params[param_idx];
                        if (pl.is_bool) {
                            AigLit al = cbb.encode_bool(ScopedTerm{arg_term, nullptr});
                            guard_aig = aig_.mk_and(
                                guard_aig, aig_.mk_iff(brl.cur_aig[pl.bit_offset], al));
                        } else {
                            Bits ab = cbb.encode_bv(ScopedTerm{arg_term, nullptr});
                            Bits sb(brl.cur_aig.begin() + pl.bit_offset,
                                    brl.cur_aig.begin() + pl.bit_offset + pl.width);
                            guard_aig = aig_.mk_and(guard_aig, bb_.bv_eq(sb, ab));
                        }
                        if (guard_aig == AIG_FALSE) break;
                    }
                }

                if (guard_aig == AIG_FALSE) continue; // Unsatisfiable branch

                auto encode_head_bits = [&](const RelApp& head_app) -> std::vector<AigLit> {
                    const RelLayout& hrl = rels_[head_app.rel_id];
                    std::vector<AigLit> hbits;
                    hbits.reserve(hrl.num_bits);
                    for (size_t p = 0; p < head_app.args.size(); ++p) {
                        const ParamLayout& pl = hrl.params[p];
                        if (pl.is_bool) {
                            hbits.push_back(cbb.encode_bool(ScopedTerm{head_app.args[p], nullptr}));
                        } else {
                            Bits ab = cbb.encode_bv(ScopedTerm{head_app.args[p], nullptr});
                            hbits.insert(hbits.end(), ab.begin(), ab.end());
                        }
                    }
                    assert(hbits.size() == hrl.num_bits);
                    return hbits;
                };

                if (c.is_fact()) {
                    const uint32_t h = c.head->rel_id;
                    FactSub fs;
                    fs.orig_clause_id = c.id;
                    fs.head_rel = h;
                    fs.guard_aig = guard_aig;
                    fs.head_bits = encode_head_bits(*c.head);
                    fs.sel_lit = sat_->new_var();

                    enc_->assert_aig(fs.guard_aig, fs.sel_lit);
                    for (uint32_t b = 0; b < rels_[h].num_bits; ++b) {
                        encode_guarded_bit_eq(fs.sel_lit, rels_[h].cur_sat[b], fs.head_bits[b]);
                    }
                    uint32_t idx = static_cast<uint32_t>(fact_subs_.size());
                    fact_subs_.push_back(std::move(fs));
                    rels_[h].fact_subs.push_back(idx);
                } else if (c.is_query()) {
                    const uint32_t b = c.body[0].rel_id;
                    QuerySub qs;
                    qs.orig_clause_id = c.id;
                    qs.body_rel = b;
                    qs.guard_aig = guard_aig;
                    qs.sel_lit = sat_->new_var();

                    sat_->add_clause({-qs.sel_lit, rels_[b].body_rel_lit});
                    enc_->assert_aig(qs.guard_aig, qs.sel_lit);
                    uint32_t idx = static_cast<uint32_t>(query_subs_.size());
                    query_subs_.push_back(std::move(qs));
                    rels_[b].query_subs.push_back(idx);
                } else {
                    const uint32_t b = c.body[0].rel_id;
                    const uint32_t h = c.head->rel_id;
                    TransSub ts;
                    ts.orig_clause_id = c.id;
                    ts.body_rel = b;
                    ts.head_rel = h;
                    ts.guard_aig = guard_aig;
                    ts.head_bits = encode_head_bits(*c.head);
                    ts.sel_lit = sat_->new_var();

                    sat_->add_clause({-ts.sel_lit, rels_[b].body_rel_lit});
                    enc_->assert_aig(ts.guard_aig, ts.sel_lit);
                    for (uint32_t bit = 0; bit < rels_[h].num_bits; ++bit) {
                        encode_guarded_bit_eq(ts.sel_lit, rels_[h].nxt_sat[bit], ts.head_bits[bit]);
                    }
                    uint32_t idx = static_cast<uint32_t>(trans_subs_.size());
                    trans_subs_.push_back(std::move(ts));
                    rels_[h].incoming_trans.push_back(idx);
                }
            }
        }

        // If no satisfiable query branches remain at all, all queries are trivially unreachable!
        if (query_subs_.empty()) {
            res.status = LBool::SAT;
            for (const RelSym& r : prob_.rels) {
                res.solution.set(r.id, r.fn, r.canonical_params, th_.true_term());
            }
            return true;
        }

        // 3. Wire relation-level init_any, trans_to, and global bad_any selectors.
        for (RelLayout& rl : rels_) {
            if (rl.fact_subs.empty()) {
                sat_->add_clause({-rl.init_any_lit});
            } else {
                std::vector<int32_t> cl;
                cl.reserve(rl.fact_subs.size() + 1);
                cl.push_back(-rl.init_any_lit);
                for (uint32_t fi : rl.fact_subs) cl.push_back(fact_subs_[fi].sel_lit);
                sat_->add_clause(cl);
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

        // 4. Initialize frame activation literals: act_f_[0] encodes F_0 = Init, act_inf_ encodes F_inf.
        act_inf_ = sat_->new_var();
        act_f_.push_back(sat_->new_var());
        for (const RelLayout& rl : rels_) {
            sat_->add_clause({-act_f_[0], -rl.body_rel_lit, rl.init_any_lit});
        }
        frames_.emplace_back(rels_.size()); // frame 0 (symbolic Init)
        inf_clauses_.resize(rels_.size());
        max_frame_ = 0;

        return true;
    }

    // =========================================================================
    // Justification + 3-Valued Ternary Simulation Predecessor Reduction
    // =========================================================================

    Cube extract_reduced_cube(uint32_t body_rel,
                              AigLit guard_aig,
                              const std::vector<AigLit>* head_bits,
                              const Cube* target_cube,
                              std::vector<uint8_t>* out_full_state) {
        const RelLayout& rl = rels_[body_rel];
        const uint32_t nbits = rl.num_bits;

        std::vector<uint8_t> full_state(nbits, 0);
        for (uint32_t b = 0; b < nbits; ++b) {
            full_state[b] = (sat_->value(rl.cur_sat[b]) > 0) ? 1u : 0u;
        }
        if (out_full_state) *out_full_state = full_state;

        auto make_full_cube = [&]() -> Cube {
            Cube c;
            c.reserve(nbits);
            for (uint32_t b = 0; b < nbits; ++b) {
                c.push_back(mk_bit_lit(b, full_state[b] == 0u));
            }
            return c;
        };

        if (!cfg_.use_ternary_sim || nbits == 0) {
            return make_full_cube();
        }

        // 1. Collect target roots that must evaluate to 1.
        std::vector<AigLit> roots;
        if (guard_aig == AIG_FALSE) return make_full_cube();
        if (guard_aig != AIG_TRUE) roots.push_back(guard_aig);
        if (head_bits && target_cube) {
            for (BitLit tl : *target_cube) {
                AigLit hb = (*head_bits)[bit_lit_var(tl)];
                AigLit req = bit_lit_is_neg(tl) ? aig_not(hb) : hb;
                if (req == AIG_FALSE) return make_full_cube();
                if (req != AIG_TRUE) roots.push_back(req);
            }
        }
        if (roots.empty()) {
            return {}; // Unconditionally holds for every state of body_rel!
        }

        // 2. Collect Cone-of-Influence (COI) in topological order (inputs before parents).
        const size_t total_nodes = aig_.num_nodes();
        if (coi_mark_.size() < total_nodes) {
            coi_mark_.resize(total_nodes, 0);
            node_to_coi_.resize(total_nodes, 0);
        }
        ++coi_gen_;
        if (coi_gen_ == 0) {
            std::fill(coi_mark_.begin(), coi_mark_.end(), 0);
            coi_gen_ = 1;
        }
        const uint32_t gen = coi_gen_;

        std::vector<AigLit> coi_nodes;
        struct WalkFrame {
            AigLit pos;
            bool post;
        };
        std::vector<WalkFrame> stk;
        stk.reserve(roots.size() * 2);
        for (AigLit r : roots) {
            AigLit rp = aig_var(r);
            size_t idx = static_cast<size_t>(rp - 2);
            if (coi_mark_[idx] != gen) {
                stk.push_back({rp, false});
            }
        }
        while (!stk.empty()) {
            auto [p, post] = stk.back();
            stk.pop_back();
            size_t idx = static_cast<size_t>(p - 2);
            if (coi_mark_[idx] == gen) continue;
            const auto& nd = aig_.node(p);
            if (nd.is_input() || post) {
                coi_mark_[idx] = gen;
                node_to_coi_[idx] = static_cast<uint32_t>(coi_nodes.size());
                coi_nodes.push_back(p);
            } else {
                stk.push_back({p, true});
                if (!aig_is_const(nd.right)) {
                    AigLit rp = aig_var(nd.right);
                    if (coi_mark_[static_cast<size_t>(rp - 2)] != gen) {
                        stk.push_back({rp, false});
                    }
                }
                if (!aig_is_const(nd.left)) {
                    AigLit lp = aig_var(nd.left);
                    if (coi_mark_[static_cast<size_t>(lp - 2)] != gen) {
                        stk.push_back({lp, false});
                    }
                }
            }
        }

        const uint32_t n_coi = static_cast<uint32_t>(coi_nodes.size());
        struct CoiGate {
            int32_t l_ci = -1;
            int32_t r_ci = -1;
            uint8_t l_const = 0;
            uint8_t r_const = 0;
            bool l_neg = false;
            bool r_neg = false;
            bool is_input = true;
            bool has_state_dep = false;
            int32_t state_bit = -1; // >= 0 if this COI input is a state bit of body_rel
        };
        std::vector<CoiGate> gates(n_coi);
        std::vector<uint8_t> val2(n_coi, 0);
        struct CoiStateBit {
            uint32_t bit_idx;
            uint32_t coi_idx;
            uint8_t model_val;
        };
        std::vector<CoiStateBit> coi_state_bits;

        auto lit_val2 = [&](AigLit a) -> uint8_t {
            if (a == AIG_TRUE) return 1u;
            if (a == AIG_FALSE) return 0u;
            uint8_t v = val2[node_to_coi_[static_cast<size_t>(aig_var(a) - 2)]];
            return aig_is_neg(a) ? static_cast<uint8_t>(v ^ 1u) : v;
        };

        for (uint32_t ci = 0; ci < n_coi; ++ci) {
            AigLit p = coi_nodes[ci];
            const auto& nd = aig_.node(p);
            CoiGate& g = gates[ci];
            if (nd.is_input()) {
                g.is_input = true;
                size_t nid = static_cast<size_t>(p - 2);
                if (nid < aig_node_owner_.size() && aig_node_owner_[nid].first == body_rel) {
                    uint32_t sb = aig_node_owner_[nid].second;
                    g.state_bit = static_cast<int32_t>(sb);
                    g.has_state_dep = true;
                    val2[ci] = full_state[sb];
                    coi_state_bits.push_back({sb, ci, full_state[sb]});
                } else {
                    int32_t sv = enc_->encoded_sat_lit(p);
                    val2[ci] = (sv != 0 && sat_->value(sv) > 0) ? 1u : 0u;
                    g.has_state_dep = false;
                }
            } else {
                g.is_input = false;
                if (aig_is_const(nd.left)) {
                    g.l_ci = -1;
                    g.l_const = (nd.left == AIG_TRUE) ? 1u : 0u;
                } else {
                    g.l_ci = static_cast<int32_t>(node_to_coi_[static_cast<size_t>(aig_var(nd.left) - 2)]);
                    g.l_neg = aig_is_neg(nd.left);
                }
                if (aig_is_const(nd.right)) {
                    g.r_ci = -1;
                    g.r_const = (nd.right == AIG_TRUE) ? 1u : 0u;
                } else {
                    g.r_ci = static_cast<int32_t>(node_to_coi_[static_cast<size_t>(aig_var(nd.right) - 2)]);
                    g.r_neg = aig_is_neg(nd.right);
                }
                uint8_t lv = (g.l_ci < 0) ? g.l_const
                                          : (g.l_neg ? static_cast<uint8_t>(val2[g.l_ci] ^ 1u)
                                                     : val2[g.l_ci]);
                uint8_t rv = (g.r_ci < 0) ? g.r_const
                                          : (g.r_neg ? static_cast<uint8_t>(val2[g.r_ci] ^ 1u)
                                                     : val2[g.r_ci]);
                val2[ci] = static_cast<uint8_t>(lv & rv);
                g.has_state_dep = (g.l_ci >= 0 && gates[g.l_ci].has_state_dep) ||
                                  (g.r_ci >= 0 && gates[g.r_ci].has_state_dep);
            }
        }

        // Defensive check: every root must evaluate to 1 under val2.
        for (AigLit r : roots) {
            if (lit_val2(r) != 1u) {
                return make_full_cube();
            }
        }

        if (coi_state_bits.empty()) {
            return {};
        }

        // 3. Linear-time top-down justification pass over COI.
        std::vector<uint8_t> justified(n_coi, 0);
        std::vector<uint32_t> jstk;
        jstk.reserve(roots.size() * 2);
        for (AigLit r : roots) {
            uint32_t rci = node_to_coi_[static_cast<size_t>(aig_var(r) - 2)];
            if (!justified[rci]) {
                justified[rci] = 1;
                jstk.push_back(rci);
            }
        }
        while (!jstk.empty()) {
            uint32_t ci = jstk.back();
            jstk.pop_back();
            const CoiGate& g = gates[ci];
            if (g.is_input) continue;

            if (val2[ci] == 1u) {
                if (g.l_ci >= 0 && !justified[g.l_ci]) {
                    justified[g.l_ci] = 1;
                    jstk.push_back(static_cast<uint32_t>(g.l_ci));
                }
                if (g.r_ci >= 0 && !justified[g.r_ci]) {
                    justified[g.r_ci] = 1;
                    jstk.push_back(static_cast<uint32_t>(g.r_ci));
                }
            } else {
                uint8_t lv = (g.l_ci < 0) ? g.l_const
                                          : (g.l_neg ? static_cast<uint8_t>(val2[g.l_ci] ^ 1u)
                                                     : val2[g.l_ci]);
                uint8_t rv = (g.r_ci < 0) ? g.r_const
                                          : (g.r_neg ? static_cast<uint8_t>(val2[g.r_ci] ^ 1u)
                                                     : val2[g.r_ci]);
                bool l0 = (lv == 0u);
                bool r0 = (rv == 0u);
                int32_t pick = -1;
                if (l0 && !r0) {
                    pick = g.l_ci;
                } else if (!l0 && r0) {
                    pick = g.r_ci;
                } else if (l0 && r0) {
                    auto child_cost = [&](int32_t cci) -> int {
                        if (cci < 0) return 0; // constant 0: zero leaves!
                        if (justified[cci]) return 1;
                        if (!gates[cci].has_state_dep) return 2;
                        return 3;
                    };
                    pick = (child_cost(g.l_ci) <= child_cost(g.r_ci)) ? g.l_ci : g.r_ci;
                }
                if (pick >= 0 && !justified[pick]) {
                    justified[pick] = 1;
                    jstk.push_back(static_cast<uint32_t>(pick));
                }
            }
        }

        // 4. Greedy 3-valued ternary simulation refinement over the remaining justified state bits.
        std::vector<uint8_t> accepted_v3(n_coi, 0);
        std::vector<CoiStateBit> kept_bits;
        kept_bits.reserve(coi_state_bits.size());

        for (uint32_t ci = 0; ci < n_coi; ++ci) {
            const CoiGate& g = gates[ci];
            if (g.is_input) {
                if (g.state_bit >= 0) {
                    if (justified[ci]) {
                        accepted_v3[ci] = val2[ci];
                        kept_bits.push_back({static_cast<uint32_t>(g.state_bit), ci, val2[ci]});
                    } else {
                        accepted_v3[ci] = 2u; // X (dropped by justification!)
                    }
                } else {
                    accepted_v3[ci] = val2[ci];
                }
            }
        }

        auto eval3_all = [&](std::vector<uint8_t>& v3, uint32_t start_ci) -> bool {
            for (uint32_t ci = start_ci; ci < n_coi; ++ci) {
                const CoiGate& g = gates[ci];
                if (g.is_input) continue;
                uint8_t lv = (g.l_ci < 0) ? g.l_const
                                          : (g.l_neg ? not3(v3[g.l_ci]) : v3[g.l_ci]);
                if (lv == 0u) {
                    v3[ci] = 0u;
                    continue;
                }
                uint8_t rv = (g.r_ci < 0) ? g.r_const
                                          : (g.r_neg ? not3(v3[g.r_ci]) : v3[g.r_ci]);
                v3[ci] = and3(lv, rv);
            }
            for (AigLit r : roots) {
                uint32_t rci = node_to_coi_[static_cast<size_t>(aig_var(r) - 2)];
                uint8_t rv = aig_is_neg(r) ? not3(v3[rci]) : v3[rci];
                if (rv != 1u) return false;
            }
            return true;
        };

        // Verify baseline after justification
        if (!eval3_all(accepted_v3, 0)) {
            return make_full_cube();
        }

        // Order kept bits by ascending activity (drop least active bits first).
        std::sort(kept_bits.begin(), kept_bits.end(), [&](const CoiStateBit& a, const CoiStateBit& b) {
            uint32_t aa = rl.bit_activity[a.bit_idx];
            uint32_t ab = rl.bit_activity[b.bit_idx];
            if (aa != ab) return aa < ab;
            return a.bit_idx > b.bit_idx;
        });

        constexpr size_t kMaxTernaryTrials = 256;
        if (n_coi <= 16384 && kept_bits.size() > 1) {
            std::vector<uint8_t> trial_v3(n_coi);
            const size_t limit = std::min(kept_bits.size(), kMaxTernaryTrials);
            for (size_t t = 0; t < limit; ++t) {
                uint32_t ci = kept_bits[t].coi_idx;
                trial_v3 = accepted_v3;
                trial_v3[ci] = 2u; // try X
                if (eval3_all(trial_v3, ci + 1)) {
                    accepted_v3.swap(trial_v3);
                }
            }
        }

        Cube reduced;
        reduced.reserve(kept_bits.size());
        for (const CoiStateBit& sb : kept_bits) {
            uint8_t v = accepted_v3[sb.coi_idx];
            if (v != 2u) {
                reduced.push_back(mk_bit_lit(sb.bit_idx, v == 0u));
            }
        }
        std::sort(reduced.begin(), reduced.end());
        return reduced;
    }

    // =========================================================================
    // Core SAT Queries: Init, Bad, and Relative Inductiveness
    // =========================================================================

    // Returns SAT (10) if Init(r) /\ cube is SAT (populating out_fired_fact if non-null),
    // UNSAT (20) otherwise, UNKNOWN (0) on timeout.
    int check_init_intersects(uint32_t r,
                              const Cube& cube,
                              int32_t* out_fired_fact = nullptr,
                              std::vector<uint8_t>* out_state = nullptr) {
        if (rels_[r].fact_subs.empty()) return SatSolver::UNSAT;
        sat_->assume(rels_[r].init_any_lit);
        for (BitLit l : cube) sat_->assume(to_cur_sat(r, l));
        int res = sat_solve();
        if (res == SatSolver::SAT) {
            if (out_fired_fact) {
                *out_fired_fact = -1;
                for (uint32_t fi : rels_[r].fact_subs) {
                    if (sat_->value(fact_subs_[fi].sel_lit) > 0) {
                        *out_fired_fact = static_cast<int32_t>(fi);
                        break;
                    }
                }
            }
            if (out_state) {
                const RelLayout& rl = rels_[r];
                out_state->resize(rl.num_bits);
                for (uint32_t b = 0; b < rl.num_bits; ++b) {
                    (*out_state)[b] = (sat_->value(rl.cur_sat[b]) > 0) ? 1u : 0u;
                }
            }
            sat_->release_model();
        }
        return res;
    }

    // Given `core <= full_cube` where `Init(r) /\ full_cube` is known UNSAT,
    // minimally extend `core` with literals from `full_cube \ core` until `Init(r) /\ core` is UNSAT.
    bool fix_init_disjoint(uint32_t r, Cube& core, const Cube& full_cube) {
        if (rels_[r].fact_subs.empty()) return true;
        while (true) {
            if (check_timed_out()) return false;
            sat_->assume(rels_[r].init_any_lit);
            for (BitLit l : core) sat_->assume(to_cur_sat(r, l));
            int res = sat_solve();
            if (res == SatSolver::UNSAT) return true;
            if (res == SatSolver::UNKNOWN) return false;
            // Find a literal in full_cube \ core that is falsified in this Init model.
            BitLit chosen = UINT32_MAX;
            for (BitLit l : full_cube) {
                if (std::binary_search(core.begin(), core.end(), l)) continue;
                if (sat_->value(to_cur_sat(r, l)) < 0) {
                    chosen = l;
                    break;
                }
            }
            sat_->release_model();
            if (chosen == UINT32_MAX) {
                // Defensive fallback (should not occur if Init /\ full_cube is UNSAT).
                core = full_cube;
                return false;
            }
            core.insert(std::lower_bound(core.begin(), core.end(), chosen), chosen);
        }
    }

    // Check relative inductiveness:
    //   F_level /\ (if assume_neg_cube && self-loop: ~cube) /\ T_{\to r} /\ cube'
    // `level == kInfLevel` checks relative to F_inf alone.
    // On UNSAT: extracts UNSAT-assumption core of `cube` into `out_core` (if non-null).
    // On SAT: extracts reduced predecessor into `out_pred` (if non-null).
    int check_rel_ind(uint32_t level,
                      uint32_t r,
                      const Cube& cube,
                      bool assume_neg_cube,
                      Cube* out_core,
                      Predecessor* out_pred) {
        if (rels_[r].incoming_trans.empty()) {
            if (out_core) out_core->clear();
            return SatSolver::UNSAT;
        }

        int32_t tmp_act = 0;
        int32_t direct_cur_assume = 0;
        if (assume_neg_cube && rels_[r].has_self_loop) {
            if (cube.empty()) {
                direct_cur_assume = -rels_[r].body_rel_lit;
            } else if (cube.size() == 1 && rels_.size() == 1) {
                direct_cur_assume = to_cur_sat(r, bit_lit_neg(cube[0]));
            } else {
                tmp_act = sat_->new_var();
                ++tmp_vars_since_simplify_;
                std::vector<int32_t> cl;
                cl.reserve(cube.size() + 2);
                cl.push_back(-tmp_act);
                cl.push_back(-rels_[r].body_rel_lit);
                for (BitLit l : cube) {
                    cl.push_back(to_cur_sat(r, bit_lit_neg(l)));
                }
                sat_->add_clause(cl);
            }
        }

        sat_->assume(rels_[r].trans_to_lit);
        sat_->assume(act_inf_);
        if (level != kInfLevel) {
            for (uint32_t j = level; j <= max_frame_; ++j) {
                sat_->assume(act_f_[j]);
            }
        }
        if (direct_cur_assume != 0) sat_->assume(direct_cur_assume);
        if (tmp_act != 0) sat_->assume(tmp_act);
        for (BitLit l : cube) sat_->assume(to_nxt_sat(r, l));

        int res = sat_solve();
        if (res == SatSolver::UNSAT) {
            if (out_core) {
                out_core->clear();
                out_core->reserve(cube.size());
                for (BitLit l : cube) {
                    if (sat_->failed(to_nxt_sat(r, l))) {
                        out_core->push_back(l);
                    }
                }
            }
        } else if (res == SatSolver::SAT) {
            if (out_pred) {
                uint32_t fired_ti = rels_[r].incoming_trans[0];
                for (uint32_t ti : rels_[r].incoming_trans) {
                    if (sat_->value(trans_subs_[ti].sel_lit) > 0) {
                        fired_ti = ti;
                        break;
                    }
                }
                const TransSub& ts = trans_subs_[fired_ti];
                out_pred->rel_id = ts.body_rel;
                out_pred->orig_clause_id = ts.orig_clause_id;
                out_pred->trans_sub_idx = fired_ti;
                out_pred->fired_fact_sub = -1;
                if (level == 0) {
                    for (uint32_t fi : rels_[ts.body_rel].fact_subs) {
                        if (sat_->value(fact_subs_[fi].sel_lit) > 0) {
                            out_pred->fired_fact_sub = static_cast<int32_t>(fi);
                            break;
                        }
                    }
                }
                out_pred->cube = extract_reduced_cube(
                    ts.body_rel, ts.guard_aig, &ts.head_bits, &cube, &out_pred->full_state);
            }
            sat_->release_model();
        }

        if (tmp_act != 0) {
            sat_->add_clause({-tmp_act});
            maybe_simplify_sat();
        }
        return res;
    }

    // =========================================================================
    // Frame Management, Subsumption & Clause Storage
    // =========================================================================

    // Returns the highest frame level >= `level` where `cube` is already syntactically blocked
    // (returns `kInfLevel` if blocked in F_inf, or 0 if not syntactically blocked at `level`).
    uint32_t highest_syntactically_blocked_level(uint32_t level, uint32_t r, const Cube& cube) const {
        Clause target_cl = negate_cube(cube);
        uint64_t target_sig = compute_sig(target_cl);
        for (const ClauseEntry& ce : inf_clauses_[r]) {
            if (clause_subsumes(ce.lits, ce.sig, target_cl, target_sig)) return kInfLevel;
        }
        for (uint32_t j = max_frame_; j >= level; --j) {
            for (const ClauseEntry& ce : frames_[j][r]) {
                if (clause_subsumes(ce.lits, ce.sig, target_cl, target_sig)) return j;
            }
            if (j == 0) break;
        }
        return 0;
    }

    bool is_clause_subsumed_at_or_above(uint32_t min_level,
                                        uint32_t r,
                                        const Clause& cl,
                                        uint64_t sig) const {
        for (const ClauseEntry& ce : inf_clauses_[r]) {
            if (clause_subsumes(ce.lits, ce.sig, cl, sig)) return true;
        }
        if (min_level == kInfLevel) return false;
        for (uint32_t j = min_level; j <= max_frame_; ++j) {
            for (const ClauseEntry& ce : frames_[j][r]) {
                if (clause_subsumes(ce.lits, ce.sig, cl, sig)) return true;
            }
        }
        return false;
    }

    void add_clause_to_sat(uint32_t level, uint32_t r, const Clause& cl) {
        std::vector<int32_t> sat_cl;
        sat_cl.reserve(cl.size() + 2);
        sat_cl.push_back((level == kInfLevel) ? -act_inf_ : -act_f_[level]);
        sat_cl.push_back(-rels_[r].body_rel_lit);
        for (BitLit l : cl) sat_cl.push_back(to_cur_sat(r, l));
        sat_->add_clause(sat_cl);
    }

    void add_lemma(uint32_t level, uint32_t r, const Clause& cl, bool bump_activity = true) {
        const uint64_t sig = compute_sig(cl);
        if (is_clause_subsumed_at_or_above(level, r, cl, sig)) return;

        // Remove strictly weaker clauses at or below `level`.
        const uint32_t sweep_hi = (level == kInfLevel) ? max_frame_ : level;
        for (uint32_t j = 1; j <= sweep_hi; ++j) {
            auto& bucket = frames_[j][r];
            bucket.erase(
                std::remove_if(bucket.begin(), bucket.end(),
                               [&](const ClauseEntry& ce) {
                                   return clause_subsumes(cl, sig, ce.lits, ce.sig);
                               }),
                bucket.end());
        }
        if (level == kInfLevel) {
            auto& ib = inf_clauses_[r];
            ib.erase(
                std::remove_if(ib.begin(), ib.end(),
                               [&](const ClauseEntry& ce) {
                                   return clause_subsumes(cl, sig, ce.lits, ce.sig);
                               }),
                ib.end());
            ib.push_back({cl, sig});
        } else {
            frames_[level][r].push_back({cl, sig});
        }

        add_clause_to_sat(level, r, cl);
        ++lemmas_learned_;

        if (bump_activity) {
            auto& act = rels_[r].bit_activity;
            for (BitLit l : cl) {
                uint32_t b = bit_lit_var(l);
                if (b < act.size() && act[b] < UINT32_MAX) ++act[b];
            }
        }
    }

    // =========================================================================
    // Inductive Generalization: MIC + CTG + Down
    // =========================================================================

    // Push a blocked cube `cube` (already Init-disjoint and blocked at `base_level`) as high
    // as possible up to `max_frame_` (and optionally `kInfLevel`).
    uint32_t push_blocked_cube(uint32_t base_level, uint32_t r, Cube& cube) {
        uint32_t lvl = base_level;
        while (lvl < max_frame_) {
            if (check_timed_out()) return lvl;
            Cube core;
            int res = check_rel_ind(lvl, r, cube, /*assume_neg_cube=*/true, &core, nullptr);
            if (res == SatSolver::UNSAT) {
                if (fix_init_disjoint(r, core, cube)) {
                    cube = std::move(core);
                }
                ++lvl;
            } else {
                break;
            }
        }
        if (lvl == max_frame_ && !check_timed_out()) {
            Cube core;
            int res = check_rel_ind(kInfLevel, r, cube, /*assume_neg_cube=*/true, &core, nullptr);
            if (res == SatSolver::UNSAT) {
                if (fix_init_disjoint(r, core, cube)) {
                    cube = std::move(core);
                }
                return kInfLevel;
            }
        }
        return lvl;
    }

    // Try to show `trial` is inductive relative to `F_level` (possibly blocking CTGs or joining).
    bool down_ctg(uint32_t level, uint32_t r, Cube& trial, uint32_t depth) {
        uint32_t ctg_count = 0;
        while (true) {
            if (check_timed_out()) return false;
            Cube core;
            Predecessor pred;
            int res = check_rel_ind(level, r, trial, /*assume_neg_cube=*/true, &core, &pred);
            if (res == SatSolver::UNKNOWN) return false;
            if (res == SatSolver::UNSAT) {
                if (!fix_init_disjoint(r, core, trial)) return false;
                trial = std::move(core);
                return true;
            }

            // SAT: we got a counterexample-to-generalization `pred` at `level`.
            bool tried_ctg = false;
            if (cfg_.use_ctg && depth < cfg_.max_ctg_depth &&
                ctg_count < cfg_.max_ctgs && level > 0) {
                int init_r = check_init_intersects(pred.rel_id, pred.cube);
                if (init_r == SatSolver::UNSAT) {
                    Cube ctg_core;
                    int ctg_res = check_rel_ind(
                        level - 1, pred.rel_id, pred.cube, /*assume_neg_cube=*/true,
                        &ctg_core, nullptr);
                    if (ctg_res == SatSolver::UNSAT) {
                        if (fix_init_disjoint(pred.rel_id, ctg_core, pred.cube)) {
                            generalize_mic(level - 1, pred.rel_id, ctg_core, depth + 1);
                            uint32_t ctg_lvl = push_blocked_cube(level, pred.rel_id, ctg_core);
                            add_lemma(ctg_lvl, pred.rel_id, negate_cube(ctg_core));
                            ++ctg_count;
                            tried_ctg = true;
                        }
                    }
                }
            }
            if (tried_ctg) continue;

            // Standard `down` join (only applicable for self-loop predecessor on the same relation):
            // Intersect `trial` with `pred.full_state` so `pred` is no longer a model of `~trial`.
            if (pred.rel_id != r || pred.full_state.size() != rels_[r].num_bits) {
                return false;
            }
            Cube joined;
            joined.reserve(trial.size());
            for (BitLit l : trial) {
                uint8_t bit_val = pred.full_state[bit_lit_var(l)];
                bool holds = bit_lit_is_neg(l) ? (bit_val == 0u) : (bit_val == 1u);
                if (holds) joined.push_back(l);
            }
            if (joined.size() >= trial.size()) {
                return false; // No progress
            }
            if (check_init_intersects(r, joined) != SatSolver::UNSAT) {
                return false;
            }
            trial = std::move(joined);
        }
    }

    // Minimal Inductive Clause (MIC) generalization at frame `level` (`F_level /\ ~cube /\ T => ~cube'`).
    void generalize_mic(uint32_t level, uint32_t r, Cube& cube, uint32_t depth) {
        if (cube.size() <= 1 || check_timed_out()) return;

        // Order candidate literals to try dropping: ascending bit activity (drop noise bits first).
        std::vector<BitLit> order = cube;
        const auto& act = rels_[r].bit_activity;
        std::sort(order.begin(), order.end(), [&](BitLit a, BitLit b) {
            uint32_t aa = act[bit_lit_var(a)];
            uint32_t ab = act[bit_lit_var(b)];
            if (aa != ab) return aa < ab;
            return a > b;
        });

        uint32_t consecutive_fails = 0;
        const uint32_t fail_cap = (depth > 0 && cfg_.max_mic_attempts > 0)
                                      ? cfg_.max_mic_attempts
                                      : (cube.size() > 32 && cfg_.max_mic_attempts > 0
                                             ? cfg_.max_mic_attempts * 2u
                                             : UINT32_MAX);

        for (BitLit lit : order) {
            if (check_timed_out()) return;
            if (!std::binary_search(cube.begin(), cube.end(), lit)) {
                continue; // Already dropped by an earlier UNSAT core / down step
            }
            Cube trial;
            trial.reserve(cube.size() - 1);
            for (BitLit l : cube) {
                if (l != lit) trial.push_back(l);
            }
            if (check_init_intersects(r, trial) != SatSolver::UNSAT) {
                if (++consecutive_fails >= fail_cap) break;
                continue;
            }
            if (down_ctg(level, r, trial, depth)) {
                cube = std::move(trial);
                consecutive_fails = 0;
                if (cube.empty()) break;
            } else {
                if (++consecutive_fails >= fail_cap) break;
            }
        }
    }

    // =========================================================================
    // Counterexample Replay & Ground BV/Bool Decoding
    // =========================================================================

    std::vector<Term*> decode_state_to_ground_args(uint32_t r,
                                                   const std::vector<uint8_t>& state_bits) {
        const RelLayout& rl = rels_[r];
        std::vector<Term*> args;
        args.reserve(rl.params.size());
        for (const ParamLayout& pl : rl.params) {
            if (pl.is_bool) {
                args.push_back(state_bits[pl.bit_offset] ? th_.true_term() : th_.false_term());
            } else {
                BigInt val(0);
                for (uint32_t b = 0; b < pl.width; ++b) {
                    if (state_bits[pl.bit_offset + b]) {
                        mpz_setbit(val.raw(), b);
                    }
                }
                args.push_back(th_.bitvec_const(val, pl.width));
            }
        }
        return args;
    }

    bool build_counterexample(uint32_t fact_sub_idx,
                              uint32_t start_rel,
                              const Cube& start_cube,
                              const std::vector<uint32_t>& trans_sub_chain,
                              const std::vector<Cube>& post_cubes,
                              uint32_t query_sub_idx,
                              ChcCounterexample& out_cex,
                              std::string& out_error) {
        const size_t steps = trans_sub_chain.size();
        assert(post_cubes.size() == steps);

        // Step 0: solve exact initial state from fact_sub_idx /\ start_cube.
        std::vector<std::vector<uint8_t>> trace_states;
        std::vector<uint32_t> trace_rels;
        trace_states.reserve(steps + 1);
        trace_rels.reserve(steps + 1);

        {
            const FactSub& fs = fact_subs_[fact_sub_idx];
            sat_->assume(fs.sel_lit);
            for (BitLit l : start_cube) sat_->assume(to_cur_sat(start_rel, l));
            int r = sat_solve();
            if (r != SatSolver::SAT) {
                out_error = "cex-replay-init-failed";
                return false;
            }
            const RelLayout& rl = rels_[start_rel];
            std::vector<uint8_t> s0(rl.num_bits, 0);
            for (uint32_t b = 0; b < rl.num_bits; ++b) {
                s0[b] = (sat_->value(rl.cur_sat[b]) > 0) ? 1u : 0u;
            }
            sat_->release_model();
            trace_states.push_back(std::move(s0));
            trace_rels.push_back(start_rel);
        }

        // Steps 1..steps: replay each transition concretely from trace_states[t] into post_cubes[t].
        for (size_t t = 0; t < steps; ++t) {
            const TransSub& ts = trans_subs_[trans_sub_chain[t]];
            const RelLayout& brl = rels_[ts.body_rel];
            const RelLayout& hrl = rels_[ts.head_rel];
            sat_->assume(ts.sel_lit);
            for (uint32_t b = 0; b < brl.num_bits; ++b) {
                sat_->assume(trace_states[t][b] ? brl.cur_sat[b] : -brl.cur_sat[b]);
            }
            for (BitLit l : post_cubes[t]) {
                sat_->assume(to_nxt_sat(ts.head_rel, l));
            }
            int r = sat_solve();
            if (r != SatSolver::SAT) {
                out_error = "cex-replay-step-failed";
                return false;
            }
            std::vector<uint8_t> sn(hrl.num_bits, 0);
            for (uint32_t b = 0; b < hrl.num_bits; ++b) {
                sn[b] = (sat_->value(hrl.nxt_sat[b]) > 0) ? 1u : 0u;
            }
            sat_->release_model();
            trace_states.push_back(std::move(sn));
            trace_rels.push_back(ts.head_rel);
        }

        // Construct ChcCounterexample DAG (linear chain: fact -> trans_0 -> ... -> trans_{d-1} -> query).
        ChcCounterexample cex;
        cex.nodes.reserve(steps + 2);

        CexNode fact_node;
        fact_node.id = 0;
        fact_node.clause_id = fact_subs_[fact_sub_idx].orig_clause_id;
        fact_node.head_instance = RelApp{
            trace_rels[0], decode_state_to_ground_args(trace_rels[0], trace_states[0])};
        cex.nodes.push_back(std::move(fact_node));

        for (size_t t = 0; t < steps; ++t) {
            CexNode tn;
            tn.id = static_cast<uint32_t>(t + 1);
            tn.clause_id = trans_subs_[trans_sub_chain[t]].orig_clause_id;
            tn.children.push_back(static_cast<uint32_t>(t));
            tn.head_instance = RelApp{
                trace_rels[t + 1],
                decode_state_to_ground_args(trace_rels[t + 1], trace_states[t + 1])};
            cex.nodes.push_back(std::move(tn));
        }

        CexNode qnode;
        qnode.id = static_cast<uint32_t>(steps + 1);
        qnode.clause_id = query_subs_[query_sub_idx].orig_clause_id;
        qnode.children.push_back(static_cast<uint32_t>(steps));
        cex.nodes.push_back(std::move(qnode));

        cex.root = static_cast<uint32_t>(steps + 1);
        cex.valid = true;

        if (cfg_.verify_result) {
            std::string verr;
            if (!ChcVerifier::verify_counterexample(
                    prob_, cex, verr, timeout_, cfg_.sat_solver)) {
                out_error = "cex-verify-failed: " + verr;
                return false;
            }
        }
        out_cex = std::move(cex);
        return true;
    }

    // Build CEX chain starting from a fact + optional first transition into `pob_idx`.
    bool finish_cex_from_pob(uint32_t fact_sub_idx,
                             uint32_t start_rel,
                             const Cube& start_cube,
                             int32_t first_trans_sub,
                             int32_t first_pob_idx,
                             BitIc3Result& res) {
        std::vector<uint32_t> trans_chain;
        std::vector<Cube> post_cubes;
        if (first_trans_sub >= 0) {
            trans_chain.push_back(static_cast<uint32_t>(first_trans_sub));
            post_cubes.push_back(pobs_[static_cast<size_t>(first_pob_idx)].cube);
        }
        int32_t cur = first_pob_idx;
        uint32_t query_sub_idx = 0;
        while (cur >= 0) {
            const PobNode& pn = pobs_[static_cast<size_t>(cur)];
            if (pn.succ_pob < 0) {
                query_sub_idx = pn.via_sub_idx;
                break;
            }
            trans_chain.push_back(pn.via_sub_idx);
            post_cubes.push_back(pobs_[static_cast<size_t>(pn.succ_pob)].cube);
            cur = pn.succ_pob;
        }

        std::string err;
        if (!build_counterexample(fact_sub_idx, start_rel, start_cube,
                                  trans_chain, post_cubes, query_sub_idx,
                                  res.cex, err)) {
            res.status = LBool::UNKNOWN;
            res.reason_unknown = err;
            return false;
        }
        res.status = LBool::UNSAT;
        return true;
    }

    // =========================================================================
    // Compact Pure BV/Bool SMT-LIB2 Invariant Reconstruction
    // =========================================================================

    Term* mk_extract_term(Term* bv_var, uint32_t hi, uint32_t lo) {
        std::string hi_s = std::to_string(hi);
        std::string lo_s = std::to_string(lo);
        std::string_view idxs[2] = {hi_s, lo_s};
        Term* args[1] = {bv_var};
        return th_.term(smtlib::EXTRACT, idxs, nullptr, args);
    }

    // Group bit constraints `(bit_idx, want_val)` on one BV parameter `x` of width `w`:
    //   - If `is_conj == true`: returns `AND_j (x[b_j] == want_j)`
    //   - If `is_conj == false`: returns `OR_j (x[b_j] == want_j) <=> NOT (AND_j (x[b_j] == !want_j))`
    Term* reconstruct_bv_param_group(TermVariable* var,
                                     uint32_t width,
                                     const std::vector<std::pair<uint32_t, bool>>& bit_reqs,
                                     bool is_conj) {
        assert(!bit_reqs.empty());
        // Single bit
        if (bit_reqs.size() == 1) {
            uint32_t b = bit_reqs[0].first;
            bool want = bit_reqs[0].second;
            Term* target_const = th_.bitvec_const(BigInt(want ? 1 : 0), 1);
            if (width == 1) {
                return th_.mk_eq(var, target_const);
            }
            return th_.mk_eq(mk_extract_term(var, b, b), target_const);
        }

        // For disjunction, invert values to build the forbidden conjunction, then wrap in `not`.
        auto eq_val = [&](bool want) -> bool { return is_conj ? want : !want; };

        // Check if bits form a contiguous slice [lo .. hi]
        uint32_t lo = bit_reqs.front().first;
        uint32_t hi = bit_reqs.back().first;
        bool contiguous = (hi - lo + 1u == static_cast<uint32_t>(bit_reqs.size()));

        Term* eq_atom = nullptr;
        if (contiguous) {
            uint32_t slice_w = hi - lo + 1u;
            BigInt pattern(0);
            for (const auto& [b, want] : bit_reqs) {
                if (eq_val(want)) {
                    mpz_setbit(pattern.raw(), b - lo);
                }
            }
            Term* rhs = th_.bitvec_const(pattern, slice_w);
            if (lo == 0 && hi + 1u == width) {
                eq_atom = th_.mk_eq(var, rhs);
            } else {
                eq_atom = th_.mk_eq(mk_extract_term(var, hi, lo), rhs);
            }
        } else {
            // Non-contiguous bits on the same BV parameter -> single bitmask atom:
            //   `(= (bvand x mask) pattern)`
            BigInt mask(0);
            BigInt pattern(0);
            for (const auto& [b, want] : bit_reqs) {
                mpz_setbit(mask.raw(), b);
                if (eq_val(want)) {
                    mpz_setbit(pattern.raw(), b);
                }
            }
            Term* and_args[2] = {var, th_.bitvec_const(mask, width)};
            Term* masked = th_.term(smtlib::BVAND, and_args);
            eq_atom = th_.mk_eq(masked, th_.bitvec_const(pattern, width));
        }

        return is_conj ? eq_atom : th_.mk_not(eq_atom);
    }

    Term* reconstruct_clause(uint32_t r, const Clause& cl) {
        if (cl.empty()) return th_.false_term();

        const RelLayout& rl = rels_[r];
        const auto& params = prob_.rels[r].canonical_params;

        // Partition clause literals by parameter index.
        std::vector<std::vector<std::pair<uint32_t, bool>>> by_param(rl.params.size());
        auto find_param = [&](uint32_t bit) -> uint32_t {
            // Binary search over param bit offsets
            size_t lo = 0;
            size_t hi = rl.params.size();
            while (lo + 1 < hi) {
                size_t mid = lo + (hi - lo) / 2;
                if (rl.params[mid].bit_offset <= bit) lo = mid;
                else hi = mid;
            }
            return static_cast<uint32_t>(lo);
        };

        for (BitLit l : cl) {
            uint32_t b = bit_lit_var(l);
            uint32_t p = find_param(b);
            uint32_t local_bit = b - rl.params[p].bit_offset;
            bool want = !bit_lit_is_neg(l);
            by_param[p].emplace_back(local_bit, want);
        }

        std::vector<Term*> disj;
        for (size_t p = 0; p < rl.params.size(); ++p) {
            if (by_param[p].empty()) continue;
            const ParamLayout& pl = rl.params[p];
            TermVariable* var = params[p];
            if (pl.is_bool) {
                bool want = by_param[p][0].second;
                disj.push_back(want ? static_cast<Term*>(var) : th_.mk_not(var));
            } else {
                auto& reqs = by_param[p];
                std::sort(reqs.begin(), reqs.end());
                disj.push_back(reconstruct_bv_param_group(var, pl.width, reqs, /*is_conj=*/false));
            }
        }
        return mk_disj(th_, disj);
    }

    Term* reconstruct_rel_invariant(uint32_t r, const std::vector<Clause>& clauses) {
        if (clauses.empty()) return th_.true_term();
        for (const Clause& cl : clauses) {
            if (cl.empty()) return th_.false_term();
        }

        const RelLayout& rl = rels_[r];
        const auto& params = prob_.rels[r].canonical_params;

        auto find_param = [&](uint32_t bit) -> uint32_t {
            size_t lo = 0;
            size_t hi = rl.params.size();
            while (lo + 1 < hi) {
                size_t mid = lo + (hi - lo) / 2;
                if (rl.params[mid].bit_offset <= bit) lo = mid;
                else hi = mid;
            }
            return static_cast<uint32_t>(lo);
        };

        // Merge unit clauses per parameter into compact equalities/extracts/bitmasks.
        std::vector<std::vector<std::pair<uint32_t, bool>>> unit_by_param(rl.params.size());
        std::vector<Term*> conj;
        conj.reserve(clauses.size());

        for (const Clause& cl : clauses) {
            if (cl.size() == 1) {
                BitLit l = cl[0];
                uint32_t b = bit_lit_var(l);
                uint32_t p = find_param(b);
                uint32_t local_bit = b - rl.params[p].bit_offset;
                bool want = !bit_lit_is_neg(l);
                unit_by_param[p].emplace_back(local_bit, want);
            } else {
                conj.push_back(reconstruct_clause(r, cl));
            }
        }

        for (size_t p = 0; p < rl.params.size(); ++p) {
            auto& reqs = unit_by_param[p];
            if (reqs.empty()) continue;
            std::sort(reqs.begin(), reqs.end());
            // Check for contradictory unit clauses (safety guard)
            for (size_t i = 0; i + 1 < reqs.size(); ++i) {
                if (reqs[i].first == reqs[i + 1].first && reqs[i].second != reqs[i + 1].second) {
                    return th_.false_term();
                }
            }
            reqs.erase(std::unique(reqs.begin(), reqs.end()), reqs.end());

            const ParamLayout& pl = rl.params[p];
            TermVariable* var = params[p];
            if (pl.is_bool) {
                conj.push_back(reqs[0].second ? static_cast<Term*>(var) : th_.mk_not(var));
            } else {
                conj.push_back(reconstruct_bv_param_group(var, pl.width, reqs, /*is_conj=*/true));
            }
        }

        return mk_conj(th_, conj);
    }

    bool build_solution_from_fixedpoint(uint32_t fp_level, BitIc3Result& res) {
        ChcSolution sol;
        for (size_t r = 0; r < rels_.size(); ++r) {
            std::vector<Clause> inv_clauses;
            for (const ClauseEntry& ce : inf_clauses_[r]) {
                inv_clauses.push_back(ce.lits);
            }
            for (uint32_t j = fp_level + 1; j <= max_frame_; ++j) {
                for (const ClauseEntry& ce : frames_[j][r]) {
                    inv_clauses.push_back(ce.lits);
                }
            }
            Term* body = reconstruct_rel_invariant(static_cast<uint32_t>(r), inv_clauses);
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

    // =========================================================================
    // Bit-Level Houdini: Reachability + Exact Unit-Bit Invariant Fixedpoint -> F_inf
    // =========================================================================

    // Discovers all provably unreachable relations and all globally inductive 1-literal
    // state-bit invariants via exact 2-bit-domain fixedpoint over (Init, Trans),
    // committing them to F_inf. Returns true if F_inf alone already proves safety!
    bool run_unit_houdini(BitIc3Result& res) {
        if (!cfg_.use_unit_houdini || rels_.empty() || total_state_bits_ > 2048) {
            return false;
        }

        const size_t nrels = rels_.size();
        constexpr uint32_t kMaxHoudiniSatCalls = 320;
        uint32_t h_calls = 0;

        // domain[r][b]: 0 = unreached, 1 = may_be_0, 2 = may_be_1, 3 = may_be_0_or_1
        std::vector<bool> reachable(nrels, false);
        std::vector<std::vector<uint8_t>> domain(nrels);
        for (size_t r = 0; r < nrels; ++r) {
            domain[r].assign(rels_[r].num_bits, 0u);
        }

        // Phase 1: Exact bit-level Init backbone for each relation.
        for (size_t r = 0; r < nrels; ++r) {
            const RelLayout& rl = rels_[r];
            if (rl.fact_subs.empty()) continue;
            if (check_timed_out() || ++h_calls > kMaxHoudiniSatCalls) return false;

            sat_->assume(rl.init_any_lit);
            int sr = sat_solve();
            if (sr == SatSolver::UNKNOWN) return false;
            if (sr == SatSolver::UNSAT) continue;

            reachable[r] = true;
            for (uint32_t b = 0; b < rl.num_bits; ++b) {
                domain[r][b] |= (sat_->value(rl.cur_sat[b]) > 0) ? 2u : 1u;
            }
            sat_->release_model();

            while (true) {
                std::vector<int32_t> flip_lits;
                for (uint32_t b = 0; b < rl.num_bits; ++b) {
                    if (domain[r][b] == 1u) flip_lits.push_back(rl.cur_sat[b]);
                    else if (domain[r][b] == 2u) flip_lits.push_back(-rl.cur_sat[b]);
                }
                if (flip_lits.empty()) break;
                if (check_timed_out() || ++h_calls > kMaxHoudiniSatCalls) return false;

                int32_t tmp = sat_->new_var();
                ++tmp_vars_since_simplify_;
                flip_lits.push_back(-tmp);
                sat_->add_clause(flip_lits);
                sat_->assume(rl.init_any_lit);
                sat_->assume(tmp);
                int r2 = sat_solve();
                if (r2 == SatSolver::SAT) {
                    for (uint32_t b = 0; b < rl.num_bits; ++b) {
                        domain[r][b] |= (sat_->value(rl.cur_sat[b]) > 0) ? 2u : 1u;
                    }
                    sat_->release_model();
                    sat_->add_clause({-tmp});
                } else {
                    sat_->add_clause({-tmp});
                    if (r2 == SatSolver::UNKNOWN) return false;
                    break;
                }
            }
        }

        // Precompute distinct body relations feeding each target relation `h`.
        std::vector<std::vector<uint32_t>> incoming_body_rels(nrels);
        for (size_t h = 0; h < nrels; ++h) {
            auto& srcs = incoming_body_rels[h];
            for (uint32_t ti : rels_[h].incoming_trans) {
                srcs.push_back(trans_subs_[ti].body_rel);
            }
            std::sort(srcs.begin(), srcs.end());
            srcs.erase(std::unique(srcs.begin(), srcs.end()), srcs.end());
        }

        // Phase 2: Monotone transition greatest fixedpoint.
        bool changed = true;
        while (changed) {
            changed = false;
            for (size_t h = 0; h < nrels; ++h) {
                const RelLayout& hrl = rels_[h];
                if (hrl.incoming_trans.empty()) continue;

                // Quick skip: if all incoming body relations are currently unreachable, skip!
                bool any_src_reach = false;
                for (uint32_t src : incoming_body_rels[h]) {
                    if (reachable[src]) {
                        any_src_reach = true;
                        break;
                    }
                }
                if (!any_src_reach) continue;

                std::vector<int32_t> flip_lits;
                if (reachable[h]) {
                    for (uint32_t b = 0; b < hrl.num_bits; ++b) {
                        if (domain[h][b] == 1u) flip_lits.push_back(hrl.nxt_sat[b]);
                        else if (domain[h][b] == 2u) flip_lits.push_back(-hrl.nxt_sat[b]);
                    }
                    if (flip_lits.empty()) continue; // Nothing fixed left in h
                }

                if (check_timed_out() || ++h_calls > kMaxHoudiniSatCalls) return false;

                int32_t h_act = 0;
                const bool single_src = (incoming_body_rels[h].size() == 1);
                if (single_src) {
                    // Direct assumption fast-path: zero dead body clauses!
                    uint32_t src = incoming_body_rels[h][0];
                    const RelLayout& srl = rels_[src];
                    for (uint32_t b = 0; b < srl.num_bits; ++b) {
                        if (domain[src][b] == 1u) sat_->assume(-srl.cur_sat[b]);
                        else if (domain[src][b] == 2u) sat_->assume(srl.cur_sat[b]);
                    }
                    if (reachable[h]) {
                        h_act = sat_->new_var();
                        ++tmp_vars_since_simplify_;
                        flip_lits.push_back(-h_act);
                        sat_->add_clause(flip_lits);
                        sat_->assume(h_act);
                    }
                } else {
                    h_act = sat_->new_var();
                    ++tmp_vars_since_simplify_;
                    for (uint32_t src : incoming_body_rels[h]) {
                        const RelLayout& srl = rels_[src];
                        if (!reachable[src]) {
                            sat_->add_clause({-h_act, -srl.body_rel_lit});
                        } else {
                            for (uint32_t b = 0; b < srl.num_bits; ++b) {
                                if (domain[src][b] == 1u) {
                                    sat_->add_clause({-h_act, -srl.body_rel_lit, -srl.cur_sat[b]});
                                } else if (domain[src][b] == 2u) {
                                    sat_->add_clause({-h_act, -srl.body_rel_lit, srl.cur_sat[b]});
                                }
                            }
                        }
                    }
                    if (reachable[h]) {
                        flip_lits.push_back(-h_act);
                        sat_->add_clause(flip_lits);
                    }
                    sat_->assume(h_act);
                }

                sat_->assume(hrl.trans_to_lit);
                int sr = sat_solve();
                if (sr == SatSolver::SAT) {
                    if (!reachable[h]) {
                        reachable[h] = true;
                        changed = true;
                        for (uint32_t b = 0; b < hrl.num_bits; ++b) {
                            domain[h][b] |= (sat_->value(hrl.nxt_sat[b]) > 0) ? 2u : 1u;
                        }
                    } else {
                        for (uint32_t b = 0; b < hrl.num_bits; ++b) {
                            uint8_t flag = (sat_->value(hrl.nxt_sat[b]) > 0) ? 2u : 1u;
                            if ((domain[h][b] & flag) == 0u) {
                                domain[h][b] |= flag;
                                changed = true;
                            }
                        }
                    }
                    sat_->release_model();
                }
                if (h_act != 0) sat_->add_clause({-h_act});
                if (sr == SatSolver::UNKNOWN) return false;
            }
        }

        // Phase 3: Genuine fixedpoint reached! Commit all proven unreachable relations
        // and invariant bits permanently into F_inf!
        bool added_any = false;
        for (size_t r = 0; r < nrels; ++r) {
            const uint32_t rid = static_cast<uint32_t>(r);
            if (!reachable[r]) {
                add_lemma(kInfLevel, rid, Clause{}, /*bump_activity=*/false);
                added_any = true;
            } else {
                for (uint32_t b = 0; b < rels_[r].num_bits; ++b) {
                    if (domain[r][b] == 1u) {
                        add_lemma(kInfLevel, rid, Clause{mk_bit_lit(b, true)}, /*bump_activity=*/false);
                        added_any = true;
                    } else if (domain[r][b] == 2u) {
                        add_lemma(kInfLevel, rid, Clause{mk_bit_lit(b, false)}, /*bump_activity=*/false);
                        added_any = true;
                    }
                }
            }
        }
        maybe_simplify_sat();

        // Check if F_inf alone already blocks all Bad queries!
        if (added_any && !check_timed_out()) {
            sat_->assume(bad_any_lit_);
            sat_->assume(act_inf_);
            int bres = sat_solve();
            if (bres == SatSolver::UNSAT) {
                build_solution_from_fixedpoint(max_frame_, res);
                return true;
            }
            if (bres == SatSolver::SAT) {
                sat_->release_model();
            }
        }
        return false;
    }

    // =========================================================================
    // Main IC3 / PDR Loop
    // =========================================================================

    void run_ic3(BitIc3Result& res) {
        // 0. Pre-seed F_inf with exact bit-level Houdini unit invariants & reachability!
        if (run_unit_houdini(res)) {
            return;
        }
        if (check_timed_out()) {
            res.status = LBool::UNKNOWN;
            res.reason_unknown = timeout_reason();
            return;
        }

        // 1. Check 0-step safety: F_0 /\ Bad
        {
            sat_->assume(bad_any_lit_);
            sat_->assume(act_f_[0]);
            sat_->assume(act_inf_);
            int r = sat_solve();
            if (r == SatSolver::UNKNOWN) {
                res.status = LBool::UNKNOWN;
                res.reason_unknown = timeout_reason();
                return;
            }
            if (r == SatSolver::SAT) {
                uint32_t fired_qi = 0;
                for (size_t qi = 0; qi < query_subs_.size(); ++qi) {
                    if (sat_->value(query_subs_[qi].sel_lit) > 0) {
                        fired_qi = static_cast<uint32_t>(qi);
                        break;
                    }
                }
                const QuerySub& qs = query_subs_[fired_qi];
                uint32_t fired_fi = rels_[qs.body_rel].fact_subs[0];
                for (uint32_t fi : rels_[qs.body_rel].fact_subs) {
                    if (sat_->value(fact_subs_[fi].sel_lit) > 0) {
                        fired_fi = fi;
                        break;
                    }
                }
                Cube bad_cube = extract_reduced_cube(qs.body_rel, qs.guard_aig, nullptr, nullptr, nullptr);
                sat_->release_model();
                std::string err;
                if (!build_counterexample(fired_fi, qs.body_rel, bad_cube, {}, {}, fired_qi,
                                          res.cex, err)) {
                    res.status = LBool::UNKNOWN;
                    res.reason_unknown = err;
                    return;
                }
                res.status = LBool::UNSAT;
                return;
            }
        }

        // Allocate frame 1.
        act_f_.push_back(sat_->new_var());
        frames_.emplace_back(rels_.size());
        max_frame_ = 1;

        uint32_t pobs_processed = 0;
        uint32_t next_prio = 0;

        // 2. Main frontier loop: k = 1 .. cfg_.max_level
        for (uint32_t k = 1; k <= cfg_.max_level; ++k) {
            if (check_timed_out()) {
                res.status = LBool::UNKNOWN;
                res.reason_unknown = timeout_reason();
                return;
            }

            // Phase A: Strengthen F_k until F_k /\ Bad is UNSAT.
            while (true) {
                if (check_timed_out()) {
                    res.status = LBool::UNKNOWN;
                    res.reason_unknown = timeout_reason();
                    return;
                }
                if (pobs_processed >= cfg_.max_pobs) {
                    res.status = LBool::UNKNOWN;
                    res.reason_unknown = "pob-limit";
                    return;
                }

                // Query F_k /\ Bad (max_frame_ == k, so F_k = frames_[k] /\ F_inf).
                sat_->assume(bad_any_lit_);
                sat_->assume(act_f_[k]);
                sat_->assume(act_inf_);
                int qres = sat_solve();
                if (qres == SatSolver::UNKNOWN) {
                    res.status = LBool::UNKNOWN;
                    res.reason_unknown = timeout_reason();
                    return;
                }
                if (qres == SatSolver::UNSAT) {
                    break; // Frontier F_k is now safe!
                }

                // SAT: extract shrunk bad cube and seed the POB priority queue.
                uint32_t fired_qi = 0;
                for (size_t qi = 0; qi < query_subs_.size(); ++qi) {
                    if (sat_->value(query_subs_[qi].sel_lit) > 0) {
                        fired_qi = static_cast<uint32_t>(qi);
                        break;
                    }
                }
                const QuerySub& qs = query_subs_[fired_qi];
                Cube bad_cube = extract_reduced_cube(qs.body_rel, qs.guard_aig, nullptr, nullptr, nullptr);
                sat_->release_model();

                pobs_.clear();
                std::priority_queue<PobQueueItem, std::vector<PobQueueItem>, std::greater<PobQueueItem>> pq;

                PobNode root;
                root.level = k;
                root.rel_id = qs.body_rel;
                root.cube = std::move(bad_cube);
                root.prio = next_prio++;
                root.succ_pob = -1;
                root.via_clause_id = qs.orig_clause_id;
                root.via_sub_idx = fired_qi;
                pobs_.push_back(std::move(root));
                pq.push({k, static_cast<uint32_t>(pobs_[0].cube.size()), pobs_[0].prio, 0});

                while (!pq.empty()) {
                    if (check_timed_out()) {
                        res.status = LBool::UNKNOWN;
                        res.reason_unknown = timeout_reason();
                        return;
                    }
                    if (++pobs_processed > cfg_.max_pobs) {
                        res.status = LBool::UNKNOWN;
                        res.reason_unknown = "pob-limit";
                        return;
                    }

                    PobQueueItem top = pq.top();
                    pq.pop();
                    const uint32_t cur_idx = top.pob_idx;
                    const uint32_t lvl = top.level;
                    const uint32_t r = pobs_[cur_idx].rel_id;
                    const Cube c = pobs_[cur_idx].cube;

                    if (uint32_t blk_lvl = highest_syntactically_blocked_level(lvl, r, c);
                        blk_lvl > 0) {
                        if (blk_lvl != kInfLevel && blk_lvl < k) {
                            pq.push({blk_lvl + 1, static_cast<uint32_t>(c.size()),
                                     next_prio++, cur_idx});
                        }
                        continue;
                    }

                    // Safety check: does `c` already intersect Init(r)?
                    {
                        int32_t fired_fi = -1;
                        int ires = check_init_intersects(r, c, &fired_fi);
                        if (ires == SatSolver::UNKNOWN) {
                            res.status = LBool::UNKNOWN;
                            res.reason_unknown = timeout_reason();
                            return;
                        }
                        if (ires == SatSolver::SAT && fired_fi >= 0) {
                            finish_cex_from_pob(static_cast<uint32_t>(fired_fi), r, c,
                                                -1, static_cast<int32_t>(cur_idx), res);
                            return;
                        }
                    }

                    assert(lvl >= 1);
                    Cube core;
                    Predecessor pred;
                    int rres = check_rel_ind(lvl - 1, r, c, /*assume_neg_cube=*/true, &core, &pred);
                    if (rres == SatSolver::UNKNOWN) {
                        res.status = LBool::UNKNOWN;
                        res.reason_unknown = timeout_reason();
                        return;
                    }
                    if (rres == SatSolver::UNSAT) {
                        // Blocked relative to F_{lvl - 1}! Generalize with MIC + CTG and push high.
                        if (!fix_init_disjoint(r, core, c)) {
                            if (check_timed_out()) {
                                res.status = LBool::UNKNOWN;
                                res.reason_unknown = timeout_reason();
                                return;
                            }
                            core = c;
                        }
                        generalize_mic(lvl - 1, r, core, /*depth=*/0);
                        if (check_timed_out()) {
                            res.status = LBool::UNKNOWN;
                            res.reason_unknown = timeout_reason();
                            return;
                        }
                        uint32_t push_lvl = push_blocked_cube(lvl, r, core);
                        add_lemma(push_lvl, r, negate_cube(core));

                        if (push_lvl != kInfLevel && push_lvl < k) {
                            pq.push({push_lvl + 1, static_cast<uint32_t>(c.size()),
                                     next_prio++, cur_idx});
                        }
                    } else {
                        // SAT: predecessor exists at lvl - 1!
                        if (lvl == 1) {
                            // F_0 == Init, so pred.fired_fact_sub is a genuine initial state!
                            int32_t fired_fi = pred.fired_fact_sub;
                            if (fired_fi < 0) {
                                int ires = check_init_intersects(pred.rel_id, pred.cube, &fired_fi);
                                if (ires != SatSolver::SAT || fired_fi < 0) {
                                    res.status = LBool::UNKNOWN;
                                    res.reason_unknown = "init-fact-not-found";
                                    return;
                                }
                            }
                            finish_cex_from_pob(static_cast<uint32_t>(fired_fi),
                                                pred.rel_id, pred.cube,
                                                static_cast<int32_t>(pred.trans_sub_idx),
                                                static_cast<int32_t>(cur_idx), res);
                            return;
                        }

                        // Early check if predecessor already hits Init -> shorter real CEX!
                        int32_t early_fi = -1;
                        int eires = check_init_intersects(pred.rel_id, pred.cube, &early_fi);
                        if (eires == SatSolver::UNKNOWN) {
                            res.status = LBool::UNKNOWN;
                            res.reason_unknown = timeout_reason();
                            return;
                        }
                        if (eires == SatSolver::SAT && early_fi >= 0) {
                            finish_cex_from_pob(static_cast<uint32_t>(early_fi),
                                                pred.rel_id, pred.cube,
                                                static_cast<int32_t>(pred.trans_sub_idx),
                                                static_cast<int32_t>(cur_idx), res);
                            return;
                        }

                        // Push predecessor POB at lvl - 1, and re-push current POB at lvl.
                        uint32_t pred_idx = static_cast<uint32_t>(pobs_.size());
                        PobNode pn;
                        pn.level = lvl - 1;
                        pn.rel_id = pred.rel_id;
                        pn.cube = std::move(pred.cube);
                        pn.prio = next_prio++;
                        pn.succ_pob = static_cast<int32_t>(cur_idx);
                        pn.via_clause_id = pred.orig_clause_id;
                        pn.via_sub_idx = pred.trans_sub_idx;
                        pobs_.push_back(std::move(pn));

                        pq.push({lvl - 1, static_cast<uint32_t>(pobs_[pred_idx].cube.size()),
                                 pobs_[pred_idx].prio, pred_idx});
                        pq.push({lvl, static_cast<uint32_t>(c.size()), next_prio++, cur_idx});
                    }
                }
            }

            // Phase B: Advance frontier to k + 1 and propagate clauses forward.
            act_f_.push_back(sat_->new_var());
            frames_.emplace_back(rels_.size());
            max_frame_ = k + 1;

            for (uint32_t i = 1; i <= k; ++i) {
                for (size_t r = 0; r < rels_.size(); ++r) {
                    const uint32_t rid = static_cast<uint32_t>(r);
                    std::vector<ClauseEntry> cur = std::move(frames_[i][r]);
                    frames_[i][r].clear();

                    for (ClauseEntry& ce : cur) {
                        if (check_timed_out()) {
                            res.status = LBool::UNKNOWN;
                            res.reason_unknown = timeout_reason();
                            return;
                        }
                        if (is_clause_subsumed_at_or_above(i + 1, rid, ce.lits, ce.sig)) {
                            continue;
                        }
                        Cube neg_cl = negate_clause(ce.lits);
                        Cube core;
                        int pres = check_rel_ind(i, rid, neg_cl, /*assume_neg_cube=*/false,
                                                 &core, nullptr);
                        if (pres == SatSolver::UNKNOWN) {
                            res.status = LBool::UNKNOWN;
                            res.reason_unknown = timeout_reason();
                            return;
                        }
                        if (pres == SatSolver::UNSAT) {
                            if (!fix_init_disjoint(rid, core, neg_cl)) {
                                core = std::move(neg_cl);
                            }
                            Clause pushed = negate_cube(core);
                            add_lemma(i + 1, rid, pushed, /*bump_activity=*/false);
                        } else {
                            // Keep in frame i (already in SAT under act_f_[i]).
                            frames_[i][r].push_back(std::move(ce));
                        }
                    }
                }

                // Syntactic fixedpoint check: F_i == F_{i+1} iff frames_[i][r] is empty for all r!
                bool all_empty = true;
                for (size_t r = 0; r < rels_.size(); ++r) {
                    if (!frames_[i][r].empty()) {
                        all_empty = false;
                        break;
                    }
                }
                if (all_empty) {
                    build_solution_from_fixedpoint(i, res);
                    return;
                }
            }
        }

        res.status = LBool::UNKNOWN;
        res.reason_unknown = "max-level";
    }

    const ChcProblem& prob_;
    Theory& th_;
    BitIc3Config cfg_;
    const TimeoutHandler* timeout_ = nullptr;

    AigMgr aig_;
    BitBlaster bb_;
    std::unique_ptr<SatSolver> sat_;
    std::unique_ptr<AigCnfEncoder> enc_;

    std::vector<RelLayout> rels_;
    std::vector<FactSub> fact_subs_;
    std::vector<TransSub> trans_subs_;
    std::vector<QuerySub> query_subs_;

    // Maps (aig_var - 2) -> (rel_id, bit_idx) for current-state AIG inputs.
    std::vector<std::pair<uint32_t, uint32_t>> aig_node_owner_;

    // Reusable COI scratch buffers for ternary simulation.
    std::vector<uint32_t> coi_mark_;
    std::vector<uint32_t> node_to_coi_;
    uint32_t coi_gen_ = 0;

    int32_t bad_any_lit_ = 0;
    int32_t act_inf_ = 0;
    std::vector<int32_t> act_f_;
    uint32_t max_frame_ = 0;
    uint32_t total_state_bits_ = 0;

    // Delta frames: frames_[level][rel_id] for 1 <= level <= max_frame_.
    std::vector<std::vector<std::vector<ClauseEntry>>> frames_;
    std::vector<std::vector<ClauseEntry>> inf_clauses_;

    std::vector<PobNode> pobs_;

    uint32_t lemmas_learned_ = 0;
    uint64_t sat_calls_ = 0;
    uint32_t tmp_vars_since_simplify_ = 0;
    bool timed_out_ = false;
};

} // namespace

// =========================================================================
// Public Entrypoints
// =========================================================================

bool ChcBitIc3::is_applicable(const ChcProblem& prob,
                              const BitIc3Config& cfg,
                              std::string* reason) {
    if (!prob.th) {
        if (reason) *reason = "null-theory";
        return false;
    }
    if (!prob.is_linear()) {
        if (reason) *reason = "nonlinear-chc";
        return false;
    }
    for (FunctionSymbol* bg : prob.bg_funs) {
        if (bg && !bg->is_defined()) {
            if (reason) *reason = "uninterpreted-bg-fun:" + std::string(bg->name());
            return false;
        }
    }

    uint64_t total_bits = 0;
    for (const RelSym& r : prob.rels) {
        uint64_t rel_bits = 0;
        for (Sort* s : r.arg_sorts) {
            if (!is_pure_bv_bool_sort(s)) {
                if (reason) *reason = "non-bv-bool-rel-param";
                return false;
            }
            const Sort* rs = s->real_sort();
            rel_bits += rs->is_bool_sort() ? 1u : rs->bitvec_width();
        }
        if (rel_bits > cfg.max_state_bits) {
            if (reason) *reason = "max-state-bits-exceeded";
            return false;
        }
        total_bits += rel_bits;
        if (total_bits > cfg.max_total_state_bits) {
            if (reason) *reason = "max-total-state-bits-exceeded";
            return false;
        }
    }

    std::unordered_set<const Term*> visited;
    std::unordered_set<const FunctionSymbol*> visited_defs;
    for (const HornClause& c : prob.clauses) {
        if (c.constraint &&
            !validate_pure_bv_bool_term(c.constraint, visited, visited_defs, reason)) {
            return false;
        }
        for (const RelApp& b : c.body) {
            for (Term* a : b.args) {
                if (!validate_pure_bv_bool_term(a, visited, visited_defs, reason)) {
                    return false;
                }
            }
        }
        if (c.head.has_value()) {
            for (Term* a : c.head->args) {
                if (!validate_pure_bv_bool_term(a, visited, visited_defs, reason)) {
                    return false;
                }
            }
        }
    }
    return true;
}

BitIc3Result ChcBitIc3::solve(const ChcProblem& prob,
                              const BitIc3Config& cfg,
                              const TimeoutHandler* timeout) {
    BitIc3Result res;
    std::string why;
    if (!is_applicable(prob, cfg, &why)) {
        res.status = LBool::UNKNOWN;
        res.reason_unknown = "inapplicable:" + why;
        return res;
    }

    BitIc3Engine engine(prob, cfg, timeout);
    return engine.run();
}

} // namespace helix::chc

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
#include <array>
#include <cassert>
#include <charconv>
#include <chrono>
#include <cstdint>
#include <functional>
#include <limits>
#include <map>
#include <memory>
#include <queue>
#include <set>
#include <string>
#include <tuple>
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
// Shared Safe 64-Bit BV Helpers, Acyclic Subst & Term-Level Parameter COI
// =========================================================================

inline uint64_t bv_mask_u64(uint32_t w) noexcept {
    assert(w >= 1u && w <= 64u);
    return (w == 64u) ? ~uint64_t{0} : ((uint64_t{1} << w) - uint64_t{1});
}

inline uint64_t bv_sign_bit_u64(uint32_t w) noexcept {
    assert(w >= 1u && w <= 64u);
    return uint64_t{1} << (w - 1u);
}

inline bool bv_sle_u64(uint64_t a, uint64_t b, uint32_t w) noexcept {
    uint64_t s = bv_sign_bit_u64(w);
    return (a ^ s) <= (b ^ s);
}

inline uint64_t splitmix64(uint64_t& state) noexcept {
    uint64_t z = (state += 0x9e3779b97f4a7c15ULL);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}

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
// Returns live_params[rel_id][param_idx] = true iff param can affect any query or live guard.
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

// Collect BV constants (up to 64-bit) appearing in clauses, grouped by width.
std::unordered_map<uint32_t, std::vector<uint64_t>> collect_problem_bv_constants(
    const ChcProblem& prob) {
    std::unordered_map<uint32_t, std::unordered_set<uint64_t>> by_w;
    std::unordered_set<const Term*> visited;
    std::vector<const Term*> stk;

    auto push_term = [&](const Term* t) {
        if (t) stk.push_back(t);
    };
    for (const HornClause& c : prob.clauses) {
        push_term(c.constraint);
        for (const RelApp& b : c.body) {
            for (Term* a : b.args) push_term(a);
        }
        if (c.head.has_value()) {
            for (Term* a : c.head->args) push_term(a);
        }
    }

    while (!stk.empty()) {
        const Term* t = stk.back();
        stk.pop_back();
        if (!t || !visited.insert(t).second) continue;
        if (t->is_annotated()) {
            stk.push_back(t->as_annot()->subterm());
        } else if (t->is_constant() && t->as_const()->is_bitvec()) {
            const uint32_t w = t->sort()->real_sort()->bitvec_width();
            if (w >= 2 && w <= 64) {
                const BigInt& bi = t->as_const()->as_bigint();
                if (bi.signum() >= 0 && bi.fits_u64()) {
                    uint64_t v = bi.to_u64() & bv_mask_u64(w);
                    auto& s = by_w[w];
                    if (s.size() < 24) {
                        s.insert(v);
                        if (v > 0) s.insert((v - 1u) & bv_mask_u64(w));
                        if (v < bv_mask_u64(w)) s.insert((v + 1u) & bv_mask_u64(w));
                    }
                }
            }
        } else if (t->is_let()) {
            for (Term* v : t->as_let()->values()) stk.push_back(v);
            stk.push_back(t->as_let()->subterm());
        } else if (t->is_application()) {
            for (Term* p : t->as_app()->parameters()) stk.push_back(p);
        }
    }

    std::unordered_map<uint32_t, std::vector<uint64_t>> out;
    for (auto& [w, s] : by_w) {
        s.insert(0u);
        s.insert(1u);
        std::vector<uint64_t> vec(s.begin(), s.end());
        std::sort(vec.begin(), vec.end());
        if (vec.size() > 12) vec.resize(12);
        out[w] = std::move(vec);
    }
    return out;
}

enum class WordPredKind : uint8_t {
    Eq = 0,       // p1 == p2
    Ule = 1,      // bvule(p1, p2)
    Sle = 2,      // bvsle(p1, p2)
    ConstUle = 3, // bvule(p1, bound)
    ConstUge = 4, // bvule(bound, p1)
    ConstSle = 5, // bvsle(p1, bound)
    ConstSge = 6, // bvsle(bound, p1)
    AddEq = 7,    // bvadd(p1, p2) == p3
    AddSle = 8,   // bvsle(bvadd(p1, p2), p3)
    SleAdd = 9,   // bvsle(p3, bvadd(p1, p2))
};

enum class PcGuardMode : uint8_t {
    None = 0,      // unconditional pred
    ExcludePc = 1, // (~pc_cube) => pred  (i.e. pc_cube \/ pred)
    RequirePc = 2, // pc_cube => pred     (i.e. (~pc_cube) \/ pred)
};

struct WordLemma {
    WordPredKind kind = WordPredKind::Eq;
    uint32_t param1 = 0; // original parameter index
    uint32_t param2 = 0; // second original parameter index (for Eq/Ule/Sle/Add*)
    uint32_t width = 0;
    uint64_t bound = 0;  // masked w-bit constant (for Const*)
    PcGuardMode pc_mode = PcGuardMode::None;
    Cube pc_cube;
    uint32_t param3 = 0; // third original parameter index (for AddEq/AddSle/SleAdd)
};

struct PcReachDomain {
    std::vector<Cube> reachable_mode_cubes; // disjunction of reachable PC cubes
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
                res.total_state_bits = total_state_bits_;
                res.pruned_state_bits = pruned_state_bits_;
                res.aig_nodes_merged = aig_nodes_merged_;
                res.aig_nodes = aig_.num_nodes();
                res.sat_calls = sat_calls_;
                return res;
            }
        } catch (const bv::BvTimeout&) {
            res.status = LBool::UNKNOWN;
            res.reason_unknown = timeout_reason();
            res.total_state_bits = total_state_bits_;
            res.pruned_state_bits = pruned_state_bits_;
            res.aig_nodes_merged = aig_nodes_merged_;
            res.aig_nodes = aig_.num_nodes();
            res.sat_calls = sat_calls_;
            return res;
        } catch (const AigLimitExceeded&) {
            res.status = LBool::UNKNOWN;
            res.reason_unknown = "aig-limit";
            res.total_state_bits = total_state_bits_;
            res.pruned_state_bits = pruned_state_bits_;
            res.aig_nodes_merged = aig_nodes_merged_;
            res.aig_nodes = aig_.num_nodes();
            res.sat_calls = sat_calls_;
            return res;
        }

        res.total_state_bits = total_state_bits_;
        res.pruned_state_bits = pruned_state_bits_;
        res.aig_nodes_merged = aig_nodes_merged_;
        res.aig_nodes = aig_.num_nodes();

        if (res.status != LBool::UNKNOWN) {
            res.sat_calls = sat_calls_;
            return res;
        }

        try {
            run_ic3(res);
        } catch (const bv::BvTimeout&) {
            res.status = LBool::UNKNOWN;
            res.reason_unknown = timeout_reason();
        } catch (const AigLimitExceeded&) {
            res.status = LBool::UNKNOWN;
            res.reason_unknown = "aig-limit";
        }

        res.max_level_reached = max_frame_;
        res.lemmas_learned = lemmas_learned_;
        res.word_lemmas_learned = word_lemmas_learned_;
        res.sat_calls = sat_calls_;
        res.aig_nodes = aig_.num_nodes();
        return res;
    }

private:
    static constexpr uint32_t kInfLevel = std::numeric_limits<uint32_t>::max();

    struct ParamLayout {
        bool is_bool = false;
        uint32_t width = 1;
        uint32_t orig_bit_offset = 0;
    };

    struct OrigBitInfo {
        uint32_t param_idx = 0;
        uint32_t local_bit = 0;
    };

    struct BodySlotRef {
        uint32_t rel_id = 0;
        uint32_t slot = 0;
    };

    struct SlotFactEntry {
        uint32_t primary_fact_idx = 0;
        int32_t sel_lit = 0;
    };

    struct AigBitOwner {
        uint32_t rel_id = UINT32_MAX;
        uint32_t slot = 0;
        uint32_t bit_idx = 0;
    };

    struct RelLayout {
        uint32_t rel_id = 0;
        uint32_t orig_num_bits = 0;
        uint32_t num_bits = 0;
        uint32_t max_body_mult = 1;
        bool has_self_loop = false;
        bool has_sat_fact = false;
        bool reaches_query = true;
        bool fwd_reachable = true;

        std::vector<ParamLayout> params;
        std::vector<OrigBitInfo> orig_bit_info;
        std::vector<uint32_t> orig_to_live;
        std::vector<uint32_t> live_to_orig;

        // Per body slot s in [0 .. max_body_mult - 1]:
        std::vector<std::vector<AigLit>> slot_aig;
        std::vector<std::vector<int32_t>> slot_sat;
        std::vector<int32_t> slot_active_lit;
        std::vector<int32_t> slot_init_any_lit;
        std::vector<std::vector<SlotFactEntry>> slot_facts;

        // Next-state (head of transitions):
        std::vector<AigLit> nxt_aig;
        std::vector<int32_t> nxt_sat;
        std::vector<uint32_t> bit_activity;

        int32_t trans_to_lit = 0;
        std::vector<uint32_t> fact_subs;      // primary fact_subs_ indices (slot 0)
        std::vector<uint32_t> incoming_trans; // trans_subs_ indices
        std::vector<uint32_t> query_subs;     // query_subs_ indices mentioning rel_id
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
        std::vector<BodySlotRef> body_slots;
        uint32_t head_rel = 0;
        int32_t sel_lit = 0;
        AigLit guard_aig = AIG_TRUE;
        std::vector<AigLit> head_bits;
    };

    struct QuerySub {
        uint32_t orig_clause_id = 0;
        std::vector<BodySlotRef> body_slots;
        int32_t sel_lit = 0;
        AigLit guard_aig = AIG_TRUE;
    };

    struct ClauseEntry {
        Clause lits;
        uint64_t sig = 0;
    };

    struct Predecessor {
        uint32_t orig_clause_id = 0;
        uint32_t trans_sub_idx = 0;
        std::vector<uint32_t> rel_ids;
        std::vector<uint32_t> slots;
        std::vector<Cube> cubes;
        std::vector<std::vector<uint8_t>> full_states;
        std::vector<int32_t> fired_fact_subs; // primary fact_sub index per slot if level == 0
    };

    struct ReachWitness {
        uint32_t rel_id = 0;
        uint32_t orig_clause_id = 0;
        std::vector<uint8_t> state; // live state bits
        std::vector<uint32_t> child_witnesses;
    };

    struct BranchWait {
        int32_t parent_pob = -1; // -1 for root query branch
        bool is_query = false;
        bool cancelled = false;
        uint32_t sub_idx = 0;      // query_sub_idx or trans_sub_idx
        uint32_t target_level = 0; // parent_pob level (or k for root query)
        std::vector<uint32_t> child_rels;
        std::vector<Cube> child_cubes;
        std::vector<int32_t> child_witnesses; // -1 if unresolved
    };

    struct PobNode {
        uint32_t level = 0;
        uint32_t rel_id = 0;
        Cube cube;
        uint32_t prio = 0;
        int32_t parent_branch = -1; // -1 if detached
        uint32_t branch_slot = 0;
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

    int32_t to_slot_sat(uint32_t r, uint32_t s, BitLit l) const noexcept {
        int32_t v = rels_[r].slot_sat[s][bit_lit_var(l)];
        return bit_lit_is_neg(l) ? -v : v;
    }

    int32_t to_cur_sat(uint32_t r, BitLit l) const noexcept {
        return to_slot_sat(r, 0, l);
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

    void register_aig_owner(std::vector<AigBitOwner>& tbl,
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

    // Bind body arguments of one body atom to its assigned slot's raw AIG bits.
    void bind_body_args_slot(const RelApp& body_app,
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
    AigLit clone_aig_lit(AigLit root, std::unordered_map<AigLit, AigLit>& memo) {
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

    // =========================================================================
    // Upgrade 1A: Relation Reachability + Exact Bit-Level AIG COI Pruning
    // =========================================================================

    void prune_unreachable_relations() {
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

    bool prune_dead_state_bits_coi(const std::vector<AigBitOwner>& raw_owner,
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

    // =========================================================================
    // Upgrade 1B: AIG Structural Optimization + Random Sim + Bounded SAT Sweeping
    // =========================================================================

    void sweep_aigs() {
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

    // =========================================================================
    // Problem Encoding (Linear + Nonlinear Multi-Body, COI-Pruned, AIG-Swept)
    // =========================================================================

    bool finish_trivially_safe(BitIc3Result& res) {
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

    bool encode_problem(BitIc3Result& res) {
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

    // =========================================================================
    // Multi-Body Justification + 3-Valued Ternary Simulation Reduction
    // =========================================================================

    void extract_reduced_cubes_multi(const std::vector<BodySlotRef>& body_slots,
                                     AigLit guard_aig,
                                     const std::vector<AigLit>* head_bits,
                                     const Cube* target_cube,
                                     std::vector<Cube>& out_cubes,
                                     std::vector<std::vector<uint8_t>>* out_full_states) {
        const size_t m = body_slots.size();
        out_cubes.assign(m, Cube{});

        std::vector<std::vector<uint8_t>> full_states(m);
        size_t total_live_bits = 0;
        for (size_t k = 0; k < m; ++k) {
            const RelLayout& rl = rels_[body_slots[k].rel_id];
            const uint32_t s = body_slots[k].slot;
            full_states[k].resize(rl.num_bits, 0);
            for (uint32_t b = 0; b < rl.num_bits; ++b) {
                full_states[k][b] = (sat_->value(rl.slot_sat[s][b]) > 0) ? 1u : 0u;
            }
            total_live_bits += rl.num_bits;
        }
        if (out_full_states) *out_full_states = full_states;

        auto fill_full_cubes = [&]() {
            for (size_t k = 0; k < m; ++k) {
                const uint32_t nb = static_cast<uint32_t>(full_states[k].size());
                out_cubes[k].clear();
                out_cubes[k].reserve(nb);
                for (uint32_t b = 0; b < nb; ++b) {
                    out_cubes[k].push_back(mk_bit_lit(b, full_states[k][b] == 0u));
                }
            }
        };

        if (!cfg_.use_ternary_sim || total_live_bits == 0) {
            fill_full_cubes();
            return;
        }

        // 1. Collect target roots that must evaluate to 1.
        std::vector<AigLit> roots;
        if (guard_aig == AIG_FALSE) {
            fill_full_cubes();
            return;
        }
        if (guard_aig != AIG_TRUE) roots.push_back(guard_aig);
        if (head_bits && target_cube) {
            for (BitLit tl : *target_cube) {
                AigLit hb = (*head_bits)[bit_lit_var(tl)];
                AigLit req = bit_lit_is_neg(tl) ? aig_not(hb) : hb;
                if (req == AIG_FALSE) {
                    fill_full_cubes();
                    return;
                }
                if (req != AIG_TRUE) roots.push_back(req);
            }
        }
        if (roots.empty()) {
            return; // Empty cubes: holds unconditionally for all states of all body slots!
        }

        // Map (rel_id, slot) -> body index k in [0 .. m-1] for O(1) lookup.
        auto find_body_pos = [&](uint32_t r, uint32_t s) -> int32_t {
            for (size_t k = 0; k < m; ++k) {
                if (body_slots[k].rel_id == r && body_slots[k].slot == s) {
                    return static_cast<int32_t>(k);
                }
            }
            return -1;
        };

        // 2. Collect Cone-of-Influence (COI) in topological order.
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
            if (coi_mark_[idx] != gen) stk.push_back({rp, false});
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
                    if (coi_mark_[static_cast<size_t>(rp - 2)] != gen) stk.push_back({rp, false});
                }
                if (!aig_is_const(nd.left)) {
                    AigLit lp = aig_var(nd.left);
                    if (coi_mark_[static_cast<size_t>(lp - 2)] != gen) stk.push_back({lp, false});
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
            int32_t body_pos = -1;
            uint32_t state_bit = 0;
        };
        std::vector<CoiGate> gates(n_coi);
        std::vector<uint8_t> val2(n_coi, 0);
        struct CoiStateBit {
            uint32_t body_pos;
            uint32_t rel_id;
            uint32_t bit_idx;
            uint32_t coi_idx;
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
                int32_t bpos = -1;
                if (nid < aig_node_owner_.size() && aig_node_owner_[nid].rel_id != UINT32_MAX) {
                    bpos = find_body_pos(aig_node_owner_[nid].rel_id, aig_node_owner_[nid].slot);
                }
                if (bpos >= 0) {
                    uint32_t sb = aig_node_owner_[nid].bit_idx;
                    g.body_pos = bpos;
                    g.state_bit = sb;
                    g.has_state_dep = true;
                    val2[ci] = full_states[static_cast<size_t>(bpos)][sb];
                    coi_state_bits.push_back({static_cast<uint32_t>(bpos),
                                              aig_node_owner_[nid].rel_id, sb, ci});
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

        for (AigLit r : roots) {
            if (lit_val2(r) != 1u) {
                fill_full_cubes();
                return;
            }
        }
        if (coi_state_bits.empty()) {
            return;
        }

        // 3. Linear-time top-down justification pass over joint COI.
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
                        if (cci < 0) return 0;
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

        // 4. Greedy 3-valued ternary simulation refinement across all body slots jointly.
        std::vector<uint8_t> accepted_v3(n_coi, 0);
        std::vector<CoiStateBit> kept_bits;
        kept_bits.reserve(coi_state_bits.size());

        for (uint32_t ci = 0; ci < n_coi; ++ci) {
            const CoiGate& g = gates[ci];
            if (g.is_input) {
                if (g.body_pos >= 0) {
                    if (justified[ci]) {
                        accepted_v3[ci] = val2[ci];
                        uint32_t bpos = static_cast<uint32_t>(g.body_pos);
                        kept_bits.push_back({bpos, body_slots[bpos].rel_id, g.state_bit, ci});
                    } else {
                        accepted_v3[ci] = 2u;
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

        if (!eval3_all(accepted_v3, 0)) {
            fill_full_cubes();
            return;
        }

        std::sort(kept_bits.begin(), kept_bits.end(), [&](const CoiStateBit& a, const CoiStateBit& b) {
            uint32_t aa = rels_[a.rel_id].bit_activity[a.bit_idx];
            uint32_t ab = rels_[b.rel_id].bit_activity[b.bit_idx];
            if (aa != ab) return aa < ab;
            if (a.body_pos != b.body_pos) return a.body_pos > b.body_pos;
            return a.bit_idx > b.bit_idx;
        });

        constexpr size_t kMaxTernaryTrials = 256;
        if (n_coi <= 16384 && kept_bits.size() > 1) {
            std::vector<uint8_t> trial_v3(n_coi);
            const size_t limit = std::min(kept_bits.size(), kMaxTernaryTrials);
            for (size_t t = 0; t < limit; ++t) {
                uint32_t ci = kept_bits[t].coi_idx;
                trial_v3 = accepted_v3;
                trial_v3[ci] = 2u;
                if (eval3_all(trial_v3, ci + 1)) {
                    accepted_v3.swap(trial_v3);
                }
            }
        }

        for (const CoiStateBit& sb : kept_bits) {
            uint8_t v = accepted_v3[sb.coi_idx];
            if (v != 2u) {
                out_cubes[sb.body_pos].push_back(mk_bit_lit(sb.bit_idx, v == 0u));
            }
        }
        for (Cube& cb : out_cubes) {
            std::sort(cb.begin(), cb.end());
        }
    }

    // =========================================================================
    // Core SAT Queries: Init, Relative Inductiveness & Witness Cache
    // =========================================================================

    static bool state_satisfies_cube(const std::vector<uint8_t>& st, const Cube& cube) noexcept {
        for (BitLit l : cube) {
            uint8_t v = st[bit_lit_var(l)];
            bool holds = bit_lit_is_neg(l) ? (v == 0u) : (v == 1u);
            if (!holds) return false;
        }
        return true;
    }

    int32_t find_cached_witness(uint32_t r, const Cube& cube) const noexcept {
        const auto& ws = rel_witnesses_[r];
        for (size_t i = ws.size(); i-- > 0;) {
            if (state_satisfies_cube(witnesses_[ws[i]].state, cube)) {
                return static_cast<int32_t>(ws[i]);
            }
        }
        return -1;
    }

    int32_t add_witness(uint32_t r,
                        uint32_t orig_clause_id,
                        std::vector<uint8_t> state,
                        std::vector<uint32_t> children) {
        // Deduplicate identical states for the same relation to keep witness cache compact.
        for (uint32_t wi : rel_witnesses_[r]) {
            if (witnesses_[wi].state == state) return static_cast<int32_t>(wi);
        }
        uint32_t idx = static_cast<uint32_t>(witnesses_.size());
        witnesses_.push_back({r, orig_clause_id, std::move(state), std::move(children)});
        if (rel_witnesses_[r].size() < 256) {
            rel_witnesses_[r].push_back(idx);
        }
        return static_cast<int32_t>(idx);
    }

    // Returns SAT (10) if Init(r) /\ cube is SAT (populating out_fired_fact & out_state),
    // UNSAT (20) otherwise, UNKNOWN (0) on timeout.
    int check_init_intersects(uint32_t r,
                              const Cube& cube,
                              int32_t* out_fired_fact = nullptr,
                              std::vector<uint8_t>* out_state = nullptr) {
        if (rels_[r].fact_subs.empty()) return SatSolver::UNSAT;
        sat_->assume(rels_[r].slot_init_any_lit[0]);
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
                    (*out_state)[b] = (sat_->value(rl.slot_sat[0][b]) > 0) ? 1u : 0u;
                }
            }
            sat_->release_model();
        }
        return res;
    }

    // Check if (r, cube) is already reachable via cached witness or Init(r).
    // Returns witness_idx >= 0 if reachable, -1 if not reachable, -2 on timeout.
    int32_t try_find_reach_witness(uint32_t r, const Cube& cube) {
        if (int32_t cw = find_cached_witness(r, cube); cw >= 0) return cw;
        int32_t fired_fi = -1;
        std::vector<uint8_t> st;
        int ires = check_init_intersects(r, cube, &fired_fi, &st);
        if (ires == SatSolver::UNKNOWN) return -2;
        if (ires == SatSolver::SAT && fired_fi >= 0) {
            return add_witness(r, fact_subs_[static_cast<size_t>(fired_fi)].orig_clause_id,
                               std::move(st), {});
        }
        return -1;
    }

    bool fix_init_disjoint(uint32_t r, Cube& core, const Cube& full_cube) {
        if (rels_[r].fact_subs.empty()) return true;
        while (true) {
            if (check_timed_out()) return false;
            sat_->assume(rels_[r].slot_init_any_lit[0]);
            for (BitLit l : core) sat_->assume(to_cur_sat(r, l));
            int res = sat_solve();
            if (res == SatSolver::UNSAT) return true;
            if (res == SatSolver::UNKNOWN) return false;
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
                core = full_cube;
                return false;
            }
            core.insert(std::lower_bound(core.begin(), core.end(), chosen), chosen);
        }
    }

    // Check relative inductiveness (linear & multi-body nonlinear):
    //   (forall body slots s: F_level /\ F_inf /\ (self-loop ? ~cube : true)) /\ T_{\to r} /\ cube'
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

        const RelLayout& rl = rels_[r];
        int32_t tmp_act = 0;
        std::vector<int32_t> direct_assumes;
        if (assume_neg_cube && rl.has_self_loop) {
            if (cube.empty()) {
                for (uint32_t s = 0; s < rl.max_body_mult; ++s) {
                    direct_assumes.push_back(-rl.slot_active_lit[s]);
                }
            } else if (cube.size() == 1 && rels_.size() == 1 && rl.max_body_mult == 1) {
                direct_assumes.push_back(to_slot_sat(r, 0, bit_lit_neg(cube[0])));
            } else {
                tmp_act = sat_->new_var();
                ++tmp_vars_since_simplify_;
                for (uint32_t s = 0; s < rl.max_body_mult; ++s) {
                    std::vector<int32_t> cl;
                    cl.reserve(cube.size() + 2);
                    cl.push_back(-tmp_act);
                    cl.push_back(-rl.slot_active_lit[s]);
                    for (BitLit l : cube) {
                        cl.push_back(to_slot_sat(r, s, bit_lit_neg(l)));
                    }
                    sat_->add_clause(cl);
                }
            }
        }

        sat_->assume(rl.trans_to_lit);
        if (level != kInfLevel) {
            for (uint32_t j = level; j <= max_frame_; ++j) {
                sat_->assume(act_f_[j]);
            }
        }
        for (int32_t da : direct_assumes) sat_->assume(da);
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
                uint32_t fired_ti = rl.incoming_trans[0];
                for (uint32_t ti : rl.incoming_trans) {
                    if (sat_->value(trans_subs_[ti].sel_lit) > 0) {
                        fired_ti = ti;
                        break;
                    }
                }
                const TransSub& ts = trans_subs_[fired_ti];
                const size_t m = ts.body_slots.size();
                out_pred->orig_clause_id = ts.orig_clause_id;
                out_pred->trans_sub_idx = fired_ti;
                out_pred->rel_ids.resize(m);
                out_pred->slots.resize(m);
                out_pred->fired_fact_subs.assign(m, -1);
                for (size_t k = 0; k < m; ++k) {
                    uint32_t br = ts.body_slots[k].rel_id;
                    uint32_t bs = ts.body_slots[k].slot;
                    out_pred->rel_ids[k] = br;
                    out_pred->slots[k] = bs;
                    if (level == 0) {
                        for (const SlotFactEntry& sf : rels_[br].slot_facts[bs]) {
                            if (sat_->value(sf.sel_lit) > 0) {
                                out_pred->fired_fact_subs[k] =
                                    static_cast<int32_t>(sf.primary_fact_idx);
                                break;
                            }
                        }
                    }
                }
                extract_reduced_cubes_multi(ts.body_slots, ts.guard_aig, &ts.head_bits, &cube,
                                            out_pred->cubes, &out_pred->full_states);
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
    // Frame Management, Subsumption & Multi-Slot Clause Storage
    // =========================================================================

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
        const RelLayout& rl = rels_[r];
        // For globally inductive F_inf clauses on relations with verified satisfiable Init,
        // assert directly without guard literals so CaDiCaL propagates level-0 units!
        const bool unguarded_inf = (level == kInfLevel && rl.has_sat_fact && !cl.empty());
        for (uint32_t s = 0; s < rl.max_body_mult; ++s) {
            std::vector<int32_t> sat_cl;
            sat_cl.reserve(cl.size() + 2);
            if (!unguarded_inf) {
                if (level != kInfLevel) sat_cl.push_back(-act_f_[level]);
                sat_cl.push_back(-rl.slot_active_lit[s]);
            }
            for (BitLit l : cl) sat_cl.push_back(to_slot_sat(r, s, l));
            sat_->add_clause(sat_cl);
        }
    }

    void add_lemma(uint32_t level, uint32_t r, const Clause& cl, bool bump_activity = true) {
        const uint64_t sig = compute_sig(cl);
        if (is_clause_subsumed_at_or_above(level, r, cl, sig)) return;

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
    // Inductive Generalization: MIC + Multi-Body CTG + Down
    // =========================================================================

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

            // SAT: try blocking any one body slot of the CTG at level - 1.
            bool tried_ctg = false;
            if (cfg_.use_ctg && depth < cfg_.max_ctg_depth &&
                ctg_count < cfg_.max_ctgs && level > 0) {
                for (size_t k = 0; k < pred.rel_ids.size(); ++k) {
                    const uint32_t pr = pred.rel_ids[k];
                    const Cube& pc = pred.cubes[k];
                    int init_r = check_init_intersects(pr, pc);
                    if (init_r == SatSolver::UNSAT) {
                        Cube ctg_core;
                        int ctg_res = check_rel_ind(
                            level - 1, pr, pc, /*assume_neg_cube=*/true, &ctg_core, nullptr);
                        if (ctg_res == SatSolver::UNSAT) {
                            if (fix_init_disjoint(pr, ctg_core, pc)) {
                                generalize_mic(level - 1, pr, ctg_core, depth + 1);
                                uint32_t ctg_lvl = push_blocked_cube(level, pr, ctg_core);
                                add_lemma(ctg_lvl, pr, negate_cube(ctg_core));
                                ++ctg_count;
                                tried_ctg = true;
                                break;
                            }
                        }
                    }
                }
            }
            if (tried_ctg) continue;

            // Standard `down` join on any self-loop body slot of relation r:
            int32_t self_k = -1;
            for (size_t k = 0; k < pred.rel_ids.size(); ++k) {
                if (pred.rel_ids[k] == r && pred.full_states[k].size() == rels_[r].num_bits) {
                    self_k = static_cast<int32_t>(k);
                    break;
                }
            }
            if (self_k < 0) return false;

            const auto& fst = pred.full_states[static_cast<size_t>(self_k)];
            Cube joined;
            joined.reserve(trial.size());
            for (BitLit l : trial) {
                uint8_t bit_val = fst[bit_lit_var(l)];
                bool holds = bit_lit_is_neg(l) ? (bit_val == 0u) : (bit_val == 1u);
                if (holds) joined.push_back(l);
            }
            if (joined.size() >= trial.size()) return false;
            if (check_init_intersects(r, joined) != SatSolver::UNSAT) return false;
            trial = std::move(joined);
        }
    }

    void generalize_mic(uint32_t level, uint32_t r, Cube& cube, uint32_t depth) {
        if (cube.size() <= 1 || check_timed_out()) return;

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
            if (!std::binary_search(cube.begin(), cube.end(), lit)) continue;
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
    // Concrete Tree/DAG Counterexample Replay & Verification (Linear + Nonlinear)
    // =========================================================================

    std::vector<Term*> decode_live_state_to_ground_args(uint32_t r,
                                                        const std::vector<uint8_t>& live_bits) {
        const RelLayout& rl = rels_[r];
        std::vector<uint8_t> orig_bits(rl.orig_num_bits, 0);
        for (uint32_t cb = 0; cb < rl.num_bits && cb < live_bits.size(); ++cb) {
            orig_bits[rl.live_to_orig[cb]] = live_bits[cb];
        }
        std::vector<Term*> args;
        args.reserve(rl.params.size());
        for (const ParamLayout& pl : rl.params) {
            if (pl.is_bool) {
                args.push_back(orig_bits[pl.orig_bit_offset] ? th_.true_term() : th_.false_term());
            } else {
                BigInt val(0);
                for (uint32_t b = 0; b < pl.width; ++b) {
                    if (orig_bits[pl.orig_bit_offset + b]) {
                        mpz_setbit(val.raw(), b);
                    }
                }
                args.push_back(th_.bitvec_const(val, pl.width));
            }
        }
        return args;
    }

    // Concrete single-step replay for a multi-body transition `trans_sub_idx`:
    // Pins every body slot k to `witnesses_[child_witnesses[k]].state` and `nxt` to `target_cube`.
    // Returns new ReachWitness index (>= 0) on success, -1 on failure/timeout.
    int32_t replay_trans_witness(uint32_t trans_sub_idx,
                                 const std::vector<int32_t>& child_witnesses,
                                 const Cube& target_cube) {
        const TransSub& ts = trans_subs_[trans_sub_idx];
        const uint32_t h = ts.head_rel;
        const RelLayout& hrl = rels_[h];
        assert(child_witnesses.size() == ts.body_slots.size());

        sat_->assume(ts.sel_lit);
        for (size_t k = 0; k < ts.body_slots.size(); ++k) {
            const uint32_t br = ts.body_slots[k].rel_id;
            const uint32_t bs = ts.body_slots[k].slot;
            const RelLayout& brl = rels_[br];
            const auto& cst = witnesses_[static_cast<size_t>(child_witnesses[k])].state;
            for (uint32_t b = 0; b < brl.num_bits; ++b) {
                sat_->assume(cst[b] ? brl.slot_sat[bs][b] : -brl.slot_sat[bs][b]);
            }
        }
        for (BitLit l : target_cube) sat_->assume(to_nxt_sat(h, l));

        int r = sat_solve();
        if (r != SatSolver::SAT) return -1;

        std::vector<uint8_t> head_state(hrl.num_bits, 0);
        for (uint32_t b = 0; b < hrl.num_bits; ++b) {
            head_state[b] = (sat_->value(hrl.nxt_sat[b]) > 0) ? 1u : 0u;
        }
        sat_->release_model();

        std::vector<uint32_t> kids;
        kids.reserve(child_witnesses.size());
        for (int32_t cw : child_witnesses) kids.push_back(static_cast<uint32_t>(cw));
        return add_witness(h, ts.orig_clause_id, std::move(head_state), std::move(kids));
    }

    bool finish_cex_from_query_witnesses(uint32_t query_sub_idx,
                                         const std::vector<int32_t>& child_witnesses,
                                         BitIc3Result& res) {
        const QuerySub& qs = query_subs_[query_sub_idx];
        assert(child_witnesses.size() == qs.body_slots.size());

        ChcCounterexample cex;
        std::unordered_map<uint32_t, uint32_t> w_to_node;

        std::function<uint32_t(uint32_t)> emit_witness = [&](uint32_t wi) -> uint32_t {
            if (auto it = w_to_node.find(wi); it != w_to_node.end()) return it->second;
            const ReachWitness& w = witnesses_[wi];
            std::vector<uint32_t> child_ids;
            child_ids.reserve(w.child_witnesses.size());
            for (uint32_t cwi : w.child_witnesses) {
                child_ids.push_back(emit_witness(cwi));
            }
            uint32_t nid = static_cast<uint32_t>(cex.nodes.size());
            CexNode cn;
            cn.id = nid;
            cn.clause_id = w.orig_clause_id;
            cn.children = std::move(child_ids);
            cn.head_instance = RelApp{w.rel_id, decode_live_state_to_ground_args(w.rel_id, w.state)};
            cex.nodes.push_back(std::move(cn));
            w_to_node[wi] = nid;
            return nid;
        };

        std::vector<uint32_t> q_children;
        q_children.reserve(child_witnesses.size());
        for (int32_t cw : child_witnesses) {
            q_children.push_back(emit_witness(static_cast<uint32_t>(cw)));
        }

        uint32_t qid = static_cast<uint32_t>(cex.nodes.size());
        CexNode qn;
        qn.id = qid;
        qn.clause_id = qs.orig_clause_id;
        qn.children = std::move(q_children);
        cex.nodes.push_back(std::move(qn));
        cex.root = qid;
        cex.valid = true;

        if (cfg_.verify_result) {
            std::string verr;
            // Populate exact ground instances on original parameters (including COI-pruned bits).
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

    // =========================================================================
    // Upgrade 4: Compact Invariant Reconstruction & Bit-Level Clause Simplification
    // =========================================================================

    static uint64_t compute_var_sig(const Clause& cl) noexcept {
        uint64_t s = 0;
        for (BitLit l : cl) s |= (uint64_t{1} << (bit_lit_var(l) & 63u));
        return s;
    }

    // Check if clause `a` resolves with clause `b` on a single literal `l in a`, `~l in b`
    // such that `(a \ {l}) subseteq (b \ {~l})`. If so, writes `~l` into `out_neg_lit`.
    static bool check_self_subsuming_res(const Clause& a,
                                         const Clause& b,
                                         BitLit& out_neg_lit) noexcept {
        if (a.empty() || a.size() > b.size()) return false;
        size_t i = 0;
        size_t j = 0;
        uint32_t flips = 0;
        BitLit flipped_in_b = 0;
        while (i < a.size() && j < b.size()) {
            uint32_t va = bit_lit_var(a[i]);
            uint32_t vb = bit_lit_var(b[j]);
            if (va == vb) {
                if (a[i] != b[j]) {
                    if (++flips > 1) return false;
                    flipped_in_b = b[j];
                }
                ++i;
                ++j;
            } else if (va > vb) {
                ++j;
            } else {
                return false;
            }
        }
        if (i != a.size() || flips != 1) return false;
        out_neg_lit = flipped_in_b;
        return true;
    }

    static void simplify_bit_clauses(std::vector<Clause>& clauses) {
        if (clauses.empty()) return;

        // 1. Canonicalize each clause: sort, deduplicate, drop tautologies.
        std::vector<Clause> clean;
        clean.reserve(clauses.size());
        for (Clause& cl : clauses) {
            std::sort(cl.begin(), cl.end());
            cl.erase(std::unique(cl.begin(), cl.end()), cl.end());
            bool taut = false;
            for (size_t i = 0; i + 1 < cl.size(); ++i) {
                if (cl[i] == bit_lit_neg(cl[i + 1])) {
                    taut = true;
                    break;
                }
            }
            if (!taut) clean.push_back(std::move(cl));
        }
        clauses.swap(clean);
        if (clauses.empty()) return;

        auto drop_dups_and_subsumed = [&]() -> bool {
            std::sort(clauses.begin(), clauses.end(), [](const Clause& a, const Clause& b) {
                if (a.size() != b.size()) return a.size() < b.size();
                return a < b;
            });
            clauses.erase(std::unique(clauses.begin(), clauses.end()), clauses.end());
            if (!clauses.empty() && clauses[0].empty()) {
                clauses.resize(1);
                return false;
            }
            std::vector<uint64_t> sigs(clauses.size());
            for (size_t i = 0; i < clauses.size(); ++i) sigs[i] = compute_sig(clauses[i]);
            std::vector<uint8_t> dead(clauses.size(), 0);
            bool any_removed = false;
            const size_t n = clauses.size();
            if (n <= 2048) {
                for (size_t i = 0; i < n; ++i) {
                    if (dead[i]) continue;
                    for (size_t j = i + 1; j < n; ++j) {
                        if (dead[j]) continue;
                        if (clause_subsumes(clauses[i], sigs[i], clauses[j], sigs[j])) {
                            dead[j] = 1;
                            any_removed = true;
                        }
                    }
                }
            }
            if (any_removed) {
                std::vector<Clause> kept;
                kept.reserve(n);
                for (size_t i = 0; i < n; ++i) {
                    if (!dead[i]) kept.push_back(std::move(clauses[i]));
                }
                clauses.swap(kept);
            }
            return any_removed;
        };

        // 2. Bounded fixpoint: unit propagation + subsumption + self-subsuming resolution.
        for (int round = 0; round < 4; ++round) {
            bool changed = false;

            // Unit propagation
            std::unordered_set<BitLit> units;
            for (const Clause& cl : clauses) {
                if (cl.empty()) {
                    clauses.assign(1, Clause{});
                    return;
                }
                if (cl.size() == 1) units.insert(cl[0]);
            }
            for (BitLit u : units) {
                if (units.count(bit_lit_neg(u))) {
                    clauses.assign(1, Clause{});
                    return;
                }
            }
            if (!units.empty()) {
                std::vector<Clause> next;
                next.reserve(clauses.size());
                for (Clause& cl : clauses) {
                    if (cl.size() == 1) {
                        next.push_back(std::move(cl));
                        continue;
                    }
                    bool satisfied = false;
                    Clause shrunk;
                    shrunk.reserve(cl.size());
                    for (BitLit l : cl) {
                        if (units.count(l)) {
                            satisfied = true;
                            break;
                        }
                        if (units.count(bit_lit_neg(l))) {
                            changed = true;
                            continue;
                        }
                        shrunk.push_back(l);
                    }
                    if (satisfied) {
                        changed = true;
                        continue;
                    }
                    if (shrunk.empty()) {
                        clauses.assign(1, Clause{});
                        return;
                    }
                    next.push_back(std::move(shrunk));
                }
                clauses.swap(next);
            }

            if (drop_dups_and_subsumed()) changed = true;
            if (clauses.size() == 1 && clauses[0].empty()) return;

            // Self-subsuming resolution & complementary pair merging (on compact clause sets).
            const size_t n = clauses.size();
            if (n <= 512) {
                std::vector<uint64_t> vsigs(n);
                for (size_t i = 0; i < n; ++i) vsigs[i] = compute_var_sig(clauses[i]);
                std::vector<uint8_t> dead(n, 0);
                bool ssr_changed = false;

                for (size_t i = 0; i < n; ++i) {
                    if (dead[i] || clauses[i].empty()) continue;
                    for (size_t j = i + 1; j < n; ++j) {
                        if (dead[j] || clauses[j].empty()) continue;
                        if ((vsigs[i] & ~vsigs[j]) != 0ULL) continue;
                        BitLit neg_lit = 0;
                        if (check_self_subsuming_res(clauses[i], clauses[j], neg_lit)) {
                            const bool exact_pair = (clauses[i].size() == clauses[j].size());
                            auto it = std::lower_bound(clauses[j].begin(), clauses[j].end(), neg_lit);
                            if (it != clauses[j].end() && *it == neg_lit) {
                                clauses[j].erase(it);
                                vsigs[j] = compute_var_sig(clauses[j]);
                                ssr_changed = true;
                                if (exact_pair) dead[i] = 1;
                                if (clauses[j].empty()) {
                                    clauses.assign(1, Clause{});
                                    return;
                                }
                            }
                        }
                    }
                }
                if (ssr_changed) {
                    std::vector<Clause> kept;
                    kept.reserve(n);
                    for (size_t i = 0; i < n; ++i) {
                        if (!dead[i]) kept.push_back(std::move(clauses[i]));
                    }
                    clauses.swap(kept);
                    changed = true;
                }
            }

            if (!changed) break;
        }
        drop_dups_and_subsumed();
    }

    Term* mk_extract_term(Term* bv_var, uint32_t hi, uint32_t lo) {
        std::string hi_s = std::to_string(hi);
        std::string lo_s = std::to_string(lo);
        std::string_view idxs[2] = {hi_s, lo_s};
        Term* args[1] = {bv_var};
        return th_.term(smtlib::EXTRACT, idxs, nullptr, args);
    }

    Term* mk_bv_not_term(Term* bv_term) {
        Term* args[1] = {bv_term};
        return th_.term(smtlib::BVNOT, args);
    }

    Term* reconstruct_bv_param_group(TermVariable* var,
                                     uint32_t width,
                                     const std::vector<std::pair<uint32_t, bool>>& bit_reqs,
                                     bool is_conj) {
        assert(!bit_reqs.empty());
        if (bit_reqs.size() == 1) {
            uint32_t b = bit_reqs[0].first;
            bool want = bit_reqs[0].second;
            Term* target_const = th_.bitvec_const(BigInt(want ? 1 : 0), 1);
            if (width == 1) {
                return th_.mk_eq(var, target_const);
            }
            return th_.mk_eq(mk_extract_term(var, b, b), target_const);
        }

        auto eq_val = [&](bool want) -> bool { return is_conj ? want : !want; };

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

    Term* reconstruct_cube_conj(uint32_t r, const Cube& cube) {
        if (cube.empty()) return th_.true_term();
        const RelLayout& rl = rels_[r];
        const auto& params = prob_.rels[r].canonical_params;

        std::vector<std::vector<std::pair<uint32_t, bool>>> by_param(rl.params.size());
        for (BitLit l : cube) {
            uint32_t ob = rl.live_to_orig[bit_lit_var(l)];
            const OrigBitInfo& bi = rl.orig_bit_info[ob];
            by_param[bi.param_idx].emplace_back(bi.local_bit, !bit_lit_is_neg(l));
        }
        std::vector<Term*> conj;
        for (size_t p = 0; p < rl.params.size(); ++p) {
            auto& reqs = by_param[p];
            if (reqs.empty()) continue;
            std::sort(reqs.begin(), reqs.end());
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

    Term* reconstruct_clause(uint32_t r, const Clause& cl) {
        if (cl.empty()) return th_.false_term();

        const RelLayout& rl = rels_[r];
        const auto& params = prob_.rels[r].canonical_params;

        std::vector<std::vector<std::pair<uint32_t, bool>>> by_param(rl.params.size());
        for (BitLit l : cl) {
            uint32_t ob = rl.live_to_orig[bit_lit_var(l)];
            const OrigBitInfo& bi = rl.orig_bit_info[ob];
            by_param[bi.param_idx].emplace_back(bi.local_bit, !bit_lit_is_neg(l));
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

    Term* reconstruct_word_pred(uint32_t r, const WordLemma& wl) {
        const auto& params = prob_.rels[r].canonical_params;
        Term* v1 = params[wl.param1];
        auto mk_bin = [&](const char* op, Term* a, Term* b) -> Term* {
            Term* args[2] = {a, b};
            return th_.term(op, args);
        };
        switch (wl.kind) {
            case WordPredKind::Eq:
                return th_.mk_eq(v1, params[wl.param2]);
            case WordPredKind::Ule:
                return mk_bin(smtlib::BVULE, v1, params[wl.param2]);
            case WordPredKind::Sle:
                return mk_bin(smtlib::BVSLE, v1, params[wl.param2]);
            case WordPredKind::ConstUle:
                return mk_bin(smtlib::BVULE, v1, th_.bitvec_const(BigInt(wl.bound), wl.width));
            case WordPredKind::ConstUge:
                return mk_bin(smtlib::BVULE, th_.bitvec_const(BigInt(wl.bound), wl.width), v1);
            case WordPredKind::ConstSle:
                return mk_bin(smtlib::BVSLE, v1, th_.bitvec_const(BigInt(wl.bound), wl.width));
            case WordPredKind::ConstSge:
                return mk_bin(smtlib::BVSLE, th_.bitvec_const(BigInt(wl.bound), wl.width), v1);
            case WordPredKind::AddEq:
                return th_.mk_eq(mk_bin(smtlib::BVADD, v1, params[wl.param2]), params[wl.param3]);
            case WordPredKind::AddSle:
                return mk_bin(smtlib::BVSLE, mk_bin(smtlib::BVADD, v1, params[wl.param2]),
                              params[wl.param3]);
            case WordPredKind::SleAdd:
                return mk_bin(smtlib::BVSLE, params[wl.param3],
                              mk_bin(smtlib::BVADD, v1, params[wl.param2]));
        }
        return th_.true_term();
    }

    Term* reconstruct_rel_invariant(uint32_t r, std::vector<Clause> clauses) {
        if (clauses.empty() && word_inf_lemmas_[r].empty() &&
            pc_reach_modes_[r].reachable_mode_cubes.empty()) {
            return th_.true_term();
        }
        for (const Clause& cl : clauses) {
            if (cl.empty()) return th_.false_term();
        }

        if (cfg_.use_clause_simplify) {
            simplify_bit_clauses(clauses);
            if (!clauses.empty() && clauses[0].empty()) return th_.false_term();
        }

        const RelLayout& rl = rels_[r];
        const auto& params = prob_.rels[r].canonical_params;

        std::vector<Term*> conj;
        conj.reserve(clauses.size() + word_inf_lemmas_[r].size() + 1);

        // 0. Emit reachable PC-mode disjunction if discovered by PC-mode Houdini.
        if (!pc_reach_modes_[r].reachable_mode_cubes.empty()) {
            std::vector<Term*> modes;
            modes.reserve(pc_reach_modes_[r].reachable_mode_cubes.size());
            for (const Cube& mc : pc_reach_modes_[r].reachable_mode_cubes) {
                modes.push_back(reconstruct_cube_conj(r, mc));
            }
            conj.push_back(mk_disj(th_, modes));
        }

        // Track unconditional word equalities from word_inf_lemmas_ so we skip duplicate bit-eqs.
        std::set<std::pair<uint32_t, uint32_t>> word_eq_pairs;

        // 1. Emit compact WordLemmas (grouping by (pc_mode, pc_cube)).
        if (!word_inf_lemmas_[r].empty()) {
            std::map<std::pair<uint8_t, Cube>, std::vector<Term*>> by_pc;
            for (const WordLemma& wl : word_inf_lemmas_[r]) {
                if (wl.pc_mode == PcGuardMode::None && wl.kind == WordPredKind::Eq) {
                    uint32_t pmin = std::min(wl.param1, wl.param2);
                    uint32_t pmax = std::max(wl.param1, wl.param2);
                    word_eq_pairs.insert({pmin, pmax});
                }
                by_pc[{static_cast<uint8_t>(wl.pc_mode), wl.pc_cube}].push_back(
                    reconstruct_word_pred(r, wl));
            }
            for (auto& [key, preds] : by_pc) {
                auto mode = static_cast<PcGuardMode>(key.first);
                const Cube& pc_cube = key.second;
                Term* body = mk_conj(th_, preds);
                if (mode == PcGuardMode::None || pc_cube.empty()) {
                    conj.push_back(body);
                } else if (mode == PcGuardMode::ExcludePc) {
                    Term* pc_t = reconstruct_cube_conj(r, pc_cube);
                    Term* disj_args[2] = {pc_t, body};
                    conj.push_back(mk_disj(th_, disj_args));
                } else {
                    Term* pc_t = reconstruct_cube_conj(r, pc_cube);
                    conj.push_back(th_.mk_implies(pc_t, body));
                }
            }
        }

        // 2. Detect complementary binary clause pairs representing bit equalities (b1 == b2 / b1 == !b2).
        std::vector<uint8_t> consumed(clauses.size(), 0);
        if (cfg_.use_clause_simplify) {
            struct BinKey {
                BitLit l1;
                BitLit l2;
                bool operator<(const BinKey& o) const noexcept {
                    return l1 != o.l1 ? l1 < o.l1 : l2 < o.l2;
                }
            };
            std::map<BinKey, size_t> bin_map;
            for (size_t i = 0; i < clauses.size(); ++i) {
                if (clauses[i].size() == 2) {
                    bin_map[{clauses[i][0], clauses[i][1]}] = i;
                }
            }

            struct BitEqItem {
                uint32_t p1;
                uint32_t lb1;
                uint32_t p2;
                uint32_t lb2;
                bool same_pol;
            };
            std::vector<BitEqItem> bit_eqs;

            for (size_t i = 0; i < clauses.size(); ++i) {
                if (consumed[i] || clauses[i].size() != 2) continue;
                BitLit a = clauses[i][0];
                BitLit b = clauses[i][1];
                BitLit na = bit_lit_neg(a);
                BitLit nb = bit_lit_neg(b);
                if (na > nb) std::swap(na, nb);
                auto it = bin_map.find({na, nb});
                if (it == bin_map.end() || it->second == i || consumed[it->second]) continue;

                // (a v b) /\ (~a v ~b)  <=>  a == ~b.
                uint32_t ob1 = rl.live_to_orig[bit_lit_var(a)];
                uint32_t ob2 = rl.live_to_orig[bit_lit_var(b)];
                const OrigBitInfo& bi1 = rl.orig_bit_info[ob1];
                const OrigBitInfo& bi2 = rl.orig_bit_info[ob2];
                // Only merge when both are Bool or both are BV (keeps SMT terms crisp & clean).
                if (rl.params[bi1.param_idx].is_bool != rl.params[bi2.param_idx].is_bool) continue;

                consumed[i] = 1;
                consumed[it->second] = 1;

                // a == ~b means: (bit1 ^ neg(a)) == !(bit2 ^ neg(b))
                // => same_pol iff neg(a) != neg(b).
                bool same_pol = (bit_lit_is_neg(a) != bit_lit_is_neg(b));
                uint32_t p1 = bi1.param_idx, lb1 = bi1.local_bit;
                uint32_t p2 = bi2.param_idx, lb2 = bi2.local_bit;
                if (p1 > p2 || (p1 == p2 && lb1 > lb2)) {
                    std::swap(p1, p2);
                    std::swap(lb1, lb2);
                }
                bit_eqs.push_back({p1, lb1, p2, lb2, same_pol});
            }

            // Group aligned BV bit equalities (p1 != p2, same width, lb1 == lb2, same_pol) into slices/words!
            std::map<std::tuple<uint32_t, uint32_t, bool>, std::vector<uint32_t>> aligned_bv;
            std::vector<BitEqItem> misc_eqs;
            for (const BitEqItem& eq : bit_eqs) {
                if (!rl.params[eq.p1].is_bool && eq.p1 != eq.p2 &&
                    rl.params[eq.p1].width == rl.params[eq.p2].width && eq.lb1 == eq.lb2) {
                    if (eq.same_pol && word_eq_pairs.count({eq.p1, eq.p2})) {
                        continue; // Already emitted as (= x y) from WordLemma!
                    }
                    aligned_bv[{eq.p1, eq.p2, eq.same_pol}].push_back(eq.lb1);
                } else {
                    misc_eqs.push_back(eq);
                }
            }

            for (auto& [key, bits] : aligned_bv) {
                auto [p1, p2, same_pol] = key;
                const uint32_t w = rl.params[p1].width;
                std::sort(bits.begin(), bits.end());
                bits.erase(std::unique(bits.begin(), bits.end()), bits.end());
                Term* v1 = params[p1];
                Term* v2 = params[p2];

                if (bits.size() == w) {
                    conj.push_back(same_pol ? th_.mk_eq(v1, v2) : th_.mk_eq(v1, mk_bv_not_term(v2)));
                } else {
                    // Emit maximal contiguous runs [lo .. hi] as slice equalities!
                    size_t idx = 0;
                    while (idx < bits.size()) {
                        uint32_t lo = bits[idx];
                        uint32_t hi = lo;
                        while (idx + 1 < bits.size() && bits[idx + 1] == hi + 1u) {
                            hi = bits[++idx];
                        }
                        ++idx;
                        Term* s1 = (lo == 0 && hi + 1u == w) ? v1 : mk_extract_term(v1, hi, lo);
                        Term* s2 = (lo == 0 && hi + 1u == w) ? v2 : mk_extract_term(v2, hi, lo);
                        if (same_pol) {
                            conj.push_back(th_.mk_eq(s1, s2));
                        } else if (lo == hi) {
                            conj.push_back(th_.mk_not(th_.mk_eq(s1, s2)));
                        } else {
                            conj.push_back(th_.mk_eq(s1, mk_bv_not_term(s2)));
                        }
                    }
                }
            }

            for (const BitEqItem& eq : misc_eqs) {
                Term* v1 = params[eq.p1];
                Term* v2 = params[eq.p2];
                if (rl.params[eq.p1].is_bool) {
                    conj.push_back(eq.same_pol ? th_.mk_eq(v1, v2)
                                               : th_.mk_eq(v1, th_.mk_not(v2)));
                } else {
                    Term* b1 = (rl.params[eq.p1].width == 1u)
                                   ? v1
                                   : mk_extract_term(v1, eq.lb1, eq.lb1);
                    Term* b2 = (rl.params[eq.p2].width == 1u)
                                   ? v2
                                   : mk_extract_term(v2, eq.lb2, eq.lb2);
                    conj.push_back(eq.same_pol ? th_.mk_eq(b1, b2)
                                               : th_.mk_not(th_.mk_eq(b1, b2)));
                }
            }
        }

        // 3. Merge remaining unit clauses per parameter and reconstruct general clauses.
        std::vector<std::vector<std::pair<uint32_t, bool>>> unit_by_param(rl.params.size());
        for (size_t i = 0; i < clauses.size(); ++i) {
            if (consumed[i]) continue;
            const Clause& cl = clauses[i];
            if (cl.size() == 1) {
                BitLit l = cl[0];
                uint32_t ob = rl.live_to_orig[bit_lit_var(l)];
                const OrigBitInfo& bi = rl.orig_bit_info[ob];
                unit_by_param[bi.param_idx].emplace_back(bi.local_bit, !bit_lit_is_neg(l));
            } else {
                conj.push_back(reconstruct_clause(r, cl));
            }
        }

        for (size_t p = 0; p < rl.params.size(); ++p) {
            auto& reqs = unit_by_param[p];
            if (reqs.empty()) continue;
            std::sort(reqs.begin(), reqs.end());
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
            Term* body = nullptr;
            if (!rels_[r].fwd_reachable) {
                body = th_.false_term();
            } else if (!rels_[r].reaches_query) {
                body = th_.true_term();
            } else {
                std::vector<Clause> inv_clauses;
                for (const ClauseEntry& ce : inf_clauses_[r]) {
                    inv_clauses.push_back(ce.lits);
                }
                for (uint32_t j = fp_level + 1; j <= max_frame_; ++j) {
                    for (const ClauseEntry& ce : frames_[j][r]) {
                        inv_clauses.push_back(ce.lits);
                    }
                }
                body = reconstruct_rel_invariant(static_cast<uint32_t>(r), std::move(inv_clauses));
            }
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
    // Upgrade 2A: Multi-Body Bit-Level Unit Houdini -> F_inf
    // =========================================================================

    bool run_unit_houdini(BitIc3Result& res) {
        if (!cfg_.use_unit_houdini || rels_.empty() || total_state_bits_ > 4096) {
            return false;
        }

        const size_t nrels = rels_.size();
        constexpr uint32_t kMaxHoudiniSatCalls = 320;
        constexpr double kMaxUnitHoudiniMs = 150.0;
        const auto h_start = std::chrono::steady_clock::now();
        auto h_budget_ok = [&]() -> bool {
            if (check_timed_out()) return false;
            double ms = std::chrono::duration<double, std::milli>(
                            std::chrono::steady_clock::now() - h_start)
                            .count();
            return ms < kMaxUnitHoudiniMs;
        };
        uint32_t h_calls = 0;

        // Opposite-phase hinting helper: tells CaDiCaL to prefer the UNSEEN polarity for
        // every currently-fixed bit so a single SAT call flips hundreds of free bits at once!
        std::vector<int32_t> phased_lits;
        auto clear_phases = [&]() {
            for (int32_t l : phased_lits) sat_->unphase(l);
            phased_lits.clear();
        };
        struct PhaseGuard {
            std::function<void()> fn;
            ~PhaseGuard() { fn(); }
        } phase_guard{clear_phases};

        // domain[r][b]: 0 = unreached, 1 = may_be_0, 2 = may_be_1, 3 = may_be_0_or_1
        std::vector<bool> reachable(nrels, false);
        std::vector<std::vector<uint8_t>> domain(nrels);
        for (size_t r = 0; r < nrels; ++r) {
            domain[r].assign(rels_[r].num_bits, 0u);
        }

        auto record_init_sample = [&](size_t r) {
            const RelLayout& rl = rels_[r];
            std::vector<uint8_t> st(rl.num_bits, 0u);
            for (uint32_t b = 0; b < rl.num_bits; ++b) {
                uint8_t v = (sat_->value(rl.slot_sat[0][b]) > 0) ? 1u : 0u;
                st[b] = v;
                domain[r][b] |= v ? 2u : 1u;
            }
            if (init_samples_[r].size() < 16) {
                init_samples_[r].push_back(std::move(st));
            }
        };

        // Phase 1: Exact bit-level Init backbone for each relation.
        for (size_t r = 0; r < nrels; ++r) {
            RelLayout& rl = rels_[r];
            if (rl.fact_subs.empty()) continue;
            if (!h_budget_ok() || ++h_calls > kMaxHoudiniSatCalls) return false;

            sat_->assume(rl.slot_init_any_lit[0]);
            int sr = sat_solve();
            if (sr == SatSolver::UNKNOWN) return false;
            if (sr == SatSolver::UNSAT) continue;

            reachable[r] = true;
            rl.has_sat_fact = true;
            record_init_sample(r);
            sat_->release_model();

            while (true) {
                std::vector<int32_t> flip_lits;
                clear_phases();
                for (uint32_t b = 0; b < rl.num_bits; ++b) {
                    if (domain[r][b] == 1u) {
                        flip_lits.push_back(rl.slot_sat[0][b]);
                        sat_->set_phase(rl.slot_sat[0][b]);
                        phased_lits.push_back(rl.slot_sat[0][b]);
                    } else if (domain[r][b] == 2u) {
                        flip_lits.push_back(-rl.slot_sat[0][b]);
                        sat_->set_phase(-rl.slot_sat[0][b]);
                        phased_lits.push_back(rl.slot_sat[0][b]);
                    }
                }
                if (flip_lits.empty()) break;
                if (!h_budget_ok() || ++h_calls > kMaxHoudiniSatCalls) return false;

                int32_t tmp = sat_->new_var();
                ++tmp_vars_since_simplify_;
                flip_lits.push_back(-tmp);
                sat_->add_clause(flip_lits);
                sat_->assume(rl.slot_init_any_lit[0]);
                sat_->assume(tmp);
                int r2 = sat_solve();
                clear_phases();
                if (r2 == SatSolver::SAT) {
                    record_init_sample(r);
                    sat_->release_model();
                    sat_->add_clause({-tmp});
                } else {
                    sat_->add_clause({-tmp});
                    if (r2 == SatSolver::UNKNOWN) return false;
                    break;
                }
            }
            init_domain_[r] = domain[r];
        }

        // Precompute distinct incoming (rel_id, slot) pairs per target relation h.
        std::vector<std::vector<BodySlotRef>> incoming_slots(nrels);
        for (size_t h = 0; h < nrels; ++h) {
            auto& srcs = incoming_slots[h];
            for (uint32_t ti : rels_[h].incoming_trans) {
                for (const BodySlotRef& bs : trans_subs_[ti].body_slots) {
                    srcs.push_back(bs);
                }
            }
            std::sort(srcs.begin(), srcs.end(), [](const BodySlotRef& a, const BodySlotRef& b) {
                return a.rel_id != b.rel_id ? a.rel_id < b.rel_id : a.slot < b.slot;
            });
            srcs.erase(
                std::unique(srcs.begin(), srcs.end(),
                            [](const BodySlotRef& a, const BodySlotRef& b) {
                                return a.rel_id == b.rel_id && a.slot == b.slot;
                            }),
                srcs.end());
        }

        // Phase 2: Multi-body monotone transition greatest fixedpoint.
        bool changed = true;
        while (changed) {
            changed = false;
            for (size_t h = 0; h < nrels; ++h) {
                const RelLayout& hrl = rels_[h];
                if (hrl.incoming_trans.empty()) continue;

                // At least one incoming transition must have ALL body relations reachable!
                bool any_trans_enabled = false;
                for (uint32_t ti : hrl.incoming_trans) {
                    bool all_r = true;
                    for (const BodySlotRef& bs : trans_subs_[ti].body_slots) {
                        if (!reachable[bs.rel_id]) {
                            all_r = false;
                            break;
                        }
                    }
                    if (all_r) {
                        any_trans_enabled = true;
                        break;
                    }
                }
                if (!any_trans_enabled) continue;

                std::vector<int32_t> flip_lits;
                clear_phases();
                if (reachable[h]) {
                    for (uint32_t b = 0; b < hrl.num_bits; ++b) {
                        if (domain[h][b] == 1u) {
                            flip_lits.push_back(hrl.nxt_sat[b]);
                            sat_->set_phase(hrl.nxt_sat[b]);
                            phased_lits.push_back(hrl.nxt_sat[b]);
                        } else if (domain[h][b] == 2u) {
                            flip_lits.push_back(-hrl.nxt_sat[b]);
                            sat_->set_phase(-hrl.nxt_sat[b]);
                            phased_lits.push_back(hrl.nxt_sat[b]);
                        }
                    }
                    if (flip_lits.empty()) continue;
                }

                if (!h_budget_ok() || ++h_calls > kMaxHoudiniSatCalls) return false;

                int32_t h_act = 0;
                const bool single_src = (incoming_slots[h].size() == 1);
                if (single_src) {
                    const BodySlotRef bs = incoming_slots[h][0];
                    const RelLayout& srl = rels_[bs.rel_id];
                    for (uint32_t b = 0; b < srl.num_bits; ++b) {
                        if (domain[bs.rel_id][b] == 1u) sat_->assume(-srl.slot_sat[bs.slot][b]);
                        else if (domain[bs.rel_id][b] == 2u) sat_->assume(srl.slot_sat[bs.slot][b]);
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
                    for (const BodySlotRef& bs : incoming_slots[h]) {
                        const RelLayout& srl = rels_[bs.rel_id];
                        if (!reachable[bs.rel_id]) {
                            sat_->add_clause({-h_act, -srl.slot_active_lit[bs.slot]});
                        } else {
                            for (uint32_t b = 0; b < srl.num_bits; ++b) {
                                if (domain[bs.rel_id][b] == 1u) {
                                    sat_->add_clause({-h_act, -srl.slot_active_lit[bs.slot],
                                                      -srl.slot_sat[bs.slot][b]});
                                } else if (domain[bs.rel_id][b] == 2u) {
                                    sat_->add_clause({-h_act, -srl.slot_active_lit[bs.slot],
                                                      srl.slot_sat[bs.slot][b]});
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
                clear_phases();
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

        // Phase 3: Exact fixedpoint reached! Commit unreachable rels & unit bits permanently to F_inf.
        bool added_any = false;
        bool added_level0_unit = false;
        houdini_reachable_ = reachable;
        houdini_unit_domain_ = domain;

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
                        if (rels_[r].has_sat_fact) added_level0_unit = true;
                    } else if (domain[r][b] == 2u) {
                        add_lemma(kInfLevel, rid, Clause{mk_bit_lit(b, false)}, /*bump_activity=*/false);
                        added_any = true;
                        if (rels_[r].has_sat_fact) added_level0_unit = true;
                    }
                }
            }
        }

        if (added_level0_unit) {
            tmp_vars_since_simplify_ = 0;
            (void)sat_->simplify();
        } else {
            maybe_simplify_sat();
        }

        if (added_any && !check_timed_out()) {
            sat_->assume(bad_any_lit_);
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
    // Upgrade 2B: Relational 2-Bit Equivalence Houdini -> F_inf
    // =========================================================================

    bool run_equiv_houdini(BitIc3Result& res) {
        if (!cfg_.use_word_houdini || rels_.empty() || total_state_bits_ > 1024 ||
            aig_.num_nodes() > 40000 || rels_.size() > 24 || check_timed_out()) {
            return false;
        }
        const auto eq_start = std::chrono::steady_clock::now();
        auto eq_budget_ok = [&]() -> bool {
            if (check_timed_out()) return false;
            double ms = std::chrono::duration<double, std::milli>(
                            std::chrono::steady_clock::now() - eq_start)
                            .count();
            return ms < 80.0;
        };

        const size_t nrels = rels_.size();
        // Per-relation equivalence classes of signed BitLits (star representation).
        // Each class has >= 2 literals; class[0] is the representative.
        std::vector<std::vector<std::vector<BitLit>>> classes(nrels);
        bool any_cand = false;

        auto refine_classes_with_state = [&](size_t r, const std::vector<uint8_t>& st) -> bool {
            auto& rcls = classes[r];
            std::vector<std::vector<BitLit>> next;
            next.reserve(rcls.size());
            bool split = false;
            for (auto& cls : rcls) {
                std::vector<BitLit> g0, g1;
                for (BitLit l : cls) {
                    uint8_t v = st[bit_lit_var(l)];
                    bool holds = bit_lit_is_neg(l) ? (v == 0u) : (v == 1u);
                    if (holds) g1.push_back(l);
                    else g0.push_back(l);
                }
                if (!g0.empty() && !g1.empty()) split = true;
                if (g0.size() >= 2) next.push_back(std::move(g0));
                if (g1.size() >= 2) next.push_back(std::move(g1));
            }
            rcls.swap(next);
            return split;
        };

        // Initialize candidate classes from non-constant bits of relations with verified Init samples.
        for (size_t r = 0; r < nrels; ++r) {
            const RelLayout& rl = rels_[r];
            if (!rl.has_sat_fact || rl.num_bits < 2 || rl.num_bits > 512) continue;
            if (init_samples_[r].empty()) continue;
            // Skip VMT init-PC relations where all BV bits are unconstrained in Init (0 init equivs).
            if (r < init_domain_.size() && init_domain_[r].size() == rl.num_bits) {
                uint32_t free_bits = 0;
                for (uint8_t d : init_domain_[r]) {
                    if (d == 3u) ++free_bits;
                }
                if (free_bits >= 64u && init_samples_[r].size() >= 2) continue;
            }

            const auto& first = init_samples_[r][0];
            std::vector<BitLit> init_cls;
            for (uint32_t b = 0; b < rl.num_bits; ++b) {
                if (r < houdini_unit_domain_.size() && b < houdini_unit_domain_[r].size() &&
                    houdini_unit_domain_[r][b] != 3u) {
                    continue; // Already constant bit
                }
                init_cls.push_back(mk_bit_lit(b, first[b] == 0u));
            }
            if (init_cls.size() < 2) continue;
            classes[r].push_back(std::move(init_cls));
            for (size_t si = 1; si < init_samples_[r].size(); ++si) {
                refine_classes_with_state(r, init_samples_[r][si]);
            }
            if (!classes[r].empty()) any_cand = true;
        }
        if (!any_cand) return false;

        constexpr uint32_t kMaxEquivSatCalls = 120;
        uint32_t e_calls = 0;

        // Phase 1: Exact Init verification for all candidate 2-bit equivalences.
        for (size_t r = 0; r < nrels; ++r) {
            const RelLayout& rl = rels_[r];
            while (!classes[r].empty()) {
                if (!eq_budget_ok() || ++e_calls > kMaxEquivSatCalls) return false;
                int32_t tmp = sat_->new_var();
                ++tmp_vars_since_simplify_;
                std::vector<int32_t> disj;
                disj.push_back(-tmp);

                for (const auto& cls : classes[r]) {
                    int32_t rep_s = to_slot_sat(static_cast<uint32_t>(r), 0, cls[0]);
                    for (size_t j = 1; j < cls.size(); ++j) {
                        int32_t cur_s = to_slot_sat(static_cast<uint32_t>(r), 0, cls[j]);
                        // d <=> (rep_s XOR cur_s)
                        int32_t d = sat_->new_var();
                        ++tmp_vars_since_simplify_;
                        sat_->add_clause({-d, -rep_s, -cur_s});
                        sat_->add_clause({-d, rep_s, cur_s});
                        disj.push_back(d);
                    }
                }
                sat_->add_clause(disj);
                sat_->assume(rl.slot_init_any_lit[0]);
                sat_->assume(tmp);
                int sr = sat_solve();
                if (sr == SatSolver::SAT) {
                    std::vector<uint8_t> st(rl.num_bits, 0u);
                    for (uint32_t b = 0; b < rl.num_bits; ++b) {
                        st[b] = (sat_->value(rl.slot_sat[0][b]) > 0) ? 1u : 0u;
                    }
                    sat_->release_model();
                    sat_->add_clause({-tmp});
                    if (!refine_classes_with_state(r, st)) {
                        classes[r].clear();
                        break;
                    }
                } else {
                    sat_->add_clause({-tmp});
                    if (sr == SatSolver::UNKNOWN) return false;
                    break;
                }
            }
        }

        // Check if any candidates survived Init.
        any_cand = false;
        for (size_t r = 0; r < nrels; ++r) {
            if (!classes[r].empty()) {
                any_cand = true;
                break;
            }
        }
        if (!any_cand) return false;

        // Precompute incoming body slots per target h.
        std::vector<std::vector<BodySlotRef>> incoming_slots(nrels);
        for (size_t h = 0; h < nrels; ++h) {
            auto& srcs = incoming_slots[h];
            for (uint32_t ti : rels_[h].incoming_trans) {
                for (const BodySlotRef& bs : trans_subs_[ti].body_slots) srcs.push_back(bs);
            }
            std::sort(srcs.begin(), srcs.end(), [](const BodySlotRef& a, const BodySlotRef& b) {
                return a.rel_id != b.rel_id ? a.rel_id < b.rel_id : a.slot < b.slot;
            });
            srcs.erase(
                std::unique(srcs.begin(), srcs.end(),
                            [](const BodySlotRef& a, const BodySlotRef& b) {
                                return a.rel_id == b.rel_id && a.slot == b.slot;
                            }),
                srcs.end());
        }

        // Phase 2: Monotone transition greatest fixedpoint.
        bool changed = true;
        while (changed) {
            changed = false;
            for (size_t h = 0; h < nrels; ++h) {
                if (classes[h].empty()) continue;
                const RelLayout& hrl = rels_[h];
                if (hrl.incoming_trans.empty()) continue;
                if (!eq_budget_ok() || ++e_calls > kMaxEquivSatCalls) return false;

                int32_t h_act = sat_->new_var();
                ++tmp_vars_since_simplify_;

                // Assume surviving equivalence classes on every incoming body slot.
                for (const BodySlotRef& bs : incoming_slots[h]) {
                    const uint32_t sr_id = bs.rel_id;
                    if (classes[sr_id].empty()) continue;
                    int32_t act_b = rels_[sr_id].slot_active_lit[bs.slot];
                    for (const auto& cls : classes[sr_id]) {
                        int32_t rep_s = to_slot_sat(sr_id, bs.slot, cls[0]);
                        for (size_t j = 1; j < cls.size(); ++j) {
                            int32_t cur_s = to_slot_sat(sr_id, bs.slot, cls[j]);
                            sat_->add_clause({-h_act, -act_b, -rep_s, cur_s});
                            sat_->add_clause({-h_act, -act_b, rep_s, -cur_s});
                        }
                    }
                }

                // Require at least one equivalence in h to be violated in nxt_sat.
                std::vector<int32_t> disj;
                disj.push_back(-h_act);
                for (const auto& cls : classes[h]) {
                    int32_t rep_n = to_nxt_sat(static_cast<uint32_t>(h), cls[0]);
                    for (size_t j = 1; j < cls.size(); ++j) {
                        int32_t cur_n = to_nxt_sat(static_cast<uint32_t>(h), cls[j]);
                        int32_t d = sat_->new_var();
                        ++tmp_vars_since_simplify_;
                        sat_->add_clause({-d, -rep_n, -cur_n});
                        sat_->add_clause({-d, rep_n, cur_n});
                        disj.push_back(d);
                    }
                }
                sat_->add_clause(disj);
                sat_->assume(h_act);
                sat_->assume(hrl.trans_to_lit);
                int sr = sat_solve();
                if (sr == SatSolver::SAT) {
                    std::vector<uint8_t> st(hrl.num_bits, 0u);
                    for (uint32_t b = 0; b < hrl.num_bits; ++b) {
                        st[b] = (sat_->value(hrl.nxt_sat[b]) > 0) ? 1u : 0u;
                    }
                    sat_->release_model();
                    sat_->add_clause({-h_act});
                    if (refine_classes_with_state(h, st)) {
                        changed = true;
                    } else {
                        classes[h].clear();
                        changed = true;
                    }
                } else {
                    sat_->add_clause({-h_act});
                    if (sr == SatSolver::UNKNOWN) return false;
                }
            }
        }

        // Phase 3: Genuine fixedpoint reached! Commit all proven 2-bit equivalences to F_inf!
        bool added_any = false;
        for (size_t r = 0; r < nrels; ++r) {
            const uint32_t rid = static_cast<uint32_t>(r);
            for (const auto& cls : classes[r]) {
                BitLit rep = cls[0];
                for (size_t j = 1; j < cls.size(); ++j) {
                    BitLit cur = cls[j];
                    Clause c1 = {bit_lit_neg(rep), cur};
                    Clause c2 = {rep, bit_lit_neg(cur)};
                    std::sort(c1.begin(), c1.end());
                    std::sort(c2.begin(), c2.end());
                    add_lemma(kInfLevel, rid, c1, /*bump_activity=*/false);
                    add_lemma(kInfLevel, rid, c2, /*bump_activity=*/false);
                    added_any = true;
                }
            }
        }
        maybe_simplify_sat();

        if (added_any && !check_timed_out()) {
            sat_->assume(bad_any_lit_);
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
    // Upgrade 2C: Word-Level Equality, Inequality & Binary-Search Interval Houdini
    //             (with PC-Guarded VMT Mode -> F_inf)
    // =========================================================================

    bool param_all_bits_live(uint32_t r, uint32_t p) const noexcept {
        const RelLayout& rl = rels_[r];
        const ParamLayout& pl = rl.params[p];
        for (uint32_t lb = 0; lb < pl.width; ++lb) {
            if (rl.orig_to_live[pl.orig_bit_offset + lb] == UINT32_MAX) return false;
        }
        return true;
    }

    Bits extract_param_aig_bits(uint32_t r,
                                uint32_t p,
                                const std::vector<AigLit>& state_aig) const {
        const RelLayout& rl = rels_[r];
        const ParamLayout& pl = rl.params[p];
        Bits out;
        out.reserve(pl.width);
        for (uint32_t lb = 0; lb < pl.width; ++lb) {
            uint32_t cb = rl.orig_to_live[pl.orig_bit_offset + lb];
            out.push_back(state_aig[cb]);
        }
        return out;
    }

    uint64_t eval_param_u64(uint32_t r,
                            uint32_t p,
                            const std::vector<uint8_t>& live_state) const noexcept {
        const RelLayout& rl = rels_[r];
        const ParamLayout& pl = rl.params[p];
        uint64_t val = 0;
        for (uint32_t lb = 0; lb < pl.width; ++lb) {
            uint32_t cb = rl.orig_to_live[pl.orig_bit_offset + lb];
            if (live_state[cb]) val |= (uint64_t{1} << lb);
        }
        return val;
    }

    bool eval_word_lemma_on_state(uint32_t r,
                                  const WordLemma& wl,
                                  const std::vector<uint8_t>& live_state) const noexcept {
        if (wl.pc_mode == PcGuardMode::ExcludePc && !wl.pc_cube.empty() &&
            state_satisfies_cube(live_state, wl.pc_cube)) {
            return true;
        }
        if (wl.pc_mode == PcGuardMode::RequirePc && !wl.pc_cube.empty() &&
            !state_satisfies_cube(live_state, wl.pc_cube)) {
            return true;
        }
        uint64_t v1 = eval_param_u64(r, wl.param1, live_state);
        switch (wl.kind) {
            case WordPredKind::Eq:
                return v1 == eval_param_u64(r, wl.param2, live_state);
            case WordPredKind::Ule:
                return v1 <= eval_param_u64(r, wl.param2, live_state);
            case WordPredKind::Sle:
                return bv_sle_u64(v1, eval_param_u64(r, wl.param2, live_state), wl.width);
            case WordPredKind::ConstUle:
                return v1 <= wl.bound;
            case WordPredKind::ConstUge:
                return wl.bound <= v1;
            case WordPredKind::ConstSle:
                return bv_sle_u64(v1, wl.bound, wl.width);
            case WordPredKind::ConstSge:
                return bv_sle_u64(wl.bound, v1, wl.width);
            case WordPredKind::AddEq: {
                uint64_t s = (v1 + eval_param_u64(r, wl.param2, live_state)) & bv_mask_u64(wl.width);
                return s == eval_param_u64(r, wl.param3, live_state);
            }
            case WordPredKind::AddSle: {
                uint64_t s = (v1 + eval_param_u64(r, wl.param2, live_state)) & bv_mask_u64(wl.width);
                return bv_sle_u64(s, eval_param_u64(r, wl.param3, live_state), wl.width);
            }
            case WordPredKind::SleAdd: {
                uint64_t s = (v1 + eval_param_u64(r, wl.param2, live_state)) & bv_mask_u64(wl.width);
                return bv_sle_u64(eval_param_u64(r, wl.param3, live_state), s, wl.width);
            }
        }
        return true;
    }

    AigLit build_word_lemma_aig(uint32_t r,
                                const WordLemma& wl,
                                const std::vector<AigLit>& state_aig) {
        Bits b1 = extract_param_aig_bits(r, wl.param1, state_aig);
        AigLit pred = AIG_TRUE;
        switch (wl.kind) {
            case WordPredKind::Eq:
                pred = bb_.bv_eq(b1, extract_param_aig_bits(r, wl.param2, state_aig));
                break;
            case WordPredKind::Ule:
                pred = bb_.bv_ule(b1, extract_param_aig_bits(r, wl.param2, state_aig));
                break;
            case WordPredKind::Sle:
                pred = bb_.bv_sle(b1, extract_param_aig_bits(r, wl.param2, state_aig));
                break;
            case WordPredKind::ConstUle:
                pred = bb_.bv_ule(b1, bb_.bv_const(BigInt(wl.bound), wl.width));
                break;
            case WordPredKind::ConstUge:
                pred = bb_.bv_ule(bb_.bv_const(BigInt(wl.bound), wl.width), b1);
                break;
            case WordPredKind::ConstSle:
                pred = bb_.bv_sle(b1, bb_.bv_const(BigInt(wl.bound), wl.width));
                break;
            case WordPredKind::ConstSge:
                pred = bb_.bv_sle(bb_.bv_const(BigInt(wl.bound), wl.width), b1);
                break;
            case WordPredKind::AddEq: {
                Bits s = bb_.bv_add(b1, extract_param_aig_bits(r, wl.param2, state_aig));
                pred = bb_.bv_eq(s, extract_param_aig_bits(r, wl.param3, state_aig));
                break;
            }
            case WordPredKind::AddSle: {
                Bits s = bb_.bv_add(b1, extract_param_aig_bits(r, wl.param2, state_aig));
                pred = bb_.bv_sle(s, extract_param_aig_bits(r, wl.param3, state_aig));
                break;
            }
            case WordPredKind::SleAdd: {
                Bits s = bb_.bv_add(b1, extract_param_aig_bits(r, wl.param2, state_aig));
                pred = bb_.bv_sle(extract_param_aig_bits(r, wl.param3, state_aig), s);
                break;
            }
        }
        if (wl.pc_mode == PcGuardMode::None || wl.pc_cube.empty()) return pred;

        AigLit pc_holds = AIG_TRUE;
        for (BitLit l : wl.pc_cube) {
            AigLit bit = state_aig[bit_lit_var(l)];
            pc_holds = aig_.mk_and(pc_holds, bit_lit_is_neg(l) ? aig_not(bit) : bit);
        }
        if (wl.pc_mode == PcGuardMode::ExcludePc) {
            return aig_.mk_or(pc_holds, pred);
        }
        return aig_.mk_or(aig_not(pc_holds), pred);
    }

    // Per-PC-Mode Word-Level & Reachability Houdini for VMT-style BV transition systems:
    // Simultaneously discovers reachable Bool PC modes and per-mode word-level invariants
    // ((pc == m) => W_m), proving unreachable error-sink PCs and multi-phase BV invariants!
    bool run_pc_mode_word_houdini(BitIc3Result& res, std::vector<bool>& handled_rels) {
        handled_rels.assign(rels_.size(), false);
        if (!cfg_.use_word_houdini || rels_.size() != 1 || total_state_bits_ > 2048 ||
            aig_.num_nodes() > 55000 || check_timed_out()) {
            return false;
        }

        const uint32_t r = 0;
        const RelLayout& rl = rels_[r];
        if (!rl.has_sat_fact || !rl.has_self_loop || rl.max_body_mult != 1 ||
            rl.incoming_trans.empty() || init_domain_[r].size() != rl.num_bits) {
            return false;
        }

        // Collect all live Bool PC bits fixed in Init(r).
        std::vector<uint32_t> pc_bits;
        uint32_t init_mode = 0;
        for (size_t p = 0; p < rl.params.size(); ++p) {
            if (!rl.params[p].is_bool) continue;
            uint32_t cb = rl.orig_to_live[rl.params[p].orig_bit_offset];
            if (cb == UINT32_MAX) continue;
            uint8_t dom = init_domain_[r][cb];
            if (dom != 1u && dom != 2u) return false; // Bool param not fixed at Init
            if (pc_bits.size() >= 10) return false;
            if (dom == 2u) init_mode |= (uint32_t{1} << pc_bits.size());
            pc_bits.push_back(cb);
        }
        if (pc_bits.empty()) return false;

        // Collect live full-width BV params (2..64 bits).
        std::vector<uint32_t> bv_params;
        bool any_free_bv = false;
        for (size_t p = 0; p < rl.params.size(); ++p) {
            const ParamLayout& pl = rl.params[p];
            if (!pl.is_bool && pl.width >= 2 && pl.width <= 64 &&
                param_all_bits_live(r, static_cast<uint32_t>(p))) {
                bv_params.push_back(static_cast<uint32_t>(p));
                bool all_free = true;
                for (uint32_t lb = 0; lb < pl.width; ++lb) {
                    uint32_t cb = rl.orig_to_live[pl.orig_bit_offset + lb];
                    if (init_domain_[r][cb] != 3u) {
                        all_free = false;
                        break;
                    }
                }
                if (all_free) any_free_bv = true;
                if (bv_params.size() >= 20) break;
            }
        }
        if (bv_params.empty() || !any_free_bv) return false;

        // Scan prob_ to see whether signed vs unsigned BV comparisons occur (avoids unused comparators).
        bool has_signed_cmp = false;
        bool has_unsigned_cmp = false;
        {
            std::unordered_set<const Term*> vis;
            std::vector<const Term*> stk;
            for (const HornClause& c : prob_.clauses) {
                if (c.constraint) stk.push_back(c.constraint);
            }
            while (!stk.empty()) {
                const Term* t = stk.back();
                stk.pop_back();
                if (!t || !vis.insert(t).second) continue;
                if (t->is_annotated()) {
                    stk.push_back(t->as_annot()->subterm());
                } else if (t->is_let()) {
                    for (Term* v : t->as_let()->values()) stk.push_back(v);
                    stk.push_back(t->as_let()->subterm());
                } else if (t->is_application()) {
                    std::string_view nm = t->as_app()->function()->name();
                    if (nm == smtlib::BVSLT || nm == smtlib::BVSLE ||
                        nm == smtlib::BVSGT || nm == smtlib::BVSGE) {
                        has_signed_cmp = true;
                    } else if (nm == smtlib::BVULT || nm == smtlib::BVULE ||
                               nm == smtlib::BVUGT || nm == smtlib::BVUGE) {
                        has_unsigned_cmp = true;
                    }
                    for (Term* p : t->as_app()->parameters()) stk.push_back(p);
                }
            }
            if (!has_signed_cmp && !has_unsigned_cmp) {
                has_signed_cmp = true;
                has_unsigned_cmp = true;
            }
        }

        const auto prob_consts = collect_problem_bv_constants(prob_);
        const auto pc_start = std::chrono::steady_clock::now();
        auto pc_budget_ok = [&]() -> bool {
            if (check_timed_out()) return false;
            double ms = std::chrono::duration<double, std::milli>(
                            std::chrono::steady_clock::now() - pc_start)
                            .count();
            return ms < 300.0;
        };

        // Shared predicate templates (Stage 1: zero adders; lazily encoded ONCE across all modes!).
        struct SharedPred {
            WordLemma wl; // pc_mode == None
            int32_t cur_sat = 0;
            int32_t nxt_sat = 0;
        };
        std::vector<SharedPred> preds;
        auto add_pred = [&](WordLemma wl) {
            if (preds.size() >= 180) return;
            preds.push_back({std::move(wl), 0, 0});
        };

        // Pairwise: Eq, Sle (if signed), Ule (if unsigned)
        for (size_t i = 0; i < bv_params.size(); ++i) {
            uint32_t p1 = bv_params[i];
            uint32_t w1 = rl.params[p1].width;
            for (size_t j = i + 1; j < bv_params.size(); ++j) {
                uint32_t p2 = bv_params[j];
                if (rl.params[p2].width != w1) continue;
                add_pred({WordPredKind::Eq, p1, p2, w1, 0, PcGuardMode::None, {}, 0});
                if (has_signed_cmp) {
                    add_pred({WordPredKind::Sle, p1, p2, w1, 0, PcGuardMode::None, {}, 0});
                    add_pred({WordPredKind::Sle, p2, p1, w1, 0, PcGuardMode::None, {}, 0});
                }
                if (has_unsigned_cmp) {
                    add_pred({WordPredKind::Ule, p1, p2, w1, 0, PcGuardMode::None, {}, 0});
                    add_pred({WordPredKind::Ule, p2, p1, w1, 0, PcGuardMode::None, {}, 0});
                }
            }
        }
        // Per-param bounds: non-negativity, positivity, 0, -1, problem constants
        for (uint32_t p : bv_params) {
            const uint32_t w = rl.params[p].width;
            const uint64_t mask = bv_mask_u64(w);
            const uint64_t sbit = bv_sign_bit_u64(w);
            const uint64_t smax = sbit - 1u;
            if (has_signed_cmp) {
                add_pred({WordPredKind::ConstSge, p, 0, w, 0u, PcGuardMode::None, {}, 0});
                if (smax >= 1u) add_pred({WordPredKind::ConstSge, p, 0, w, 1u, PcGuardMode::None, {}, 0});
                add_pred({WordPredKind::ConstSle, p, 0, w, 0u, PcGuardMode::None, {}, 0});
                add_pred({WordPredKind::ConstSle, p, 0, w, mask, PcGuardMode::None, {}, 0});
            }
            if (auto it = prob_consts.find(w); it != prob_consts.end()) {
                size_t cnt = 0;
                for (uint64_t cv : it->second) {
                    if (++cnt > 6) break;
                    if (has_signed_cmp) {
                        if (cv != 0u && cv != 1u && cv != sbit) {
                            add_pred({WordPredKind::ConstSge, p, 0, w, cv, PcGuardMode::None, {}, 0});
                        }
                        if (cv != 0u && cv != mask && cv != smax) {
                            add_pred({WordPredKind::ConstSle, p, 0, w, cv, PcGuardMode::None, {}, 0});
                        }
                    }
                    if (has_unsigned_cmp) {
                        if (cv != mask) {
                            add_pred({WordPredKind::ConstUle, p, 0, w, cv, PcGuardMode::None, {}, 0});
                        }
                        if (cv != 0u) {
                            add_pred({WordPredKind::ConstUge, p, 0, w, cv, PcGuardMode::None, {}, 0});
                        }
                    }
                }
            }
        }
        if (preds.empty()) return false;

        auto ensure_pred_encoded = [&](size_t pid) {
            SharedPred& sp = preds[pid];
            if (sp.cur_sat == 0) {
                sp.cur_sat = enc_->encode(build_word_lemma_aig(r, sp.wl, rl.slot_aig[0]));
                sp.nxt_sat = enc_->encode(build_word_lemma_aig(r, sp.wl, rl.nxt_aig));
            }
        };

        auto make_mode_cube = [&](uint32_t mode) -> Cube {
            Cube c;
            c.reserve(pc_bits.size());
            for (size_t i = 0; i < pc_bits.size(); ++i) {
                bool bit1 = ((mode >> i) & 1u) != 0u;
                c.push_back(mk_bit_lit(pc_bits[i], !bit1));
            }
            std::sort(c.begin(), c.end());
            return c;
        };

        auto decode_mode = [&](const std::vector<uint8_t>& st) -> uint32_t {
            uint32_t m = 0;
            for (size_t i = 0; i < pc_bits.size(); ++i) {
                if (st[pc_bits[i]]) m |= (uint32_t{1} << i);
            }
            return m;
        };

        struct ModeInfo {
            uint32_t mode = 0;
            int32_t cur_lit = 0; // cur_lit <=> (pc(cur) == mode)
            int32_t nxt_lit = 0; // nxt_lit <=> (pc(nxt) == mode)
            std::vector<uint32_t> alive_preds;
        };
        std::vector<ModeInfo> modes;
        std::unordered_map<uint32_t, size_t> mode_to_idx;

        auto encode_mode_lit = [&](uint32_t mode, const std::vector<int32_t>& state_sat) -> int32_t {
            if (pc_bits.size() == 1) {
                int32_t v = state_sat[pc_bits[0]];
                return (mode & 1u) ? v : -v;
            }
            int32_t m_lit = sat_->new_var();
            std::vector<int32_t> rev;
            rev.reserve(pc_bits.size() + 1);
            rev.push_back(m_lit);
            for (size_t i = 0; i < pc_bits.size(); ++i) {
                int32_t bl = ((mode >> i) & 1u) ? state_sat[pc_bits[i]] : -state_sat[pc_bits[i]];
                sat_->add_clause({-m_lit, bl});
                rev.push_back(-bl);
            }
            sat_->add_clause(rev);
            return m_lit;
        };

        auto add_mode = [&](uint32_t mode, const std::vector<uint8_t>* seed_state) -> size_t {
            size_t idx = modes.size();
            ModeInfo mi;
            mi.mode = mode;
            mi.cur_lit = encode_mode_lit(mode, rl.slot_sat[0]);
            mi.nxt_lit = encode_mode_lit(mode, rl.nxt_sat);
            if (seed_state) {
                for (size_t pid = 0; pid < preds.size(); ++pid) {
                    if (eval_word_lemma_on_state(r, preds[pid].wl, *seed_state)) {
                        ensure_pred_encoded(pid);
                        mi.alive_preds.push_back(static_cast<uint32_t>(pid));
                    }
                }
            }
            modes.push_back(std::move(mi));
            mode_to_idx[mode] = idx;
            return idx;
        };

        add_mode(init_mode, nullptr); // Mode 0 is init_mode with unconstrained BV vars

        constexpr uint32_t kMaxModes = 32;
        constexpr uint32_t kMaxPcCalls = 220;
        uint32_t pc_calls = 0;

        auto assert_cur_invariants = [&](int32_t h_act) {
            std::vector<int32_t> reach_cl;
            reach_cl.reserve(modes.size() + 1);
            reach_cl.push_back(-h_act);
            for (const ModeInfo& mi : modes) reach_cl.push_back(mi.cur_lit);
            sat_->add_clause(reach_cl);

            for (const ModeInfo& mi : modes) {
                for (uint32_t pid : mi.alive_preds) {
                    sat_->add_clause({-h_act, -mi.cur_lit, preds[pid].cur_sat});
                }
            }
        };

        bool changed = true;
        while (changed) {
            changed = false;

            // Step 1: Discover any newly reachable PC mode from current reachable modes + invariants!
            while (true) {
                if (!pc_budget_ok() || ++pc_calls > kMaxPcCalls) return false;
                int32_t h_act = sat_->new_var();
                ++tmp_vars_since_simplify_;
                assert_cur_invariants(h_act);
                for (const ModeInfo& mi : modes) {
                    sat_->add_clause({-h_act, -mi.nxt_lit});
                }
                sat_->assume(h_act);
                sat_->assume(rl.trans_to_lit);
                int sr = sat_solve();
                if (sr == SatSolver::SAT) {
                    std::vector<uint8_t> st(rl.num_bits, 0u);
                    for (uint32_t b = 0; b < rl.num_bits; ++b) {
                        st[b] = (sat_->value(rl.nxt_sat[b]) > 0) ? 1u : 0u;
                    }
                    sat_->release_model();
                    sat_->add_clause({-h_act});
                    uint32_t m_new = decode_mode(st);
                    if (mode_to_idx.count(m_new) || modes.size() >= kMaxModes) {
                        return false; // Mode cap exceeded
                    }
                    add_mode(m_new, &st);
                    changed = true;
                } else {
                    sat_->add_clause({-h_act});
                    if (sr == SatSolver::UNKNOWN) return false;
                    break;
                }
            }

            // Step 2: Refine alive word predicates in each non-init reachable mode!
            for (size_t mi_idx = 1; mi_idx < modes.size(); ++mi_idx) {
                while (!modes[mi_idx].alive_preds.empty()) {
                    if (!pc_budget_ok() || ++pc_calls > kMaxPcCalls) return false;
                    int32_t h_act = sat_->new_var();
                    ++tmp_vars_since_simplify_;
                    assert_cur_invariants(h_act);
                    sat_->add_clause({-h_act, modes[mi_idx].nxt_lit});
                    std::vector<int32_t> viol;
                    viol.reserve(modes[mi_idx].alive_preds.size() + 1);
                    viol.push_back(-h_act);
                    for (uint32_t pid : modes[mi_idx].alive_preds) {
                        int32_t nl = -preds[pid].nxt_sat;
                        viol.push_back(nl);
                        sat_->set_phase(nl);
                    }
                    sat_->add_clause(viol);
                    sat_->assume(h_act);
                    sat_->assume(rl.trans_to_lit);
                    int sr = sat_solve();
                    for (uint32_t pid : modes[mi_idx].alive_preds) {
                        sat_->unphase(preds[pid].nxt_sat);
                    }
                    if (sr == SatSolver::SAT) {
                        std::vector<uint8_t> st(rl.num_bits, 0u);
                        for (uint32_t b = 0; b < rl.num_bits; ++b) {
                            st[b] = (sat_->value(rl.nxt_sat[b]) > 0) ? 1u : 0u;
                        }
                        sat_->release_model();
                        sat_->add_clause({-h_act});
                        auto& ap = modes[mi_idx].alive_preds;
                        size_t before = ap.size();
                        ap.erase(std::remove_if(ap.begin(), ap.end(),
                                                [&](uint32_t pid) {
                                                    return !eval_word_lemma_on_state(
                                                        r, preds[pid].wl, st);
                                                }),
                                 ap.end());
                        if (ap.size() == before) {
                            ap.clear();
                        }
                        changed = true;
                    } else {
                        sat_->add_clause({-h_act});
                        if (sr == SatSolver::UNKNOWN) return false;
                        break;
                    }
                }
            }
        }

        // Fixedpoint reached cleanly! Commit reachable PC modes + per-mode WordLemmas into F_inf!
        handled_rels[r] = true;
        bool added_any = false;
        const uint32_t total_possible_modes = uint32_t{1} << pc_bits.size();
        if (modes.size() < total_possible_modes) {
            std::vector<int32_t> reach_cl;
            reach_cl.reserve(modes.size());
            pc_reach_modes_[r].reachable_mode_cubes.clear();
            for (const ModeInfo& mi : modes) {
                reach_cl.push_back(mi.cur_lit);
                pc_reach_modes_[r].reachable_mode_cubes.push_back(make_mode_cube(mi.mode));
            }
            sat_->add_clause(reach_cl);
            added_any = true;
        }

        for (size_t mi_idx = 1; mi_idx < modes.size(); ++mi_idx) {
            const ModeInfo& mi = modes[mi_idx];
            if (mi.alive_preds.empty()) continue;

            std::set<std::pair<uint32_t, uint32_t>> eq_set;
            std::unordered_map<uint32_t, uint64_t> min_ule, max_uge, min_sle, max_sge;
            for (uint32_t pid : mi.alive_preds) {
                const WordLemma& wl = preds[pid].wl;
                if (wl.kind == WordPredKind::Eq) {
                    eq_set.insert({std::min(wl.param1, wl.param2), std::max(wl.param1, wl.param2)});
                } else if (wl.kind == WordPredKind::ConstUle) {
                    auto [it, ins] = min_ule.emplace(wl.param1, wl.bound);
                    if (!ins && wl.bound < it->second) it->second = wl.bound;
                } else if (wl.kind == WordPredKind::ConstUge) {
                    auto [it, ins] = max_uge.emplace(wl.param1, wl.bound);
                    if (!ins && wl.bound > it->second) it->second = wl.bound;
                } else if (wl.kind == WordPredKind::ConstSle) {
                    auto [it, ins] = min_sle.emplace(wl.param1, wl.bound);
                    if (!ins && bv_sle_u64(wl.bound, it->second, wl.width)) it->second = wl.bound;
                } else if (wl.kind == WordPredKind::ConstSge) {
                    auto [it, ins] = max_sge.emplace(wl.param1, wl.bound);
                    if (!ins && bv_sle_u64(it->second, wl.bound, wl.width)) it->second = wl.bound;
                }
            }

            // Prune AddSle/SleAdd when AddEq holds on the same (p1, p2, p3).
            std::set<std::tuple<uint32_t, uint32_t, uint32_t>> add_eq_set;
            for (uint32_t pid : mi.alive_preds) {
                const WordLemma& wl = preds[pid].wl;
                if (wl.kind == WordPredKind::AddEq) {
                    add_eq_set.insert({wl.param1, wl.param2, wl.param3});
                }
            }

            Cube mcube = make_mode_cube(mi.mode);
            for (uint32_t pid : mi.alive_preds) {
                WordLemma wl = preds[pid].wl;
                if (wl.kind == WordPredKind::Ule || wl.kind == WordPredKind::Sle) {
                    if (eq_set.count({std::min(wl.param1, wl.param2), std::max(wl.param1, wl.param2)})) {
                        continue;
                    }
                } else if (wl.kind == WordPredKind::AddSle || wl.kind == WordPredKind::SleAdd) {
                    if (add_eq_set.count({wl.param1, wl.param2, wl.param3})) continue;
                } else if (wl.kind == WordPredKind::ConstUle && wl.bound != min_ule[wl.param1]) {
                    continue;
                } else if (wl.kind == WordPredKind::ConstUge && wl.bound != max_uge[wl.param1]) {
                    continue;
                } else if (wl.kind == WordPredKind::ConstSle && wl.bound != min_sle[wl.param1]) {
                    continue;
                } else if (wl.kind == WordPredKind::ConstSge && wl.bound != max_sge[wl.param1]) {
                    continue;
                }
                wl.pc_mode = PcGuardMode::RequirePc;
                wl.pc_cube = mcube;
                sat_->add_clause({-mi.cur_lit, preds[pid].cur_sat});
                word_inf_lemmas_[r].push_back(std::move(wl));
                ++word_lemmas_learned_;
                added_any = true;
            }
        }

        if (added_any) {
            tmp_vars_since_simplify_ = 0;
            (void)sat_->simplify();
            if (!check_timed_out()) {
                sat_->assume(bad_any_lit_);
                int bres = sat_solve();
                if (bres == SatSolver::UNSAT) {
                    build_solution_from_fixedpoint(max_frame_, res);
                    return true;
                }
                if (bres == SatSolver::SAT) {
                    sat_->release_model();
                }
            }
        }

        // Stage 2 (Additive 3-var per-mode Houdini on top of committed Stage 1 F_inf!):
        // Runs ONLY for compact VMT loops (3..5 BV params, <= 12 modes) where Stage 1 did not
        // yet prove safety (e.g. two-phase counter loops needing `p1 + p2 >=s p3` / `p1 + p2 == p3`).
        if (has_signed_cmp && bv_params.size() >= 3 && bv_params.size() <= 5 &&
            modes.size() >= 2 && modes.size() <= 12 && !check_timed_out()) {
            const auto st2_start = std::chrono::steady_clock::now();
            auto st2_budget_ok = [&]() -> bool {
                if (check_timed_out()) return false;
                double ms = std::chrono::duration<double, std::milli>(
                                std::chrono::steady_clock::now() - st2_start)
                                .count();
                return ms < 220.0;
            };

            std::vector<SharedPred> add_preds;
            for (size_t i = 0; i < bv_params.size(); ++i) {
                uint32_t p1 = bv_params[i];
                uint32_t w1 = rl.params[p1].width;
                for (size_t j = i + 1; j < bv_params.size(); ++j) {
                    uint32_t p2 = bv_params[j];
                    if (rl.params[p2].width != w1) continue;
                    for (size_t k = 0; k < bv_params.size(); ++k) {
                        if (k == i || k == j) continue;
                        uint32_t p3 = bv_params[k];
                        if (rl.params[p3].width != w1) continue;
                        add_preds.push_back(
                            {{WordPredKind::AddEq, p1, p2, w1, 0, PcGuardMode::None, {}, p3}, 0, 0});
                        add_preds.push_back(
                            {{WordPredKind::AddSle, p1, p2, w1, 0, PcGuardMode::None, {}, p3}, 0, 0});
                        add_preds.push_back(
                            {{WordPredKind::SleAdd, p1, p2, w1, 0, PcGuardMode::None, {}, p3}, 0, 0});
                    }
                }
            }
            if (!add_preds.empty()) {
                auto ensure_add_enc = [&](size_t pid) {
                    if (add_preds[pid].cur_sat == 0) {
                        add_preds[pid].cur_sat =
                            enc_->encode(build_word_lemma_aig(r, add_preds[pid].wl, rl.slot_aig[0]));
                        add_preds[pid].nxt_sat =
                            enc_->encode(build_word_lemma_aig(r, add_preds[pid].wl, rl.nxt_aig));
                    }
                };

                // Re-discover reachable modes starting from init_mode (so Stage 2 can prune modes
                // that become unreachable once additive invariants are known!).
                std::vector<ModeInfo> m2;
                std::unordered_map<uint32_t, size_t> m2_idx;
                auto add_m2 = [&](uint32_t mode, const std::vector<uint8_t>* seed) {
                    size_t idx = m2.size();
                    ModeInfo mi;
                    mi.mode = mode;
                    mi.cur_lit = encode_mode_lit(mode, rl.slot_sat[0]);
                    mi.nxt_lit = encode_mode_lit(mode, rl.nxt_sat);
                    if (seed) {
                        for (size_t pid = 0; pid < add_preds.size(); ++pid) {
                            if (eval_word_lemma_on_state(r, add_preds[pid].wl, *seed)) {
                                ensure_add_enc(pid);
                                mi.alive_preds.push_back(static_cast<uint32_t>(pid));
                            }
                        }
                    }
                    m2.push_back(std::move(mi));
                    m2_idx[mode] = idx;
                };
                add_m2(init_mode, nullptr);

                uint32_t st2_calls = 0;
                bool st2_ok = true;
                bool st2_changed = true;
                while (st2_changed && st2_ok) {
                    st2_changed = false;
                    // Discover reachable modes under Stage 1 (already in SAT) + Stage 2 candidates.
                    while (true) {
                        if (!st2_budget_ok() || ++st2_calls > 120u) {
                            st2_ok = false;
                            break;
                        }
                        int32_t h_act = sat_->new_var();
                        ++tmp_vars_since_simplify_;
                        std::vector<int32_t> rc;
                        rc.push_back(-h_act);
                        for (const ModeInfo& mi : m2) rc.push_back(mi.cur_lit);
                        sat_->add_clause(rc);
                        for (const ModeInfo& mi : m2) {
                            for (uint32_t pid : mi.alive_preds) {
                                sat_->add_clause({-h_act, -mi.cur_lit, add_preds[pid].cur_sat});
                            }
                            sat_->add_clause({-h_act, -mi.nxt_lit});
                        }
                        sat_->assume(h_act);
                        sat_->assume(rl.trans_to_lit);
                        int sr = sat_solve();
                        if (sr == SatSolver::SAT) {
                            std::vector<uint8_t> st(rl.num_bits, 0u);
                            for (uint32_t b = 0; b < rl.num_bits; ++b) {
                                st[b] = (sat_->value(rl.nxt_sat[b]) > 0) ? 1u : 0u;
                            }
                            sat_->release_model();
                            sat_->add_clause({-h_act});
                            uint32_t mn = decode_mode(st);
                            if (m2_idx.count(mn) || m2.size() >= 16u) {
                                st2_ok = false;
                                break;
                            }
                            add_m2(mn, &st);
                            st2_changed = true;
                        } else {
                            sat_->add_clause({-h_act});
                            if (sr == SatSolver::UNKNOWN) st2_ok = false;
                            break;
                        }
                    }
                    if (!st2_ok) break;

                    for (size_t mi_idx = 1; mi_idx < m2.size() && st2_ok; ++mi_idx) {
                        while (!m2[mi_idx].alive_preds.empty()) {
                            if (!st2_budget_ok() || ++st2_calls > 120u) {
                                st2_ok = false;
                                break;
                            }
                            int32_t h_act = sat_->new_var();
                            ++tmp_vars_since_simplify_;
                            std::vector<int32_t> rc;
                            rc.push_back(-h_act);
                            for (const ModeInfo& mi : m2) rc.push_back(mi.cur_lit);
                            sat_->add_clause(rc);
                            for (const ModeInfo& mi : m2) {
                                for (uint32_t pid : mi.alive_preds) {
                                    sat_->add_clause({-h_act, -mi.cur_lit, add_preds[pid].cur_sat});
                                }
                            }
                            sat_->add_clause({-h_act, m2[mi_idx].nxt_lit});
                            std::vector<int32_t> viol;
                            viol.push_back(-h_act);
                            for (uint32_t pid : m2[mi_idx].alive_preds) {
                                int32_t nl = -add_preds[pid].nxt_sat;
                                viol.push_back(nl);
                                sat_->set_phase(nl);
                            }
                            sat_->add_clause(viol);
                            sat_->assume(h_act);
                            sat_->assume(rl.trans_to_lit);
                            int sr = sat_solve();
                            for (uint32_t pid : m2[mi_idx].alive_preds) {
                                sat_->unphase(add_preds[pid].nxt_sat);
                            }
                            if (sr == SatSolver::SAT) {
                                std::vector<uint8_t> st(rl.num_bits, 0u);
                                for (uint32_t b = 0; b < rl.num_bits; ++b) {
                                    st[b] = (sat_->value(rl.nxt_sat[b]) > 0) ? 1u : 0u;
                                }
                                sat_->release_model();
                                sat_->add_clause({-h_act});
                                auto& ap = m2[mi_idx].alive_preds;
                                size_t before = ap.size();
                                ap.erase(std::remove_if(ap.begin(), ap.end(),
                                                        [&](uint32_t pid) {
                                                            return !eval_word_lemma_on_state(
                                                                r, add_preds[pid].wl, st);
                                                        }),
                                         ap.end());
                                if (ap.size() == before) ap.clear();
                                st2_changed = true;
                            } else {
                                sat_->add_clause({-h_act});
                                if (sr == SatSolver::UNKNOWN) st2_ok = false;
                                break;
                            }
                        }
                    }
                }

                if (st2_ok) {
                    bool st2_added = false;
                    if (m2.size() < modes.size()) {
                        std::vector<int32_t> rc;
                        pc_reach_modes_[r].reachable_mode_cubes.clear();
                        for (const ModeInfo& mi : m2) {
                            rc.push_back(mi.cur_lit);
                            pc_reach_modes_[r].reachable_mode_cubes.push_back(
                                make_mode_cube(mi.mode));
                        }
                        sat_->add_clause(rc);
                        st2_added = true;
                    }
                    for (size_t mi_idx = 1; mi_idx < m2.size(); ++mi_idx) {
                        const ModeInfo& mi = m2[mi_idx];
                        if (mi.alive_preds.empty()) continue;
                        std::set<std::tuple<uint32_t, uint32_t, uint32_t>> eq3;
                        for (uint32_t pid : mi.alive_preds) {
                            const WordLemma& wl = add_preds[pid].wl;
                            if (wl.kind == WordPredKind::AddEq) {
                                eq3.insert({wl.param1, wl.param2, wl.param3});
                            }
                        }
                        Cube mcube = make_mode_cube(mi.mode);
                        for (uint32_t pid : mi.alive_preds) {
                            WordLemma wl = add_preds[pid].wl;
                            if ((wl.kind == WordPredKind::AddSle ||
                                 wl.kind == WordPredKind::SleAdd) &&
                                eq3.count({wl.param1, wl.param2, wl.param3})) {
                                continue;
                            }
                            wl.pc_mode = PcGuardMode::RequirePc;
                            wl.pc_cube = mcube;
                            sat_->add_clause({-mi.cur_lit, add_preds[pid].cur_sat});
                            word_inf_lemmas_[r].push_back(std::move(wl));
                            ++word_lemmas_learned_;
                            st2_added = true;
                        }
                    }
                    if (st2_added && !check_timed_out()) {
                        tmp_vars_since_simplify_ = 0;
                        (void)sat_->simplify();
                        sat_->assume(bad_any_lit_);
                        int bres = sat_solve();
                        if (bres == SatSolver::UNSAT) {
                            build_solution_from_fixedpoint(max_frame_, res);
                            return true;
                        }
                        if (bres == SatSolver::SAT) sat_->release_model();
                    }
                }
            }
        }
        return false;
    }

    // Fast bounded concrete forward witness rollout (<= 15ms):
    // Catches deterministic / shallow BV UNSAT loops (e.g. modular multiplication wrap-around)
    // and pre-populates `witnesses_` for IC3 reuse.
    bool run_forward_witness_rollout(BitIc3Result& res) {
        if (rels_.empty() || aig_.num_nodes() > 60000 || check_timed_out()) return false;
        const auto start = std::chrono::steady_clock::now();
        auto budget_ok = [&]() -> bool {
            if (check_timed_out()) return false;
            double ms = std::chrono::duration<double, std::milli>(
                            std::chrono::steady_clock::now() - start)
                            .count();
            return ms < 20.0;
        };

        // Seed 1 concrete Init witness per has_sat_fact relation.
        std::vector<uint32_t> frontier;
        for (size_t r = 0; r < rels_.size(); ++r) {
            const RelLayout& rl = rels_[r];
            if (rl.fact_subs.empty() || !budget_ok()) continue;
            int32_t fired_fi = -1;
            std::vector<uint8_t> st;
            int sr = check_init_intersects(static_cast<uint32_t>(r), {}, &fired_fi, &st);
            if (sr == SatSolver::SAT && fired_fi >= 0) {
                int32_t wi = add_witness(
                    static_cast<uint32_t>(r),
                    fact_subs_[static_cast<size_t>(fired_fi)].orig_clause_id,
                    std::move(st), {});
                frontier.push_back(static_cast<uint32_t>(wi));
            }
        }
        if (frontier.empty()) return false;

        // Precompute outgoing single-body transitions per relation.
        std::vector<std::vector<uint32_t>> out_lin_trans(rels_.size());
        for (size_t ti = 0; ti < trans_subs_.size(); ++ti) {
            if (trans_subs_[ti].body_slots.size() == 1) {
                out_lin_trans[trans_subs_[ti].body_slots[0].rel_id].push_back(
                    static_cast<uint32_t>(ti));
            }
        }

        uint32_t rollout_calls = 0;
        constexpr uint32_t kMaxRolloutCalls = 64;
        for (uint32_t step = 0; step < 24 && !frontier.empty() && rollout_calls < kMaxRolloutCalls;
             ++step) {
            if (!budget_ok()) break;
            std::vector<uint32_t> next_frontier;
            const size_t lim = std::min<size_t>(frontier.size(), 2);
            for (size_t fi = 0; fi < lim && rollout_calls < kMaxRolloutCalls; ++fi) {
                if (!budget_ok()) break;
                const uint32_t wi = frontier[fi];
                const uint32_t r = witnesses_[wi].rel_id;
                const RelLayout& rl = rels_[r];
                const std::vector<uint8_t> st = witnesses_[wi].state;

                // Check if any single-body query on `r` fires directly on `st`!
                for (uint32_t qi : rl.query_subs) {
                    const QuerySub& qs = query_subs_[qi];
                    if (qs.body_slots.size() != 1) continue;
                    if (!budget_ok() || ++rollout_calls > kMaxRolloutCalls) break;
                    sat_->assume(qs.sel_lit);
                    for (uint32_t b = 0; b < rl.num_bits; ++b) {
                        sat_->assume(st[b] ? rl.slot_sat[0][b] : -rl.slot_sat[0][b]);
                    }
                    int qr = sat_solve();
                    if (qr == SatSolver::SAT) {
                        sat_->release_model();
                        return finish_cex_from_query_witnesses(
                            qi, {static_cast<int32_t>(wi)}, res);
                    }
                }

                // Take 1 concrete step along outgoing linear transitions (try up to 2).
                size_t tried = 0;
                for (uint32_t ti : out_lin_trans[r]) {
                    if (tried >= 2 || rollout_calls >= kMaxRolloutCalls || !budget_ok()) break;
                    ++rollout_calls;
                    const size_t before_w = witnesses_.size();
                    int32_t nwi = replay_trans_witness(ti, {static_cast<int32_t>(wi)}, {});
                    if (nwi >= 0 && static_cast<size_t>(nwi) >= before_w) {
                        next_frontier.push_back(static_cast<uint32_t>(nwi));
                        ++tried;
                    }
                }
            }
            frontier.swap(next_frontier);
        }
        return false;
    }

    bool run_word_houdini(BitIc3Result& res, const std::vector<bool>& skip_rels) {
        if (!cfg_.use_word_houdini || rels_.empty() || total_state_bits_ > 1024 ||
            aig_.num_nodes() > 35000 || rels_.size() > 16 || check_timed_out()) {
            return false;
        }
        const auto w_start = std::chrono::steady_clock::now();
        auto w_budget_ok = [&]() -> bool {
            if (check_timed_out()) return false;
            double ms = std::chrono::duration<double, std::milli>(
                            std::chrono::steady_clock::now() - w_start)
                            .count();
            return ms < 150.0;
        };

        const size_t nrels = rels_.size();
        const auto prob_consts = collect_problem_bv_constants(prob_);

        // 1. Identify candidate live BV params, PC-guards (for VMT), and initial samples per rel.
        std::vector<std::vector<uint32_t>> bv_params(nrels);
        std::vector<Cube> excluded_pc(nrels);
        std::vector<std::vector<std::vector<uint8_t>>> samples(nrels);
        bool any_bv_rel = false;

        for (size_t r = 0; r < nrels; ++r) {
            if (r < skip_rels.size() && skip_rels[r]) continue;
            const RelLayout& rl = rels_[r];
            if (!rl.reaches_query || !rl.fwd_reachable) continue;
            if (r < houdini_reachable_.size() && !houdini_reachable_[r]) continue;

            for (size_t p = 0; p < rl.params.size(); ++p) {
                const ParamLayout& pl = rl.params[p];
                if (!pl.is_bool && pl.width >= 2 && pl.width <= 64 &&
                    param_all_bits_live(static_cast<uint32_t>(r), static_cast<uint32_t>(p))) {
                    bv_params[r].push_back(static_cast<uint32_t>(p));
                    if (bv_params[r].size() >= 16) break;
                }
            }
            if (bv_params[r].empty()) continue;
            any_bv_rel = true;

            // Detect VMT init-PC pattern: all live Bool params fixed in Init, while at least one
            // BV param is unconstrained across all bits in Init!
            if (rl.has_sat_fact && r < init_domain_.size() &&
                init_domain_[r].size() == rl.num_bits) {
                Cube pc_cube;
                bool all_bools_fixed = true;
                uint32_t n_live_bools = 0;
                for (size_t p = 0; p < rl.params.size(); ++p) {
                    if (!rl.params[p].is_bool) continue;
                    uint32_t cb = rl.orig_to_live[rl.params[p].orig_bit_offset];
                    if (cb == UINT32_MAX) continue;
                    ++n_live_bools;
                    uint8_t dom = init_domain_[r][cb];
                    if (dom == 1u) pc_cube.push_back(mk_bit_lit(cb, true));
                    else if (dom == 2u) pc_cube.push_back(mk_bit_lit(cb, false));
                    else {
                        all_bools_fixed = false;
                        break;
                    }
                }
                bool any_free_bv = false;
                for (uint32_t p : bv_params[r]) {
                    const ParamLayout& pl = rl.params[p];
                    bool all_free = true;
                    for (uint32_t lb = 0; lb < pl.width; ++lb) {
                        uint32_t cb = rl.orig_to_live[pl.orig_bit_offset + lb];
                        if (init_domain_[r][cb] != 3u) {
                            all_free = false;
                            break;
                        }
                    }
                    if (all_free) {
                        any_free_bv = true;
                        break;
                    }
                }
                if (all_bools_fixed && n_live_bools >= 1 && n_live_bools <= 10 &&
                    any_free_bv && rl.has_self_loop) {
                    std::sort(pc_cube.begin(), pc_cube.end());
                    excluded_pc[r] = std::move(pc_cube);
                }
            }

            if (excluded_pc[r].empty()) {
                samples[r] = init_samples_[r];
            } else if (!rl.incoming_trans.empty()) {
                // Collect up to 8 concrete 1-step post-init_pc sample states!
                int32_t tmp = sat_->new_var();
                ++tmp_vars_since_simplify_;
                std::vector<int32_t> not_pc;
                not_pc.reserve(excluded_pc[r].size() + 1);
                not_pc.push_back(-tmp);
                for (BitLit l : excluded_pc[r]) {
                    not_pc.push_back(to_nxt_sat(static_cast<uint32_t>(r), bit_lit_neg(l)));
                }
                sat_->add_clause(not_pc);

                for (int si = 0; si < 6 && !check_timed_out(); ++si) {
                    sat_->assume(act_f_[0]);
                    sat_->assume(rl.trans_to_lit);
                    sat_->assume(tmp);
                    int sr = sat_solve();
                    if (sr != SatSolver::SAT) break;
                    std::vector<uint8_t> st(rl.num_bits, 0u);
                    for (uint32_t b = 0; b < rl.num_bits; ++b) {
                        st[b] = (sat_->value(rl.nxt_sat[b]) > 0) ? 1u : 0u;
                    }
                    sat_->release_model();
                    // Block exact state on next sample for diversity
                    std::vector<int32_t> blk;
                    blk.reserve(rl.num_bits + 1);
                    blk.push_back(-tmp);
                    for (uint32_t b = 0; b < rl.num_bits; ++b) {
                        blk.push_back(st[b] ? -rl.nxt_sat[b] : rl.nxt_sat[b]);
                    }
                    sat_->add_clause(blk);
                    samples[r].push_back(std::move(st));
                }
                sat_->add_clause({-tmp});
            }
        }
        if (!any_bv_rel) return false;

        // 2. Binary-search tight Init BV interval discovery (for unconditional has_sat_fact rels).
        std::vector<std::unordered_map<uint32_t, std::vector<uint64_t>>> bs_bounds(nrels);
        uint32_t bs_calls = 0;
        constexpr uint32_t kMaxBsCalls = 96;

        for (size_t r = 0; r < nrels && bs_calls < kMaxBsCalls; ++r) {
            const RelLayout& rl = rels_[r];
            if (!rl.has_sat_fact || !excluded_pc[r].empty() || samples[r].empty()) continue;
            const size_t n_bs = std::min<size_t>(bv_params[r].size(), 6);
            for (size_t pi = 0; pi < n_bs && bs_calls < kMaxBsCalls; ++pi) {
                if (check_timed_out()) return false;
                const uint32_t p = bv_params[r][pi];
                const uint32_t w = rl.params[p].width;
                const uint64_t mask = bv_mask_u64(w);
                const uint64_t sbit = bv_sign_bit_u64(w);
                const uint64_t smax = sbit - 1u;

                uint64_t u_lo_s = mask, u_hi_s = 0;
                uint64_t s_lo_s = smax, s_hi_s = sbit;
                for (const auto& st : samples[r]) {
                    uint64_t v = eval_param_u64(static_cast<uint32_t>(r), p, st);
                    if (v < u_lo_s) u_lo_s = v;
                    if (v > u_hi_s) u_hi_s = v;
                    if (bv_sle_u64(v, s_lo_s, w)) s_lo_s = v;
                    if (bv_sle_u64(s_hi_s, v, w)) s_hi_s = v;
                }

                Bits pbits = extract_param_aig_bits(static_cast<uint32_t>(r), p, rl.slot_aig[0]);
                auto check_init_gt_u = [&](uint64_t thresh, uint64_t& out_val) -> int {
                    AigLit gt = bb_.bv_ult(bb_.bv_const(BigInt(thresh), w), pbits);
                    int32_t gsat = enc_->encode(gt);
                    sat_->assume(rl.slot_init_any_lit[0]);
                    sat_->assume(gsat);
                    ++bs_calls;
                    int sr = sat_solve();
                    if (sr == SatSolver::SAT) {
                        std::vector<uint8_t> st(rl.num_bits, 0u);
                        for (uint32_t b = 0; b < rl.num_bits; ++b) {
                            st[b] = (sat_->value(rl.slot_sat[0][b]) > 0) ? 1u : 0u;
                        }
                        sat_->release_model();
                        out_val = eval_param_u64(static_cast<uint32_t>(r), p, st);
                        if (samples[r].size() < 24) samples[r].push_back(std::move(st));
                    }
                    return sr;
                };

                // Binary search tight unsigned upper bound in Init (fast 1-call skip if unbounded!).
                if (u_hi_s < mask && bs_calls + 2 < kMaxBsCalls) {
                    // Quick check: is max value `mask` achievable in Init?
                    AigLit eq_max = bb_.bv_eq(pbits, bb_.bv_const(BigInt(mask), w));
                    sat_->assume(rl.slot_init_any_lit[0]);
                    sat_->assume(enc_->encode(eq_max));
                    ++bs_calls;
                    int rmax = sat_solve();
                    if (rmax == SatSolver::SAT) {
                        sat_->release_model();
                    } else if (rmax == SatSolver::UNSAT) {
                        uint64_t lo = u_hi_s;
                        uint64_t hi = mask - 1u;
                        uint64_t got = 0;
                        // First check if lo is ALREADY exact max!
                        int r0 = check_init_gt_u(lo, got);
                        if (r0 == SatSolver::UNSAT) {
                            hi = lo;
                        } else if (r0 == SatSolver::SAT) {
                            lo = std::max(lo + 1u, got);
                            for (int step = 0; step < 12 && lo < hi && bs_calls < kMaxBsCalls; ++step) {
                                uint64_t mid = lo + (hi - lo) / 2u;
                                int rm = check_init_gt_u(mid, got);
                                if (rm == SatSolver::UNSAT) {
                                    hi = mid;
                                } else if (rm == SatSolver::SAT) {
                                    lo = std::max(mid + 1u, got);
                                } else {
                                    break;
                                }
                            }
                        }
                        if (hi < mask) {
                            bs_bounds[r][p].push_back(hi);
                            if (hi + 1u < mask) bs_bounds[r][p].push_back(hi + 1u);
                        }
                    }
                }

                // Quick unsigned lower bound check if u_lo_s > 0.
                if (u_lo_s > 0 && bs_calls + 2 < kMaxBsCalls) {
                    AigLit lt = bb_.bv_ult(pbits, bb_.bv_const(BigInt(u_lo_s), w));
                    sat_->assume(rl.slot_init_any_lit[0]);
                    sat_->assume(enc_->encode(lt));
                    ++bs_calls;
                    int rlt = sat_solve();
                    if (rlt == SatSolver::UNSAT) {
                        bs_bounds[r][p].push_back(u_lo_s);
                    } else if (rlt == SatSolver::SAT) {
                        sat_->release_model();
                    }
                }

                // Quick signed lower/upper bound check if tight on samples.
                if (s_lo_s != sbit && bs_calls + 2 < kMaxBsCalls) {
                    AigLit slt = bb_.bv_slt(pbits, bb_.bv_const(BigInt(s_lo_s), w));
                    sat_->assume(rl.slot_init_any_lit[0]);
                    sat_->assume(enc_->encode(slt));
                    ++bs_calls;
                    int rslt = sat_solve();
                    if (rslt == SatSolver::UNSAT) {
                        bs_bounds[r][p].push_back(s_lo_s);
                    } else if (rslt == SatSolver::SAT) {
                        sat_->release_model();
                    }
                }
                if (s_hi_s != smax && bs_calls + 2 < kMaxBsCalls) {
                    AigLit sgt = bb_.bv_slt(bb_.bv_const(BigInt(s_hi_s), w), pbits);
                    sat_->assume(rl.slot_init_any_lit[0]);
                    sat_->assume(enc_->encode(sgt));
                    ++bs_calls;
                    int rsgt = sat_solve();
                    if (rsgt == SatSolver::UNSAT) {
                        bs_bounds[r][p].push_back(s_hi_s);
                    } else if (rsgt == SatSolver::SAT) {
                        sat_->release_model();
                    }
                }
            }
        }

        // 3. Build sample-filtered WordLemma candidate pool per relation.
        struct CandEntry {
            WordLemma wl;
            bool alive = true;
            std::vector<int32_t> slot_sat; // per slot s
            int32_t nxt_sat = 0;
        };
        std::vector<std::vector<CandEntry>> cands(nrels);
        bool any_cand = false;

        for (size_t r = 0; r < nrels; ++r) {
            if (bv_params[r].empty()) continue;
            const RelLayout& rl = rels_[r];
            const auto& smps = samples[r];
            auto try_add = [&](WordLemma wl) {
                if (cands[r].size() >= 140) return;
                for (const auto& st : smps) {
                    if (!eval_word_lemma_on_state(static_cast<uint32_t>(r), wl, st)) return;
                }
                cands[r].push_back({std::move(wl), true, {}, 0});
            };

            const Cube& pc = excluded_pc[r];
            const PcGuardMode pmode = pc.empty() ? PcGuardMode::None : PcGuardMode::ExcludePc;
            // Pairwise relational candidates: Eq, Ule, Sle
            for (size_t i = 0; i < bv_params[r].size(); ++i) {
                uint32_t p1 = bv_params[r][i];
                uint32_t w1 = rl.params[p1].width;
                for (size_t j = i + 1; j < bv_params[r].size(); ++j) {
                    uint32_t p2 = bv_params[r][j];
                    if (rl.params[p2].width != w1) continue;
                    try_add({WordPredKind::Eq, p1, p2, w1, 0, pmode, pc});
                    try_add({WordPredKind::Sle, p1, p2, w1, 0, pmode, pc});
                    try_add({WordPredKind::Sle, p2, p1, w1, 0, pmode, pc});
                    try_add({WordPredKind::Ule, p1, p2, w1, 0, pmode, pc});
                    try_add({WordPredKind::Ule, p2, p1, w1, 0, pmode, pc});
                }
            }

            // Per-parameter constant/interval bounds (sign/non-negativity, problem consts, BS bounds)
            for (uint32_t p : bv_params[r]) {
                const uint32_t w = rl.params[p].width;
                const uint64_t mask = bv_mask_u64(w);
                const uint64_t sbit = bv_sign_bit_u64(w);
                const uint64_t smax = sbit - 1u;

                std::vector<uint64_t> cvals = {0u, 1u};
                if (auto it = prob_consts.find(w); it != prob_consts.end()) {
                    cvals.insert(cvals.end(), it->second.begin(), it->second.end());
                }
                if (auto it = bs_bounds[r].find(p); it != bs_bounds[r].end()) {
                    cvals.insert(cvals.end(), it->second.begin(), it->second.end());
                }
                std::sort(cvals.begin(), cvals.end());
                cvals.erase(std::unique(cvals.begin(), cvals.end()), cvals.end());
                if (cvals.size() > 10) cvals.resize(10);

                // Prioritize signed non-negativity (p >=s 0) and positivity (p >=s 1) first!
                try_add({WordPredKind::ConstSge, p, 0, w, 0u, pmode, pc});
                if (smax >= 1u) try_add({WordPredKind::ConstSge, p, 0, w, 1u, pmode, pc});
                for (uint64_t cv : cvals) {
                    if (cv != 0u && cv != 1u && cv != sbit) {
                        try_add({WordPredKind::ConstSge, p, 0, w, cv, pmode, pc});
                    }
                    if (cv != smax) try_add({WordPredKind::ConstSle, p, 0, w, cv, pmode, pc});
                    if (cv != mask) try_add({WordPredKind::ConstUle, p, 0, w, cv, pmode, pc});
                    if (cv != 0u) try_add({WordPredKind::ConstUge, p, 0, w, cv, pmode, pc});
                }
            }

            if (!cands[r].empty()) any_cand = true;
        }
        if (!any_cand) return false;

        constexpr uint32_t kMaxWordSatCalls = 180;
        uint32_t w_calls = 0;

        // 4. Phase W-Init: verify unconditional candidates against Init(r).
        for (size_t r = 0; r < nrels; ++r) {
            if (cands[r].empty() || !excluded_pc[r].empty()) continue;
            const RelLayout& rl = rels_[r];
            if (!rl.has_sat_fact) continue;

            for (CandEntry& ce : cands[r]) {
                ce.slot_sat.assign(rl.max_body_mult, 0);
                AigLit a0 = build_word_lemma_aig(static_cast<uint32_t>(r), ce.wl, rl.slot_aig[0]);
                ce.slot_sat[0] = enc_->encode(a0);
            }

            while (true) {
                std::vector<int32_t> viol;
                for (const CandEntry& ce : cands[r]) {
                    if (ce.alive) viol.push_back(-ce.slot_sat[0]);
                }
                if (viol.empty()) break;
                if (!w_budget_ok() || ++w_calls > kMaxWordSatCalls) return false;

                int32_t tmp = sat_->new_var();
                ++tmp_vars_since_simplify_;
                viol.push_back(-tmp);
                sat_->add_clause(viol);
                sat_->assume(rl.slot_init_any_lit[0]);
                sat_->assume(tmp);
                int sr = sat_solve();
                if (sr == SatSolver::SAT) {
                    std::vector<uint8_t> st(rl.num_bits, 0u);
                    for (uint32_t b = 0; b < rl.num_bits; ++b) {
                        st[b] = (sat_->value(rl.slot_sat[0][b]) > 0) ? 1u : 0u;
                    }
                    sat_->release_model();
                    sat_->add_clause({-tmp});
                    bool dropped = false;
                    for (CandEntry& ce : cands[r]) {
                        if (ce.alive &&
                            !eval_word_lemma_on_state(static_cast<uint32_t>(r), ce.wl, st)) {
                            ce.alive = false;
                            dropped = true;
                        }
                    }
                    if (!dropped) {
                        // Defensive fallback against unexpected model discrepancy.
                        for (CandEntry& ce : cands[r]) ce.alive = false;
                        break;
                    }
                } else {
                    sat_->add_clause({-tmp});
                    if (sr == SatSolver::UNKNOWN) return false;
                    break;
                }
            }
        }

        // Encode surviving candidates on all body slots and nxt_aig.
        any_cand = false;
        for (size_t r = 0; r < nrels; ++r) {
            const RelLayout& rl = rels_[r];
            for (CandEntry& ce : cands[r]) {
                if (!ce.alive) continue;
                any_cand = true;
                if (ce.slot_sat.size() < rl.max_body_mult) {
                    ce.slot_sat.assign(rl.max_body_mult, 0);
                }
                for (uint32_t s = 0; s < rl.max_body_mult; ++s) {
                    if (ce.slot_sat[s] == 0) {
                        AigLit as = build_word_lemma_aig(
                            static_cast<uint32_t>(r), ce.wl, rl.slot_aig[s]);
                        ce.slot_sat[s] = enc_->encode(as);
                    }
                }
                AigLit an = build_word_lemma_aig(static_cast<uint32_t>(r), ce.wl, rl.nxt_aig);
                ce.nxt_sat = enc_->encode(an);
            }
        }
        if (!any_cand) return false;

        // Precompute incoming body slots per target h.
        std::vector<std::vector<BodySlotRef>> incoming_slots(nrels);
        for (size_t h = 0; h < nrels; ++h) {
            auto& srcs = incoming_slots[h];
            for (uint32_t ti : rels_[h].incoming_trans) {
                for (const BodySlotRef& bs : trans_subs_[ti].body_slots) srcs.push_back(bs);
            }
            std::sort(srcs.begin(), srcs.end(), [](const BodySlotRef& a, const BodySlotRef& b) {
                return a.rel_id != b.rel_id ? a.rel_id < b.rel_id : a.slot < b.slot;
            });
            srcs.erase(
                std::unique(srcs.begin(), srcs.end(),
                            [](const BodySlotRef& a, const BodySlotRef& b) {
                                return a.rel_id == b.rel_id && a.slot == b.slot;
                            }),
                srcs.end());
        }

        // 5. Phase W-Trans: Unified monotone transition greatest fixedpoint!
        bool changed = true;
        while (changed) {
            changed = false;
            for (size_t h = 0; h < nrels; ++h) {
                const RelLayout& hrl = rels_[h];
                if (hrl.incoming_trans.empty()) continue;

                std::vector<int32_t> viol;
                for (const CandEntry& ce : cands[h]) {
                    if (ce.alive) viol.push_back(-ce.nxt_sat);
                }
                if (viol.empty()) continue;
                if (!w_budget_ok() || ++w_calls > kMaxWordSatCalls) return false;

                int32_t w_act = sat_->new_var();
                ++tmp_vars_since_simplify_;
                for (const BodySlotRef& bs : incoming_slots[h]) {
                    const uint32_t sr_id = bs.rel_id;
                    int32_t act_b = rels_[sr_id].slot_active_lit[bs.slot];
                    for (const CandEntry& ce : cands[sr_id]) {
                        if (ce.alive) {
                            sat_->add_clause({-w_act, -act_b, ce.slot_sat[bs.slot]});
                        }
                    }
                }
                for (int32_t vl : viol) sat_->set_phase(vl);
                viol.push_back(-w_act);
                sat_->add_clause(viol);
                sat_->assume(w_act);
                sat_->assume(hrl.trans_to_lit);
                int sr = sat_solve();
                for (size_t vi = 0; vi + 1 < viol.size(); ++vi) {
                    sat_->unphase(std::abs(viol[vi]));
                }
                if (sr == SatSolver::SAT) {
                    std::vector<uint8_t> st(hrl.num_bits, 0u);
                    for (uint32_t b = 0; b < hrl.num_bits; ++b) {
                        st[b] = (sat_->value(hrl.nxt_sat[b]) > 0) ? 1u : 0u;
                    }
                    sat_->release_model();
                    sat_->add_clause({-w_act});
                    bool dropped = false;
                    for (CandEntry& ce : cands[h]) {
                        if (ce.alive &&
                            !eval_word_lemma_on_state(static_cast<uint32_t>(h), ce.wl, st)) {
                            ce.alive = false;
                            dropped = true;
                            changed = true;
                        }
                    }
                    if (!dropped) {
                        for (CandEntry& ce : cands[h]) ce.alive = false;
                        changed = true;
                    }
                } else {
                    sat_->add_clause({-w_act});
                    if (sr == SatSolver::UNKNOWN) return false;
                }
            }
        }

        // 6. Phase W-Commit: Fixedpoint reached! Prune redundant bounds & commit to F_inf!
        bool added_any = false;
        for (size_t r = 0; r < nrels; ++r) {
            const RelLayout& rl = rels_[r];
            std::vector<CandEntry*> kept;
            for (CandEntry& ce : cands[r]) {
                if (ce.alive) kept.push_back(&ce);
            }
            if (kept.empty()) continue;

            // Track equalities and tightest constant bounds per param.
            std::set<std::pair<uint32_t, uint32_t>> eq_set;
            std::unordered_map<uint32_t, uint64_t> min_ule, max_uge, min_sle, max_sge;
            std::unordered_map<uint32_t, uint32_t> p_width;

            for (const CandEntry* ce : kept) {
                const WordLemma& wl = ce->wl;
                p_width[wl.param1] = wl.width;
                if (wl.kind == WordPredKind::Eq) {
                    eq_set.insert({std::min(wl.param1, wl.param2), std::max(wl.param1, wl.param2)});
                } else if (wl.kind == WordPredKind::ConstUle) {
                    auto [it, ins] = min_ule.emplace(wl.param1, wl.bound);
                    if (!ins && wl.bound < it->second) it->second = wl.bound;
                } else if (wl.kind == WordPredKind::ConstUge) {
                    auto [it, ins] = max_uge.emplace(wl.param1, wl.bound);
                    if (!ins && wl.bound > it->second) it->second = wl.bound;
                } else if (wl.kind == WordPredKind::ConstSle) {
                    auto [it, ins] = min_sle.emplace(wl.param1, wl.bound);
                    if (!ins && bv_sle_u64(wl.bound, it->second, wl.width)) it->second = wl.bound;
                } else if (wl.kind == WordPredKind::ConstSge) {
                    auto [it, ins] = max_sge.emplace(wl.param1, wl.bound);
                    if (!ins && bv_sle_u64(it->second, wl.bound, wl.width)) it->second = wl.bound;
                }
            }

            for (const CandEntry* ce : kept) {
                const WordLemma& wl = ce->wl;
                if (wl.kind == WordPredKind::Ule || wl.kind == WordPredKind::Sle) {
                    if (eq_set.count({std::min(wl.param1, wl.param2), std::max(wl.param1, wl.param2)})) {
                        continue;
                    }
                } else if (wl.kind == WordPredKind::ConstUle && wl.bound != min_ule[wl.param1]) {
                    continue;
                } else if (wl.kind == WordPredKind::ConstUge && wl.bound != max_uge[wl.param1]) {
                    continue;
                } else if (wl.kind == WordPredKind::ConstSle && wl.bound != min_sle[wl.param1]) {
                    continue;
                } else if (wl.kind == WordPredKind::ConstSge && wl.bound != max_sge[wl.param1]) {
                    continue;
                }

                // Assert permanently in SAT on every body slot of r!
                for (uint32_t s = 0; s < rl.max_body_mult; ++s) {
                    if (rl.has_sat_fact) {
                        sat_->add_clause({ce->slot_sat[s]});
                    } else {
                        sat_->add_clause({-rl.slot_active_lit[s], ce->slot_sat[s]});
                    }
                }
                word_inf_lemmas_[r].push_back(wl);
                ++word_lemmas_learned_;
                added_any = true;
            }
        }

        if (added_any) {
            tmp_vars_since_simplify_ = 0;
            (void)sat_->simplify();
            if (!check_timed_out()) {
                sat_->assume(bad_any_lit_);
                int bres = sat_solve();
                if (bres == SatSolver::UNSAT) {
                    build_solution_from_fixedpoint(max_frame_, res);
                    return true;
                }
                if (bres == SatSolver::SAT) {
                    sat_->release_model();
                }
            }
        }
        return false;
    }

    // =========================================================================
    // Exact Bounded Nonlinear Tree/DAG Unrolling (BMC) in Isolated AIG/SAT
    // =========================================================================

    bool run_nonlinear_bmc(BitIc3Result& res) {
        if (prob_.is_linear() || rels_.size() > 24 || aig_.num_nodes() > 200000 ||
            query_subs_.empty() || check_timed_out()) {
            return false;
        }

        const size_t nrels = rels_.size();
        std::vector<uint32_t> min_depth(nrels, UINT32_MAX);
        for (const FactSub& fs : fact_subs_) min_depth[fs.head_rel] = 0;
        bool changed = true;
        while (changed) {
            changed = false;
            for (const TransSub& ts : trans_subs_) {
                uint32_t mx = 0;
                bool ok = true;
                for (const BodySlotRef& bs : ts.body_slots) {
                    if (min_depth[bs.rel_id] == UINT32_MAX) {
                        ok = false;
                        break;
                    }
                    mx = std::max(mx, min_depth[bs.rel_id]);
                }
                if (ok && mx + 1u < min_depth[ts.head_rel]) {
                    min_depth[ts.head_rel] = mx + 1u;
                    changed = true;
                }
            }
        }

        uint32_t q_min_depth = UINT32_MAX;
        for (const QuerySub& qs : query_subs_) {
            uint32_t mx = 0;
            bool ok = true;
            for (const BodySlotRef& bs : qs.body_slots) {
                if (min_depth[bs.rel_id] == UINT32_MAX) {
                    ok = false;
                    break;
                }
                mx = std::max(mx, min_depth[bs.rel_id]);
            }
            if (ok) q_min_depth = std::min(q_min_depth, mx);
        }
        if (q_min_depth == UINT32_MAX || q_min_depth > 4u) return false;

        const auto bmc_deadline =
            std::chrono::steady_clock::now() + std::chrono::milliseconds(1200);
        struct BmcTermState {
            const TimeoutHandler* parent = nullptr;
            std::chrono::steady_clock::time_point deadline;
        };
        BmcTermState term_state{timeout_, bmc_deadline};
        auto bmc_timed_out = [&]() -> bool {
            if (timeout_ && timeout_->is_termination_requested()) {
                timed_out_ = true;
                return true;
            }
            return std::chrono::steady_clock::now() >= bmc_deadline;
        };

        const uint32_t max_d = std::min<uint32_t>(q_min_depth + 1u, 4u);
        std::vector<AigLit> memo(aig_.num_nodes(), AIG_NULL);
        std::vector<uint32_t> memo_touched;
        memo_touched.reserve(4096);
        auto clear_memo = [&]() {
            for (uint32_t idx : memo_touched) memo[idx] = AIG_NULL;
            memo_touched.clear();
        };
        auto set_memo = [&](AigLit pos, AigLit mapped) {
            const uint32_t idx = static_cast<uint32_t>(aig_var(pos) - 2);
            if (memo[idx] == AIG_NULL) memo_touched.push_back(idx);
            memo[idx] = mapped;
        };

        for (uint32_t target_d = q_min_depth; target_d <= max_d; ++target_d) {
            if (bmc_timed_out()) break;

            AigMgr bmc_aig;
            NullLogger null_logger;
            auto bmc_sat = make_sat_solver(cfg_.sat_solver, th_, null_logger,
                                           const_cast<TimeoutHandler*>(timeout_));
            if (!bmc_sat) return false;
            bmc_sat->set_terminate(
                &term_state,
                [](void* st) -> int {
                    const auto* ts = static_cast<const BmcTermState*>(st);
                    if (ts->parent && ts->parent->is_termination_requested()) return 1;
                    return (std::chrono::steady_clock::now() >= ts->deadline) ? 1 : 0;
                });
            AigCnfEncoder bmc_enc(bmc_aig, *bmc_sat);
            bmc_enc.set_term_req(const_cast<TimeoutHandler*>(timeout_));

            struct CloneFrame {
                AigLit p;
                bool post;
            };
            std::vector<CloneFrame> clone_stk;
            clone_stk.reserve(1024);

            auto clone_to_bmc = [&](AigLit root) -> AigLit {
                if (aig_is_const(root) || root == AIG_NULL) return root;
                const AigLit pos = aig_var(root);
                const uint32_t ridx = static_cast<uint32_t>(pos - 2);
                if (memo[ridx] != AIG_NULL) {
                    return aig_is_neg(root) ? aig_not(memo[ridx]) : memo[ridx];
                }
                clone_stk.clear();
                clone_stk.push_back({pos, false});
                while (!clone_stk.empty()) {
                    const auto [p, post] = clone_stk.back();
                    clone_stk.pop_back();
                    const uint32_t pidx = static_cast<uint32_t>(p - 2);
                    if (memo[pidx] != AIG_NULL) continue;
                    const auto& nd = aig_.node(p);
                    if (nd.is_input()) {
                        set_memo(p, bmc_aig.mk_var());
                        continue;
                    }
                    if (!post) {
                        clone_stk.push_back({p, true});
                        if (!aig_is_const(nd.right)) {
                            const AigLit rp = aig_var(nd.right);
                            if (memo[static_cast<uint32_t>(rp - 2)] == AIG_NULL) {
                                clone_stk.push_back({rp, false});
                            }
                        }
                        if (!aig_is_const(nd.left)) {
                            const AigLit lp = aig_var(nd.left);
                            if (memo[static_cast<uint32_t>(lp - 2)] == AIG_NULL) {
                                clone_stk.push_back({lp, false});
                            }
                        }
                    } else {
                        auto ml = [&](AigLit a) -> AigLit {
                            if (aig_is_const(a)) return a;
                            AigLit m = memo[static_cast<uint32_t>(aig_var(a) - 2)];
                            return aig_is_neg(a) ? aig_not(m) : m;
                        };
                        set_memo(p, bmc_aig.mk_and(ml(nd.left), ml(nd.right)));
                    }
                }
                AigLit rlit = memo[ridx];
                return aig_is_neg(root) ? aig_not(rlit) : rlit;
            };

            auto bmc_guarded_eq = [&](int32_t sel, int32_t dst_sat, AigLit val) {
                if (val == AIG_TRUE) {
                    bmc_sat->add_clause({-sel, dst_sat});
                } else if (val == AIG_FALSE) {
                    bmc_sat->add_clause({-sel, -dst_sat});
                } else {
                    int32_t sv = bmc_enc.encode(val);
                    if (sv == dst_sat) return;
                    if (sv == -dst_sat) {
                        bmc_sat->add_clause({-sel});
                        return;
                    }
                    bmc_sat->add_clause({-sel, -dst_sat, sv});
                    bmc_sat->add_clause({-sel, dst_sat, -sv});
                }
            };

            struct BmcTransChoice {
                uint32_t trans_sub_idx = 0;
                int32_t sel_lit = 0;
                std::vector<uint32_t> child_nodes;
            };
            struct BmcNode {
                uint32_t rel_id = 0;
                int32_t active_lit = 0;
                std::vector<AigLit> state_aig;
                std::vector<int32_t> state_sat;
                std::vector<std::pair<uint32_t, int32_t>> fact_choices;
                std::vector<BmcTransChoice> trans_choices;
            };
            std::vector<BmcNode> nodes;
            bool aborted = false;

            std::function<int32_t(uint32_t, uint32_t)> build_node =
                [&](uint32_t r, uint32_t d) -> int32_t {
                if (min_depth[r] > d) return -1;
                if (nodes.size() >= 200 || bmc_aig.num_nodes() >= 900000 || bmc_timed_out()) {
                    aborted = true;
                    return -1;
                }
                const uint32_t nid = static_cast<uint32_t>(nodes.size());
                nodes.emplace_back();
                const RelLayout& rl = rels_[r];
                nodes[nid].rel_id = r;
                nodes[nid].active_lit = bmc_sat->new_var();
                nodes[nid].state_aig.resize(rl.num_bits);
                nodes[nid].state_sat.resize(rl.num_bits);
                for (uint32_t b = 0; b < rl.num_bits; ++b) {
                    nodes[nid].state_aig[b] = bmc_aig.mk_var();
                    nodes[nid].state_sat[b] = bmc_enc.encode(nodes[nid].state_aig[b]);
                }

                std::vector<int32_t> any_disj;
                any_disj.push_back(-nodes[nid].active_lit);

                // Fact choices (available at any depth >= 0)
                for (uint32_t fi : rl.fact_subs) {
                    if (bmc_aig.num_nodes() >= 900000 || bmc_timed_out()) {
                        aborted = true;
                        return -1;
                    }
                    const FactSub& fs = fact_subs_[fi];
                    clear_memo();
                    AigLit cg = clone_to_bmc(fs.guard_aig);
                    if (cg == AIG_FALSE) continue;
                    int32_t sel = bmc_sat->new_var();
                    bmc_enc.assert_aig(cg, sel);
                    for (uint32_t b = 0; b < rl.num_bits; ++b) {
                        bmc_guarded_eq(sel, nodes[nid].state_sat[b],
                                       clone_to_bmc(fs.head_bits[b]));
                    }
                    nodes[nid].fact_choices.emplace_back(fi, sel);
                    any_disj.push_back(sel);
                }

                // Transition choices (only when d >= 1, sharing child BmcNodes per (rel, slot)!)
                if (d >= 1u) {
                    std::vector<uint32_t> enabled_ts;
                    std::map<std::pair<uint32_t, uint32_t>, uint32_t> slot_to_child;
                    for (uint32_t ti : rl.incoming_trans) {
                        const TransSub& ts = trans_subs_[ti];
                        bool all_ok = true;
                        for (const BodySlotRef& bs : ts.body_slots) {
                            if (min_depth[bs.rel_id] > d - 1u) {
                                all_ok = false;
                                break;
                            }
                        }
                        if (!all_ok) continue;
                        enabled_ts.push_back(ti);
                        for (const BodySlotRef& bs : ts.body_slots) {
                            auto key = std::make_pair(bs.rel_id, bs.slot);
                            if (!slot_to_child.count(key)) {
                                int32_t cid = build_node(bs.rel_id, d - 1u);
                                if (aborted || cid < 0) return -1;
                                slot_to_child[key] = static_cast<uint32_t>(cid);
                            }
                        }
                    }

                    for (uint32_t ti : enabled_ts) {
                        if (bmc_aig.num_nodes() >= 900000 || bmc_timed_out()) {
                            aborted = true;
                            return -1;
                        }
                        const TransSub& ts = trans_subs_[ti];
                        clear_memo();
                        std::vector<uint32_t> cids;
                        cids.reserve(ts.body_slots.size());
                        for (const BodySlotRef& bs : ts.body_slots) {
                            uint32_t cid = slot_to_child[{bs.rel_id, bs.slot}];
                            cids.push_back(cid);
                            const RelLayout& brl = rels_[bs.rel_id];
                            for (uint32_t b = 0; b < brl.num_bits; ++b) {
                                set_memo(aig_var(brl.slot_aig[bs.slot][b]),
                                         nodes[cid].state_aig[b]);
                            }
                        }
                        AigLit cg = clone_to_bmc(ts.guard_aig);
                        if (cg == AIG_FALSE) continue;
                        int32_t sel = bmc_sat->new_var();
                        for (uint32_t cid : cids) {
                            bmc_sat->add_clause({-sel, nodes[cid].active_lit});
                        }
                        bmc_enc.assert_aig(cg, sel);
                        for (uint32_t b = 0; b < rl.num_bits; ++b) {
                            bmc_guarded_eq(sel, nodes[nid].state_sat[b],
                                           clone_to_bmc(ts.head_bits[b]));
                        }
                        nodes[nid].trans_choices.push_back({ti, sel, std::move(cids)});
                        any_disj.push_back(sel);
                    }
                }

                bmc_sat->add_clause(any_disj);
                return static_cast<int32_t>(nid);
            };

            // Build query layer at target_d.
            std::map<std::pair<uint32_t, uint32_t>, uint32_t> q_slot_to_child;
            struct BmcQueryChoice {
                uint32_t qi = 0;
                int32_t sel_lit = 0;
                std::vector<uint32_t> child_nodes;
            };
            std::vector<BmcQueryChoice> q_choices;
            std::vector<int32_t> q_any;

            for (size_t qi = 0; qi < query_subs_.size() && !aborted; ++qi) {
                const QuerySub& qs = query_subs_[qi];
                bool all_ok = true;
                for (const BodySlotRef& bs : qs.body_slots) {
                    if (min_depth[bs.rel_id] > target_d) {
                        all_ok = false;
                        break;
                    }
                }
                if (!all_ok) continue;
                std::vector<uint32_t> cids;
                cids.reserve(qs.body_slots.size());
                // Build any needed children first (build_node resets memo).
                for (const BodySlotRef& bs : qs.body_slots) {
                    auto key = std::make_pair(bs.rel_id, bs.slot);
                    auto it = q_slot_to_child.find(key);
                    uint32_t cid = 0;
                    if (it == q_slot_to_child.end()) {
                        int32_t built = build_node(bs.rel_id, target_d);
                        if (aborted || built < 0) break;
                        cid = static_cast<uint32_t>(built);
                        q_slot_to_child[key] = cid;
                    } else {
                        cid = it->second;
                    }
                    cids.push_back(cid);
                }
                if (aborted) break;
                clear_memo();
                for (size_t bi = 0; bi < qs.body_slots.size(); ++bi) {
                    const BodySlotRef& bs = qs.body_slots[bi];
                    const uint32_t cid = cids[bi];
                    const RelLayout& brl = rels_[bs.rel_id];
                    for (uint32_t b = 0; b < brl.num_bits; ++b) {
                        set_memo(aig_var(brl.slot_aig[bs.slot][b]),
                                 nodes[cid].state_aig[b]);
                    }
                }
                AigLit cg = clone_to_bmc(qs.guard_aig);
                if (cg == AIG_FALSE) continue;
                int32_t qsel = bmc_sat->new_var();
                for (uint32_t cid : cids) bmc_sat->add_clause({-qsel, nodes[cid].active_lit});
                bmc_enc.assert_aig(cg, qsel);
                q_choices.push_back({static_cast<uint32_t>(qi), qsel, std::move(cids)});
                q_any.push_back(qsel);
            }

            if (aborted || q_any.empty()) continue;
            bmc_sat->add_clause(q_any);
            ++sat_calls_;
            int sr = bmc_sat->solve();
            if (sr == SatSolver::SAT) {
                // Reconstruct verified tree ChcCounterexample directly from bmc_sat model!
                const BmcQueryChoice* fired_q = nullptr;
                for (const BmcQueryChoice& qc : q_choices) {
                    if (bmc_sat->value(qc.sel_lit) > 0) {
                        fired_q = &qc;
                        break;
                    }
                }
                if (fired_q) {
                    ChcCounterexample cex;
                    std::unordered_map<uint32_t, uint32_t> bmc_to_cex;
                    bool ok_tree = true;

                    std::function<uint32_t(uint32_t)> emit_bmc = [&](uint32_t b_nid) -> uint32_t {
                        if (auto it = bmc_to_cex.find(b_nid); it != bmc_to_cex.end()) {
                            return it->second;
                        }
                        const BmcNode& bn = nodes[b_nid];
                        // Prefer fact choice if satisfied (shortest derivation!)
                        for (const auto& [fi, fsel] : bn.fact_choices) {
                            if (bmc_sat->value(fsel) > 0) {
                                uint32_t cid = static_cast<uint32_t>(cex.nodes.size());
                                CexNode cn;
                                cn.id = cid;
                                cn.clause_id = fact_subs_[fi].orig_clause_id;
                                cex.nodes.push_back(std::move(cn));
                                bmc_to_cex[b_nid] = cid;
                                return cid;
                            }
                        }
                        for (const BmcTransChoice& tc : bn.trans_choices) {
                            if (bmc_sat->value(tc.sel_lit) > 0) {
                                std::vector<uint32_t> kids;
                                kids.reserve(tc.child_nodes.size());
                                for (uint32_t kc : tc.child_nodes) kids.push_back(emit_bmc(kc));
                                uint32_t cid = static_cast<uint32_t>(cex.nodes.size());
                                CexNode cn;
                                cn.id = cid;
                                cn.clause_id = trans_subs_[tc.trans_sub_idx].orig_clause_id;
                                cn.children = std::move(kids);
                                cex.nodes.push_back(std::move(cn));
                                bmc_to_cex[b_nid] = cid;
                                return cid;
                            }
                        }
                        ok_tree = false;
                        return 0;
                    };

                    std::vector<uint32_t> qkids;
                    qkids.reserve(fired_q->child_nodes.size());
                    for (uint32_t kc : fired_q->child_nodes) qkids.push_back(emit_bmc(kc));
                    bmc_sat->release_model();

                    if (ok_tree) {
                        uint32_t qid = static_cast<uint32_t>(cex.nodes.size());
                        CexNode qn;
                        qn.id = qid;
                        qn.clause_id = query_subs_[fired_q->qi].orig_clause_id;
                        qn.children = std::move(qkids);
                        cex.nodes.push_back(std::move(qn));
                        cex.root = qid;
                        cex.valid = true;

                        if (cfg_.verify_result) {
                            std::string verr;
                            if (ChcVerifier::verify_counterexample(
                                    prob_, cex, verr, timeout_, cfg_.sat_solver, &cex)) {
                                res.status = LBool::UNSAT;
                                res.cex = std::move(cex);
                                return true;
                            }
                        } else {
                            res.status = LBool::UNSAT;
                            res.cex = std::move(cex);
                            return true;
                        }
                    }
                } else {
                    bmc_sat->release_model();
                }
            } else if (sr == SatSolver::UNKNOWN) {
                break; // Hit BMC budget or parent timeout -> hand over to IC3 cleanly!
            }
        }
        return false;
    }

    // =========================================================================
    // Main IC3 / PDR Loop (Linear + Multi-Body Nonlinear Spacer-Style POBs)
    // =========================================================================

    void run_ic3(BitIc3Result& res) {
        // 0. Pre-seed F_inf with exact bit-level Houdini unit invariants & reachability.
        if (run_unit_houdini(res)) {
            return;
        }
        if (check_timed_out()) {
            res.status = LBool::UNKNOWN;
            res.reason_unknown = timeout_reason();
            return;
        }

        // 1. Check 0-step safety: F_0 /\ Bad (handles multi-body queries directly!).
        {
            sat_->assume(bad_any_lit_);
            sat_->assume(act_f_[0]);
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
                std::vector<int32_t> child_ws;
                child_ws.reserve(qs.body_slots.size());
                for (const BodySlotRef& bs : qs.body_slots) {
                    const RelLayout& brl = rels_[bs.rel_id];
                    uint32_t fired_fi = brl.slot_facts[bs.slot][0].primary_fact_idx;
                    for (const SlotFactEntry& sf : brl.slot_facts[bs.slot]) {
                        if (sat_->value(sf.sel_lit) > 0) {
                            fired_fi = sf.primary_fact_idx;
                            break;
                        }
                    }
                    std::vector<uint8_t> st(brl.num_bits, 0u);
                    for (uint32_t b = 0; b < brl.num_bits; ++b) {
                        st[b] = (sat_->value(brl.slot_sat[bs.slot][b]) > 0) ? 1u : 0u;
                    }
                    child_ws.push_back(add_witness(
                        bs.rel_id, fact_subs_[fired_fi].orig_clause_id, std::move(st), {}));
                }
                sat_->release_model();
                finish_cex_from_query_witnesses(fired_qi, child_ws, res);
                return;
            }
        }

        // Allocate frame 1.
        act_f_.push_back(sat_->new_var());
        frames_.emplace_back(rels_.size());
        max_frame_ = 1;

        // 1a. Fast concrete forward witness rollout (<= 20ms) for deterministic/shallow UNSAT!
        if (run_forward_witness_rollout(res)) {
            return;
        }
        if (check_timed_out()) {
            res.status = LBool::UNKNOWN;
            res.reason_unknown = timeout_reason();
            return;
        }

        // 1a-ii. Bounded exact nonlinear tree/DAG BMC (<= 1200ms) for shallow nonlinear BV UNSAT!
        if (run_nonlinear_bmc(res)) {
            return;
        }
        if (check_timed_out()) {
            res.status = LBool::UNKNOWN;
            res.reason_unknown = timeout_reason();
            return;
        }

        // 1b. Relational 2-bit equivalence + Per-PC-mode & Word-level Houdini -> F_inf!
        if (run_equiv_houdini(res)) {
            return;
        }
        if (check_timed_out()) {
            res.status = LBool::UNKNOWN;
            res.reason_unknown = timeout_reason();
            return;
        }
        std::vector<bool> pc_handled;
        if (run_pc_mode_word_houdini(res, pc_handled)) {
            return;
        }
        if (check_timed_out()) {
            res.status = LBool::UNKNOWN;
            res.reason_unknown = timeout_reason();
            return;
        }
        if (run_word_houdini(res, pc_handled)) {
            return;
        }
        if (check_timed_out()) {
            res.status = LBool::UNKNOWN;
            res.reason_unknown = timeout_reason();
            return;
        }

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

                // Query F_k /\ Bad (max_frame_ == k, F_inf permanently active).
                sat_->assume(bad_any_lit_);
                sat_->assume(act_f_[k]);
                int qres = sat_solve();
                if (qres == SatSolver::UNKNOWN) {
                    res.status = LBool::UNKNOWN;
                    res.reason_unknown = timeout_reason();
                    return;
                }
                if (qres == SatSolver::UNSAT) {
                    break; // Frontier F_k is safe!
                }

                uint32_t fired_qi = 0;
                for (size_t qi = 0; qi < query_subs_.size(); ++qi) {
                    if (sat_->value(query_subs_[qi].sel_lit) > 0) {
                        fired_qi = static_cast<uint32_t>(qi);
                        break;
                    }
                }
                const QuerySub& qs = query_subs_[fired_qi];
                std::vector<Cube> bad_cubes;
                extract_reduced_cubes_multi(qs.body_slots, qs.guard_aig, nullptr, nullptr,
                                            bad_cubes, nullptr);
                sat_->release_model();

                pobs_.clear();
                branches_.clear();
                using PobPQ = std::priority_queue<PobQueueItem, std::vector<PobQueueItem>,
                                                  std::greater<PobQueueItem>>;
                PobPQ pq;

                // Helper: advance/resolve a BranchWait after checking/setting witnesses.
                // Returns true if UNSAT (or error/timeout) terminated the search.
                auto resolve_branch = [&](uint32_t br_idx) -> bool {
                    int32_t cur_br = static_cast<int32_t>(br_idx);
                    while (cur_br >= 0) {
                        BranchWait& br = branches_[static_cast<size_t>(cur_br)];
                        if (br.cancelled) return false;

                        // Check for any remaining unresolved child slot.
                        int32_t next_slot = -1;
                        for (size_t j = 0; j < br.child_rels.size(); ++j) {
                            if (br.child_witnesses[j] >= 0) continue;
                            int32_t wi = try_find_reach_witness(br.child_rels[j], br.child_cubes[j]);
                            if (wi == -2) {
                                res.status = LBool::UNKNOWN;
                                res.reason_unknown = timeout_reason();
                                return true;
                            }
                            if (wi >= 0) {
                                br.child_witnesses[j] = wi;
                            } else {
                                next_slot = static_cast<int32_t>(j);
                                break;
                            }
                        }

                        if (next_slot >= 0) {
                            uint32_t child_lvl = br.is_query ? br.target_level : (br.target_level - 1u);
                            uint32_t sj = static_cast<uint32_t>(next_slot);
                            uint32_t pid = static_cast<uint32_t>(pobs_.size());
                            PobNode pn;
                            pn.level = child_lvl;
                            pn.rel_id = br.child_rels[sj];
                            pn.cube = br.child_cubes[sj];
                            pn.prio = next_prio++;
                            pn.parent_branch = cur_br;
                            pn.branch_slot = sj;
                            pobs_.push_back(std::move(pn));
                            pq.push({child_lvl, static_cast<uint32_t>(pobs_[pid].cube.size()),
                                     pobs_[pid].prio, pid});
                            return false;
                        }

                        // ALL children of this branch have concrete ReachWitnesses!
                        if (br.is_query) {
                            finish_cex_from_query_witnesses(br.sub_idx, br.child_witnesses, res);
                            return true;
                        }
                        const uint32_t ppob = static_cast<uint32_t>(br.parent_pob);
                        int32_t pw = replay_trans_witness(
                            br.sub_idx, br.child_witnesses, pobs_[ppob].cube);
                        if (pw < 0) {
                            if (check_timed_out()) {
                                res.status = LBool::UNKNOWN;
                                res.reason_unknown = timeout_reason();
                                return true;
                            }
                            br.cancelled = true;
                            return false;
                        }

                        // Propagate witness upward to ppob's parent branch!
                        int32_t up_br = pobs_[ppob].parent_branch;
                        if (up_br < 0) return false;
                        branches_[static_cast<size_t>(up_br)]
                            .child_witnesses[pobs_[ppob].branch_slot] = pw;
                        cur_br = up_br;
                    }
                    return false;
                };

                auto on_pob_blocked = [&](uint32_t cur_idx, uint32_t blocked_lvl) {
                    const int32_t pbr = pobs_[cur_idx].parent_branch;
                    if (pbr >= 0) {
                        BranchWait& br = branches_[static_cast<size_t>(pbr)];
                        if (!br.cancelled) {
                            br.cancelled = true;
                            if (!br.is_query && br.parent_pob >= 0) {
                                uint32_t pp = static_cast<uint32_t>(br.parent_pob);
                                pq.push({br.target_level,
                                         static_cast<uint32_t>(pobs_[pp].cube.size()),
                                         next_prio++, pp});
                            }
                        }
                    }
                    // Frontier reuse: re-push detached copy at blocked_lvl + 1 if < k.
                    if (blocked_lvl != kInfLevel && blocked_lvl < k &&
                        !branches_[0].cancelled) {
                        uint32_t det_id = static_cast<uint32_t>(pobs_.size());
                        PobNode det;
                        det.level = blocked_lvl + 1u;
                        det.rel_id = pobs_[cur_idx].rel_id;
                        det.cube = pobs_[cur_idx].cube;
                        det.prio = next_prio++;
                        det.parent_branch = -1;
                        pobs_.push_back(std::move(det));
                        pq.push({blocked_lvl + 1u, static_cast<uint32_t>(pobs_[det_id].cube.size()),
                                 pobs_[det_id].prio, det_id});
                    }
                };

                // Seed root BranchWait for fired query!
                {
                    BranchWait root_br;
                    root_br.parent_pob = -1;
                    root_br.is_query = true;
                    root_br.sub_idx = fired_qi;
                    root_br.target_level = k;
                    root_br.child_rels.reserve(qs.body_slots.size());
                    for (const BodySlotRef& bs : qs.body_slots) {
                        root_br.child_rels.push_back(bs.rel_id);
                    }
                    root_br.child_cubes = std::move(bad_cubes);
                    root_br.child_witnesses.assign(qs.body_slots.size(), -1);
                    branches_.push_back(std::move(root_br));
                    if (resolve_branch(0)) return;
                }

                while (!pq.empty()) {
                    if (branches_[0].cancelled) break;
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
                    const int32_t pbr = pobs_[cur_idx].parent_branch;
                    if (pbr >= 0 && branches_[static_cast<size_t>(pbr)].cancelled) {
                        continue;
                    }

                    const uint32_t r = pobs_[cur_idx].rel_id;
                    const Cube c = pobs_[cur_idx].cube;

                    if (uint32_t blk_lvl = highest_syntactically_blocked_level(lvl, r, c);
                        blk_lvl > 0) {
                        on_pob_blocked(cur_idx, blk_lvl);
                        continue;
                    }

                    // Check if (r, c) is already reachable via witness cache or Init!
                    {
                        int32_t wi = try_find_reach_witness(r, c);
                        if (wi == -2) {
                            res.status = LBool::UNKNOWN;
                            res.reason_unknown = timeout_reason();
                            return;
                        }
                        if (wi >= 0) {
                            if (pbr >= 0) {
                                branches_[static_cast<size_t>(pbr)]
                                    .child_witnesses[pobs_[cur_idx].branch_slot] = wi;
                                if (resolve_branch(static_cast<uint32_t>(pbr))) return;
                            }
                            continue;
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
                        on_pob_blocked(cur_idx, push_lvl);
                    } else {
                        // SAT: predecessor tuple exists at lvl - 1!
                        const size_t m = pred.rel_ids.size();
                        BranchWait nbr;
                        nbr.parent_pob = static_cast<int32_t>(cur_idx);
                        nbr.is_query = false;
                        nbr.sub_idx = pred.trans_sub_idx;
                        nbr.target_level = lvl;
                        nbr.child_rels = std::move(pred.rel_ids);
                        nbr.child_cubes = std::move(pred.cubes);
                        nbr.child_witnesses.assign(m, -1);

                        // At lvl == 1, F_0 == Init, so every slot ALREADY has a concrete Init witness!
                        if (lvl == 1) {
                            for (size_t j = 0; j < m; ++j) {
                                int32_t fi = pred.fired_fact_subs[j];
                                if (fi >= 0) {
                                    nbr.child_witnesses[j] = add_witness(
                                        nbr.child_rels[j],
                                        fact_subs_[static_cast<size_t>(fi)].orig_clause_id,
                                        std::move(pred.full_states[j]), {});
                                }
                            }
                        }

                        uint32_t br_idx = static_cast<uint32_t>(branches_.size());
                        branches_.push_back(std::move(nbr));
                        if (resolve_branch(br_idx)) return;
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

    // Maps (aig_var - 2) -> (rel_id, slot, compact_bit_idx) for live body AIG inputs.
    std::vector<AigBitOwner> aig_node_owner_;

    // Reusable COI scratch buffers for ternary simulation.
    std::vector<uint32_t> coi_mark_;
    std::vector<uint32_t> node_to_coi_;
    uint32_t coi_gen_ = 0;

    int32_t bad_any_lit_ = 0;
    std::vector<int32_t> act_f_;
    uint32_t max_frame_ = 0;
    uint32_t total_state_bits_ = 0;
    uint32_t pruned_state_bits_ = 0;
    uint32_t aig_nodes_merged_ = 0;

    // Delta frames: frames_[level][rel_id] for 1 <= level <= max_frame_.
    std::vector<std::vector<std::vector<ClauseEntry>>> frames_;
    std::vector<std::vector<ClauseEntry>> inf_clauses_;
    std::vector<std::vector<WordLemma>> word_inf_lemmas_;
    std::vector<PcReachDomain> pc_reach_modes_;

    // Houdini cached summaries (populated by run_unit_houdini for equiv & word Houdini).
    std::vector<bool> houdini_reachable_;
    std::vector<std::vector<uint8_t>> houdini_unit_domain_;
    std::vector<std::vector<uint8_t>> init_domain_;
    std::vector<std::vector<std::vector<uint8_t>>> init_samples_;

    // Concrete reachability witness cache & active nonlinear POB/branch trees.
    std::vector<ReachWitness> witnesses_;
    std::vector<std::vector<uint32_t>> rel_witnesses_;
    std::vector<PobNode> pobs_;
    std::vector<BranchWait> branches_;

    uint32_t lemmas_learned_ = 0;
    uint32_t word_lemmas_learned_ = 0;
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
    for (FunctionSymbol* bg : prob.bg_funs) {
        if (bg && !bg->is_defined()) {
            if (reason) *reason = "uninterpreted-bg-fun:" + std::string(bg->name());
            return false;
        }
    }

    for (const RelSym& r : prob.rels) {
        for (Sort* s : r.arg_sorts) {
            if (!is_pure_bv_bool_sort(s)) {
                if (reason) *reason = "non-bv-bool-rel-param";
                return false;
            }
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

    // Check COI-pruned live parameter bit budgets when COI is enabled.
    std::vector<std::vector<bool>> live_params;
    if (cfg.use_coi_pruning) {
        live_params = compute_live_params(prob, cfg.max_or_branches);
    }

    uint64_t total_bits = 0;
    for (size_t r = 0; r < prob.rels.size(); ++r) {
        const RelSym& rs = prob.rels[r];
        uint64_t rel_bits = 0;
        for (size_t p = 0; p < rs.arg_sorts.size(); ++p) {
            if (cfg.use_coi_pruning && !live_params[r][p]) continue;
            const Sort* s = rs.arg_sorts[p]->real_sort();
            rel_bits += s->is_bool_sort() ? 1u : s->bitvec_width();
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

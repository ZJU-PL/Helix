#pragma once

#include <array>
#include <cstdint>
#include <span>
#include <string>
#include <utility>
#include <vector>

namespace helix {
class Theory;
class Sort;
class FunctionSymbol;
class Term;
} // namespace helix

namespace helix::fo {

using FoSortId = uint16_t;
using FoSymId = uint32_t;
using FoTermId = uint32_t;

constexpr FoTermId kNullTerm = 0x7FFFFFFFu;
constexpr FoTermId kVarBit = 0x80000000u;
constexpr FoSortId kBoolSortId = 0x7FFFu;

inline bool is_var(FoTermId t) noexcept { return (t & kVarBit) != 0; }
inline FoSortId var_sort(FoTermId t) noexcept { return static_cast<FoSortId>((t >> 16) & 0x7FFFu); }
inline uint16_t var_index(FoTermId t) noexcept { return static_cast<uint16_t>(t & 0xFFFFu); }
inline FoTermId make_var(FoSortId sort, uint16_t idx) noexcept {
    return kVarBit | (static_cast<uint32_t>(sort & 0x7FFFu) << 16) | static_cast<uint32_t>(idx);
}
// Shift variable index by bank offset (0 or 32768) so two clauses never share variable IDs during unification.
inline FoTermId shift_var_bank(FoTermId v, uint16_t offset) noexcept {
    return make_var(var_sort(v), static_cast<uint16_t>((var_index(v) & 0x7FFFu) + offset));
}

struct FoSymInfo {
    std::string name;
    std::vector<FoSortId> arg_sorts;
    FoSortId ret_sort = 0;
    bool is_pred = false;
    bool is_skolem = false;
    bool is_ctor = false;
    bool is_theory = false;
    bool is_dt_builtin = false;
    bool is_aux_def = false;
    bool is_curried_app = false;
    uint32_t precedence = 0;
    uint32_t weight = 1;
    uint32_t freq = 0;
};

// Lightweight reverse mapping from FO sorts/symbols back to Helix AST nodes.
// Populated ONLY when interpreted theories (Int/Real/BV/Array) are present;
// remains completely empty on pure UF/UFDT for zero overhead.
struct FoTheoryContext {
    Theory* src_theory = nullptr;
    bool has_theory = false;
    bool has_inductive_sort = false;
    FoSortId bool_proxy_sort = 0xFFFFu;
    FoSymId bool_true_sym = 0xFFFFFFFFu;
    FoSymId bool_false_sym = 0xFFFFFFFFu;
    std::vector<Sort*> sort_to_helix;             // FoSortId -> Sort* (nullptr for @fo_bool)
    std::vector<uint8_t> sort_is_theory;          // 1 iff Int/Real/BV/Array
    std::vector<FunctionSymbol*> sym_to_helix_fn; // FoSymId -> FunctionSymbol* (nullptr for const/skolem/aux)
    std::vector<Term*> sym_to_helix_const;        // FoSymId -> ConstantTerm* (numeral/decimal/BV const)
};

struct FoAppNode {
    FoSymId sym = 0;
    FoSortId sort = 0;
    uint16_t arity = 0;
    bool is_ground = true;
    uint32_t weight = 1;
    uint32_t args_offset = 0;
    uint32_t hash = 0;
};

// Zero-allocation small-buffer substitution map (variable FoTermId -> bound FoTermId).
// Supports O(1) rollback via checkpoint/truncate for fast subsumption backtracking.
class FoSubst {
public:
    static constexpr size_t kInlineCap = 16;

    bool empty() const noexcept { return size_ == 0; }
    size_t size() const noexcept { return size_; }

    void clear() noexcept {
        size_ = 0;
        overflow_.clear();
    }

    void truncate(size_t new_size) noexcept {
        if (new_size >= size_) return;
        size_ = new_size;
        if (new_size <= kInlineCap) {
            overflow_.clear();
        } else {
            overflow_.resize(new_size - kInlineCap);
        }
    }

    bool find_val(FoTermId v, FoTermId& out) const noexcept {
        const size_t n_in = size_ < kInlineCap ? size_ : kInlineCap;
        for (size_t i = 0; i < n_in; ++i) {
            if (inline_buf_[i].first == v) {
                out = inline_buf_[i].second;
                return true;
            }
        }
        for (const auto& kv : overflow_) {
            if (kv.first == v) {
                out = kv.second;
                return true;
            }
        }
        return false;
    }

    void bind(FoTermId v, FoTermId val) {
        const size_t n_in = size_ < kInlineCap ? size_ : kInlineCap;
        for (size_t i = 0; i < n_in; ++i) {
            if (inline_buf_[i].first == v) {
                inline_buf_[i].second = val;
                return;
            }
        }
        for (auto& kv : overflow_) {
            if (kv.first == v) {
                kv.second = val;
                return;
            }
        }
        if (size_ < kInlineCap) {
            inline_buf_[size_] = {v, val};
        } else {
            overflow_.emplace_back(v, val);
        }
        ++size_;
    }

    template <typename Fn>
    void for_each(Fn&& fn) const {
        const size_t n_in = size_ < kInlineCap ? size_ : kInlineCap;
        for (size_t i = 0; i < n_in; ++i) {
            fn(inline_buf_[i].first, inline_buf_[i].second);
        }
        for (const auto& kv : overflow_) {
            fn(kv.first, kv.second);
        }
    }

private:
    std::array<std::pair<FoTermId, FoTermId>, kInlineCap> inline_buf_{};
    std::vector<std::pair<FoTermId, FoTermId>> overflow_;
    size_t size_ = 0;
};

enum class PrecOrder : uint8_t {
    InvFreq = 0,
    ReverseArity = 1,
};

enum class TermOrdering : uint8_t {
    KBO = 0,
    LPO = 1,
};

// Hash-consed arena for compact first-order terms.
class FoTermArena {
public:
    FoSortId add_sort(std::string name);
    FoSymId add_sym(std::string name,
                    std::vector<FoSortId> arg_sorts,
                    FoSortId ret_sort,
                    bool is_pred,
                    bool is_skolem = false,
                    bool is_ctor = false,
                    bool is_theory = false,
                    bool is_dt_builtin = false,
                    bool is_aux_def = false);

    FoTermId mk_app(FoSymId sym, std::span<const FoTermId> args);
    FoTermId mk_const(FoSymId sym) { return mk_app(sym, {}); }

    const FoAppNode& node(FoTermId t) const noexcept { return nodes_[t]; }
    std::span<const FoTermId> args(FoTermId t) const noexcept {
        const auto& n = nodes_[t];
        return {args_pool_.data() + n.args_offset, n.arity};
    }
    // Safe indexed argument accessor immune to `args_pool_` / `nodes_` reallocation during recursion!
    FoTermId arg_at(uint32_t offset, uint16_t i) const noexcept {
        return args_pool_[offset + i];
    }
    FoSortId sort_of(FoTermId t) const noexcept {
        return is_var(t) ? var_sort(t) : nodes_[t].sort;
    }
    uint32_t weight_of(FoTermId t) const noexcept {
        return is_var(t) ? 1u : nodes_[t].weight;
    }
    bool is_ground(FoTermId t) const noexcept {
        return !is_var(t) && nodes_[t].is_ground;
    }
    FoSymId sym_of(FoTermId t) const noexcept { return nodes_[t].sym; }
    uint16_t arity_of(FoTermId t) const noexcept { return nodes_[t].arity; }

    const FoSymInfo& sym_info(FoSymId s) const noexcept { return syms_[s]; }
    FoSymInfo& sym_info_mut(FoSymId s) noexcept { return syms_[s]; }
    uint32_t num_syms() const noexcept { return static_cast<uint32_t>(syms_.size()); }
    uint32_t num_sorts() const noexcept { return static_cast<uint32_t>(sort_names_.size()); }
    uint32_t num_nodes() const noexcept { return static_cast<uint32_t>(nodes_.size()); }
    const std::string& sort_name(FoSortId s) const noexcept { return sort_names_[s]; }

    // Detect dominant curried application symbols (e.g. `app(f, x)` / `hAPP(f, x)` / scrambled binary apps).
    void detect_curried_apps();

    // Assign symbol precedences based on arity, Skolem status, curried app role, and frequency.
    void assign_kbo_precedences(PrecOrder mode = PrecOrder::InvFreq);

    void set_ordering(TermOrdering ord) noexcept { ordering_ = ord; }
    TermOrdering ordering() const noexcept { return ordering_; }

    // Collect all variable FoTermIds occurring in `t`.
    void collect_vars(FoTermId t, std::vector<FoTermId>& out) const;
    // Collect all function/predicate symbols occurring in `t`.
    void collect_syms(FoTermId t, std::vector<FoSymId>& out) const;
    // Fast syntactic occurs-check (no substitution).
    bool occurs_var(FoTermId v, FoTermId t) const noexcept;

    // Shift all variables in `t` by bank offset (e.g. 0 or 32768).
    FoTermId shift_vars(FoTermId t, uint16_t offset);

    // Replace subterm at position `path` inside `root` with `replacement`.
    FoTermId replace_subterm_at(FoTermId root, std::span<const uint16_t> path, FoTermId replacement);

    std::string to_string(FoTermId t) const;

private:
    std::vector<std::string> sort_names_;
    std::vector<FoSymInfo> syms_;
    std::vector<FoAppNode> nodes_;
    std::vector<FoTermId> args_pool_;
    // Open-addressed hash table storing node indices (kNullTerm = empty)
    std::vector<FoTermId> table_;
    size_t table_count_ = 0;
    TermOrdering ordering_ = TermOrdering::KBO;

    void rehash(size_t new_cap);
    static uint32_t hash_app(FoSymId sym, std::span<const FoTermId> args) noexcept;
};

// Knuth-Bendix Ordering comparison result.
enum class KboOrd : uint8_t {
    EQ = 0,
    GT = 1,
    LT = 2,
    INCOMP = 3,
};

// Standard Knuth-Bendix Ordering (uniform weight w_0 = 1, w(f) = 1 -> always admissible).
// Automatically dispatches to LPO when `arena.ordering() == TermOrdering::LPO`.
KboOrd kbo_compare(const FoTermArena& arena, FoTermId s, FoTermId t);

// Lexicographic Path Ordering (LPO) using `arena`'s symbol precedences.
KboOrd lpo_compare(const FoTermArena& arena, FoTermId s, FoTermId t);

// Robinson unification with strict occurs-check and sort matching.
bool fo_unify(const FoTermArena& arena, FoTermId s, FoTermId t, FoSubst& subst);

// One-way matching: find `subst` such that `apply_match_subst(pattern, subst) == target`.
bool fo_match(const FoTermArena& arena, FoTermId pattern, FoTermId target, FoSubst& subst);

// Apply unification substitution transitively (chasing acyclic chains in `subst`).
FoTermId fo_apply_subst(FoTermArena& arena, FoTermId t, const FoSubst& subst);

// Apply one-way matching substitution simultaneously (NEVER chases chains in `subst`,
// since pattern variables and target variables share bank 0!).
FoTermId fo_apply_match_subst(FoTermArena& arena, FoTermId t, const FoSubst& subst);

// Check if variable `v` occurs inside `t` under `subst`.
bool fo_occurs(const FoTermArena& arena, FoTermId v, FoTermId t, const FoSubst& subst);

} // namespace helix::fo

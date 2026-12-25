#pragma once

#include "mcsat/mcsat_types.hpp"

#include <cstdint>
#include <deque>
#include <functional>
#include <string>
#include <string_view>
#include <unordered_map>
#include <vector>

namespace helix::mcsat {

enum class TermKind : uint8_t {
    BOOL_CONST = 0, // index 0: kTrueTerm (0) / kFalseTerm (1)
    BOOL_VAR,       // Boolean variable
    ARITH_VAR,      // Int or Real variable (or aux var for div/mod/rdiv/to_int)
    ARITH_CONST,    // Exact Rational constant (used in substitutions)
    OR,             // N-ary Boolean disjunction
    XOR,            // N-ary Boolean XOR
    BOOL_EQ,        // Binary Boolean equality (canonical positive args a < b)
    BOOL_ITE,       // Boolean ITE(c, t, e)
    ARITH_ITE,      // Arithmetic ITE(c, p_then, p_else)
    POLY_EQ0,       // p == 0 (canonical primitive positive leading coeff)
    POLY_GE0,       // p >= 0 (canonical primitive)
    ROOT_ATOM,      // x R root(k, p) (internal)
};

struct TermNode {
    TermKind kind = TermKind::BOOL_CONST;
    VarType type = VarType::BOOL;
    bool is_internal = false;

    std::string name;               // BOOL_VAR / ARITH_VAR
    Rational const_val;             // ARITH_CONST
    std::vector<TermId> children;   // OR / XOR / BOOL_EQ / BOOL_ITE (3) / ARITH_ITE (cond only in children[0])
    RationalPoly ite_then;          // ARITH_ITE
    RationalPoly ite_else;          // ARITH_ITE
    CanonicalPoly poly;             // POLY_EQ0 / POLY_GE0 / ROOT_ATOM
    TermId root_var = kNullTerm;    // ROOT_ATOM (positive arith TermId)
    uint32_t root_index = 0;        // ROOT_ATOM (0-based root index)
    SignCond root_rel = SignCond::EQ; // ROOT_ATOM
};

// Self-contained hash-consed term manager for MCSAT with O(1) polarity bit negation.
class McsatTermTable {
public:
    McsatTermTable();

    // Accessors (accept signed TermId, inspect underlying node).
    const TermNode& node(TermId t) const noexcept { return nodes_[term_index(t)]; }
    TermKind kind(TermId t) const noexcept { return nodes_[term_index(t)].kind; }
    VarType type(TermId t) const noexcept { return nodes_[term_index(t)].type; }
    bool is_bool(TermId t) const noexcept { return nodes_[term_index(t)].type == VarType::BOOL; }
    bool is_int(TermId t) const noexcept { return nodes_[term_index(t)].type == VarType::INT; }
    bool is_real(TermId t) const noexcept { return nodes_[term_index(t)].type == VarType::REAL; }
    bool is_arith(TermId t) const noexcept { return !is_bool(t); }
    bool is_internal(TermId t) const noexcept { return nodes_[term_index(t)].is_internal; }
    uint32_t num_terms() const noexcept { return static_cast<uint32_t>(nodes_.size()); }

    // Variables & constants
    TermId mk_bool_var(std::string_view name);
    TermId mk_arith_var(std::string_view name, bool is_int);
    TermId mk_arith_const(const Rational& r, bool is_int = false);

    // Boolean constructors
    TermId mk_not(TermId a) const noexcept { return negate_term(a); }
    TermId mk_or(std::vector<TermId> args);
    TermId mk_or(TermId a, TermId b) { return mk_or(std::vector<TermId>{a, b}); }
    TermId mk_and(std::vector<TermId> args);
    TermId mk_and(TermId a, TermId b) { return mk_and(std::vector<TermId>{a, b}); }
    TermId mk_implies(TermId a, TermId b) { return mk_or(negate_term(a), b); }
    TermId mk_xor(std::vector<TermId> args);
    TermId mk_xor(TermId a, TermId b) { return mk_xor(std::vector<TermId>{a, b}); }
    TermId mk_bool_eq(TermId a, TermId b);
    TermId mk_bool_ite(TermId c, TermId t, TermId e);

    // Arithmetic ITE term (returns a positive arithmetic TermId or constant/var if simplified).
    // Returns a RationalPoly directly when simplified, or a single ARITH_ITE leaf variable.
    RationalPoly mk_arith_ite(TermId c, const RationalPoly& p_then, const RationalPoly& p_else, bool is_int);
    TermId mk_arith_ite_term(TermId c, const RationalPoly& p_then, const RationalPoly& p_else, bool is_int);

    // Polynomial atom constructors (canonicalized & simplified; return signed Bool TermId).
    TermId mk_poly_eq0(CanonicalPoly p);
    TermId mk_poly_ne0(CanonicalPoly p) { return negate_term(mk_poly_eq0(std::move(p))); }
    TermId mk_poly_ge0(CanonicalPoly p);
    TermId mk_poly_lt0(CanonicalPoly p) { return negate_term(mk_poly_ge0(std::move(p))); }
    TermId mk_poly_le0(CanonicalPoly p) { p.negate_inplace(); return mk_poly_ge0(std::move(p)); }
    TermId mk_poly_gt0(CanonicalPoly p) { p.negate_inplace(); return negate_term(mk_poly_ge0(std::move(p))); }

    // RationalPoly atom convenience helpers (clear denominator > 0 automatically).
    TermId mk_rpoly_eq(const RationalPoly& a, const RationalPoly& b);
    TermId mk_rpoly_ge(const RationalPoly& a, const RationalPoly& b);
    TermId mk_rpoly_gt(const RationalPoly& a, const RationalPoly& b);
    TermId mk_rpoly_le(const RationalPoly& a, const RationalPoly& b);
    TermId mk_rpoly_lt(const RationalPoly& a, const RationalPoly& b);

    // Root atom: x R root(k, p) (internal).
    TermId mk_root_atom(TermId pos_x, uint32_t root_index, CanonicalPoly p, SignCond rel);

    // Substitution used during conflict resolution: replaces positive var `pos_var` by `subst`.
    TermId substitute(TermId t, TermId pos_var, TermId subst);
    // Frontier-aware substitution: stops descending at proper subterms for which `is_frontier_stop` holds.
    TermId substitute_frontier(TermId t, TermId pos_var, TermId subst,
                               const std::function<bool(TermId)>& is_frontier_stop);

    // Pretty-printing for diagnostics.
    std::string to_string(TermId t) const;
    std::string poly_to_string(const CanonicalPoly& p) const;

    void clear();

private:
    struct VecKey {
        TermKind kind;
        std::vector<TermId> args;
        bool operator==(const VecKey& o) const noexcept { return kind == o.kind && args == o.args; }
    };
    struct VecKeyHash {
        size_t operator()(const VecKey& k) const noexcept;
    };

    struct PolyAtomKey {
        TermKind kind;
        CanonicalPoly poly;
        bool operator==(const PolyAtomKey& o) const noexcept { return kind == o.kind && poly == o.poly; }
    };
    struct PolyAtomKeyHash {
        size_t operator()(const PolyAtomKey& k) const noexcept;
    };

    struct RootAtomKey {
        TermId x;
        uint32_t k;
        SignCond rel;
        CanonicalPoly poly;
        bool operator==(const RootAtomKey& o) const noexcept {
            return x == o.x && k == o.k && rel == o.rel && poly == o.poly;
        }
    };
    struct RootAtomKeyHash {
        size_t operator()(const RootAtomKey& k) const noexcept;
    };

    struct ArithIteKey {
        TermId cond;
        bool is_int;
        RationalPoly t_branch;
        RationalPoly e_branch;
        bool operator==(const ArithIteKey& o) const noexcept {
            return cond == o.cond && is_int == o.is_int &&
                   t_branch == o.t_branch && e_branch == o.e_branch;
        }
    };
    struct ArithIteKeyHash {
        size_t operator()(const ArithIteKey& k) const noexcept;
    };

    struct ArithConstKey {
        Rational val;
        bool is_int;
        bool operator==(const ArithConstKey& o) const noexcept {
            return is_int == o.is_int && val == o.val;
        }
    };
    struct ArithConstKeyHash {
        size_t operator()(const ArithConstKey& k) const noexcept {
            return static_cast<size_t>(k.val.hash_code()) ^ (k.is_int ? 0x9e3779b9ULL : 0ULL);
        }
    };

    bool all_vars_are_int(const CanonicalPoly& p) const noexcept;
    static bool modular_unsat_check(const CanonicalPoly& p);

    TermId add_node(TermNode n);

    std::deque<TermNode> nodes_;
    std::unordered_map<VecKey, TermId, VecKeyHash> bool_cache_;
    std::unordered_map<PolyAtomKey, TermId, PolyAtomKeyHash> poly_atom_cache_;
    std::unordered_map<RootAtomKey, TermId, RootAtomKeyHash> root_atom_cache_;
    std::unordered_map<ArithIteKey, TermId, ArithIteKeyHash> arith_ite_cache_;
    std::unordered_map<ArithConstKey, TermId, ArithConstKeyHash> arith_const_cache_;
};

} // namespace helix::mcsat

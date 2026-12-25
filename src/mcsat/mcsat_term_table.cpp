#include "mcsat/mcsat_term_table.hpp"

#include <algorithm>
#include <sstream>

namespace helix::mcsat {

namespace {

inline void hash_combine(size_t& seed, size_t v) noexcept {
    seed ^= v + 0x9e3779b97f4a7c15ULL + (seed << 6) + (seed >> 2);
}

int64_t mod_pos(const BigInt& x, int64_t m) {
    unsigned long r = mpz_fdiv_ui(x.raw(), static_cast<unsigned long>(m));
    return static_cast<int64_t>(r);
}

int64_t pow_mod(int64_t base, uint32_t exp, int64_t m) {
    int64_t res = 1 % m;
    int64_t b = base % m;
    while (exp > 0) {
        if (exp & 1u) res = (res * b) % m;
        b = (b * b) % m;
        exp >>= 1u;
    }
    return res;
}

} // namespace

size_t McsatTermTable::VecKeyHash::operator()(const VecKey& k) const noexcept {
    size_t h = static_cast<size_t>(k.kind) * 0x9e3779b97f4a7c15ULL;
    for (TermId c : k.args) hash_combine(h, static_cast<size_t>(c));
    return h;
}

size_t McsatTermTable::PolyAtomKeyHash::operator()(const PolyAtomKey& k) const noexcept {
    size_t h = static_cast<size_t>(k.kind) * 0x517cc1b727220a95ULL;
    hash_combine(h, k.poly.hash());
    return h;
}

size_t McsatTermTable::RootAtomKeyHash::operator()(const RootAtomKey& k) const noexcept {
    size_t h = static_cast<size_t>(k.x);
    hash_combine(h, static_cast<size_t>(k.k));
    hash_combine(h, static_cast<size_t>(k.rel));
    hash_combine(h, k.poly.hash());
    return h;
}

size_t McsatTermTable::ArithIteKeyHash::operator()(const ArithIteKey& k) const noexcept {
    size_t h = static_cast<size_t>(k.cond);
    hash_combine(h, k.is_int ? 1ULL : 0ULL);
    hash_combine(h, k.t_branch.hash());
    hash_combine(h, k.e_branch.hash());
    return h;
}

McsatTermTable::McsatTermTable() {
    clear();
}

void McsatTermTable::clear() {
    nodes_.clear();
    bool_cache_.clear();
    poly_atom_cache_.clear();
    root_atom_cache_.clear();
    arith_ite_cache_.clear();
    arith_const_cache_.clear();

    // Index 0 is BOOL_CONST: kTrueTerm = 0, kFalseTerm = 1.
    TermNode true_node;
    true_node.kind = TermKind::BOOL_CONST;
    true_node.type = VarType::BOOL;
    true_node.name = "true";
    nodes_.push_back(std::move(true_node));
}

TermId McsatTermTable::add_node(TermNode n) {
    uint32_t idx = static_cast<uint32_t>(nodes_.size());
    nodes_.push_back(std::move(n));
    return pos_term(idx);
}

TermId McsatTermTable::mk_bool_var(std::string_view name) {
    TermNode n;
    n.kind = TermKind::BOOL_VAR;
    n.type = VarType::BOOL;
    n.name = std::string(name);
    return add_node(std::move(n));
}

TermId McsatTermTable::mk_arith_var(std::string_view name, bool is_int_var) {
    TermNode n;
    n.kind = TermKind::ARITH_VAR;
    n.type = is_int_var ? VarType::INT : VarType::REAL;
    n.name = std::string(name);
    return add_node(std::move(n));
}

TermId McsatTermTable::mk_arith_const(const Rational& r, bool is_int_val) {
    ArithConstKey key{r, is_int_val};
    if (auto it = arith_const_cache_.find(key); it != arith_const_cache_.end()) {
        return it->second;
    }
    TermNode n;
    n.kind = TermKind::ARITH_CONST;
    n.type = is_int_val ? VarType::INT : VarType::REAL;
    n.const_val = r;
    TermId id = add_node(std::move(n));
    arith_const_cache_.emplace(std::move(key), id);
    return id;
}

TermId McsatTermTable::mk_or(std::vector<TermId> args) {
    std::vector<TermId> flat;
    flat.reserve(args.size());
    for (TermId a : args) {
        if (a == kTrueTerm) return kTrueTerm;
        if (a == kFalseTerm) continue;
        if (is_pos_term(a) && kind(a) == TermKind::OR) {
            const auto& ch = node(a).children;
            flat.insert(flat.end(), ch.begin(), ch.end());
        } else {
            flat.push_back(a);
        }
    }
    if (flat.empty()) return kFalseTerm;
    std::sort(flat.begin(), flat.end());
    flat.erase(std::unique(flat.begin(), flat.end()), flat.end());
    for (size_t i = 0; i + 1 < flat.size(); ++i) {
        if (flat[i] == negate_term(flat[i + 1])) return kTrueTerm;
    }
    if (flat.size() == 1) return flat[0];

    VecKey key{TermKind::OR, flat};
    if (auto it = bool_cache_.find(key); it != bool_cache_.end()) {
        return it->second;
    }
    TermNode n;
    n.kind = TermKind::OR;
    n.type = VarType::BOOL;
    n.children = std::move(flat);
    TermId id = add_node(std::move(n));
    bool_cache_.emplace(std::move(key), id);
    return id;
}

TermId McsatTermTable::mk_and(std::vector<TermId> args) {
    for (TermId& a : args) a = negate_term(a);
    return negate_term(mk_or(std::move(args)));
}

TermId McsatTermTable::mk_xor(std::vector<TermId> args) {
    bool parity = false;
    std::vector<TermId> pos;
    pos.reserve(args.size());
    for (TermId a : args) {
        if (a == kFalseTerm) continue;
        if (a == kTrueTerm) {
            parity = !parity;
            continue;
        }
        if (is_neg_term(a)) {
            parity = !parity;
            a = unsigned_term(a);
        }
        if (kind(a) == TermKind::XOR) {
            const auto& ch = node(a).children;
            pos.insert(pos.end(), ch.begin(), ch.end());
        } else {
            pos.push_back(a);
        }
    }
    std::sort(pos.begin(), pos.end());
    std::vector<TermId> reduced;
    reduced.reserve(pos.size());
    for (size_t i = 0; i < pos.size();) {
        if (i + 1 < pos.size() && pos[i] == pos[i + 1]) {
            i += 2; // x xor x = false
        } else {
            reduced.push_back(pos[i]);
            ++i;
        }
    }
    if (reduced.empty()) return parity ? kTrueTerm : kFalseTerm;
    if (reduced.size() == 1) return parity ? negate_term(reduced[0]) : reduced[0];
    // Decompose into balanced/linear chain of binary BOOL_EQ so CNF encoding is always O(k).
    TermId acc = reduced[0];
    for (size_t i = 1; i < reduced.size(); ++i) {
        acc = negate_term(mk_bool_eq(acc, reduced[i]));
    }
    return parity ? negate_term(acc) : acc;
}

TermId McsatTermTable::mk_bool_eq(TermId a, TermId b) {
    if (a == b) return kTrueTerm;
    if (a == negate_term(b)) return kFalseTerm;
    if (a == kTrueTerm) return b;
    if (b == kTrueTerm) return a;
    if (a == kFalseTerm) return negate_term(b);
    if (b == kFalseTerm) return negate_term(a);

    bool neg = false;
    if (is_neg_term(a)) { neg = !neg; a = unsigned_term(a); }
    if (is_neg_term(b)) { neg = !neg; b = unsigned_term(b); }
    if (a > b) std::swap(a, b);

    VecKey key{TermKind::BOOL_EQ, {a, b}};
    TermId base = kNullTerm;
    if (auto it = bool_cache_.find(key); it != bool_cache_.end()) {
        base = it->second;
    } else {
        TermNode n;
        n.kind = TermKind::BOOL_EQ;
        n.type = VarType::BOOL;
        n.children = {a, b};
        base = add_node(std::move(n));
        bool_cache_.emplace(std::move(key), base);
    }
    return neg ? negate_term(base) : base;
}

TermId McsatTermTable::mk_bool_ite(TermId c, TermId t, TermId e) {
    if (c == kTrueTerm) return t;
    if (c == kFalseTerm) return e;
    if (t == e) return t;
    if (t == kTrueTerm && e == kFalseTerm) return c;
    if (t == kFalseTerm && e == kTrueTerm) return negate_term(c);
    if (t == kTrueTerm) return mk_or(c, e);
    if (e == kTrueTerm) return mk_or(negate_term(c), t);
    if (t == kFalseTerm) return mk_and(negate_term(c), e);
    if (e == kFalseTerm) return mk_and(c, t);
    if (t == negate_term(e)) return mk_bool_eq(c, t);

    if (is_neg_term(c)) {
        c = unsigned_term(c);
        std::swap(t, e);
    }
    bool neg = false;
    if (is_neg_term(t)) {
        neg = true;
        t = negate_term(t);
        e = negate_term(e);
    }

    VecKey key{TermKind::BOOL_ITE, {c, t, e}};
    TermId base = kNullTerm;
    if (auto it = bool_cache_.find(key); it != bool_cache_.end()) {
        base = it->second;
    } else {
        TermNode n;
        n.kind = TermKind::BOOL_ITE;
        n.type = VarType::BOOL;
        n.children = {c, t, e};
        base = add_node(std::move(n));
        bool_cache_.emplace(std::move(key), base);
    }
    return neg ? negate_term(base) : base;
}

RationalPoly McsatTermTable::mk_arith_ite(TermId c,
                                          const RationalPoly& p_then,
                                          const RationalPoly& p_else,
                                          bool is_int_ite) {
    if (c == kTrueTerm) return p_then;
    if (c == kFalseTerm) return p_else;
    if (p_then == p_else) return p_then;
    TermId t = mk_arith_ite_term(c, p_then, p_else, is_int_ite);
    return RationalPoly::from_var(t);
}

TermId McsatTermTable::mk_arith_ite_term(TermId c,
                                         const RationalPoly& p_then,
                                         const RationalPoly& p_else,
                                         bool is_int_ite) {
    RationalPoly pt = p_then;
    RationalPoly pe = p_else;
    pt.reduce();
    pe.reduce();
    if (is_neg_term(c)) {
        c = unsigned_term(c);
        std::swap(pt, pe);
    }
    ArithIteKey key{c, is_int_ite, pt, pe};
    if (auto it = arith_ite_cache_.find(key); it != arith_ite_cache_.end()) {
        return it->second;
    }
    TermNode n;
    n.kind = TermKind::ARITH_ITE;
    n.type = is_int_ite ? VarType::INT : VarType::REAL;
    n.children = {c};
    n.ite_then = std::move(pt);
    n.ite_else = std::move(pe);
    TermId id = add_node(std::move(n));
    arith_ite_cache_.emplace(std::move(key), id);
    return id;
}

bool McsatTermTable::all_vars_are_int(const CanonicalPoly& p) const noexcept {
    for (const auto& m : p.terms) {
        for (const auto& [v, _] : m.vars) {
            if (!is_int(v)) return false;
        }
    }
    return true;
}

bool McsatTermTable::modular_unsat_check(const CanonicalPoly& p) {
    std::vector<TermId> vars;
    p.collect_vars(vars);
    const size_t k = vars.size();
    if (k == 0 || k > 4) return false;

    // Map TermId -> local index [0..k-1]
    struct FastMono {
        BigInt coeff;
        std::vector<std::pair<uint32_t, uint32_t>> factors;
    };
    std::vector<FastMono> monos;
    monos.reserve(p.terms.size());
    for (const auto& m : p.terms) {
        FastMono fm;
        fm.coeff = m.coeff;
        fm.factors.reserve(m.vars.size());
        for (const auto& [v, e] : m.vars) {
            auto it = std::lower_bound(vars.begin(), vars.end(), v);
            fm.factors.emplace_back(static_cast<uint32_t>(it - vars.begin()), e);
        }
        monos.push_back(std::move(fm));
    }

    static constexpr int64_t kModuliSmall[] = {2, 3, 4, 5, 7, 8, 9};
    static constexpr int64_t kModuliTiny[] = {2, 3, 4, 5};
    const int64_t* mods = (k <= 3) ? kModuliSmall : kModuliTiny;
    const size_t nmods = (k <= 3) ? 7 : 4;

    int64_t assign[4] = {0, 0, 0, 0};
    for (size_t mi = 0; mi < nmods; ++mi) {
        const int64_t mod = mods[mi];
        std::vector<int64_t> cmod(monos.size());
        for (size_t i = 0; i < monos.size(); ++i) {
            cmod[i] = mod_pos(monos[i].coeff, mod);
        }
        bool has_root = false;
        auto dfs = [&](auto&& self, size_t idx) -> void {
            if (has_root) return;
            if (idx == k) {
                int64_t sum = 0;
                for (size_t i = 0; i < monos.size(); ++i) {
                    if (cmod[i] == 0) continue;
                    int64_t term_v = cmod[i];
                    for (const auto& [vi, e] : monos[i].factors) {
                        term_v = (term_v * pow_mod(assign[vi], e, mod)) % mod;
                        if (term_v == 0) break;
                    }
                    sum = (sum + term_v) % mod;
                }
                if (sum == 0) has_root = true;
                return;
            }
            for (int64_t v = 0; v < mod && !has_root; ++v) {
                assign[idx] = v;
                self(self, idx + 1);
            }
        };
        dfs(dfs, 0);
        if (!has_root) return true;
    }
    return false;
}

TermId McsatTermTable::mk_poly_eq0(CanonicalPoly p) {
    p.canonicalize();
    if (p.is_zero()) return kTrueTerm;
    if (p.is_constant()) return kFalseTerm;
    p.make_primitive_positive();

    if (all_vars_are_int(p)) {
        // GCD test: if gcd of all non-constant coefficients does not divide constant term -> UNSAT.
        BigInt g = BigInt::zero();
        BigInt c = BigInt::zero();
        for (const auto& m : p.terms) {
            if (m.vars.empty()) {
                c = m.coeff;
            } else {
                g = g.is_zero() ? m.coeff.abs() : BigInt::gcd(g, m.coeff);
            }
        }
        if (g > BigInt::one() && !(c % g).is_zero()) {
            return kFalseTerm;
        }
        if (p.total_degree() >= 2 && modular_unsat_check(p)) {
            return kFalseTerm;
        }
    }

    PolyAtomKey key{TermKind::POLY_EQ0, p};
    if (auto it = poly_atom_cache_.find(key); it != poly_atom_cache_.end()) {
        return it->second;
    }
    TermNode n;
    n.kind = TermKind::POLY_EQ0;
    n.type = VarType::BOOL;
    n.poly = std::move(p);
    TermId id = add_node(std::move(n));
    poly_atom_cache_.emplace(std::move(key), id);
    return id;
}

TermId McsatTermTable::mk_poly_ge0(CanonicalPoly p) {
    p.canonicalize();
    if (p.is_zero()) return kTrueTerm;
    if (p.is_constant()) {
        return p.const_value().is_negative() ? kFalseTerm : kTrueTerm;
    }
    p.make_primitive();

    // Integer tightening: g*q + c >= 0 (all Int vars, g > 1) <=> q + floor(c / g) >= 0.
    if (all_vars_are_int(p)) {
        BigInt g = BigInt::zero();
        for (const auto& m : p.terms) {
            if (!m.vars.empty()) {
                g = g.is_zero() ? m.coeff.abs() : BigInt::gcd(g, m.coeff);
                if (g.is_one()) break;
            }
        }
        if (g > BigInt::one()) {
            for (auto& m : p.terms) {
                if (m.vars.empty()) {
                    m.coeff = BigInt::floor_div(m.coeff, g);
                } else {
                    mpz_divexact(m.coeff.raw(), m.coeff.raw(), g.raw());
                }
            }
            p.canonicalize();
            if (p.is_zero()) return kTrueTerm;
            if (p.is_constant()) {
                return p.const_value().is_negative() ? kFalseTerm : kTrueTerm;
            }
        }
    }

    PolyAtomKey key{TermKind::POLY_GE0, p};
    if (auto it = poly_atom_cache_.find(key); it != poly_atom_cache_.end()) {
        return it->second;
    }
    TermNode n;
    n.kind = TermKind::POLY_GE0;
    n.type = VarType::BOOL;
    n.poly = std::move(p);
    TermId id = add_node(std::move(n));
    poly_atom_cache_.emplace(std::move(key), id);
    return id;
}

TermId McsatTermTable::mk_rpoly_eq(const RationalPoly& a, const RationalPoly& b) {
    RationalPoly d = RationalPoly::sub(a, b);
    return mk_poly_eq0(std::move(d.num));
}

TermId McsatTermTable::mk_rpoly_ge(const RationalPoly& a, const RationalPoly& b) {
    RationalPoly d = RationalPoly::sub(a, b);
    return mk_poly_ge0(std::move(d.num));
}

TermId McsatTermTable::mk_rpoly_gt(const RationalPoly& a, const RationalPoly& b) {
    RationalPoly d = RationalPoly::sub(a, b);
    return mk_poly_gt0(std::move(d.num));
}

TermId McsatTermTable::mk_rpoly_le(const RationalPoly& a, const RationalPoly& b) {
    RationalPoly d = RationalPoly::sub(a, b);
    return mk_poly_le0(std::move(d.num));
}

TermId McsatTermTable::mk_rpoly_lt(const RationalPoly& a, const RationalPoly& b) {
    RationalPoly d = RationalPoly::sub(a, b);
    return mk_poly_lt0(std::move(d.num));
}

TermId McsatTermTable::mk_root_atom(TermId pos_x, uint32_t root_index, CanonicalPoly p, SignCond rel) {
    pos_x = unsigned_term(pos_x);
    p.canonicalize();
    p.make_primitive_positive();

    RootAtomKey key{pos_x, root_index, rel, p};
    if (auto it = root_atom_cache_.find(key); it != root_atom_cache_.end()) {
        return it->second;
    }
    TermNode n;
    n.kind = TermKind::ROOT_ATOM;
    n.type = VarType::BOOL;
    n.is_internal = true;
    n.root_var = pos_x;
    n.root_index = root_index;
    n.root_rel = rel;
    n.poly = std::move(p);
    TermId id = add_node(std::move(n));
    root_atom_cache_.emplace(std::move(key), id);
    return id;
}

TermId McsatTermTable::substitute(TermId t, TermId pos_var, TermId subst) {
    return substitute_frontier(t, pos_var, subst, {});
}

TermId McsatTermTable::substitute_frontier(TermId t, TermId pos_var, TermId subst,
                                           const std::function<bool(TermId)>& is_frontier_stop) {
    if (t == kNullTerm || pos_var == kNullTerm || subst == kNullTerm) return t;
    pos_var = unsigned_term(pos_var);
    const TermId root_pos = unsigned_term(t);
    const bool root_neg = is_neg_term(t);

    if (root_pos == pos_var) {
        return root_neg ? negate_term(subst) : subst;
    }

    const bool bool_subst = is_bool(pos_var);
    const bool arith_const_subst = is_arith(pos_var) && kind(subst) == TermKind::ARITH_CONST;
    if (!bool_subst && !arith_const_subst) return t;

    auto subst_arith_atom = [&](TermId atom_pos) -> TermId {
        const TermKind ak = kind(atom_pos);
        const Rational& r = node(subst).const_val;
        if (ak == TermKind::POLY_EQ0 || ak == TermKind::POLY_GE0) {
            auto [new_p, den] = node(atom_pos).poly.substitute_rational(
                pos_var, r.numerator(), r.denominator());
            (void)den; // den > 0, preserves sign & zero set
            return (ak == TermKind::POLY_EQ0) ? mk_poly_eq0(std::move(new_p))
                                              : mk_poly_ge0(std::move(new_p));
        }
        if (ak == TermKind::ROOT_ATOM) {
            const TermId rvar = node(atom_pos).root_var;
            if (rvar == pos_var) return atom_pos;
            auto [new_p, den] = node(atom_pos).poly.substitute_rational(
                pos_var, r.numerator(), r.denominator());
            (void)den;
            if (new_p.is_constant()) return atom_pos;
            bool has_rvar = false;
            for (const auto& m : new_p.terms) {
                for (const auto& [v, _] : m.vars) {
                    if (v == rvar) { has_rvar = true; break; }
                }
                if (has_rvar) break;
            }
            if (!has_rvar) return atom_pos;
            return mk_root_atom(rvar, node(atom_pos).root_index,
                                std::move(new_p), node(atom_pos).root_rel);
        }
        return atom_pos;
    };

    const TermKind rk = kind(root_pos);
    if (rk == TermKind::POLY_EQ0 || rk == TermKind::POLY_GE0 || rk == TermKind::ROOT_ATOM) {
        if (!arith_const_subst) return t;
        TermId res = subst_arith_atom(root_pos);
        return root_neg ? negate_term(res) : res;
    }
    if (rk != TermKind::OR && rk != TermKind::XOR &&
        rk != TermKind::BOOL_EQ && rk != TermKind::BOOL_ITE) {
        return t;
    }

    // Iterative, memoized substitution on Boolean DAGs (OR / XOR / BOOL_EQ / BOOL_ITE),
    // stopping at any proper subterm marked as a frontier boundary.
    std::unordered_map<TermId, TermId> memo;
    struct Frame {
        TermId pos;
        bool expanded;
    };
    std::vector<Frame> stk;
    stk.push_back(Frame{root_pos, false});

    auto lookup = [&](TermId x) -> TermId {
        if (x == kTrueTerm || x == kFalseTerm) return x;
        TermId r = memo.at(unsigned_term(x));
        return is_neg_term(x) ? negate_term(r) : r;
    };

    while (!stk.empty()) {
        Frame f = stk.back();
        stk.pop_back();
        const TermId pos = f.pos;
        if (memo.find(pos) != memo.end()) continue;

        if (pos == pos_var) {
            memo.emplace(pos, subst);
            continue;
        }
        if (pos != root_pos && is_frontier_stop && is_frontier_stop(pos)) {
            memo.emplace(pos, pos);
            continue;
        }

        const TermKind k = kind(pos);
        if (!f.expanded) {
            if (k == TermKind::POLY_EQ0 || k == TermKind::POLY_GE0 || k == TermKind::ROOT_ATOM) {
                memo.emplace(pos, arith_const_subst ? subst_arith_atom(pos) : pos);
                continue;
            }
            if (k == TermKind::OR || k == TermKind::XOR ||
                k == TermKind::BOOL_EQ || k == TermKind::BOOL_ITE) {
                stk.push_back(Frame{pos, true});
                const auto& ch = node(pos).children;
                for (size_t i = ch.size(); i-- > 0;) {
                    const TermId cp = unsigned_term(ch[i]);
                    if (cp != kTrueTerm && memo.find(cp) == memo.end()) {
                        stk.push_back(Frame{cp, false});
                    }
                }
            } else {
                memo.emplace(pos, pos);
            }
            continue;
        }

        TermId res = pos;
        if (k == TermKind::OR || k == TermKind::XOR) {
            std::vector<TermId> ch = node(pos).children;
            bool changed = false;
            for (TermId& c : ch) {
                TermId sc = lookup(c);
                if (sc != c) { c = sc; changed = true; }
            }
            if (changed) {
                res = (k == TermKind::OR) ? mk_or(std::move(ch)) : mk_xor(std::move(ch));
            }
        } else if (k == TermKind::BOOL_EQ) {
            const TermId a = node(pos).children[0];
            const TermId b = node(pos).children[1];
            const TermId sa = lookup(a);
            const TermId sb = lookup(b);
            if (sa != a || sb != b) res = mk_bool_eq(sa, sb);
        } else if (k == TermKind::BOOL_ITE) {
            const TermId c = node(pos).children[0];
            const TermId tb = node(pos).children[1];
            const TermId eb = node(pos).children[2];
            const TermId sc = lookup(c);
            const TermId st = lookup(tb);
            const TermId se = lookup(eb);
            if (sc != c || st != tb || se != eb) res = mk_bool_ite(sc, st, se);
        }
        memo.emplace(pos, res);
    }

    return lookup(t);
}

std::string McsatTermTable::poly_to_string(const CanonicalPoly& p) const {
    if (p.is_zero()) return "0";
    std::ostringstream os;
    for (size_t i = 0; i < p.terms.size(); ++i) {
        const auto& m = p.terms[i];
        if (i > 0) os << " + ";
        os << m.coeff.to_string();
        for (const auto& [v, e] : m.vars) {
            os << "*" << to_string(v);
            if (e > 1) os << "^" << e;
        }
    }
    return os.str();
}

std::string McsatTermTable::to_string(TermId t) const {
    if (t == kNullTerm) return "<null>";
    if (t == kTrueTerm) return "true";
    if (t == kFalseTerm) return "false";
    std::string prefix = is_neg_term(t) ? "(not " : "";
    std::string suffix = is_neg_term(t) ? ")" : "";
    const auto& n = node(t);
    std::ostringstream os;
    os << prefix;
    switch (n.kind) {
        case TermKind::BOOL_CONST: os << "true"; break;
        case TermKind::BOOL_VAR:
        case TermKind::ARITH_VAR:
            os << (n.name.empty() ? ("v" + std::to_string(term_index(t))) : n.name);
            break;
        case TermKind::ARITH_CONST:
            os << n.const_val.to_string();
            break;
        case TermKind::OR:
            os << "(or";
            for (TermId c : n.children) os << " " << to_string(c);
            os << ")";
            break;
        case TermKind::XOR:
            os << "(xor";
            for (TermId c : n.children) os << " " << to_string(c);
            os << ")";
            break;
        case TermKind::BOOL_EQ:
            os << "(= " << to_string(n.children[0]) << " " << to_string(n.children[1]) << ")";
            break;
        case TermKind::BOOL_ITE:
            os << "(ite " << to_string(n.children[0]) << " " << to_string(n.children[1])
               << " " << to_string(n.children[2]) << ")";
            break;
        case TermKind::ARITH_ITE:
            os << "(aite#" << term_index(t) << ")";
            break;
        case TermKind::POLY_EQ0:
            os << "(= (" << poly_to_string(n.poly) << ") 0)";
            break;
        case TermKind::POLY_GE0:
            os << "(>= (" << poly_to_string(n.poly) << ") 0)";
            break;
        case TermKind::ROOT_ATOM: {
            const char* rel_s = "=";
            switch (n.root_rel) {
                case SignCond::LT: rel_s = "<"; break;
                case SignCond::LE: rel_s = "<="; break;
                case SignCond::EQ: rel_s = "="; break;
                case SignCond::NE: rel_s = "!="; break;
                case SignCond::GE: rel_s = ">="; break;
                case SignCond::GT: rel_s = ">"; break;
            }
            os << "(" << rel_s << " " << to_string(n.root_var) << " root("
               << n.root_index << ", " << poly_to_string(n.poly) << "))";
            break;
        }
    }
    os << suffix;
    return os.str();
}

} // namespace helix::mcsat

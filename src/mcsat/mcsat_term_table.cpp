#include "mcsat/mcsat_term_table.hpp"

#include "mcsat/ff_poly.hpp"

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
    hash_combine(h, static_cast<size_t>(k.sort_id));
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

size_t McsatTermTable::UfAppKeyHash::operator()(const UfAppKey& k) const noexcept {
    size_t h = static_cast<size_t>(k.fid) * 0x9e3779b97f4a7c15ULL;
    for (TermId a : k.args) hash_combine(h, static_cast<size_t>(a));
    return h;
}

McsatTermTable::McsatTermTable() {
    clear();
}

void McsatTermTable::clear() {
    sorts_.clear();
    uninterp_sort_cache_.clear();
    array_sort_cache_.clear();
    ff_sort_cache_.clear();
    funcs_.clear();

    // Built-in sorts: kBoolSort=0, kIntSort=1, kRealSort=2
    sorts_.push_back(McsatSortInfo{VarType::BOOL, "Bool", kNullSort, kNullSort, BigInt::zero()});
    sorts_.push_back(McsatSortInfo{VarType::INT, "Int", kNullSort, kNullSort, BigInt::zero()});
    sorts_.push_back(McsatSortInfo{VarType::REAL, "Real", kNullSort, kNullSort, BigInt::zero()});

    nodes_.clear();
    bool_cache_.clear();
    uf_app_cache_.clear();
    const_array_cache_.clear();
    poly_atom_cache_.clear();
    root_atom_cache_.clear();
    arith_ite_cache_.clear();
    arith_const_cache_.clear();
    ff_const_cache_.clear();

    // Index 0 is BOOL_CONST: kTrueTerm = 0, kFalseTerm = 1.
    TermNode true_node;
    true_node.kind = TermKind::BOOL_CONST;
    true_node.type = VarType::BOOL;
    true_node.sort_id = kBoolSort;
    true_node.name = "true";
    nodes_.push_back(std::move(true_node));
}

McsatSortId McsatTermTable::mk_uninterp_sort(std::string_view name) {
    if (auto it = uninterp_sort_cache_.find(name); it != uninterp_sort_cache_.end()) {
        return it->second;
    }
    McsatSortId id = static_cast<McsatSortId>(sorts_.size());
    std::string key(name);
    sorts_.push_back(McsatSortInfo{VarType::UNINTERP, key, kNullSort, kNullSort, BigInt::zero()});
    uninterp_sort_cache_.emplace(std::move(key), id);
    return id;
}

McsatSortId McsatTermTable::mk_array_sort(McsatSortId idx_sort, McsatSortId elem_sort) {
    ArraySortKey key{idx_sort, elem_sort};
    if (auto it = array_sort_cache_.find(key); it != array_sort_cache_.end()) {
        return it->second;
    }
    McsatSortId id = static_cast<McsatSortId>(sorts_.size());
    std::string nm = "(Array " + sorts_[idx_sort].name + " " + sorts_[elem_sort].name + ")";
    sorts_.push_back(McsatSortInfo{VarType::ARRAY, std::move(nm), idx_sort, elem_sort, BigInt::zero()});
    array_sort_cache_.emplace(key, id);
    return id;
}

McsatSortId McsatTermTable::mk_ff_sort(const BigInt& order) {
    std::string key = order.to_string();
    if (auto it = ff_sort_cache_.find(key); it != ff_sort_cache_.end()) {
        return it->second;
    }
    McsatSortId id = static_cast<McsatSortId>(sorts_.size());
    std::string nm = "(_ FiniteField " + key + ")";
    sorts_.push_back(McsatSortInfo{VarType::FF, std::move(nm), kNullSort, kNullSort, order});
    ff_sort_cache_.emplace(std::move(key), id);
    return id;
}

FuncSymId McsatTermTable::mk_func_symbol(std::string_view name,
                                         std::vector<McsatSortId> arg_sorts,
                                         McsatSortId ret_sort) {
    FuncSymId id = static_cast<FuncSymId>(funcs_.size());
    funcs_.push_back(FuncSymbolInfo{std::string(name), std::move(arg_sorts), ret_sort});
    return id;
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
    n.sort_id = kBoolSort;
    n.name = std::string(name);
    return add_node(std::move(n));
}

TermId McsatTermTable::mk_arith_var(std::string_view name, bool is_int_var) {
    TermNode n;
    n.kind = TermKind::ARITH_VAR;
    n.type = is_int_var ? VarType::INT : VarType::REAL;
    n.sort_id = is_int_var ? kIntSort : kRealSort;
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
    n.sort_id = is_int_val ? kIntSort : kRealSort;
    n.const_val = r;
    TermId id = add_node(std::move(n));
    arith_const_cache_.emplace(std::move(key), id);
    return id;
}

TermId McsatTermTable::mk_uninterp_var(std::string_view name, McsatSortId sort_id) {
    TermNode n;
    n.kind = TermKind::UNINTERP_VAR;
    n.type = sorts_[sort_id].kind;
    n.sort_id = sort_id;
    n.name = std::string(name);
    return add_node(std::move(n));
}

TermId McsatTermTable::mk_ff_var(std::string_view name, McsatSortId sort_id) {
    TermNode n;
    n.kind = TermKind::FF_VAR;
    n.type = VarType::FF;
    n.sort_id = sort_id;
    n.name = std::string(name);
    return add_node(std::move(n));
}

TermId McsatTermTable::mk_ff_const(const BigInt& val, McsatSortId sort_id) {
    const BigInt& p = sorts_[sort_id].ff_order;
    BigInt nv = ff_norm(val, p);
    FfConstKey key{sort_id, nv};
    if (auto it = ff_const_cache_.find(key); it != ff_const_cache_.end()) {
        return it->second;
    }
    TermNode n;
    n.kind = TermKind::FF_CONST;
    n.type = VarType::FF;
    n.sort_id = sort_id;
    n.const_val = Rational::value_of(nv, BigInt::one());
    TermId id = add_node(std::move(n));
    ff_const_cache_.emplace(std::move(key), id);
    return id;
}

TermId McsatTermTable::mk_ff_poly_eq0(CanonicalPoly p, McsatSortId sort_id) {
    const BigInt& mod_p = sorts_[sort_id].ff_order;
    ff_poly_clean_zero(p, mod_p);
    if (p.is_zero()) return kTrueTerm;
    if (p.is_constant()) return kFalseTerm;

    PolyAtomKey key{TermKind::FF_POLY_EQ0, sort_id, p};
    if (auto it = poly_atom_cache_.find(key); it != poly_atom_cache_.end()) {
        return it->second;
    }
    TermNode n;
    n.kind = TermKind::FF_POLY_EQ0;
    n.type = VarType::BOOL;
    n.sort_id = kBoolSort;
    n.ff_sort_id = sort_id;
    n.poly = std::move(p);
    TermId id = add_node(std::move(n));
    poly_atom_cache_.emplace(std::move(key), id);
    return id;
}

TermId McsatTermTable::mk_uf_app(FuncSymId fid, std::vector<TermId> args) {
    for (TermId& a : args) {
        if (!is_bool(a)) a = unsigned_term(a);
    }
    UfAppKey key{fid, args};
    if (auto it = uf_app_cache_.find(key); it != uf_app_cache_.end()) {
        return it->second;
    }
    const McsatSortId ret_sort = funcs_[fid].ret_sort;
    TermNode n;
    n.kind = TermKind::UF_APP;
    n.type = sorts_[ret_sort].kind;
    n.sort_id = ret_sort;
    n.func_id = fid;
    n.children = std::move(args);
    TermId id = add_node(std::move(n));
    uf_app_cache_.emplace(std::move(key), id);
    return id;
}

TermId McsatTermTable::mk_select(TermId arr, TermId idx) {
    arr = unsigned_term(arr);
    if (!is_bool(idx)) idx = unsigned_term(idx);
    VecKey key{TermKind::SELECT, {arr, idx}};
    if (auto it = bool_cache_.find(key); it != bool_cache_.end()) {
        return it->second;
    }
    const McsatSortId arr_sort = sort_of(arr);
    const McsatSortId elem_sort = sorts_[arr_sort].elem_sort;
    TermNode n;
    n.kind = TermKind::SELECT;
    n.type = sorts_[elem_sort].kind;
    n.sort_id = elem_sort;
    n.children = {arr, idx};
    TermId id = add_node(std::move(n));
    bool_cache_.emplace(std::move(key), id);
    return id;
}

TermId McsatTermTable::mk_store(TermId arr, TermId idx, TermId val) {
    arr = unsigned_term(arr);
    if (!is_bool(idx)) idx = unsigned_term(idx);
    if (!is_bool(val)) val = unsigned_term(val);
    VecKey key{TermKind::STORE, {arr, idx, val}};
    if (auto it = bool_cache_.find(key); it != bool_cache_.end()) {
        return it->second;
    }
    const McsatSortId arr_sort = sort_of(arr);
    TermNode n;
    n.kind = TermKind::STORE;
    n.type = VarType::ARRAY;
    n.sort_id = arr_sort;
    n.children = {arr, idx, val};
    TermId id = add_node(std::move(n));
    bool_cache_.emplace(std::move(key), id);
    return id;
}

TermId McsatTermTable::mk_const_array(McsatSortId array_sort_id, TermId default_val) {
    if (!is_bool(default_val)) default_val = unsigned_term(default_val);
    ConstArrayKey key{array_sort_id, default_val};
    if (auto it = const_array_cache_.find(key); it != const_array_cache_.end()) {
        return it->second;
    }
    TermNode n;
    n.kind = TermKind::CONST_ARRAY;
    n.type = VarType::ARRAY;
    n.sort_id = array_sort_id;
    n.children = {default_val};
    TermId id = add_node(std::move(n));
    const_array_cache_.emplace(key, id);
    return id;
}

TermId McsatTermTable::mk_term_eq(TermId a, TermId b) {
    a = unsigned_term(a);
    b = unsigned_term(b);
    if (a == b) return kTrueTerm;
    if (a > b) std::swap(a, b);
    VecKey key{TermKind::TERM_EQ, {a, b}};
    if (auto it = bool_cache_.find(key); it != bool_cache_.end()) {
        return it->second;
    }
    TermNode n;
    n.kind = TermKind::TERM_EQ;
    n.type = VarType::BOOL;
    n.sort_id = kBoolSort;
    n.children = {a, b};
    TermId id = add_node(std::move(n));
    bool_cache_.emplace(std::move(key), id);
    return id;
}

TermId McsatTermTable::mk_term_ite(TermId c, TermId t, TermId e) {
    t = unsigned_term(t);
    e = unsigned_term(e);
    if (c == kTrueTerm) return t;
    if (c == kFalseTerm) return e;
    if (t == e) return t;
    if (is_neg_term(c)) {
        c = unsigned_term(c);
        std::swap(t, e);
    }
    VecKey key{TermKind::TERM_ITE, {c, t, e}};
    if (auto it = bool_cache_.find(key); it != bool_cache_.end()) {
        return it->second;
    }
    TermNode n;
    n.kind = TermKind::TERM_ITE;
    n.type = type(t);
    n.sort_id = sort_of(t);
    n.children = {c, t, e};
    TermId id = add_node(std::move(n));
    bool_cache_.emplace(std::move(key), id);
    return id;
}

TermId McsatTermTable::mk_any_eq(TermId a, TermId b) {
    if (a == b) return kTrueTerm;
    if (is_bool(a)) {
        return mk_bool_eq(a, b);
    }
    if (is_arith(a)) {
        a = unsigned_term(a);
        b = unsigned_term(b);
        if (a == b) return kTrueTerm;
        RationalPoly ra = (kind(a) == TermKind::ARITH_CONST)
                              ? RationalPoly::from_rational(node(a).const_val)
                              : RationalPoly::from_var(a);
        RationalPoly rb = (kind(b) == TermKind::ARITH_CONST)
                              ? RationalPoly::from_rational(node(b).const_val)
                              : RationalPoly::from_var(b);
        return mk_rpoly_eq(ra, rb);
    }
    if (is_ff(a)) {
        a = unsigned_term(a);
        b = unsigned_term(b);
        if (a == b) return kTrueTerm;
        const McsatSortId sid = sort_of(a);
        const BigInt& p = sorts_[sid].ff_order;
        CanonicalPoly pa = (kind(a) == TermKind::FF_CONST)
                               ? ff_poly_from_const(node(a).const_val.numerator(), p)
                               : CanonicalPoly::from_var(a);
        CanonicalPoly pb = (kind(b) == TermKind::FF_CONST)
                               ? ff_poly_from_const(node(b).const_val.numerator(), p)
                               : CanonicalPoly::from_var(b);
        return mk_ff_poly_eq0(ff_poly_sub(pa, pb, p), sid);
    }
    return mk_term_eq(a, b);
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
    n.sort_id = is_int_ite ? kIntSort : kRealSort;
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

    PolyAtomKey key{TermKind::POLY_EQ0, kBoolSort, p};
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

    PolyAtomKey key{TermKind::POLY_GE0, kBoolSort, p};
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
                                           FunctionRef<bool(TermId)> is_frontier_stop) {
    if (t == kNullTerm || pos_var == kNullTerm || subst == kNullTerm) return t;
    pos_var = unsigned_term(pos_var);
    const TermId root_pos = unsigned_term(t);
    const bool root_neg = is_neg_term(t);

    if (root_pos == pos_var) {
        return root_neg ? negate_term(subst) : subst;
    }

    const bool arith_const_subst = is_arith(pos_var) && kind(subst) == TermKind::ARITH_CONST;
    const bool arith_var_subst = is_arith(pos_var) && is_arith(subst) && !arith_const_subst;
    const bool ff_const_subst = is_ff(pos_var) && kind(subst) == TermKind::FF_CONST;
    const bool ff_var_subst = is_ff(pos_var) && is_ff(subst) && !ff_const_subst;

    auto subst_ff_atom = [&](TermId atom_pos) -> TermId {
        if (kind(atom_pos) != TermKind::FF_POLY_EQ0) return atom_pos;
        const McsatSortId sid = node(atom_pos).ff_sort_id;
        const BigInt& p = sorts_[sid].ff_order;
        if (ff_const_subst) {
            CanonicalPoly new_p = ff_poly_substitute_const(
                node(atom_pos).poly, pos_var, node(subst).const_val.numerator(), p);
            return mk_ff_poly_eq0(std::move(new_p), sid);
        }
        if (ff_var_subst) {
            CanonicalPoly new_p = ff_poly_substitute_var(
                node(atom_pos).poly, pos_var, unsigned_term(subst), p);
            return mk_ff_poly_eq0(std::move(new_p), sid);
        }
        return atom_pos;
    };

    auto subst_arith_atom = [&](TermId atom_pos) -> TermId {
        const TermKind ak = kind(atom_pos);
        if (arith_const_subst) {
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
        } else if (arith_var_subst) {
            const TermId new_v = unsigned_term(subst);
            if (ak == TermKind::POLY_EQ0 || ak == TermKind::POLY_GE0) {
                CanonicalPoly new_p = node(atom_pos).poly.substitute_var(pos_var, new_v);
                return (ak == TermKind::POLY_EQ0) ? mk_poly_eq0(std::move(new_p))
                                                  : mk_poly_ge0(std::move(new_p));
            }
        }
        return atom_pos;
    };

    const TermKind rk = kind(root_pos);
    if (rk == TermKind::POLY_EQ0 || rk == TermKind::POLY_GE0 || rk == TermKind::ROOT_ATOM) {
        if (!arith_const_subst && !arith_var_subst) return t;
        TermId res = subst_arith_atom(root_pos);
        return root_neg ? negate_term(res) : res;
    }
    if (rk == TermKind::FF_POLY_EQ0) {
        if (!ff_const_subst && !ff_var_subst) return t;
        TermId res = subst_ff_atom(root_pos);
        return root_neg ? negate_term(res) : res;
    }

    auto is_compound_subst_kind = [](TermKind k) noexcept {
        return k == TermKind::OR || k == TermKind::XOR ||
               k == TermKind::BOOL_EQ || k == TermKind::BOOL_ITE ||
               k == TermKind::TERM_EQ || k == TermKind::TERM_ITE ||
               k == TermKind::UF_APP || k == TermKind::SELECT ||
               k == TermKind::STORE || k == TermKind::CONST_ARRAY;
    };

    if (!is_compound_subst_kind(rk)) {
        return t;
    }

    // Iterative, memoized substitution on term DAGs, stopping at any proper subterm
    // marked as a frontier boundary.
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
                memo.emplace(pos, (arith_const_subst || arith_var_subst) ? subst_arith_atom(pos) : pos);
                continue;
            }
            if (k == TermKind::FF_POLY_EQ0) {
                memo.emplace(pos, (ff_const_subst || ff_var_subst) ? subst_ff_atom(pos) : pos);
                continue;
            }
            if (is_compound_subst_kind(k)) {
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
        } else if (k == TermKind::TERM_EQ) {
            const TermId a = node(pos).children[0];
            const TermId b = node(pos).children[1];
            const TermId sa = lookup(a);
            const TermId sb = lookup(b);
            if (sa != a || sb != b) res = mk_term_eq(sa, sb);
        } else if (k == TermKind::TERM_ITE) {
            const TermId c = node(pos).children[0];
            const TermId tb = node(pos).children[1];
            const TermId eb = node(pos).children[2];
            const TermId sc = lookup(c);
            const TermId st = lookup(tb);
            const TermId se = lookup(eb);
            if (sc != c || st != tb || se != eb) res = mk_term_ite(sc, st, se);
        } else if (k == TermKind::UF_APP) {
            std::vector<TermId> ch = node(pos).children;
            bool changed = false;
            for (TermId& c : ch) {
                TermId sc = lookup(c);
                if (sc != c) { c = sc; changed = true; }
            }
            if (changed) res = mk_uf_app(node(pos).func_id, std::move(ch));
        } else if (k == TermKind::SELECT) {
            const TermId a = node(pos).children[0];
            const TermId idx = node(pos).children[1];
            const TermId sa = lookup(a);
            const TermId si = lookup(idx);
            if (sa != a || si != idx) res = mk_select(sa, si);
        } else if (k == TermKind::STORE) {
            const TermId a = node(pos).children[0];
            const TermId idx = node(pos).children[1];
            const TermId val = node(pos).children[2];
            const TermId sa = lookup(a);
            const TermId si = lookup(idx);
            const TermId sv = lookup(val);
            if (sa != a || si != idx || sv != val) res = mk_store(sa, si, sv);
        } else if (k == TermKind::CONST_ARRAY) {
            const TermId dv = node(pos).children[0];
            const TermId sdv = lookup(dv);
            if (sdv != dv) res = mk_const_array(node(pos).sort_id, sdv);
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
        case TermKind::UNINTERP_VAR:
        case TermKind::FF_VAR:
            os << (n.name.empty() ? ("v" + std::to_string(term_index(t))) : n.name);
            break;
        case TermKind::ARITH_CONST:
            os << n.const_val.to_string();
            break;
        case TermKind::FF_CONST:
            os << "(_ ff" << n.const_val.numerator().to_string() << " "
               << sorts_[n.sort_id].ff_order.to_string() << ")";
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
        case TermKind::TERM_EQ:
            os << "(= " << to_string(n.children[0]) << " " << to_string(n.children[1]) << ")";
            break;
        case TermKind::BOOL_ITE:
        case TermKind::TERM_ITE:
            os << "(ite " << to_string(n.children[0]) << " " << to_string(n.children[1])
               << " " << to_string(n.children[2]) << ")";
            break;
        case TermKind::ARITH_ITE:
            os << "(aite#" << term_index(t) << ")";
            break;
        case TermKind::UF_APP:
            os << "(" << funcs_[n.func_id].name;
            for (TermId c : n.children) os << " " << to_string(c);
            os << ")";
            break;
        case TermKind::SELECT:
            os << "(select " << to_string(n.children[0]) << " " << to_string(n.children[1]) << ")";
            break;
        case TermKind::STORE:
            os << "(store " << to_string(n.children[0]) << " " << to_string(n.children[1])
               << " " << to_string(n.children[2]) << ")";
            break;
        case TermKind::CONST_ARRAY:
            os << "((as const " << sorts_[n.sort_id].name << ") " << to_string(n.children[0]) << ")";
            break;
        case TermKind::POLY_EQ0:
            os << "(= (" << poly_to_string(n.poly) << ") 0)";
            break;
        case TermKind::FF_POLY_EQ0:
            os << "(= (" << poly_to_string(n.poly) << ") 0 [mod "
               << sorts_[n.ff_sort_id].ff_order.to_string() << "])";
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

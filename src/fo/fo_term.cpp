#include "fo/fo_term.hpp"

#include <algorithm>
#include <numeric>
#include <sstream>

namespace helix::fo {

FoSortId FoTermArena::add_sort(std::string name) {
    FoSortId id = static_cast<FoSortId>(sort_names_.size());
    sort_names_.push_back(std::move(name));
    return id;
}

FoSymId FoTermArena::add_sym(std::string name,
                             std::vector<FoSortId> arg_sorts,
                             FoSortId ret_sort,
                             bool is_pred,
                             bool is_skolem,
                             bool is_ctor,
                             bool is_theory,
                             bool is_dt_builtin,
                             bool is_aux_def) {
    FoSymId id = static_cast<FoSymId>(syms_.size());
    FoSymInfo info;
    info.name = std::move(name);
    info.arg_sorts = std::move(arg_sorts);
    info.ret_sort = ret_sort;
    info.is_pred = is_pred;
    info.is_skolem = is_skolem;
    info.is_ctor = is_ctor;
    info.is_theory = is_theory;
    info.is_dt_builtin = is_dt_builtin;
    info.is_aux_def = is_aux_def;
    info.precedence = id + 1;
    info.weight = 1;
    syms_.push_back(std::move(info));
    return id;
}

uint32_t FoTermArena::hash_app(FoSymId sym, std::span<const FoTermId> args) noexcept {
    uint32_t h = sym * 2654435761u ^ static_cast<uint32_t>(args.size());
    for (FoTermId a : args) {
        h ^= a + 0x9e3779b9u + (h << 6) + (h >> 2);
    }
    return h;
}

void FoTermArena::rehash(size_t new_cap) {
    std::vector<FoTermId> nt(new_cap, kNullTerm);
    const size_t mask = new_cap - 1;
    for (FoTermId id : table_) {
        if (id == kNullTerm) continue;
        size_t pos = nodes_[id].hash & mask;
        while (nt[pos] != kNullTerm) pos = (pos + 1) & mask;
        nt[pos] = id;
    }
    table_ = std::move(nt);
}

FoTermId FoTermArena::mk_app(FoSymId sym, std::span<const FoTermId> args) {
    if (table_.empty()) {
        table_.assign(1024, kNullTerm);
    } else if ((table_count_ + 1) * 10 >= table_.size() * 7) {
        rehash(table_.size() * 2);
    }

    const uint32_t h = hash_app(sym, args);
    const size_t mask = table_.size() - 1;
    size_t pos = h & mask;
    while (table_[pos] != kNullTerm) {
        FoTermId cand = table_[pos];
        const FoAppNode& n = nodes_[cand];
        if (n.hash == h && n.sym == sym && n.arity == args.size()) {
            bool eq = true;
            for (uint16_t i = 0; i < n.arity; ++i) {
                if (args_pool_[n.args_offset + i] != args[i]) {
                    eq = false;
                    break;
                }
            }
            if (eq) return cand;
        }
        pos = (pos + 1) & mask;
    }

    FoTermId id = static_cast<FoTermId>(nodes_.size());
    FoAppNode n;
    n.sym = sym;
    n.sort = syms_[sym].ret_sort;
    n.arity = static_cast<uint16_t>(args.size());
    n.is_ground = true;
    n.weight = syms_[sym].weight;
    n.args_offset = static_cast<uint32_t>(args_pool_.size());
    n.hash = h;
    for (FoTermId a : args) {
        args_pool_.push_back(a);
        if (is_var(a) || !nodes_[a].is_ground) n.is_ground = false;
        n.weight += weight_of(a);
    }
    nodes_.push_back(n);
    table_[pos] = id;
    ++table_count_;
    return id;
}

void FoTermArena::detect_curried_apps() {
    const size_t nsyms = syms_.size();
    if (nsyms == 0 || nodes_.empty()) return;

    std::vector<uint32_t> bin_count(nsyms, 0u);
    std::vector<uint32_t> left_nested(nsyms, 0u);
    uint32_t total_bin = 0u;

    for (const FoAppNode& n : nodes_) {
        if (n.arity != 2) continue;
        const FoSymInfo& si = syms_[n.sym];
        if (si.is_pred || si.is_ctor || si.is_theory || si.is_skolem || si.is_dt_builtin) continue;
        ++bin_count[n.sym];
        ++total_bin;
        FoTermId a0 = args_pool_[n.args_offset];
        if (!is_var(a0) && nodes_[a0].arity >= 1) {
            const FoSymInfo& a0s = syms_[nodes_[a0].sym];
            if (!a0s.is_pred && !a0s.is_theory) {
                ++left_nested[n.sym];
            }
        }
    }

    auto has_app_name = [](const std::string& nm) noexcept {
        return nm == "app" || nm == "apply" || nm == "@@" || nm == "hAPP" ||
               nm.rfind("hAPP_", 0) == 0 || nm.rfind("app_", 0) == 0;
    };

    for (size_t s = 0; s < nsyms; ++s) {
        auto& si = syms_[s];
        si.is_curried_app = false;
        if (si.is_pred || si.is_ctor || si.is_theory || si.is_skolem || si.is_dt_builtin) continue;
        if (si.arg_sorts.size() != 2) continue;
        if (has_app_name(si.name) ||
            (bin_count[s] >= 8u &&
             (left_nested[s] >= 3u || (total_bin > 0 && bin_count[s] * 5u >= total_bin)))) {
            si.is_curried_app = true;
        }
    }
}

void FoTermArena::assign_kbo_precedences(PrecOrder mode) {
    std::vector<FoSymId> order(syms_.size());
    std::iota(order.begin(), order.end(), 0u);
    if (mode == PrecOrder::InvFreq) {
        // Standard Vampire-style invfreq / arity precedence:
        //   constants & constructors lower, curried `app` lower than same-arity combinators,
        //   higher-arity functions higher, rare functions higher.
        std::stable_sort(order.begin(), order.end(), [&](FoSymId a, FoSymId b) {
            const auto& sa = syms_[a];
            const auto& sb = syms_[b];
            if (sa.is_pred != sb.is_pred) return !sa.is_pred && sb.is_pred;
            if (sa.is_ctor != sb.is_ctor) return sa.is_ctor && !sb.is_ctor;
            if (sa.arg_sorts.size() != sb.arg_sorts.size()) {
                return sa.arg_sorts.size() < sb.arg_sorts.size();
            }
            if (sa.is_curried_app != sb.is_curried_app) return sa.is_curried_app && !sb.is_curried_app;
            if (sa.is_skolem != sb.is_skolem) return sa.is_skolem && !sb.is_skolem;
            if (sa.freq != sb.freq) return sa.freq > sb.freq; // higher frequency => lower precedence
            return a < b;
        });
    } else {
        // ReverseArity / freq precedence: flips equation orientations on associative/distributive problems.
        std::stable_sort(order.begin(), order.end(), [&](FoSymId a, FoSymId b) {
            const auto& sa = syms_[a];
            const auto& sb = syms_[b];
            if (sa.is_pred != sb.is_pred) return !sa.is_pred && sb.is_pred;
            if (sa.is_ctor != sb.is_ctor) return sa.is_ctor && !sb.is_ctor;
            if (sa.is_skolem != sb.is_skolem) return !sa.is_skolem && sb.is_skolem;
            if (sa.arg_sorts.size() != sb.arg_sorts.size()) {
                return sa.arg_sorts.size() > sb.arg_sorts.size();
            }
            if (sa.freq != sb.freq) return sa.freq < sb.freq;
            return a > b;
        });
    }
    for (uint32_t i = 0; i < order.size(); ++i) {
        // Offset by 16 so dynamically synthesized arithmetic constants (prec = 1) stay lowest.
        syms_[order[i]].precedence = i + 16u;
    }
}

void FoTermArena::collect_vars(FoTermId t, std::vector<FoTermId>& out) const {
    if (is_var(t)) {
        if (std::find(out.begin(), out.end(), t) == out.end()) out.push_back(t);
        return;
    }
    if (nodes_[t].is_ground) return;
    for (FoTermId a : args(t)) {
        collect_vars(a, out);
    }
}

void FoTermArena::collect_syms(FoTermId t, std::vector<FoSymId>& out) const {
    if (is_var(t)) return;
    FoSymId s = nodes_[t].sym;
    if (std::find(out.begin(), out.end(), s) == out.end()) out.push_back(s);
    for (FoTermId a : args(t)) {
        collect_syms(a, out);
    }
}

bool FoTermArena::occurs_var(FoTermId v, FoTermId t) const noexcept {
    if (t == v) return true;
    if (is_var(t) || nodes_[t].is_ground) return false;
    const uint32_t off = nodes_[t].args_offset;
    const uint16_t ar = nodes_[t].arity;
    for (uint16_t i = 0; i < ar; ++i) {
        if (occurs_var(v, args_pool_[off + i])) return true;
    }
    return false;
}

FoTermId FoTermArena::shift_vars(FoTermId t, uint16_t offset) {
    if (offset == 0) return t;
    if (is_var(t)) return shift_var_bank(t, offset);
    if (nodes_[t].is_ground) return t;
    // Copy node metadata by value BEFORE recursing so reallocation of `nodes_`/`args_pool_` is safe!
    const FoSymId sym = nodes_[t].sym;
    const uint32_t off = nodes_[t].args_offset;
    const uint16_t ar = nodes_[t].arity;
    std::array<FoTermId, 8> small_args;
    std::vector<FoTermId> big_args;
    FoTermId* dst = nullptr;
    if (ar <= small_args.size()) {
        dst = small_args.data();
    } else {
        big_args.resize(ar);
        dst = big_args.data();
    }
    for (uint16_t i = 0; i < ar; ++i) {
        dst[i] = shift_vars(args_pool_[off + i], offset);
    }
    return mk_app(sym, std::span<const FoTermId>(dst, ar));
}

FoTermId FoTermArena::replace_subterm_at(FoTermId root,
                                         std::span<const uint16_t> path,
                                         FoTermId replacement) {
    if (path.empty()) return replacement;
    if (is_var(root)) return root;
    // Copy node fields by value BEFORE recursing so reallocation of `nodes_`/`args_pool_` is safe!
    const FoSymId sym = nodes_[root].sym;
    const uint32_t off = nodes_[root].args_offset;
    const uint16_t ar = nodes_[root].arity;
    const uint16_t idx = path[0];
    if (idx >= ar) return root;
    std::array<FoTermId, 8> small_args;
    std::vector<FoTermId> big_args;
    FoTermId* dst = nullptr;
    if (ar <= small_args.size()) {
        dst = small_args.data();
    } else {
        big_args.resize(ar);
        dst = big_args.data();
    }
    for (uint16_t i = 0; i < ar; ++i) {
        dst[i] = args_pool_[off + i];
    }
    dst[idx] = replace_subterm_at(dst[idx], path.subspan(1), replacement);
    return mk_app(sym, std::span<const FoTermId>(dst, ar));
}

std::string FoTermArena::to_string(FoTermId t) const {
    if (t == kNullTerm) return "<null>";
    if (is_var(t)) {
        return "X" + std::to_string(var_index(t));
    }
    const auto& n = nodes_[t];
    if (n.arity == 0) return syms_[n.sym].name;
    std::ostringstream os;
    os << "(" << syms_[n.sym].name;
    for (FoTermId a : args(t)) {
        os << " " << to_string(a);
    }
    os << ")";
    return os.str();
}

namespace {

struct VarBalance {
    static constexpr size_t kInline = 16;
    std::array<std::pair<FoTermId, int>, kInline> buf{};
    std::vector<std::pair<FoTermId, int>> extra;
    size_t count = 0;

    void add(FoTermId v, int delta) {
        const size_t n_in = count < kInline ? count : kInline;
        for (size_t i = 0; i < n_in; ++i) {
            if (buf[i].first == v) {
                buf[i].second += delta;
                return;
            }
        }
        for (auto& kv : extra) {
            if (kv.first == v) {
                kv.second += delta;
                return;
            }
        }
        if (count < kInline) {
            buf[count] = {v, delta};
        } else {
            extra.emplace_back(v, delta);
        }
        ++count;
    }

    void add_term(const FoTermArena& arena, FoTermId t, int delta) {
        if (is_var(t)) {
            add(t, delta);
            return;
        }
        if (arena.is_ground(t)) return;
        for (FoTermId a : arena.args(t)) {
            add_term(arena, a, delta);
        }
    }
};

// Compute KBO comparison assuming `s` and `t` have variable balances already checked.
KboOrd kbo_lex(const FoTermArena& arena, FoTermId s, FoTermId t,
               bool can_gt, bool can_lt) {
    if (s == t) return KboOrd::EQ;
    if (!can_gt && !can_lt) return KboOrd::INCOMP;

    const uint32_t ws = arena.weight_of(s);
    const uint32_t wt = arena.weight_of(t);
    if (ws > wt) return can_gt ? KboOrd::GT : KboOrd::INCOMP;
    if (ws < wt) return can_lt ? KboOrd::LT : KboOrd::INCOMP;

    // Equal weights: variable cannot strictly dominate or be dominated by a term of equal weight
    // unless equal (handled above).
    if (is_var(s) || is_var(t)) return KboOrd::INCOMP;

    const FoSymId fs = arena.sym_of(s);
    const FoSymId ft = arena.sym_of(t);
    if (fs != ft) {
        const uint32_t ps = arena.sym_info(fs).precedence;
        const uint32_t pt = arena.sym_info(ft).precedence;
        if (ps > pt) return can_gt ? KboOrd::GT : KboOrd::INCOMP;
        if (ps < pt) return can_lt ? KboOrd::LT : KboOrd::INCOMP;
        return KboOrd::INCOMP;
    }

    auto sa = arena.args(s);
    auto ta = arena.args(t);
    for (size_t i = 0; i < sa.size(); ++i) {
        if (sa[i] == ta[i]) continue;
        KboOrd sub = kbo_compare(arena, sa[i], ta[i]);
        if (sub == KboOrd::GT) return can_gt ? KboOrd::GT : KboOrd::INCOMP;
        if (sub == KboOrd::LT) return can_lt ? KboOrd::LT : KboOrd::INCOMP;
        return KboOrd::INCOMP;
    }
    return KboOrd::EQ;
}

struct LpoCache {
    static constexpr size_t kCap = 128;
    struct Entry {
        FoTermId s = kNullTerm;
        FoTermId t = kNullTerm;
        uint8_t val = 0; // 1 = GT, 2 = not GT
    };
    std::array<Entry, kCap> tab{};

    static size_t slot(FoTermId s, FoTermId t) noexcept {
        uint64_t h = (static_cast<uint64_t>(s) * 2654435761ULL) ^
                     (static_cast<uint64_t>(t) * 2246822519ULL);
        return static_cast<size_t>((h ^ (h >> 16)) & (kCap - 1));
    }

    int lookup(FoTermId s, FoTermId t) const noexcept {
        const auto& e = tab[slot(s, t)];
        if (e.val != 0 && e.s == s && e.t == t) return e.val == 1 ? 1 : 0;
        return -1;
    }

    void store(FoTermId s, FoTermId t, bool gt) noexcept {
        auto& e = tab[slot(s, t)];
        e.s = s;
        e.t = t;
        e.val = gt ? 1 : 2;
    }
};

bool lpo_gt(const FoTermArena& arena, FoTermId s, FoTermId t, LpoCache& cache) {
    if (s == t || is_var(s)) return false;
    if (is_var(t)) return arena.occurs_var(t, s);

    if (int hit = cache.lookup(s, t); hit >= 0) return hit == 1;

    auto sa = arena.args(s);
    auto ta = arena.args(t);

    // Condition 1: some subterm s_i >=_lpo t
    for (FoTermId si : sa) {
        if (si == t || lpo_gt(arena, si, t, cache)) {
            cache.store(s, t, true);
            return true;
        }
    }

    const FoSymId fs = arena.sym_of(s);
    const FoSymId ft = arena.sym_of(t);
    bool res = false;
    if (fs != ft) {
        // Condition 2: prec(f) > prec(g) and forall j, s >_lpo t_j
        if (arena.sym_info(fs).precedence > arena.sym_info(ft).precedence) {
            res = true;
            for (FoTermId tj : ta) {
                if (!lpo_gt(arena, s, tj, cache)) {
                    res = false;
                    break;
                }
            }
        }
    } else {
        // Condition 3: f == g, lexicographic extension + forall j > k, s >_lpo t_j
        for (size_t i = 0; i < sa.size(); ++i) {
            if (sa[i] == ta[i]) continue;
            if (lpo_gt(arena, sa[i], ta[i], cache)) {
                res = true;
                for (size_t j = i + 1; j < ta.size(); ++j) {
                    if (!lpo_gt(arena, s, ta[j], cache)) {
                        res = false;
                        break;
                    }
                }
            }
            break;
        }
    }
    cache.store(s, t, res);
    return res;
}

} // namespace

KboOrd lpo_compare(const FoTermArena& arena, FoTermId s, FoTermId t) {
    if (s == t) return KboOrd::EQ;
    LpoCache cache;
    if (lpo_gt(arena, s, t, cache)) return KboOrd::GT;
    if (lpo_gt(arena, t, s, cache)) return KboOrd::LT;
    return KboOrd::INCOMP;
}

KboOrd kbo_compare(const FoTermArena& arena, FoTermId s, FoTermId t) {
    if (s == t) return KboOrd::EQ;
    if (arena.ordering() == TermOrdering::LPO) {
        return lpo_compare(arena, s, t);
    }

    // Fast path for ground terms: no variable-balance check needed!
    if (arena.is_ground(s) && arena.is_ground(t)) {
        return kbo_lex(arena, s, t, true, true);
    }

    VarBalance bal;
    bal.add_term(arena, s, +1);
    bal.add_term(arena, t, -1);

    bool can_gt = true;
    bool can_lt = true;
    const size_t n_in = bal.count < VarBalance::kInline ? bal.count : VarBalance::kInline;
    for (size_t i = 0; i < n_in; ++i) {
        if (bal.buf[i].second < 0) can_gt = false;
        if (bal.buf[i].second > 0) can_lt = false;
    }
    for (const auto& [_, diff] : bal.extra) {
        if (diff < 0) can_gt = false;
        if (diff > 0) can_lt = false;
    }
    return kbo_lex(arena, s, t, can_gt, can_lt);
}

namespace {

FoTermId deref(FoTermId t, const FoSubst& subst) noexcept {
    FoTermId next = kNullTerm;
    while (is_var(t) && subst.find_val(t, next)) {
        t = next;
    }
    return t;
}

} // namespace

bool fo_occurs(const FoTermArena& arena, FoTermId v, FoTermId t, const FoSubst& subst) {
    t = deref(t, subst);
    if (t == v) return true;
    if (is_var(t) || arena.is_ground(t)) return false;
    for (FoTermId a : arena.args(t)) {
        if (fo_occurs(arena, v, a, subst)) return true;
    }
    return false;
}

bool fo_unify(const FoTermArena& arena, FoTermId s, FoTermId t, FoSubst& subst) {
    s = deref(s, subst);
    t = deref(t, subst);
    if (s == t) return true;
    if (arena.sort_of(s) != arena.sort_of(t)) return false;

    if (is_var(s)) {
        if (fo_occurs(arena, s, t, subst)) return false;
        subst.bind(s, t);
        return true;
    }
    if (is_var(t)) {
        if (fo_occurs(arena, t, s, subst)) return false;
        subst.bind(t, s);
        return true;
    }

    if (arena.sym_of(s) != arena.sym_of(t) || arena.arity_of(s) != arena.arity_of(t)) {
        return false;
    }
    auto sa = arena.args(s);
    auto ta = arena.args(t);
    for (size_t i = 0; i < sa.size(); ++i) {
        if (!fo_unify(arena, sa[i], ta[i], subst)) return false;
    }
    return true;
}

bool fo_match(const FoTermArena& arena, FoTermId pattern, FoTermId target, FoSubst& subst) {
    if (arena.sort_of(pattern) != arena.sort_of(target)) return false;
    if (is_var(pattern)) {
        FoTermId bound = kNullTerm;
        if (subst.find_val(pattern, bound)) return bound == target;
        subst.bind(pattern, target);
        return true;
    }
    if (is_var(target)) return false;
    if (arena.sym_of(pattern) != arena.sym_of(target) ||
        arena.arity_of(pattern) != arena.arity_of(target)) {
        return false;
    }
    auto pa = arena.args(pattern);
    auto ta = arena.args(target);
    for (size_t i = 0; i < pa.size(); ++i) {
        if (!fo_match(arena, pa[i], ta[i], subst)) return false;
    }
    return true;
}

FoTermId fo_apply_subst(FoTermArena& arena, FoTermId t, const FoSubst& subst) {
    if (subst.empty()) return t;
    t = deref(t, subst);
    if (is_var(t)) return t;
    if (arena.is_ground(t)) return t;
    // Copy node metadata by value BEFORE recursing so `nodes_`/`args_pool_` reallocation is safe!
    const FoSymId sym = arena.sym_of(t);
    const uint32_t off = arena.node(t).args_offset;
    const uint16_t ar = arena.arity_of(t);
    std::array<FoTermId, 8> small_args;
    std::vector<FoTermId> big_args;
    FoTermId* dst = nullptr;
    if (ar <= small_args.size()) {
        dst = small_args.data();
    } else {
        big_args.resize(ar);
        dst = big_args.data();
    }
    bool changed = false;
    for (uint16_t i = 0; i < ar; ++i) {
        FoTermId a = arena.arg_at(off, i);
        FoTermId na = fo_apply_subst(arena, a, subst);
        if (na != a) changed = true;
        dst[i] = na;
    }
    return changed ? arena.mk_app(sym, std::span<const FoTermId>(dst, ar)) : t;
}

FoTermId fo_apply_match_subst(FoTermArena& arena, FoTermId t, const FoSubst& subst) {
    if (subst.empty()) return t;
    if (is_var(t)) {
        FoTermId val = kNullTerm;
        return subst.find_val(t, val) ? val : t;
    }
    if (arena.is_ground(t)) return t;
    const FoSymId sym = arena.sym_of(t);
    const uint32_t off = arena.node(t).args_offset;
    const uint16_t ar = arena.arity_of(t);
    std::array<FoTermId, 8> small_args;
    std::vector<FoTermId> big_args;
    FoTermId* dst = nullptr;
    if (ar <= small_args.size()) {
        dst = small_args.data();
    } else {
        big_args.resize(ar);
        dst = big_args.data();
    }
    bool changed = false;
    for (uint16_t i = 0; i < ar; ++i) {
        FoTermId a = arena.arg_at(off, i);
        FoTermId na = fo_apply_match_subst(arena, a, subst);
        if (na != a) changed = true;
        dst[i] = na;
    }
    return changed ? arena.mk_app(sym, std::span<const FoTermId>(dst, ar)) : t;
}

} // namespace helix::fo

#include "theory/strings/symbolic_derive.hpp"

#include "logic/smtlib_constants.hpp"

#include <algorithm>
#include <deque>
#include <limits>
#include <numeric>
#include <queue>
#include <string>

namespace helix::strings {

namespace {

inline uint64_t mix64(uint64_t x) noexcept {
    x ^= x >> 30;
    x *= 0xbf58476d1ce4e5b9ULL;
    x ^= x >> 27;
    x *= 0x94d049bb133111ebULL;
    x ^= x >> 31;
    return x;
}

inline uint64_t hash_combine64(uint64_t h, uint64_t v) noexcept {
    return h ^ (mix64(v) + 0x9e3779b97f4a7c15ULL + (h << 6) + (h >> 2));
}

inline uint64_t compute_node_hash(const ReNode& n) noexcept {
    uint64_t h = mix64(static_cast<uint64_t>(n.kind) + 1u);
    switch (n.kind) {
        case ReKind::None:
        case ReKind::Eps:
            break;
        case ReKind::CharClass:
            h = hash_combine64(h, static_cast<uint64_t>(n.chars.hash()));
            break;
        case ReKind::Concat:
            h = hash_combine64(h, n.a);
            h = hash_combine64(h, n.b);
            break;
        case ReKind::Union:
        case ReKind::Inter:
            for (ReId k : n.kids) {
                h = hash_combine64(h, k);
            }
            break;
        case ReKind::Comp:
        case ReKind::Star:
            h = hash_combine64(h, n.a);
            break;
        case ReKind::Loop:
            h = hash_combine64(h, n.a);
            h = hash_combine64(h, (static_cast<uint64_t>(n.lo) << 32) | n.hi);
            break;
    }
    return h;
}

inline bool parse_u32(std::string_view sv, uint32_t& out) noexcept {
    if (sv.empty()) return false;
    uint64_t val = 0;
    for (unsigned char c : sv) {
        if (c < '0' || c > '9') return false;
        val = val * 10u + static_cast<uint64_t>(c - '0');
        if (val > std::numeric_limits<uint32_t>::max()) return false;
    }
    out = static_cast<uint32_t>(val);
    return true;
}

inline uint64_t sat_add(uint64_t a, uint64_t b, uint64_t cap) noexcept {
    if (a >= cap || b >= cap) return cap;
    uint64_t sum = a + b;
    return (sum < a || sum > cap) ? cap : sum;
}

inline uint64_t sat_mul(uint64_t a, uint64_t b, uint64_t cap) noexcept {
    if (a == 0 || b == 0) return 0;
    if (a >= cap || b >= cap) return cap;
    if (a > cap / b) return cap;
    return a * b;
}

inline uint64_t sat_pow(uint64_t base, size_t exp, uint64_t cap) noexcept {
    if (exp == 0) return std::min<uint64_t>(1, cap);
    if (base == 0) return 0;
    if (base == 1) return std::min<uint64_t>(1, cap);
    uint64_t res = 1;
    uint64_t cur = std::min(base, cap);
    size_t e = exp;
    while (e > 0) {
        if (e & 1u) {
            res = sat_mul(res, cur, cap);
            if (res >= cap) return cap;
        }
        e >>= 1u;
        if (e > 0) {
            cur = sat_mul(cur, cur, cap);
        }
    }
    return res;
}

inline Term* strip_annots(Term* t) noexcept {
    while (t && t->is_annotated()) {
        t = t->as_annot()->subterm();
    }
    return t;
}

struct SegEntry {
    uint32_t lo;
    uint32_t hi;
    ReId target;
};

void flatten_transitions(const ReTransitionList& trs, std::vector<SegEntry>& out) {
    out.clear();
    for (const auto& tr : trs) {
        for (const auto& [lo, hi] : tr.chars.intervals()) {
            out.push_back({lo, hi, tr.target});
        }
    }
    std::sort(out.begin(), out.end(), [](const SegEntry& x, const SegEntry& y) {
        return x.lo < y.lo;
    });
}

ReTransitionListPtr merge_target_intervals(
    std::unordered_map<ReId, std::vector<CharSet::Interval>>& by_target) {
    auto res = std::make_shared<ReTransitionList>();
    res->reserve(by_target.size());
    for (auto& [target, ivs] : by_target) {
        if (ivs.empty()) continue;
        CharSet cs = CharSet::from_intervals(std::move(ivs));
        if (!cs.empty()) {
            res->push_back({std::move(cs), target});
        }
    }
    std::sort(res->begin(), res->end(), [](const ReTransition& x, const ReTransition& y) {
        return x.target < y.target;
    });
    return res;
}

struct PairReHash {
    size_t operator()(const std::pair<ReId, ReId>& p) const noexcept {
        return static_cast<size_t>(mix64((static_cast<uint64_t>(p.first) << 32) | p.second));
    }
};

} // namespace

SymbolicDerive::SymbolicDerive() {
    nodes_.reserve(256);

    // Reserve canonical constant IDs 0..3:
    // kReNone = 0
    {
        ReNode n;
        n.kind = ReKind::None;
        n.nullable = false;
        n.hash = compute_node_hash(n);
        (void)intern(std::move(n));
    }
    // kReEps = 1
    {
        ReNode n;
        n.kind = ReKind::Eps;
        n.nullable = true;
        n.hash = compute_node_hash(n);
        (void)intern(std::move(n));
    }
    // kReAllChar = 2
    {
        ReNode n;
        n.kind = ReKind::CharClass;
        n.nullable = false;
        n.chars = CharSet::full();
        n.hash = compute_node_hash(n);
        (void)intern(std::move(n));
    }
    // kReAll = 3  (Star(AllChar))
    {
        ReNode n;
        n.kind = ReKind::Star;
        n.nullable = true;
        n.a = kReAllChar;
        n.hash = compute_node_hash(n);
        (void)intern(std::move(n));
    }
}

ReId SymbolicDerive::intern(ReNode node) {
    node.hash = compute_node_hash(node);
    NodeKey key;
    key.kind = node.kind;
    key.a = node.a;
    key.b = node.b;
    key.lo = node.lo;
    key.hi = node.hi;
    key.chars = node.chars;
    key.kids = node.kids;
    key.hash = node.hash;

    auto it = intern_table_.find(key);
    if (it != intern_table_.end()) {
        return it->second;
    }
    ReId id = static_cast<ReId>(nodes_.size());
    nodes_.push_back(std::move(node));
    intern_table_.emplace(std::move(key), id);
    return id;
}

bool SymbolicDerive::is_comp_of(ReId a, ReId b) const noexcept {
    return (nodes_[a].kind == ReKind::Comp && nodes_[a].a == b) ||
           (nodes_[b].kind == ReKind::Comp && nodes_[b].a == a);
}

ReId SymbolicDerive::mk_char_class(const CharSet& cs) {
    if (cs.empty()) return kReNone;
    if (cs.is_full()) return kReAllChar;
    ReNode n;
    n.kind = ReKind::CharClass;
    n.nullable = false;
    n.chars = cs;
    return intern(std::move(n));
}

ReId SymbolicDerive::mk_char(uint32_t cp) {
    if (!is_valid_codepoint(cp)) return kReNone;
    return mk_char_class(CharSet::singleton(cp));
}

ReId SymbolicDerive::mk_range(uint32_t lo, uint32_t hi) {
    if (lo > hi || lo > kMaxCodePoint) return kReNone;
    if (hi > kMaxCodePoint) hi = kMaxCodePoint;
    return mk_char_class(CharSet::range(lo, hi));
}

ReId SymbolicDerive::mk_string(const UString& s) {
    if (s.empty()) return kReEps;
    ReId acc = mk_char(s[s.size() - 1]);
    for (size_t i = s.size() - 1; i-- > 0;) {
        acc = mk_concat_atom(mk_char(s[i]), acc);
    }
    return acc;
}

ReId SymbolicDerive::mk_concat_atom(ReId a, ReId b) {
    if (a == kReNone || b == kReNone) return kReNone;
    if (a == kReEps) return b;
    if (b == kReEps) return a;
    if (a == kReAll) {
        if (b == kReAll) return kReAll;
        if (nodes_[b].kind == ReKind::Concat && nodes_[b].a == kReAll) return b;
    }
    if (nodes_[a].kind == ReKind::Star) {
        if (b == a) return a;
        if (nodes_[b].kind == ReKind::Concat && nodes_[b].a == a) return b;
    }
    ReNode n;
    n.kind = ReKind::Concat;
    n.nullable = nodes_[a].nullable && nodes_[b].nullable;
    n.a = a;
    n.b = b;
    return intern(std::move(n));
}

ReId SymbolicDerive::mk_concat(ReId a, ReId b) {
    if (a == kReNone || b == kReNone) return kReNone;
    if (a == kReEps) return b;
    if (b == kReEps) return a;
    if (nodes_[a].kind != ReKind::Concat) {
        return mk_concat_atom(a, b);
    }
    std::vector<ReId> spine;
    ReId cur = a;
    while (nodes_[cur].kind == ReKind::Concat) {
        spine.push_back(nodes_[cur].a);
        cur = nodes_[cur].b;
    }
    spine.push_back(cur);
    ReId acc = b;
    for (size_t i = spine.size(); i-- > 0;) {
        acc = mk_concat_atom(spine[i], acc);
    }
    return acc;
}

ReId SymbolicDerive::mk_concat(std::span<const ReId> parts) {
    if (parts.empty()) return kReEps;
    for (ReId p : parts) {
        if (p == kReNone) return kReNone;
    }
    ReId acc = kReEps;
    for (size_t i = parts.size(); i-- > 0;) {
        acc = mk_concat(parts[i], acc);
    }
    return acc;
}

ReId SymbolicDerive::mk_union(ReId a, ReId b) {
    if (a == b) return a;
    if (a == kReNone) return b;
    if (b == kReNone) return a;
    if (a == kReAll || b == kReAll) return kReAll;
    if (is_comp_of(a, b)) return kReAll;
    if (a == kReEps && nodes_[b].nullable) return b;
    if (b == kReEps && nodes_[a].nullable) return a;
    if (nodes_[a].kind == ReKind::CharClass && nodes_[b].kind == ReKind::CharClass) {
        return mk_char_class(nodes_[a].chars.unite(nodes_[b].chars));
    }
    ReId pair[2] = {a, b};
    return mk_union(std::span<const ReId>(pair, 2));
}

ReId SymbolicDerive::mk_union(std::span<const ReId> parts) {
    std::vector<ReId> flat;
    std::vector<ReId> work(parts.rbegin(), parts.rend());
    CharSet merged_cc = CharSet::empty_set();
    bool has_cc = false;

    while (!work.empty()) {
        ReId r = work.back();
        work.pop_back();
        if (r == kReNone) continue;
        if (r == kReAll) return kReAll;
        const ReNode& nd = nodes_[r];
        if (nd.kind == ReKind::Union) {
            for (size_t i = nd.kids.size(); i-- > 0;) {
                work.push_back(nd.kids[i]);
            }
        } else if (nd.kind == ReKind::CharClass) {
            if (!has_cc) {
                merged_cc = nd.chars;
                has_cc = true;
            } else {
                merged_cc = merged_cc.unite(nd.chars);
            }
        } else {
            flat.push_back(r);
        }
    }

    if (has_cc) {
        flat.push_back(mk_char_class(merged_cc));
    }
    if (flat.empty()) return kReNone;

    std::sort(flat.begin(), flat.end());
    flat.erase(std::unique(flat.begin(), flat.end()), flat.end());

    if (flat.size() == 1) return flat[0];

    // Check complement pairs, Comp(Eps) + nullable => All, Eps absorption, Star(x) absorbing x
    bool has_other_nullable = false;
    bool has_comp_eps = false;
    for (ReId r : flat) {
        if (r != kReEps && nodes_[r].nullable) {
            has_other_nullable = true;
        }
        if (nodes_[r].kind == ReKind::Comp) {
            if (nodes_[r].a == kReEps) {
                has_comp_eps = true;
            }
            if (std::binary_search(flat.begin(), flat.end(), nodes_[r].a)) {
                return kReAll;
            }
        }
    }
    if (has_comp_eps) {
        // ~eps accepts all non-empty strings; union with any nullable language is Sigma*.
        for (ReId r : flat) {
            if (nodes_[r].nullable) return kReAll;
        }
    }

    // Collect Star bodies to absorb `x` when `Star(x)` is present
    std::vector<ReId> star_bodies;
    for (ReId r : flat) {
        if (nodes_[r].kind == ReKind::Star) {
            star_bodies.push_back(nodes_[r].a);
        }
    }
    if (!star_bodies.empty()) {
        std::sort(star_bodies.begin(), star_bodies.end());
    }

    std::vector<ReId> filtered;
    filtered.reserve(flat.size());
    for (ReId r : flat) {
        if (r == kReEps && has_other_nullable) continue;
        if (!star_bodies.empty() && std::binary_search(star_bodies.begin(), star_bodies.end(), r)) {
            continue;
        }
        filtered.push_back(r);
    }

    if (filtered.empty()) return kReNone;
    if (filtered.size() == 1) return filtered[0];

    bool any_null = false;
    for (ReId r : filtered) {
        if (nodes_[r].nullable) {
            any_null = true;
            break;
        }
    }

    ReNode n;
    n.kind = ReKind::Union;
    n.nullable = any_null;
    n.kids = std::move(filtered);
    return intern(std::move(n));
}

ReId SymbolicDerive::mk_inter(ReId a, ReId b) {
    if (a == b) return a;
    if (a == kReNone || b == kReNone) return kReNone;
    if (a == kReAll) return b;
    if (b == kReAll) return a;
    if (is_comp_of(a, b)) return kReNone;
    if (a == kReEps) return nodes_[b].nullable ? kReEps : kReNone;
    if (b == kReEps) return nodes_[a].nullable ? kReEps : kReNone;
    if (nodes_[a].kind == ReKind::CharClass && nodes_[b].kind == ReKind::CharClass) {
        return mk_char_class(nodes_[a].chars.intersect(nodes_[b].chars));
    }
    ReId pair[2] = {a, b};
    return mk_inter(std::span<const ReId>(pair, 2));
}

ReId SymbolicDerive::mk_inter(std::span<const ReId> parts) {
    std::vector<ReId> flat;
    std::vector<ReId> work(parts.rbegin(), parts.rend());
    CharSet merged_cc = CharSet::full();
    bool has_cc = false;

    while (!work.empty()) {
        ReId r = work.back();
        work.pop_back();
        if (r == kReAll) continue;
        if (r == kReNone) return kReNone;
        const ReNode& nd = nodes_[r];
        if (nd.kind == ReKind::Inter) {
            for (size_t i = nd.kids.size(); i-- > 0;) {
                work.push_back(nd.kids[i]);
            }
        } else if (nd.kind == ReKind::CharClass) {
            if (!has_cc) {
                merged_cc = nd.chars;
                has_cc = true;
            } else {
                merged_cc = merged_cc.intersect(nd.chars);
            }
            if (merged_cc.empty()) return kReNone;
        } else {
            flat.push_back(r);
        }
    }

    if (has_cc) {
        flat.push_back(mk_char_class(merged_cc));
    }
    if (flat.empty()) return kReAll;

    std::sort(flat.begin(), flat.end());
    flat.erase(std::unique(flat.begin(), flat.end()), flat.end());

    if (flat.size() == 1) return flat[0];

    // If kReEps is present, intersection is Eps iff every other conjunct is nullable, else None.
    if (std::binary_search(flat.begin(), flat.end(), kReEps)) {
        for (ReId r : flat) {
            if (!nodes_[r].nullable) return kReNone;
        }
        return kReEps;
    }

    bool any_other_non_nullable = false;
    for (ReId r : flat) {
        const bool is_comp_eps = (nodes_[r].kind == ReKind::Comp && nodes_[r].a == kReEps);
        if (!is_comp_eps && !nodes_[r].nullable) any_other_non_nullable = true;
        if (nodes_[r].kind == ReKind::Comp &&
            std::binary_search(flat.begin(), flat.end(), nodes_[r].a)) {
            return kReNone;
        }
    }

    // Filter redundant ~eps ONLY when some *other* conjunct is already non-nullable,
    // and drop Star(x) when x is also present (x <= x*).
    std::vector<ReId> filtered;
    filtered.reserve(flat.size());
    for (ReId r : flat) {
        if (any_other_non_nullable && nodes_[r].kind == ReKind::Comp && nodes_[r].a == kReEps) {
            continue;
        }
        if (nodes_[r].kind == ReKind::Star &&
            std::binary_search(flat.begin(), flat.end(), nodes_[r].a)) {
            continue;
        }
        filtered.push_back(r);
    }

    if (filtered.empty()) return kReAll;
    if (filtered.size() == 1) return filtered[0];

    bool all_null = true;
    for (ReId r : filtered) {
        if (!nodes_[r].nullable) {
            all_null = false;
            break;
        }
    }

    ReNode n;
    n.kind = ReKind::Inter;
    n.nullable = all_null;
    n.kids = std::move(filtered);
    return intern(std::move(n));
}

ReId SymbolicDerive::mk_comp(ReId a) {
    if (a == kReNone) return kReAll;
    if (a == kReAll) return kReNone;
    const ReNode& nd = nodes_[a];
    if (nd.kind == ReKind::Comp) return nd.a;
    // Push complement through Union/Inter (De Morgan NNF) so complemented leaves stay canonical.
    if (nd.kind == ReKind::Union) {
        std::vector<ReId> kids = nd.kids; // copy before interning may reallocate nodes_
        std::vector<ReId> comp_kids;
        comp_kids.reserve(kids.size());
        for (ReId c : kids) {
            comp_kids.push_back(mk_comp(c));
        }
        return mk_inter(comp_kids);
    }
    if (nd.kind == ReKind::Inter) {
        std::vector<ReId> kids = nd.kids;
        std::vector<ReId> comp_kids;
        comp_kids.reserve(kids.size());
        for (ReId c : kids) {
            comp_kids.push_back(mk_comp(c));
        }
        return mk_union(comp_kids);
    }
    ReNode n;
    n.kind = ReKind::Comp;
    n.nullable = !nd.nullable;
    n.a = a;
    return intern(std::move(n));
}

ReId SymbolicDerive::mk_diff(ReId a, ReId b) {
    if (a == kReNone || b == kReAll || a == b) return kReNone;
    if (b == kReNone) return a;
    return mk_inter(a, mk_comp(b));
}

ReId SymbolicDerive::mk_star(ReId a) {
    if (a == kReNone || a == kReEps) return kReEps;
    if (a == kReAllChar || a == kReAll) return kReAll;
    const ReNode& nd = nodes_[a];
    if (nd.kind == ReKind::Star) return a;
    if (nd.kind == ReKind::Loop && nd.lo <= 1) {
        return mk_star(nd.a);
    }
    // Strip Eps from Union inside Star: (eps | A)* == A*
    if (nd.kind == ReKind::Union &&
        std::binary_search(nd.kids.begin(), nd.kids.end(), kReEps)) {
        std::vector<ReId> stripped;
        stripped.reserve(nd.kids.size());
        for (ReId c : nd.kids) {
            if (c != kReEps) stripped.push_back(c);
        }
        return mk_star(mk_union(stripped));
    }
    ReNode n;
    n.kind = ReKind::Star;
    n.nullable = true;
    n.a = a;
    return intern(std::move(n));
}

ReId SymbolicDerive::mk_plus(ReId a) {
    if (a == kReNone) return kReNone;
    if (a == kReEps) return kReEps;
    if (a == kReAll) return kReAll;
    if (nodes_[a].nullable) return mk_star(a);
    return mk_concat(a, mk_star(a));
}

ReId SymbolicDerive::mk_opt(ReId a) {
    return mk_union(kReEps, a);
}

ReId SymbolicDerive::mk_loop(ReId a, uint32_t lo, uint32_t hi) {
    if (lo > hi) return kReNone;
    if (hi == 0) return kReEps;
    if (a == kReNone) return lo == 0 ? kReEps : kReNone;
    if (a == kReEps) return kReEps;
    if (a == kReAll) return kReAll;
    if (nodes_[a].kind == ReKind::Star) return a;
    // If a is nullable, L(a)^0 <= L(a)^1 <= ... <= L(a)^hi, so lo collapses to 0.
    if (nodes_[a].nullable) lo = 0;
    if (lo == 1 && hi == 1) return a;
    if (lo == 0 && hi == 1) return mk_opt(a);
    ReNode n;
    n.kind = ReKind::Loop;
    n.nullable = (lo == 0) || nodes_[a].nullable;
    n.a = a;
    n.lo = lo;
    n.hi = hi;
    return intern(std::move(n));
}

// ---------------------------------------------------------------------------
// SMT-LIB Term* <-> ReId conversion (iterative to handle deep trees safely)
// ---------------------------------------------------------------------------

ReId SymbolicDerive::compile(Term* re_term) {
    if (!re_term) return kInvalidRe;
    re_term = strip_annots(re_term);

    auto top_it = term_to_re_.find(re_term);
    if (top_it != term_to_re_.end()) {
        return top_it->second;
    }

    struct Frame {
        Term* term;
        bool expanded;
    };
    std::vector<Frame> stack;
    std::unordered_map<Term*, ReId, TermPtrHash, TermPtrEq> local;
    stack.push_back({re_term, false});

    auto lookup = [&](Term* t) -> ReId {
        if (auto it = term_to_re_.find(t); it != term_to_re_.end()) return it->second;
        if (auto it = local.find(t); it != local.end()) return it->second;
        return kInvalidRe;
    };

    while (!stack.empty()) {
        Frame f = stack.back();
        stack.pop_back();
        Term* t = strip_annots(f.term);
        if (!t) return kInvalidRe;
        if (lookup(t) != kInvalidRe) continue;

        if (!t->is_application()) {
            return kInvalidRe;
        }
        ApplicationTerm* app = t->as_app();
        FunctionSymbol* fs = app->function();
        std::string_view name = fs->name();
        auto params = app->parameters();

        // Leaf regex constructors (no RegLan children)
        if (name == smtlib::RE_NONE || name == smtlib::RE_NOSTR_LEGACY) {
            local[t] = kReNone;
            continue;
        }
        if (name == smtlib::RE_ALL) {
            local[t] = kReAll;
            continue;
        }
        if (name == smtlib::RE_ALLCHAR) {
            local[t] = kReAllChar;
            continue;
        }
        if (name == smtlib::STR_TO_RE || name == smtlib::STR_TO_RE_LEGACY) {
            if (params.size() != 1) return kInvalidRe;
            Term* s = strip_annots(params[0]);
            if (!s || !s->is_constant() || !s->as_const()->is_string()) {
                return kInvalidRe;
            }
            UString us = from_utf8(s->as_const()->raw_string());
            local[t] = mk_string(us);
            continue;
        }
        if (name == smtlib::RE_RANGE) {
            if (params.size() != 2) return kInvalidRe;
            Term* p0 = strip_annots(params[0]);
            Term* p1 = strip_annots(params[1]);
            if (!p0 || !p1 || !p0->is_constant() || !p1->is_constant() ||
                !p0->as_const()->is_string() || !p1->as_const()->is_string()) {
                return kInvalidRe;
            }
            UString u0 = from_utf8(p0->as_const()->raw_string());
            UString u1 = from_utf8(p1->as_const()->raw_string());
            // SMT-LIB 2.6: re.range(s1, s2) is re.none unless |s1| == |s2| == 1 and s1[0] <= s2[0].
            if (u0.size() != 1 || u1.size() != 1 || u0[0] > u1[0]) {
                local[t] = kReNone;
            } else {
                local[t] = mk_range(u0[0], u1[0]);
            }
            continue;
        }

        // Compound regex operators: verify supported name first
        bool is_compound =
            name == smtlib::RE_CONCAT || name == smtlib::RE_UNION ||
            name == smtlib::RE_INTER || name == smtlib::RE_DIFF ||
            name == smtlib::RE_STAR || name == smtlib::RE_PLUS ||
            name == smtlib::RE_OPT || name == smtlib::RE_COMP ||
            name == smtlib::RE_POWER || name == smtlib::RE_LOOP;
        if (!is_compound) {
            return kInvalidRe;
        }

        if (!f.expanded) {
            stack.push_back({t, true});
            for (size_t i = params.size(); i-- > 0;) {
                Term* ch = strip_annots(params[i]);
                if (!ch) return kInvalidRe;
                if (lookup(ch) == kInvalidRe) {
                    stack.push_back({ch, false});
                }
            }
            continue;
        }

        // All children are compiled
        std::vector<ReId> cids;
        cids.reserve(params.size());
        for (Term* p : params) {
            ReId cid = lookup(strip_annots(p));
            if (cid == kInvalidRe) return kInvalidRe;
            cids.push_back(cid);
        }

        ReId built = kInvalidRe;
        if (name == smtlib::RE_CONCAT) {
            built = mk_concat(cids);
        } else if (name == smtlib::RE_UNION) {
            built = mk_union(cids);
        } else if (name == smtlib::RE_INTER) {
            built = mk_inter(cids);
        } else if (name == smtlib::RE_DIFF) {
            if (cids.empty()) return kInvalidRe;
            built = cids[0];
            for (size_t i = 1; i < cids.size(); ++i) {
                built = mk_diff(built, cids[i]);
            }
        } else if (name == smtlib::RE_STAR) {
            if (cids.size() != 1) return kInvalidRe;
            built = mk_star(cids[0]);
        } else if (name == smtlib::RE_PLUS) {
            if (cids.size() != 1) return kInvalidRe;
            built = mk_plus(cids[0]);
        } else if (name == smtlib::RE_OPT) {
            if (cids.size() != 1) return kInvalidRe;
            built = mk_opt(cids[0]);
        } else if (name == smtlib::RE_COMP) {
            if (cids.size() != 1) return kInvalidRe;
            built = mk_comp(cids[0]);
        } else if (name == smtlib::RE_POWER) {
            auto idxs = fs->indices();
            uint32_t n = 0;
            if (cids.size() != 1 || idxs.size() != 1 || !parse_u32(idxs[0], n)) {
                return kInvalidRe;
            }
            built = mk_loop(cids[0], n, n);
        } else if (name == smtlib::RE_LOOP) {
            auto idxs = fs->indices();
            uint32_t n1 = 0, n2 = 0;
            if (cids.size() != 1 || idxs.size() != 2 ||
                !parse_u32(idxs[0], n1) || !parse_u32(idxs[1], n2)) {
                return kInvalidRe;
            }
            built = mk_loop(cids[0], n1, n2);
        }

        if (built == kInvalidRe) return kInvalidRe;
        local[t] = built;
    }

    ReId res = lookup(re_term);
    if (res != kInvalidRe) {
        if (term_to_re_.size() > 131072) {
            term_to_re_.clear();
        }
        for (const auto& [t, rid] : local) {
            term_to_re_[t] = rid;
        }
    }
    return res;
}

Term* SymbolicDerive::to_term(ReId root, Theory& th) {
    if (root >= nodes_.size()) {
        return th.term(smtlib::RE_NONE);
    }

    // Iterative post-order construction
    std::unordered_map<ReId, Term*> built;
    std::vector<std::pair<ReId, bool>> stack;
    stack.push_back({root, false});

    auto mk_str_re = [&](const UString& s) -> Term* {
        Term* lit = th.string_lit(to_utf8(s));
        Term* args[1] = {lit};
        return th.term(smtlib::STR_TO_RE, args);
    };

    auto fold_bin = [&](std::string_view op, const std::vector<Term*>& items) -> Term* {
        Term* acc = items[0];
        for (size_t i = 1; i < items.size(); ++i) {
            Term* args[2] = {acc, items[i]};
            acc = th.term(op, args);
        }
        return acc;
    };

    while (!stack.empty()) {
        auto [r, expanded] = stack.back();
        stack.pop_back();
        if (built.count(r)) continue;

        const ReNode& nd = nodes_[r];
        if (r == kReNone || nd.kind == ReKind::None) {
            built[r] = th.term(smtlib::RE_NONE);
            continue;
        }
        if (r == kReEps || nd.kind == ReKind::Eps) {
            built[r] = mk_str_re(UString{});
            continue;
        }
        if (r == kReAllChar) {
            built[r] = th.term(smtlib::RE_ALLCHAR);
            continue;
        }
        if (r == kReAll) {
            built[r] = th.term(smtlib::RE_ALL);
            continue;
        }
        if (nd.kind == ReKind::CharClass) {
            if (nd.chars.empty()) {
                built[r] = th.term(smtlib::RE_NONE);
            } else if (nd.chars.is_full()) {
                built[r] = th.term(smtlib::RE_ALLCHAR);
            } else {
                std::vector<Term*> parts;
                parts.reserve(nd.chars.intervals().size());
                for (const auto& [lo, hi] : nd.chars.intervals()) {
                    if (lo == hi) {
                        parts.push_back(mk_str_re(UString::from_char(lo)));
                    } else {
                        Term* a = th.string_lit(to_utf8(UString::from_char(lo)));
                        Term* b = th.string_lit(to_utf8(UString::from_char(hi)));
                        Term* args[2] = {a, b};
                        parts.push_back(th.term(smtlib::RE_RANGE, args));
                    }
                }
                built[r] = parts.size() == 1 ? parts[0] : fold_bin(smtlib::RE_UNION, parts);
            }
            continue;
        }

        if (nd.kind == ReKind::Concat) {
            // Flatten entire right-associated spine iteratively & coalesce adjacent singleton chars
            std::vector<ReId> spine;
            ReId cur = r;
            while (nodes_[cur].kind == ReKind::Concat) {
                spine.push_back(nodes_[cur].a);
                cur = nodes_[cur].b;
            }
            spine.push_back(cur);

            if (!expanded) {
                stack.push_back({r, true});
                for (size_t i = spine.size(); i-- > 0;) {
                    ReId c = spine[i];
                    if (nodes_[c].kind == ReKind::CharClass && nodes_[c].chars.is_singleton()) {
                        continue; // coalesced directly below
                    }
                    if (!built.count(c)) {
                        stack.push_back({c, false});
                    }
                }
                continue;
            }

            std::vector<Term*> items;
            UString pending_str;
            auto flush_str = [&]() {
                if (!pending_str.empty()) {
                    items.push_back(mk_str_re(pending_str));
                    pending_str = UString{};
                }
            };
            for (ReId c : spine) {
                if (nodes_[c].kind == ReKind::CharClass && nodes_[c].chars.is_singleton()) {
                    pending_str.push_back(*nodes_[c].chars.min_char());
                } else {
                    flush_str();
                    items.push_back(built.at(c));
                }
            }
            flush_str();
            built[r] = items.empty() ? mk_str_re(UString{})
                                     : (items.size() == 1 ? items[0] : fold_bin(smtlib::RE_CONCAT, items));
            continue;
        }

        if (!expanded) {
            stack.push_back({r, true});
            if (nd.kind == ReKind::Union || nd.kind == ReKind::Inter) {
                for (size_t i = nd.kids.size(); i-- > 0;) {
                    if (!built.count(nd.kids[i])) stack.push_back({nd.kids[i], false});
                }
            } else {
                if (!built.count(nd.a)) stack.push_back({nd.a, false});
            }
            continue;
        }

        switch (nd.kind) {
            case ReKind::Union: {
                std::vector<Term*> items;
                items.reserve(nd.kids.size());
                for (ReId c : nd.kids) items.push_back(built.at(c));
                built[r] = fold_bin(smtlib::RE_UNION, items);
                break;
            }
            case ReKind::Inter: {
                std::vector<Term*> items;
                items.reserve(nd.kids.size());
                for (ReId c : nd.kids) items.push_back(built.at(c));
                built[r] = fold_bin(smtlib::RE_INTER, items);
                break;
            }
            case ReKind::Comp: {
                Term* args[1] = {built.at(nd.a)};
                built[r] = th.term(smtlib::RE_COMP, args);
                break;
            }
            case ReKind::Star: {
                if (nd.a == kReAllChar) {
                    built[r] = th.term(smtlib::RE_ALL);
                } else {
                    Term* args[1] = {built.at(nd.a)};
                    built[r] = th.term(smtlib::RE_STAR, args);
                }
                break;
            }
            case ReKind::Loop: {
                Term* args[1] = {built.at(nd.a)};
                if (nd.lo == nd.hi) {
                    std::string s = std::to_string(nd.lo);
                    std::string_view idx[1] = {s};
                    built[r] = th.term(smtlib::RE_POWER, idx, th.get_reglan_sort(), args);
                } else {
                    std::string s1 = std::to_string(nd.lo);
                    std::string s2 = std::to_string(nd.hi);
                    std::string_view idx[2] = {s1, s2};
                    built[r] = th.term(smtlib::RE_LOOP, idx, th.get_reglan_sort(), args);
                }
                break;
            }
            default:
                built[r] = th.term(smtlib::RE_NONE);
                break;
        }
    }

    return built.at(root);
}

std::optional<UString> SymbolicDerive::as_singleton_string(ReId r) const {
    if (r >= nodes_.size()) return std::nullopt;
    if (r == kReEps) return UString{};
    UString out;
    ReId cur = r;
    while (true) {
        const ReNode& nd = nodes_[cur];
        if (nd.kind == ReKind::Eps) {
            return out;
        }
        if (nd.kind == ReKind::CharClass) {
            if (!nd.chars.is_singleton()) return std::nullopt;
            out.push_back(*nd.chars.min_char());
            return out;
        }
        if (nd.kind == ReKind::Concat) {
            const ReNode& hd = nodes_[nd.a];
            if (hd.kind != ReKind::CharClass || !hd.chars.is_singleton()) {
                return std::nullopt;
            }
            out.push_back(*hd.chars.min_char());
            cur = nd.b;
            continue;
        }
        return std::nullopt;
    }
}

// ---------------------------------------------------------------------------
// Symbolic Derivatives (complete disjoint minterm transition partitions)
// ---------------------------------------------------------------------------

ReTransitionListPtr SymbolicDerive::map_concat_tail(const ReTransitionList& src, ReId tail) {
    if (tail == kReEps) {
        return std::make_shared<ReTransitionList>(src);
    }
    std::unordered_map<ReId, std::vector<CharSet::Interval>> by_target;
    for (const auto& tr : src) {
        ReId nt = mk_concat(tr.target, tail);
        auto& dst = by_target[nt];
        const auto& ivs = tr.chars.intervals();
        dst.insert(dst.end(), ivs.begin(), ivs.end());
    }
    return merge_target_intervals(by_target);
}

ReTransitionListPtr SymbolicDerive::combine_transitions(
    const ReTransitionList& t1, const ReTransitionList& t2, bool is_union) {
    std::vector<SegEntry> s1, s2;
    flatten_transitions(t1, s1);
    flatten_transitions(t2, s2);

    std::unordered_map<std::pair<ReId, ReId>, ReId, PairReHash> op_memo;
    std::unordered_map<ReId, std::vector<CharSet::Interval>> by_target;

    size_t i = 0, j = 0;
    while (i < s1.size() && j < s2.size()) {
        uint32_t lo = std::max(s1[i].lo, s2[j].lo);
        uint32_t hi = std::min(s1[i].hi, s2[j].hi);
        if (lo <= hi) {
            ReId r1 = s1[i].target;
            ReId r2 = s2[j].target;
            if (r1 > r2) std::swap(r1, r2);
            ReId comb;
            if (is_union) {
                if (r1 == kReAll || r2 == kReAll) comb = kReAll;
                else if (r1 == kReNone) comb = r2;
                else if (r2 == kReNone) comb = r1;
                else if (r1 == r2) comb = r1;
                else {
                    auto key = std::make_pair(r1, r2);
                    auto it = op_memo.find(key);
                    if (it != op_memo.end()) {
                        comb = it->second;
                    } else {
                        comb = mk_union(r1, r2);
                        op_memo.emplace(key, comb);
                    }
                }
            } else {
                if (r1 == kReNone || r2 == kReNone) comb = kReNone;
                else if (r1 == kReAll) comb = r2;
                else if (r2 == kReAll) comb = r1;
                else if (r1 == r2) comb = r1;
                else {
                    auto key = std::make_pair(r1, r2);
                    auto it = op_memo.find(key);
                    if (it != op_memo.end()) {
                        comb = it->second;
                    } else {
                        comb = mk_inter(r1, r2);
                        op_memo.emplace(key, comb);
                    }
                }
            }
            by_target[comb].push_back({lo, hi});
        }
        if (s1[i].hi == hi) ++i;
        if (s2[j].hi == hi) ++j;
    }

    return merge_target_intervals(by_target);
}

ReTransitionListPtr SymbolicDerive::compute_transitions(ReId r) {
    if (auto it = trans_cache_.find(r); it != trans_cache_.end()) {
        return it->second;
    }

    // Copy node fields by value so subsequent intern() calls cannot invalidate references!
    const ReKind kind = nodes_[r].kind;
    const ReId child_a = nodes_[r].a;
    const uint32_t loop_lo = nodes_[r].lo;
    const uint32_t loop_hi = nodes_[r].hi;

    ReTransitionListPtr result;
    switch (kind) {
        case ReKind::None:
        case ReKind::Eps: {
            auto v = std::make_shared<ReTransitionList>();
            v->push_back({CharSet::full(), kReNone});
            result = std::move(v);
            break;
        }
        case ReKind::CharClass: {
            CharSet cs = nodes_[r].chars;
            auto v = std::make_shared<ReTransitionList>();
            if (cs.is_full()) {
                v->push_back({CharSet::full(), kReEps});
            } else {
                CharSet comp = cs.complement();
                v->push_back({std::move(comp), kReNone});
                v->push_back({std::move(cs), kReEps});
            }
            result = std::move(v);
            break;
        }
        case ReKind::Concat: {
            // Iteratively walk right spine while head is nullable to avoid deep recursion.
            ReId cur = r;
            ReTransitionListPtr acc;
            while (true) {
                if (nodes_[cur].kind != ReKind::Concat) {
                    ReTransitionListPtr tail_tr = compute_transitions(cur);
                    acc = acc ? combine_transitions(*acc, *tail_tr, /*is_union=*/true) : tail_tr;
                    break;
                }
                ReId hd = nodes_[cur].a;
                ReId tl = nodes_[cur].b;
                ReTransitionListPtr hd_tr = compute_transitions(hd);
                ReTransitionListPtr hd_tl = map_concat_tail(*hd_tr, tl);
                acc = acc ? combine_transitions(*acc, *hd_tl, /*is_union=*/true) : hd_tl;
                if (!nodes_[hd].nullable) {
                    break;
                }
                cur = tl;
            }
            result = std::move(acc);
            break;
        }
        case ReKind::Union: {
            std::vector<ReId> kids = nodes_[r].kids;
            ReTransitionListPtr acc = compute_transitions(kids[0]);
            for (size_t i = 1; i < kids.size(); ++i) {
                ReTransitionListPtr next = compute_transitions(kids[i]);
                acc = combine_transitions(*acc, *next, /*is_union=*/true);
            }
            result = std::move(acc);
            break;
        }
        case ReKind::Inter: {
            std::vector<ReId> kids = nodes_[r].kids;
            ReTransitionListPtr acc = compute_transitions(kids[0]);
            for (size_t i = 1; i < kids.size(); ++i) {
                ReTransitionListPtr next = compute_transitions(kids[i]);
                acc = combine_transitions(*acc, *next, /*is_union=*/false);
            }
            result = std::move(acc);
            break;
        }
        case ReKind::Comp: {
            ReTransitionListPtr sub = compute_transitions(child_a);
            std::unordered_map<ReId, std::vector<CharSet::Interval>> by_target;
            for (const auto& tr : *sub) {
                ReId ct = mk_comp(tr.target);
                auto& dst = by_target[ct];
                const auto& ivs = tr.chars.intervals();
                dst.insert(dst.end(), ivs.begin(), ivs.end());
            }
            result = merge_target_intervals(by_target);
            break;
        }
        case ReKind::Star: {
            if (r == kReAll) {
                auto v = std::make_shared<ReTransitionList>();
                v->push_back({CharSet::full(), kReAll});
                result = std::move(v);
            } else {
                ReTransitionListPtr sub = compute_transitions(child_a);
                result = map_concat_tail(*sub, r);
            }
            break;
        }
        case ReKind::Loop: {
            if (loop_hi == 0 || loop_hi < loop_lo) {
                auto v = std::make_shared<ReTransitionList>();
                v->push_back({CharSet::full(), kReNone});
                result = std::move(v);
            } else {
                ReId tail = mk_loop(child_a, loop_lo > 0 ? loop_lo - 1 : 0, loop_hi - 1);
                ReTransitionListPtr sub = compute_transitions(child_a);
                result = map_concat_tail(*sub, tail);
            }
            break;
        }
    }

    trans_cache_.emplace(r, result);
    return result;
}

ReTransitionListPtr SymbolicDerive::transitions_shared(ReId r) {
    if (r >= nodes_.size()) {
        auto v = std::make_shared<ReTransitionList>();
        v->push_back({CharSet::full(), kReNone});
        return v;
    }
    if (trans_depth_ == 0 && trans_cache_.size() > kDefaultMaxTransCache) {
        trans_cache_.clear();
    }
    if (auto it = trans_cache_.find(r); it != trans_cache_.end()) {
        return it->second;
    }
    ++trans_depth_;
    ReTransitionListPtr res = compute_transitions(r);
    --trans_depth_;
    return res;
}

ReTransitionList SymbolicDerive::transitions(ReId r) {
    return *transitions_shared(r);
}

ReId SymbolicDerive::derive_char(ReId r, uint32_t cp) {
    if (r >= nodes_.size() || !is_valid_codepoint(cp)) return kReNone;
    if (r == kReNone || r == kReEps) return kReNone;
    if (r == kReAll) return kReAll;
    if (r == kReAllChar) return kReEps;
    ReTransitionListPtr trs = transitions_shared(r);
    for (const auto& tr : *trs) {
        if (tr.chars.contains(cp)) {
            return tr.target;
        }
    }
    return kReNone;
}

ReId SymbolicDerive::derive_word(ReId r, const UString& w) {
    ReId cur = r;
    for (uint32_t cp : w) {
        if (cur == kReNone || cur == kReAll) return cur;
        cur = derive_char(cur, cp);
    }
    return cur;
}

bool SymbolicDerive::matches(const UString& s, ReId r) {
    ReId cur = derive_word(r, s);
    return is_nullable(cur);
}

std::optional<bool> SymbolicDerive::matches(const UString& s, Term* re_term) {
    ReId r = compile(re_term);
    if (r == kInvalidRe) return std::nullopt;
    return matches(s, r);
}

// ---------------------------------------------------------------------------
// Emptiness, Inclusion, Bisimulation Equivalence
// ---------------------------------------------------------------------------

std::optional<bool> SymbolicDerive::is_empty(ReId r, uint32_t state_budget) {
    if (r >= nodes_.size() || r == kReNone) return true;
    if (nodes_[r].nullable) return false;
    if (r == kReAll || r == kReAllChar || nodes_[r].kind == ReKind::CharClass) return false;

    if (auto it = empty_cache_.find(r); it != empty_cache_.end()) {
        return it->second;
    }

    // Progress-biased DFS over derivative states:
    // Popping transitions with the SMALLEST CharSet first (e.g., singleton advancing letters
    // before broad wildcard/complement self-loops) dives directly to an accepting witness in
    // O(|R1| + |R2|) steps on large intersected pattern regexes (avoiding 2^n BFS interleaving
    // blowup), while exploring the exact same full reachable set when L(r) is empty.
    std::unordered_set<ReId> visited;
    std::vector<ReId> stack;
    visited.insert(r);
    stack.push_back(r);

    auto record = [&](ReId id, bool val) {
        if (empty_cache_.size() > kDefaultMaxEmptyCache) {
            empty_cache_.clear();
        }
        empty_cache_[id] = val;
    };

    std::vector<std::pair<uint64_t, ReId>> next_cands;
    while (!stack.empty()) {
        ReId cur = stack.back();
        stack.pop_back();
        if (visited.size() > state_budget) {
            return std::nullopt;
        }
        ReTransitionListPtr trs = transitions_shared(cur);
        next_cands.clear();
        for (const auto& tr : *trs) {
            ReId nxt = tr.target;
            if (nxt == kReNone || nxt == cur) continue;
            if (nodes_[nxt].nullable || nxt == kReAll || nxt == kReAllChar) {
                record(r, false);
                return false;
            }
            if (auto it = empty_cache_.find(nxt); it != empty_cache_.end()) {
                if (!it->second) {
                    record(r, false);
                    return false;
                }
                continue; // proven empty dead state
            }
            if (!visited.count(nxt)) {
                next_cands.push_back({tr.chars.size(), nxt});
            }
        }
        // Sort descending by CharSet size so the smallest (most selective/advancing)
        // transition sits on top of the LIFO stack and is explored first.
        std::sort(next_cands.begin(), next_cands.end(),
                  [](const auto& a, const auto& b) { return a.first > b.first; });
        for (const auto& [/*sz*/ _, nxt] : next_cands) {
            if (visited.insert(nxt).second) {
                stack.push_back(nxt);
            }
        }
    }

    // Every reachable state from r is empty!
    for (ReId s : visited) {
        record(s, true);
    }
    return true;
}

std::optional<bool> SymbolicDerive::check_inclusion(ReId r1, ReId r2, uint32_t state_budget) {
    if (r1 >= nodes_.size() || r2 >= nodes_.size()) return std::nullopt;
    if (r1 == r2 || r1 == kReNone || r2 == kReAll) return true;
    if (nodes_[r1].nullable && !nodes_[r2].nullable) return false;
    if (r2 == kReNone) return is_empty(r1, state_budget);
    if (r1 == kReEps) return nodes_[r2].nullable;
    if (nodes_[r1].kind == ReKind::CharClass && nodes_[r2].kind == ReKind::CharClass) {
        return nodes_[r1].chars.is_subset_of(nodes_[r2].chars);
    }

    // Product BFS over pairs (p, q) testing whether L(p) <= L(q).
    // Decomposes Union on LHS and Inter on RHS for Antimirov-style pruning.
    std::unordered_set<std::pair<ReId, ReId>, PairReHash> visited;
    std::deque<std::pair<ReId, ReId>> queue;

    auto enqueue = [&](ReId p, ReId q) -> bool {
        // Returns false immediately if a counterexample is found!
        std::vector<std::pair<ReId, ReId>> work;
        work.push_back({p, q});
        while (!work.empty()) {
            auto [a, b] = work.back();
            work.pop_back();
            if (a == b || a == kReNone || b == kReAll) continue;
            if (nodes_[a].nullable && !nodes_[b].nullable) return false;
            if (nodes_[a].kind == ReKind::Union) {
                for (ReId ak : nodes_[a].kids) work.push_back({ak, b});
                continue;
            }
            if (nodes_[b].kind == ReKind::Inter) {
                for (ReId bk : nodes_[b].kids) work.push_back({a, bk});
                continue;
            }
            if (visited.insert({a, b}).second) {
                queue.push_back({a, b});
            }
        }
        return true;
    };

    if (!enqueue(r1, r2)) return false;

    std::vector<SegEntry> s1, s2;
    while (!queue.empty()) {
        if (visited.size() > state_budget) {
            return std::nullopt;
        }
        auto [p, q] = queue.front();
        queue.pop_front();

        ReTransitionListPtr tp = transitions_shared(p);
        ReTransitionListPtr tq = transitions_shared(q);
        flatten_transitions(*tp, s1);
        flatten_transitions(*tq, s2);

        size_t i = 0, j = 0;
        while (i < s1.size() && j < s2.size()) {
            uint32_t lo = std::max(s1[i].lo, s2[j].lo);
            uint32_t hi = std::min(s1[i].hi, s2[j].hi);
            if (lo <= hi) {
                if (!enqueue(s1[i].target, s2[j].target)) {
                    return false;
                }
            }
            if (s1[i].hi == hi) ++i;
            if (s2[j].hi == hi) ++j;
        }
    }
    return true;
}

std::optional<bool> SymbolicDerive::check_equiv(ReId r1, ReId r2, uint32_t state_budget) {
    if (r1 >= nodes_.size() || r2 >= nodes_.size()) return std::nullopt;
    if (r1 == r2) return true;
    if (nodes_[r1].nullable != nodes_[r2].nullable) return false;

    // Hopcroft-Karp union-find bisimulation (Z3 seq_regex_bisim style).
    std::unordered_map<ReId, uint32_t> id_map;
    std::vector<uint32_t> uf_parent;
    auto get_uf = [&](ReId r) -> uint32_t {
        auto [it, ins] = id_map.emplace(r, static_cast<uint32_t>(uf_parent.size()));
        if (ins) uf_parent.push_back(it->second);
        return it->second;
    };
    auto find_uf = [&](uint32_t x) -> uint32_t {
        uint32_t root = x;
        while (uf_parent[root] != root) root = uf_parent[root];
        while (uf_parent[x] != root) {
            uint32_t nxt = uf_parent[x];
            uf_parent[x] = root;
            x = nxt;
        }
        return root;
    };

    std::deque<std::pair<ReId, ReId>> work;
    auto merge_pair = [&](ReId a, ReId b) -> bool {
        if (a == b) return true;
        if (nodes_[a].nullable != nodes_[b].nullable) return false;
        uint32_t ra = find_uf(get_uf(a));
        uint32_t rb = find_uf(get_uf(b));
        if (ra != rb) {
            uf_parent[ra] = rb;
            work.push_back({a, b});
        }
        return true;
    };

    if (!merge_pair(r1, r2)) return false;

    uint32_t steps = 0;
    std::vector<SegEntry> s1, s2;
    while (!work.empty()) {
        if (++steps > state_budget) return std::nullopt;
        auto [p, q] = work.front();
        work.pop_front();

        ReTransitionListPtr tp = transitions_shared(p);
        ReTransitionListPtr tq = transitions_shared(q);
        flatten_transitions(*tp, s1);
        flatten_transitions(*tq, s2);

        size_t i = 0, j = 0;
        while (i < s1.size() && j < s2.size()) {
            uint32_t lo = std::max(s1[i].lo, s2[j].lo);
            uint32_t hi = std::min(s1[i].hi, s2[j].hi);
            if (lo <= hi) {
                if (!merge_pair(s1[i].target, s2[j].target)) {
                    return false;
                }
            }
            if (s1[i].hi == hi) ++i;
            if (s2[j].hi == hi) ++j;
        }
    }
    return true;
}

std::optional<bool> SymbolicDerive::check_equiv(Term* r1, Term* r2, uint32_t state_budget) {
    ReId id1 = compile(r1);
    ReId id2 = compile(r2);
    if (id1 == kInvalidRe || id2 == kInvalidRe) return std::nullopt;
    if (id1 == id2) return true;
    if (id1 == kReNone) return is_empty(id2, state_budget);
    if (id2 == kReNone) return is_empty(id1, state_budget);
    return check_equiv(id1, id2, state_budget);
}
// ---------------------------------------------------------------------------

uint32_t SymbolicDerive::pick_nice_char(const CharSet& cs) {
    // Prefer readable ASCII characters so SAT models are clean and easy to inspect.
    static constexpr std::pair<uint32_t, uint32_t> kPreferred[] = {
        {'a', 'z'},
        {'A', 'Z'},
        {'0', '9'},
        {' ', '~'},
    };
    for (const auto& [plo, phi] : kPreferred) {
        CharSet sub = cs.intersect(CharSet::range(plo, phi));
        if (!sub.empty()) {
            return *sub.min_char();
        }
    }
    return cs.min_char().value_or(0u);
}

void SymbolicDerive::collect_candidate_chars(const CharSet& cs, size_t limit,
                                             std::vector<uint32_t>& out) {
    out.clear();
    if (cs.empty() || limit == 0) return;

    std::unordered_set<uint32_t> seen;
    auto add_from_range = [&](uint32_t lo, uint32_t hi) {
        if (out.size() >= limit) return;
        CharSet sub = cs.intersect(CharSet::range(lo, hi));
        for (const auto& [a, b] : sub.intervals()) {
            for (uint32_t c = a; c <= b; ++c) {
                if (seen.insert(c).second) {
                    out.push_back(c);
                    if (out.size() >= limit) return;
                }
                if (c == b) break; // avoid uint32 overflow
            }
        }
    };

    add_from_range('a', 'z');
    add_from_range('A', 'Z');
    add_from_range('0', '9');
    add_from_range(' ', '~');
    if (out.size() < limit) {
        for (const auto& [a, b] : cs.intervals()) {
            for (uint32_t c = a; c <= b; ++c) {
                if (seen.insert(c).second) {
                    out.push_back(c);
                    if (out.size() >= limit) return;
                }
                if (c == b) break;
            }
        }
    }
}

std::optional<uint64_t> SymbolicDerive::count_strings_of_len(
    ReId r, size_t len, uint64_t cap, uint32_t state_budget) {
    if (r >= nodes_.size() || r == kReNone) return 0u;
    if (cap == 0) return 0u;
    if (len == 0) return nodes_[r].nullable ? 1u : 0u;

    // Fast paths for huge lengths on uniform languages
    if (r == kReAll) {
        return sat_pow(kAlphabetSize, len, cap);
    }
    if (nodes_[r].kind == ReKind::Star && nodes_[nodes_[r].a].kind == ReKind::CharClass) {
        return sat_pow(nodes_[nodes_[r].a].chars.size(), len, cap);
    }
    if (nodes_[r].kind == ReKind::CharClass) {
        return len == 1 ? std::min<uint64_t>(nodes_[r].chars.size(), cap) : 0u;
    }

    if (len > 2048) {
        return std::nullopt;
    }

    std::unordered_map<ReId, uint64_t> cur, next;
    cur[r] = 1u;
    uint32_t visits = 1;

    for (size_t step = 0; step < len; ++step) {
        next.clear();
        for (const auto& [q, ways] : cur) {
            if (++visits > state_budget * 4u) return std::nullopt;
            ReTransitionListPtr trs = transitions_shared(q);
            for (const auto& tr : *trs) {
                if (tr.target == kReNone) continue;
                uint64_t add_w = sat_mul(ways, tr.chars.size(), cap);
                auto& dst = next[tr.target];
                dst = sat_add(dst, add_w, cap);
            }
        }
        if (next.empty()) return 0u;
        cur.swap(next);
    }

    uint64_t total = 0;
    for (const auto& [q, ways] : cur) {
        if (nodes_[q].nullable) {
            total = sat_add(total, ways, cap);
            if (total >= cap) return cap;
        }
    }
    return total;
}

std::optional<std::vector<UString>> SymbolicDerive::enumerate_strings_of_len(
    ReId r, size_t len, size_t max_count, uint32_t state_budget) {
    auto cnt = count_strings_of_len(r, len, static_cast<uint64_t>(max_count) + 1u, state_budget);
    if (!cnt.has_value() || *cnt > max_count) {
        return std::nullopt;
    }
    std::vector<UString> result;
    if (*cnt == 0) return result;

    std::unordered_set<UString> seen;
    result.reserve(static_cast<size_t>(*cnt));
    while (result.size() < *cnt) {
        WitnessResult w = find_witness_exact_len(r, len, seen, state_budget);
        if (!w.found()) return std::nullopt;
        seen.insert(w.witness);
        result.push_back(std::move(w.witness));
    }
    return result;
}

WitnessResult SymbolicDerive::find_uniform_witness(
    const CharSet& cs, size_t len, const std::unordered_set<UString>& forbidden) {
    if (len == 0) {
        UString emp;
        if (forbidden.count(emp)) return {WitnessResult::Status::NoWitness, {}};
        return {WitnessResult::Status::Found, emp};
    }
    if (cs.empty()) return {WitnessResult::Status::NoWitness, {}};

    size_t need = forbidden.size() + 1;
    std::vector<uint32_t> chars;
    collect_candidate_chars(cs, need, chars);
    if (chars.empty()) return {WitnessResult::Status::NoWitness, {}};

    UString buf(std::vector<uint32_t>(len, chars[0]));
    if (!forbidden.count(buf)) {
        return {WitnessResult::Status::Found, std::move(buf)};
    }
    if (chars.size() == 1) {
        // Unique string of length `len` over singleton `cs` is forbidden!
        return {WitnessResult::Status::NoWitness, {}};
    }

    // Increment digits from right to left in base `chars.size()` (at most `forbidden.size() + 1` steps).
    size_t base = chars.size();
    std::vector<size_t> digits(len, 0);
    for (size_t attempt = 0; attempt < need; ++attempt) {
        // Increment counter
        size_t pos = len;
        bool carry = true;
        while (pos > 0 && carry) {
            --pos;
            ++digits[pos];
            if (digits[pos] < base) {
                buf.codepoints_mut()[pos] = chars[digits[pos]];
                carry = false;
            } else {
                digits[pos] = 0;
                buf.codepoints_mut()[pos] = chars[0];
            }
        }
        if (carry) {
            // Exhausted all base^len strings (since base == cs.size() whenever base < need)
            return {WitnessResult::Status::NoWitness, {}};
        }
        if (!forbidden.count(buf)) {
            return {WitnessResult::Status::Found, std::move(buf)};
        }
    }
    return {WitnessResult::Status::NoWitness, {}};
}

WitnessResult SymbolicDerive::search_layers_for_witness(
    const std::vector<std::vector<ReId>>& layers,
    const std::unordered_set<UString>& forbidden) {
    size_t len = layers.size() - 1;
    if (len == 0) {
        if (!layers[0].empty() && nodes_[layers[0][0]].nullable) {
            UString emp;
            if (!forbidden.count(emp)) {
                return {WitnessResult::Status::Found, emp};
            }
        }
        return {WitnessResult::Status::NoWitness, {}};
    }

    // Backward reachability pruning: compute dead-end-free set `can_accept[step]` for step = len..0.
    std::vector<std::unordered_set<ReId>> can_accept(len + 1);
    for (ReId q : layers[len]) {
        if (nodes_[q].nullable) {
            can_accept[len].insert(q);
        }
    }
    if (can_accept[len].empty()) {
        return {WitnessResult::Status::NoWitness, {}};
    }

    for (size_t step = len; step-- > 0;) {
        for (ReId q : layers[step]) {
            ReTransitionListPtr trs = transitions_shared(q);
            for (const auto& tr : *trs) {
                if (tr.target != kReNone && can_accept[step + 1].count(tr.target)) {
                    can_accept[step].insert(q);
                    break;
                }
            }
        }
        if (can_accept[step].empty()) {
            return {WitnessResult::Status::NoWitness, {}};
        }
    }

    ReId start = layers[0][0];
    if (!can_accept[0].count(start)) {
        return {WitnessResult::Status::NoWitness, {}};
    }

    // Fast greedy path when no strings are forbidden (O(len), zero backtracking)
    if (forbidden.empty()) {
        std::vector<uint32_t> cps;
        cps.reserve(len);
        ReId cur = start;
        for (size_t step = 0; step < len; ++step) {
            ReTransitionListPtr trs = transitions_shared(cur);
            bool moved = false;
            for (const auto& tr : *trs) {
                if (tr.target != kReNone && can_accept[step + 1].count(tr.target)) {
                    cps.push_back(pick_nice_char(tr.chars));
                    cur = tr.target;
                    moved = true;
                    break;
                }
            }
            if (!moved) return {WitnessResult::Status::NoWitness, {}};
        }
        return {WitnessResult::Status::Found, UString(std::move(cps))};
    }

    // Dead-end-free DFS avoiding `forbidden`.
    // Every edge in the pruned DAG leads to at least one valid string of length `len`,
    // so visiting at most `forbidden.size() + 1` leaves is guaranteed to find a witness if one exists!
    const size_t char_limit = forbidden.size() + 1;
    std::vector<uint32_t> cps;
    cps.reserve(len);

    struct DfsFrame {
        ReId state;
        ReTransitionListPtr trs;
        size_t tr_idx = 0;
        std::vector<uint32_t> chars;
        size_t char_idx = 0;
    };

    std::vector<DfsFrame> stack;
    stack.push_back({start, transitions_shared(start), 0, {}, 0});

    while (!stack.empty()) {
        size_t step = stack.size() - 1;
        DfsFrame& fr = stack.back();

        if (fr.char_idx < fr.chars.size()) {
            uint32_t cp = fr.chars[fr.char_idx++];
            ReId nxt = (*fr.trs)[fr.tr_idx - 1].target;
            cps.push_back(cp);
            if (step + 1 == len) {
                UString cand(cps);
                if (!forbidden.count(cand)) {
                    return {WitnessResult::Status::Found, std::move(cand)};
                }
                cps.pop_back();
            } else {
                stack.push_back({nxt, transitions_shared(nxt), 0, {}, 0});
            }
            continue;
        }

        // Advance to next valid transition in pruned DAG
        bool found_tr = false;
        while (fr.tr_idx < fr.trs->size()) {
            const auto& tr = (*fr.trs)[fr.tr_idx++];
            if (tr.target != kReNone && can_accept[step + 1].count(tr.target)) {
                collect_candidate_chars(tr.chars, char_limit, fr.chars);
                fr.char_idx = 0;
                if (!fr.chars.empty()) {
                    found_tr = true;
                    break;
                }
            }
        }
        if (!found_tr) {
            stack.pop_back();
            if (!cps.empty()) cps.pop_back();
        }
    }

    return {WitnessResult::Status::NoWitness, {}};
}

WitnessResult SymbolicDerive::find_witness_exact_len(
    ReId r, size_t len, const std::unordered_set<UString>& forbidden, uint32_t state_budget) {
    if (r >= nodes_.size() || r == kReNone) {
        return {WitnessResult::Status::NoWitness, {}};
    }
    if (len == 0) {
        if (!nodes_[r].nullable) return {WitnessResult::Status::NoWitness, {}};
        UString emp;
        if (forbidden.count(emp)) return {WitnessResult::Status::NoWitness, {}};
        return {WitnessResult::Status::Found, emp};
    }

    // Fast paths for arbitrary large lengths on Sigma* or CharClass*
    if (r == kReAll) {
        return find_uniform_witness(CharSet::full(), len, forbidden);
    }
    if (nodes_[r].kind == ReKind::Star && nodes_[nodes_[r].a].kind == ReKind::CharClass) {
        return find_uniform_witness(nodes_[nodes_[r].a].chars, len, forbidden);
    }
    if (nodes_[r].kind == ReKind::CharClass) {
        if (len != 1) return {WitnessResult::Status::NoWitness, {}};
        return find_uniform_witness(nodes_[r].chars, 1, forbidden);
    }

    // Forward layered reachability DP: layers[0..len]
    std::vector<std::vector<ReId>> layers(len + 1);
    layers[0].push_back(r);
    size_t total_layer_states = 1;
    const size_t max_visits = static_cast<size_t>(state_budget) * 8u;

    for (size_t step = 0; step < len; ++step) {
        std::unordered_set<ReId> seen;
        for (ReId q : layers[step]) {
            ReTransitionListPtr trs = transitions_shared(q);
            for (const auto& tr : *trs) {
                if (tr.target == kReNone) continue;
                if (seen.insert(tr.target).second) {
                    layers[step + 1].push_back(tr.target);
                    if (++total_layer_states > max_visits) {
                        return {WitnessResult::Status::Unknown, {}};
                    }
                }
            }
        }
        if (layers[step + 1].empty()) {
            return {WitnessResult::Status::NoWitness, {}};
        }
    }

    return search_layers_for_witness(layers, forbidden);
}

WitnessResult SymbolicDerive::find_witness(
    ReId r,
    std::optional<size_t> exact_len,
    const std::unordered_set<UString>& forbidden,
    uint32_t state_budget) {
    if (r >= nodes_.size() || r == kReNone) {
        return {WitnessResult::Status::NoWitness, {}};
    }

    if (exact_len.has_value()) {
        return find_witness_exact_len(r, *exact_len, forbidden, state_budget);
    }

    // Arbitrary shortest witness:
    if (forbidden.empty()) {
        // Fast standard BFS over derivative states
        if (nodes_[r].nullable) {
            return {WitnessResult::Status::Found, UString{}};
        }
        std::unordered_set<ReId> visited;
        std::unordered_map<ReId, std::pair<ReId, uint32_t>> parent;
        std::deque<ReId> queue;
        visited.insert(r);
        queue.push_back(r);

        while (!queue.empty()) {
            if (visited.size() > state_budget) {
                return {WitnessResult::Status::Unknown, {}};
            }
            ReId cur = queue.front();
            queue.pop_front();
            ReTransitionListPtr trs = transitions_shared(cur);
            for (const auto& tr : *trs) {
                ReId nxt = tr.target;
                if (nxt == kReNone) continue;
                if (visited.insert(nxt).second) {
                    uint32_t ch = pick_nice_char(tr.chars);
                    parent.emplace(nxt, std::make_pair(cur, ch));
                    if (nodes_[nxt].nullable) {
                        std::vector<uint32_t> rev;
                        ReId s = nxt;
                        while (s != r) {
                            auto [p, c] = parent.at(s);
                            rev.push_back(c);
                            s = p;
                        }
                        std::reverse(rev.begin(), rev.end());
                        return {WitnessResult::Status::Found, UString(std::move(rev))};
                    }
                    queue.push_back(nxt);
                }
            }
        }
        return {WitnessResult::Status::NoWitness, {}};
    }

    // Shortest witness avoiding `forbidden`: iterative-length BFS + pruned-DAG search.
    auto emp_check = is_empty(r, state_budget);
    if (emp_check == true) return {WitnessResult::Status::NoWitness, {}};
    if (!emp_check.has_value()) return {WitnessResult::Status::Unknown, {}};

    std::vector<std::vector<ReId>> layers;
    layers.push_back({r});
    size_t total_layer_states = 1;
    const size_t max_visits = static_cast<size_t>(state_budget) * 8u;

    for (size_t len = 0; ; ++len) {
        bool any_nullable = false;
        for (ReId q : layers[len]) {
            if (nodes_[q].nullable) {
                any_nullable = true;
                break;
            }
        }
        if (any_nullable) {
            WitnessResult res = search_layers_for_witness(layers, forbidden);
            if (res.found()) return res;
        }

        // Expand to layer len + 1
        std::vector<ReId> next_layer;
        std::unordered_set<ReId> seen;
        for (ReId q : layers[len]) {
            ReTransitionListPtr trs = transitions_shared(q);
            for (const auto& tr : *trs) {
                if (tr.target == kReNone) continue;
                if (seen.insert(tr.target).second) {
                    next_layer.push_back(tr.target);
                    if (++total_layer_states > max_visits) {
                        return {WitnessResult::Status::Unknown, {}};
                    }
                }
            }
        }
        if (next_layer.empty()) {
            // Finite language completely covered by `forbidden`!
            return {WitnessResult::Status::NoWitness, {}};
        }
        layers.push_back(std::move(next_layer));
    }
}

WitnessResult SymbolicDerive::find_witness(
    ReId r,
    std::optional<size_t> exact_len,
    const std::unordered_set<UString, UStringHash>& forbidden,
    uint32_t state_budget) {
    if (forbidden.empty()) {
        static const std::unordered_set<UString> kEmpty;
        return find_witness(r, exact_len, kEmpty, state_budget);
    }
    std::unordered_set<UString> copy;
    copy.reserve(forbidden.size());
    for (const auto& s : forbidden) {
        copy.insert(s);
    }
    return find_witness(r, exact_len, copy, state_budget);
}

WitnessResult SymbolicDerive::find_witness(
    Term* re_term,
    std::optional<size_t> exact_len,
    const std::unordered_set<UString>& forbidden,
    uint32_t state_budget) {
    ReId r = compile(re_term);
    if (r == kInvalidRe) {
        return {WitnessResult::Status::Unknown, {}};
    }
    return find_witness(r, exact_len, forbidden, state_budget);
}

void SymbolicDerive::clear_caches() {
    trans_cache_.clear();
    empty_cache_.clear();
    term_to_re_.clear();
}

} // namespace helix::strings

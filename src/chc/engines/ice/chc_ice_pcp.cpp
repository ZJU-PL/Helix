#include "chc/engines/ice/chc_ice_pcp.hpp"

#include "logic/smtlib_constants.hpp"
#include "logic/term_utils.hpp"

#include <algorithm>
#include <deque>
#include <numeric>
#include <unordered_map>
#include <unordered_set>

namespace helix::chc {

namespace {

using namespace helix::strings;

bool extract_ustr(Term* t, UString& out) {
    t = strip_annotations(t);
    if (!t || !t->is_constant() || !t->as_const()->is_string()) return false;
    out = from_utf8(t->as_const()->raw_string());
    return true;
}

bool is_prefix_of(const UString& p, const UString& s) {
    if (p.size() > s.size()) return false;
    for (size_t i = 0; i < p.size(); ++i) {
        if (p[i] != s[i]) return false;
    }
    return true;
}

bool are_prefix_incomparable(const UString& a, const UString& b) {
    return !is_prefix_of(a, b) && !is_prefix_of(b, a);
}

bool is_var(Term* t, TermVariable*& out) {
    t = strip_annotations(t);
    if (!t || !t->is_variable()) return false;
    out = t->as_var();
    return true;
}

// Collect top-level conjuncts (flattening nested `and`).
void flatten_conj(Term* t, std::vector<Term*>& out) {
    t = strip_annotations(t);
    if (!t) return;
    if (t->is_application() && t->as_app()->function()->name() == smtlib::AND) {
        for (Term* p : t->as_app()->parameters()) flatten_conj(p, out);
        return;
    }
    if (t != nullptr) out.push_back(t);
}

// Collect top-level disjuncts (flattening nested `or`).
void flatten_disj(Term* t, std::vector<Term*>& out) {
    t = strip_annotations(t);
    if (!t) return;
    if (t->is_application() && t->as_app()->function()->name() == smtlib::OR) {
        for (Term* p : t->as_app()->parameters()) flatten_disj(p, out);
        return;
    }
    out.push_back(t);
}

// Union-Find over TermVariable* for simple variable equalities `(= A B)`.
struct VarEqs {
    std::unordered_map<TermVariable*, TermVariable*> parent;
    std::unordered_map<TermVariable*, UString> const_val;

    TermVariable* find(TermVariable* v) {
        auto it = parent.find(v);
        if (it == parent.end()) { parent[v] = v; return v; }
        if (it->second == v) return v;
        return it->second = find(it->second);
    }

    void unite(TermVariable* a, TermVariable* b) {
        a = find(a);
        b = find(b);
        if (a != b) {
            parent[a] = b;
            auto ita = const_val.find(a);
            if (ita != const_val.end() && !const_val.count(b)) {
                const_val[b] = ita->second;
            }
        }
    }

    void set_const(TermVariable* v, const UString& u) {
        const_val[find(v)] = u;
    }

    std::optional<UString> get_const(TermVariable* v) {
        auto it = const_val.find(find(v));
        return it != const_val.end() ? std::optional<UString>(it->second) : std::nullopt;
    }
};

// Match `(= lhs rhs)` where one side is a string variable and the other is `(str.++ base "lit")`
// or `(str.++ "lit" base)` (or unary `(str.++ x)`).
bool match_append_eq(Term* eq,
                     TermVariable*& out_dst,
                     TermVariable*& out_base,
                     UString& out_lit,
                     bool& out_is_prepend) {
    eq = strip_annotations(eq);
    if (!eq || !eq->is_application() || eq->as_app()->function()->name() != smtlib::EQUALS ||
        eq->as_app()->num_params() != 2) {
        return false;
    }
    auto try_dir = [&](Term* lhs, Term* rhs) -> bool {
        TermVariable* dst = nullptr;
        if (!is_var(lhs, dst) || !dst->sort()->real_sort()->is_string_sort()) return false;
        rhs = strip_annotations(rhs);
        if (!rhs || !rhs->is_application() || rhs->as_app()->function()->name() != smtlib::STR_CONCAT) {
            return false;
        }
        auto ps = rhs->as_app()->parameters();
        if (ps.size() != 2) return false;
        TermVariable* bv = nullptr;
        UString lit;
        if (is_var(ps[0], bv) && extract_ustr(ps[1], lit)) {
            out_dst = dst; out_base = bv; out_lit = std::move(lit); out_is_prepend = false;
            return true;
        }
        if (extract_ustr(ps[0], lit) && is_var(ps[1], bv)) {
            out_dst = dst; out_base = bv; out_lit = std::move(lit); out_is_prepend = true;
            return true;
        }
        return false;
    };
    return try_dir(eq->as_app()->param(0), eq->as_app()->param(1)) ||
           try_dir(eq->as_app()->param(1), eq->as_app()->param(0));
}

// Match `(= a b)` where a and b are distinct or identical string vars.
bool match_var_eq(Term* f, TermVariable*& a, TermVariable*& b) {
    f = strip_annotations(f);
    if (!f || !f->is_application() || f->as_app()->function()->name() != smtlib::EQUALS ||
        f->as_app()->num_params() != 2) {
        return false;
    }
    return is_var(f->as_app()->param(0), a) && is_var(f->as_app()->param(1), b) &&
           a->sort()->real_sort()->is_string_sort();
}

// Match `(= v "lit")` or `(= "lit" v)`.
bool match_var_const(Term* f, TermVariable*& v, UString& lit) {
    f = strip_annotations(f);
    if (!f || !f->is_application() || f->as_app()->function()->name() != smtlib::EQUALS ||
        f->as_app()->num_params() != 2) {
        return false;
    }
    if (is_var(f->as_app()->param(0), v) && extract_ustr(f->as_app()->param(1), lit)) return true;
    if (is_var(f->as_app()->param(1), v) && extract_ustr(f->as_app()->param(0), lit)) return true;
    return false;
}

// Build `(= (str.in_re x R) ...)` helpers.
Term* mk_str_app1(Theory& th, std::string_view name, Term* a) {
    Term* ps[1] = {a};
    return th.term(name, ps);
}

Term* mk_str_app2(Theory& th, std::string_view name, Term* a, Term* b) {
    Term* ps[2] = {a, b};
    return th.term(name, ps);
}

Term* mk_incomp_term(Theory& th, Term* x, Term* y) {
    Term* not_pxy = th.mk_not(mk_str_app2(th, smtlib::STR_PREFIXOF, x, y));
    Term* not_pyx = th.mk_not(mk_str_app2(th, smtlib::STR_PREFIXOF, y, x));
    Term* conj[2] = {not_pxy, not_pyx};
    return th.mk_and(conj);
}

Term* mk_len_gt(Theory& th, Term* a, Term* b) {
    Term* la = mk_str_app1(th, smtlib::STR_LEN, a);
    Term* lb = mk_str_app1(th, smtlib::STR_LEN, b);
    Term* ps[2] = {la, lb};
    return th.term(smtlib::GT, ps);
}

// Match `Incomp(t1, t2) := (and (not (str.prefixof t1 t2)) (not (str.prefixof t2 t1)))` (either order).
bool match_incomp(Term* f, Term*& out_x, Term*& out_y) {
    std::vector<Term*> conj;
    flatten_conj(f, conj);
    if (conj.size() != 2) return false;
    auto extract_not_pref = [](Term* t, Term*& a, Term*& b) -> bool {
        t = strip_annotations(t);
        if (!t || !t->is_application() || t->as_app()->function()->name() != smtlib::NOT ||
            t->as_app()->num_params() != 1) {
            return false;
        }
        Term* inner = strip_annotations(t->as_app()->param(0));
        if (!inner || !inner->is_application() ||
            inner->as_app()->function()->name() != smtlib::STR_PREFIXOF ||
            inner->as_app()->num_params() != 2) {
            return false;
        }
        a = strip_annotations(inner->as_app()->param(0));
        b = strip_annotations(inner->as_app()->param(1));
        return true;
    };
    Term* a0 = nullptr; Term* b0 = nullptr;
    Term* a1 = nullptr; Term* b1 = nullptr;
    if (!extract_not_pref(conj[0], a0, b0) || !extract_not_pref(conj[1], a1, b1)) return false;
    if (a0 == b1 && b0 == a1) {
        out_x = a0;
        out_y = b0;
        return true;
    }
    return false;
}

// Match `(> (str.len a) (str.len b))` or `(< (str.len b) (str.len a))`.
bool match_len_gt(Term* f, Term* x, Term* y, bool& out_x_gt_y) {
    f = strip_annotations(f);
    if (!f || !f->is_application() || f->as_app()->num_params() != 2) return false;
    std::string_view fn = f->as_app()->function()->name();
    auto unwrap_len = [](Term* t) -> Term* {
        t = strip_annotations(t);
        if (!t || !t->is_application() || t->as_app()->function()->name() != smtlib::STR_LEN ||
            t->as_app()->num_params() != 1) {
            return nullptr;
        }
        return strip_annotations(t->as_app()->param(0));
    };
    Term* a = unwrap_len(f->as_app()->param(0));
    Term* b = unwrap_len(f->as_app()->param(1));
    if (!a || !b) return false;
    if (fn == smtlib::GT) {
        if (a == x && b == y) { out_x_gt_y = true; return true; }
        if (a == y && b == x) { out_x_gt_y = false; return true; }
    } else if (fn == smtlib::LT) {
        if (a == y && b == x) { out_x_gt_y = true; return true; }
        if (a == x && b == y) { out_x_gt_y = false; return true; }
    }
    return false;
}

// Build exact regular language C(g, h) = { w in Sigma+ | prefix_compat(w ++ g, h) }.
ReId build_compat_lang(SymbolicDerive& derive, const UString& g, const UString& h) {
    std::vector<ReId> parts;
    // Case 1: h is a prefix of w (so |w| >= max(1, |h|))
    if (h.empty()) {
        parts.push_back(derive.mk_plus(kReAllChar));
    } else {
        parts.push_back(derive.mk_concat(derive.mk_string(h), kReAll));
    }
    // Case 2: w is a strict non-empty prefix of h (1 <= |w| < |h|).
    // Then w ++ g and h are prefix-compatible iff h[|w|..] and g are prefix-compatible!
    for (size_t k = 1; k < h.size(); ++k) {
        const size_t rem = h.size() - k;
        const size_t cmp = std::min(rem, g.size());
        bool ok = true;
        for (size_t i = 0; i < cmp; ++i) {
            if (h[k + i] != g[i]) { ok = false; break; }
        }
        if (ok) {
            UString w = h.substr(0, k);
            parts.push_back(derive.mk_string(w));
        }
    }
    return parts.empty() ? kReNone : derive.mk_union(parts);
}

struct BlockBranch {
    bool x_gt_y = true;
    ReId rx = kInvalidRe;
    ReId ry = kInvalidRe;
};

struct PairConstBranch {
    UString x;
    UString y;
};

struct SuffixBranch {
    bool x_ahead = true; // true: X = Y ++ s, false: Y = X ++ s
    uint32_t min_len = 1;
    uint32_t mod_m = 1;  // <= 1 means no modular constraint
    uint32_t mod_r = 0;
    ReId suf_re = kInvalidRe;
};

struct KmpStateEntry {
    UString kx;
    UString ky;
    int64_t min_diff = 1;
};

struct KmpCountBranch {
    UString u;
    UString marker; // single char not occurring in u or any tile
    bool y_minus_x = true;
    std::vector<KmpStateEntry> states;
};

struct ParsedPcpInv {
    bool has_incomp = false;
    std::vector<BlockBranch> blocks;
    std::vector<PairConstBranch> consts;
    std::vector<SuffixBranch> suffixes;
    std::vector<KmpCountBranch> kmp_counts;
};

ReId mk_len_filter_re(SymbolicDerive& derive, uint32_t min_len, uint32_t mod_m, uint32_t mod_r) {
    if (mod_m <= 1) {
        if (min_len == 0) return kReAll;
        ReId head = derive.mk_loop(kReAllChar, min_len, min_len);
        return derive.mk_concat(head, kReAll);
    }
    const uint32_t cur_mod = min_len % mod_m;
    const uint32_t pad = (mod_r + mod_m - cur_mod) % mod_m;
    const uint32_t first_len = min_len + pad;
    ReId head = (first_len == 0) ? kReEps : derive.mk_loop(kReAllChar, first_len, first_len);
    ReId step = derive.mk_loop(kReAllChar, mod_m, mod_m);
    return derive.mk_concat(head, derive.mk_star(step));
}

bool matches_len_filter(size_t len, uint32_t min_len, uint32_t mod_m, uint32_t mod_r) {
    if (len < min_len) return false;
    if (mod_m <= 1) return true;
    return (len % mod_m) == (mod_r % mod_m);
}

// Compute all non-empty proper prefixes of `u` and execute greedy left-to-right
// non-overlapping scan (equivalent to `str.replace_all(w, u, marker)`).
std::pair<UString, int64_t> kmp_scan_nonov(const UString& u, const UString& init_st, const UString& w) {
    const size_t ulen = u.size();
    UString st = init_st;
    int64_t count = 0;
    for (size_t i = 0; i < w.size(); ++i) {
        uint32_t ch = w[i];
        UString s = st.concat(UString(std::span<const uint32_t>(&ch, 1)));
        if (s == u) {
            st = UString{};
            ++count;
        } else {
            UString next_st;
            const size_t lim = std::min(s.size(), ulen - 1);
            for (size_t k = lim; k > 0; --k) {
                if (s.substr(s.size() - k, k) == u.substr(0, k)) {
                    next_st = u.substr(0, k);
                    break;
                }
            }
            st = std::move(next_st);
        }
    }
    return {st, count};
}

// Exact regular language on `M(w) = str.replace_all(w, u, marker)` recognizing
// words whose KMP unmatched suffix state equals proper prefix `p` of `u`.
ReId build_kmp_state_re(SymbolicDerive& derive, const UString& u, const UString& p) {
    ReId pos = p.empty() ? kReAll : derive.mk_concat(kReAll, derive.mk_string(p));
    std::vector<ReId> parts;
    parts.push_back(pos);
    for (size_t k = p.size() + 1; k < u.size(); ++k) {
        UString q = u.substr(0, k);
        ReId ends_q = derive.mk_concat(kReAll, derive.mk_string(q));
        parts.push_back(derive.mk_comp(ends_q));
    }
    return parts.size() == 1 ? parts[0] : derive.mk_inter(parts);
}

bool match_kmp_state_prefix(SymbolicDerive& derive,
                            const UString& u,
                            ReId re,
                            UString& out_prefix) {
    for (size_t k = 0; k < u.size(); ++k) {
        UString p = u.substr(0, k);
        ReId expected = build_kmp_state_re(derive, u, p);
        auto eq = derive.check_equiv(re, expected, 256u);
        if (eq == true) {
            out_prefix = std::move(p);
            return true;
        }
    }
    return false;
}

bool contains_u(const UString& haystack, const UString& needle) {
    if (needle.empty() || needle.size() > haystack.size()) return false;
    for (size_t i = 0; i + needle.size() <= haystack.size(); ++i) {
        bool ok = true;
        for (size_t j = 0; j < needle.size(); ++j) {
            if (haystack[i + j] != needle[j]) { ok = false; break; }
        }
        if (ok) return true;
    }
    return false;
}

bool extract_int_u64(Term* t, uint32_t& out) {
    t = strip_annotations(t);
    if (!t || !t->is_constant() || !t->as_const()->is_numeral()) return false;
    if (t->as_const()->rational().is_negative()) return false;
    const BigInt& bi = t->as_const()->as_bigint();
    if (!bi.fits_i64()) return false;
    int64_t v = bi.to_i64();
    if (v < 0 || v > UINT32_MAX) return false;
    out = static_cast<uint32_t>(v);
    return true;
}

bool is_len_of(Term* t, Term* target) {
    t = strip_annotations(t);
    return t && t->is_application() && t->as_app()->function()->name() == smtlib::STR_LEN &&
           t->as_app()->num_params() == 1 && strip_annotations(t->as_app()->param(0)) == target;
}

bool is_diff_len(Term* t, Term* a, Term* b) {
    t = strip_annotations(t);
    return t && t->is_application() && t->as_app()->function()->name() == smtlib::MINUS &&
           t->as_app()->num_params() == 2 &&
           is_len_of(t->as_app()->param(0), a) && is_len_of(t->as_app()->param(1), b);
}

bool is_prefixof_term(Term* t, Term* sub, Term* full) {
    t = strip_annotations(t);
    return t && t->is_application() && t->as_app()->function()->name() == smtlib::STR_PREFIXOF &&
           t->as_app()->num_params() == 2 &&
           strip_annotations(t->as_app()->param(0)) == sub &&
           strip_annotations(t->as_app()->param(1)) == full;
}

bool is_replace_all_term(Term* t, Term* target, UString& out_u, UString& out_marker) {
    t = strip_annotations(t);
    if (!t || !t->is_application() || t->as_app()->function()->name() != smtlib::STR_REPLACE_ALL ||
        t->as_app()->num_params() != 3) {
        return false;
    }
    if (strip_annotations(t->as_app()->param(0)) != target) return false;
    return extract_ustr(t->as_app()->param(1), out_u) &&
           extract_ustr(t->as_app()->param(2), out_marker) &&
           out_u.size() >= 2 && out_marker.size() == 1 &&
           !contains_u(out_u, out_marker);
}

bool is_removed_len(Term* t, Term* var, UString& out_u, UString& out_marker) {
    t = strip_annotations(t);
    if (!t || !t->is_application() || t->as_app()->function()->name() != smtlib::MINUS ||
        t->as_app()->num_params() != 2) {
        return false;
    }
    if (!is_len_of(t->as_app()->param(0), var)) return false;
    Term* rhs = strip_annotations(t->as_app()->param(1));
    if (!rhs || !rhs->is_application() || rhs->as_app()->function()->name() != smtlib::STR_LEN ||
        rhs->as_app()->num_params() != 1) {
        return false;
    }
    return is_replace_all_term(rhs->as_app()->param(0), var, out_u, out_marker);
}

bool parse_suffix_branch(SymbolicDerive& derive,
                         const std::vector<Term*>& conj,
                         Term* x,
                         Term* y,
                         SuffixBranch& out) {
    bool has_pref = false, has_min = false, has_mod = false, has_re = false;
    SuffixBranch br;
    br.mod_m = 1;
    br.mod_r = 0;

    for (Term* raw : conj) {
        Term* c = strip_annotations(raw);
        if (!c || !c->is_application()) return false;
        std::string_view fn = c->as_app()->function()->name();
        auto ps = c->as_app()->parameters();
        if (fn == smtlib::STR_PREFIXOF && ps.size() == 2) {
            if (is_prefixof_term(c, y, x)) {
                if (has_pref && !br.x_ahead) return false;
                br.x_ahead = true; has_pref = true; continue;
            }
            if (is_prefixof_term(c, x, y)) {
                if (has_pref && br.x_ahead) return false;
                br.x_ahead = false; has_pref = true; continue;
            }
            return false;
        }
        if (fn == smtlib::GEQ && ps.size() == 2) {
            uint32_t mv = 0;
            if (!extract_int_u64(ps[1], mv)) return false;
            if (is_diff_len(ps[0], x, y)) {
                if (has_pref && !br.x_ahead) return false;
                br.x_ahead = true; br.min_len = mv; has_min = true; continue;
            }
            if (is_diff_len(ps[0], y, x)) {
                if (has_pref && br.x_ahead) return false;
                br.x_ahead = false; br.min_len = mv; has_min = true; continue;
            }
            return false;
        }
        if (fn == smtlib::EQUALS && ps.size() == 2) {
            Term* lhs = strip_annotations(ps[0]);
            uint32_t rv = 0, mv = 0;
            if (!lhs || !lhs->is_application() || lhs->as_app()->function()->name() != smtlib::MOD ||
                lhs->as_app()->num_params() != 2 || !extract_int_u64(lhs->as_app()->param(1), mv) ||
                !extract_int_u64(ps[1], rv) || mv <= 1 || rv >= mv) {
                return false;
            }
            if (is_diff_len(lhs->as_app()->param(0), x, y)) {
                if (has_pref && !br.x_ahead) return false;
                br.x_ahead = true; br.mod_m = mv; br.mod_r = rv; has_mod = true; continue;
            }
            if (is_diff_len(lhs->as_app()->param(0), y, x)) {
                if (has_pref && br.x_ahead) return false;
                br.x_ahead = false; br.mod_m = mv; br.mod_r = rv; has_mod = true; continue;
            }
            return false;
        }
        if ((fn == smtlib::STR_IN_RE || fn == smtlib::STR_IN_RE_LEGACY) && ps.size() == 2) {
            Term* sarg = strip_annotations(ps[0]);
            if (!sarg || !sarg->is_application() ||
                sarg->as_app()->function()->name() != smtlib::STR_SUBSTR ||
                sarg->as_app()->num_params() != 3) {
                return false;
            }
            Term* full = strip_annotations(sarg->as_app()->param(0));
            Term* off = strip_annotations(sarg->as_app()->param(1));
            Term* len = strip_annotations(sarg->as_app()->param(2));
            ReId re = derive.compile(ps[1]);
            if (re == kInvalidRe) return false;
            if (full == x && is_len_of(off, y) && is_diff_len(len, x, y)) {
                if (has_pref && !br.x_ahead) return false;
                br.x_ahead = true; br.suf_re = re; has_re = true; continue;
            }
            if (full == y && is_len_of(off, x) && is_diff_len(len, y, x)) {
                if (has_pref && br.x_ahead) return false;
                br.x_ahead = false; br.suf_re = re; has_re = true; continue;
            }
            return false;
        }
        return false;
    }
    if (!has_pref || !has_min || !has_re || br.min_len == 0) return false;
    (void)has_mod;
    out = br;
    return true;
}

bool parse_kmp_state_conj(SymbolicDerive& derive,
                          const std::vector<Term*>& conj,
                          Term* x,
                          Term* y,
                          UString& out_u,
                          UString& out_marker,
                          bool& out_y_minus_x,
                          KmpStateEntry& out_entry) {
    bool has_diff = false, has_kx = false, has_ky = false;
    UString u, marker;
    bool y_minus_x = true;
    int64_t min_diff = 0;
    ReId rx = kInvalidRe, ry = kInvalidRe;

    for (Term* raw : conj) {
        Term* c = strip_annotations(raw);
        if (!c || !c->is_application()) return false;
        std::string_view fn = c->as_app()->function()->name();
        auto ps = c->as_app()->parameters();
        if (fn == smtlib::GEQ && ps.size() == 2) {
            Term* lhs = strip_annotations(ps[0]);
            uint32_t k = 0;
            if (!extract_int_u64(ps[1], k) || k == 0) return false;
            if (!lhs || !lhs->is_application() ||
                lhs->as_app()->function()->name() != smtlib::MINUS ||
                lhs->as_app()->num_params() != 2) {
                return false;
            }
            UString u0, m0, u1, m1;
            if (is_removed_len(lhs->as_app()->param(0), y, u0, m0) &&
                is_removed_len(lhs->as_app()->param(1), x, u1, m1) &&
                u0 == u1 && m0 == m1) {
                y_minus_x = true;
            } else if (is_removed_len(lhs->as_app()->param(0), x, u0, m0) &&
                       is_removed_len(lhs->as_app()->param(1), y, u1, m1) &&
                       u0 == u1 && m0 == m1) {
                y_minus_x = false;
            } else {
                return false;
            }
            const uint32_t step = static_cast<uint32_t>(u0.size() - 1);
            if (step == 0 || (k % step) != 0) return false;
            u = std::move(u0);
            marker = std::move(m0);
            min_diff = static_cast<int64_t>(k / step);
            has_diff = true;
            continue;
        }
        if ((fn == smtlib::STR_IN_RE || fn == smtlib::STR_IN_RE_LEGACY) && ps.size() == 2) {
            UString cu, cm;
            ReId re = derive.compile(ps[1]);
            if (re == kInvalidRe) return false;
            if (is_replace_all_term(ps[0], x, cu, cm)) {
                if (!u.empty() && (cu != u || cm != marker)) return false;
                u = std::move(cu); marker = std::move(cm);
                rx = re; has_kx = true; continue;
            }
            if (is_replace_all_term(ps[0], y, cu, cm)) {
                if (!u.empty() && (cu != u || cm != marker)) return false;
                u = std::move(cu); marker = std::move(cm);
                ry = re; has_ky = true; continue;
            }
            return false;
        }
        return false;
    }

    if (!has_diff || !has_kx || !has_ky || min_diff < 1) return false;
    UString kx, ky;
    if (!match_kmp_state_prefix(derive, u, rx, kx) ||
        !match_kmp_state_prefix(derive, u, ry, ky)) {
        return false;
    }
    out_u = std::move(u);
    out_marker = std::move(marker);
    out_y_minus_x = y_minus_x;
    out_entry = KmpStateEntry{std::move(kx), std::move(ky), min_diff};
    return true;
}

// Parse a PCP invariant disjunct list into ParsedPcpInv over (x, y).
bool parse_pcp_inv(SymbolicDerive& derive,
                   Term* body,
                   Term* x,
                   Term* y,
                   ParsedPcpInv& out) {
    out = ParsedPcpInv{};
    std::vector<Term*> disjs;
    flatten_disj(body, disjs);
    if (disjs.empty()) return false;
    for (Term* d : disjs) {
        Term* ix = nullptr; Term* iy = nullptr;
        if (match_incomp(d, ix, iy) &&
            ((ix == x && iy == y) || (ix == y && iy == x))) {
            out.has_incomp = true;
            continue;
        }
        std::vector<Term*> conj;
        flatten_conj(d, conj);
        if (conj.empty()) return false;

        // 1. Try concrete pair `(= X "x") /\ (= Y "y")`
        if (conj.size() == 2) {
            TermVariable* v0 = nullptr; TermVariable* v1 = nullptr;
            UString s0, s1;
            if (match_var_const(conj[0], v0, s0) && match_var_const(conj[1], v1, s1)) {
                if (v0 == x && v1 == y) {
                    out.consts.push_back(PairConstBranch{std::move(s0), std::move(s1)});
                    continue;
                }
                if (v0 == y && v1 == x) {
                    out.consts.push_back(PairConstBranch{std::move(s1), std::move(s0)});
                    continue;
                }
            }
        }

        // 2. Try SuffixBranch
        {
            SuffixBranch sbr;
            if (parse_suffix_branch(derive, conj, x, y, sbr)) {
                out.suffixes.push_back(sbr);
                continue;
            }
        }

        // 3. Try KmpCountBranch state entry
        {
            UString u, marker;
            bool y_minus_x = true;
            KmpStateEntry entry;
            if (parse_kmp_state_conj(derive, conj, x, y, u, marker, y_minus_x, entry)) {
                bool merged = false;
                for (KmpCountBranch& kb : out.kmp_counts) {
                    if (kb.u == u && kb.marker == marker && kb.y_minus_x == y_minus_x) {
                        kb.states.push_back(std::move(entry));
                        merged = true;
                        break;
                    }
                }
                if (!merged) {
                    KmpCountBranch kb;
                    kb.u = std::move(u);
                    kb.marker = std::move(marker);
                    kb.y_minus_x = y_minus_x;
                    kb.states.push_back(std::move(entry));
                    out.kmp_counts.push_back(std::move(kb));
                }
                continue;
            }
        }

        // 4. Try Rule A BlockBranch
        bool has_cmp = false;
        BlockBranch br;
        br.rx = kReAll;
        br.ry = kReAll;
        for (Term* c : conj) {
            c = strip_annotations(c);
            bool xgt = false;
            if (match_len_gt(c, x, y, xgt)) {
                if (has_cmp) return false;
                has_cmp = true;
                br.x_gt_y = xgt;
                continue;
            }
            if (c && c->is_application() &&
                (c->as_app()->function()->name() == smtlib::STR_IN_RE ||
                 c->as_app()->function()->name() == smtlib::STR_IN_RE_LEGACY) &&
                c->as_app()->num_params() == 2) {
                Term* arg = strip_annotations(c->as_app()->param(0));
                ReId re = derive.compile(c->as_app()->param(1));
                if (re == kInvalidRe) return false;
                if (arg == x) br.rx = derive.mk_inter(br.rx, re);
                else if (arg == y) br.ry = derive.mk_inter(br.ry, re);
                else return false;
                continue;
            }
            return false;
        }
        if (!has_cmp) return false;
        out.blocks.push_back(br);
    }
    return out.has_incomp || !out.blocks.empty() || !out.consts.empty() ||
           !out.suffixes.empty() || !out.kmp_counts.empty();
}

bool pair_satisfies_inv(SymbolicDerive& derive,
                        const ParsedPcpInv& inv,
                        const UString& x,
                        const UString& y) {
    if (inv.has_incomp && are_prefix_incomparable(x, y)) return true;
    for (const PairConstBranch& pc : inv.consts) {
        if (pc.x == x && pc.y == y) return true;
    }
    for (const BlockBranch& br : inv.blocks) {
        const bool len_ok = br.x_gt_y ? (x.size() > y.size()) : (y.size() > x.size());
        if (len_ok && derive.matches(x, br.rx) && derive.matches(y, br.ry)) return true;
    }
    for (const SuffixBranch& sb : inv.suffixes) {
        const UString& full = sb.x_ahead ? x : y;
        const UString& pref = sb.x_ahead ? y : x;
        if (full.size() >= pref.size() && is_prefix_of(pref, full)) {
            const size_t diff = full.size() - pref.size();
            if (matches_len_filter(diff, sb.min_len, sb.mod_m, sb.mod_r) &&
                derive.matches(full.substr(pref.size(), diff), sb.suf_re)) {
                return true;
            }
        }
    }
    for (const KmpCountBranch& kb : inv.kmp_counts) {
        if (contains_u(x, kb.marker) || contains_u(y, kb.marker)) continue;
        auto [kx, cx] = kmp_scan_nonov(kb.u, UString{}, x);
        auto [ky, cy] = kmp_scan_nonov(kb.u, UString{}, y);
        const int64_t diff = kb.y_minus_x ? (cy - cx) : (cx - cy);
        for (const KmpStateEntry& se : kb.states) {
            if (se.kx == kx && se.ky == ky && diff >= se.min_diff) return true;
        }
    }
    return false;
}

// Sound check: does the branch `br` imply either some `dst_br` or `Incomp` after appending `(g, h)`?
bool branch_preserved_or_incomp(SymbolicDerive& derive,
                                const BlockBranch& src,
                                const UString& g,
                                const UString& h,
                                bool has_incomp,
                                const std::vector<BlockBranch>& dst_branches) {
    // 1. Check preservation into any target branch with matching length-comparison sign.
    const int64_t diff = static_cast<int64_t>(g.size()) - static_cast<int64_t>(h.size());
    const ReId rx_next = derive.mk_concat(src.rx, derive.mk_string(g));
    const ReId ry_next = derive.mk_concat(src.ry, derive.mk_string(h));
    for (const BlockBranch& dst : dst_branches) {
        if (src.x_gt_y != dst.x_gt_y) continue;
        const bool len_ok = src.x_gt_y ? (diff >= 0) : (diff <= 0);
        if (!len_ok) continue;
        auto inc_x = derive.check_inclusion(rx_next, dst.rx, 512u);
        auto inc_y = derive.check_inclusion(ry_next, dst.ry, 512u);
        if (inc_x == true && inc_y == true) return true;
    }
    // 2. Otherwise prove guaranteed prefix-incomparability after appending (g, h).
    if (has_incomp && ChcPcpSolver::check_append_mismatch(derive, src.rx, g, src.ry, h, src.x_gt_y)) {
        return true;
    }
    return false;
}

// =========================================================================
// Lyndon helpers (Lothaire's Combinatorics on Words, Theorem 9)
// =========================================================================

// Match `W != "" /\ forall A, V. (W = A ++ V /\ A != "" /\ V != "") => W < V`
// (accepts either order of bound vars, conjuncts, or `A ++ V = W`).
bool is_lyndon_invariant(Term* body, Term* param_w) {
    param_w = strip_annotations(param_w);
    std::vector<Term*> conj;
    flatten_conj(body, conj);
    bool has_nonempty = false;
    bool has_forall = false;

    auto is_not_empty = [](Term* t, Term* target) -> bool {
        t = strip_annotations(t);
        if (!t || !t->is_application() || t->as_app()->function()->name() != smtlib::NOT ||
            t->as_app()->num_params() != 1) {
            return false;
        }
        Term* eq = strip_annotations(t->as_app()->param(0));
        if (!eq || !eq->is_application() || eq->as_app()->function()->name() != smtlib::EQUALS ||
            eq->as_app()->num_params() != 2) {
            return false;
        }
        UString u;
        return (strip_annotations(eq->as_app()->param(0)) == target && extract_ustr(eq->as_app()->param(1), u) && u.empty()) ||
               (strip_annotations(eq->as_app()->param(1)) == target && extract_ustr(eq->as_app()->param(0), u) && u.empty());
    };

    for (Term* c : conj) {
        c = strip_annotations(c);
        if (is_not_empty(c, param_w)) {
            has_nonempty = true;
            continue;
        }
        if (c && c->is_quantified() && c->as_quant()->is_forall() &&
            c->as_quant()->variables().size() == 2) {
            auto qv = c->as_quant()->variables();
            TermVariable* va = qv[0];
            TermVariable* vb = qv[1];
            Term* qbody = strip_annotations(c->as_quant()->subformula());
            if (!qbody || !qbody->is_application() ||
                qbody->as_app()->function()->name() != smtlib::IMPLIES ||
                qbody->as_app()->num_params() != 2) {
                return false;
            }
            std::vector<Term*> pconj;
            flatten_conj(qbody->as_app()->param(0), pconj);
            Term* concl = strip_annotations(qbody->as_app()->param(1));
            if (!concl || !concl->is_application() ||
                concl->as_app()->function()->name() != smtlib::STR_LT ||
                concl->as_app()->num_params() != 2) {
                return false;
            }
            if (strip_annotations(concl->as_app()->param(0)) != param_w) return false;
            Term* suf_v = strip_annotations(concl->as_app()->param(1));
            Term* pre_a = nullptr;
            if (suf_v == vb) pre_a = va;
            else if (suf_v == va) pre_a = vb;
            else return false;

            bool got_eq = false, got_na = false, got_nv = false;
            for (Term* pc : pconj) {
                pc = strip_annotations(pc);
                if (is_not_empty(pc, pre_a)) { got_na = true; continue; }
                if (is_not_empty(pc, suf_v)) { got_nv = true; continue; }
                if (pc && pc->is_application() && pc->as_app()->function()->name() == smtlib::EQUALS &&
                    pc->as_app()->num_params() == 2) {
                    auto check_concat = [&](Term* lhs, Term* rhs) -> bool {
                        if (strip_annotations(lhs) != param_w) return false;
                        rhs = strip_annotations(rhs);
                        if (!rhs || !rhs->is_application() ||
                            rhs->as_app()->function()->name() != smtlib::STR_CONCAT ||
                            rhs->as_app()->num_params() != 2) {
                            return false;
                        }
                        return strip_annotations(rhs->as_app()->param(0)) == pre_a &&
                               strip_annotations(rhs->as_app()->param(1)) == suf_v;
                    };
                    if (check_concat(pc->as_app()->param(0), pc->as_app()->param(1)) ||
                        check_concat(pc->as_app()->param(1), pc->as_app()->param(0))) {
                        got_eq = true;
                        continue;
                    }
                }
                return false;
            }
            if (got_eq && got_na && got_nv) {
                has_forall = true;
                continue;
            }
        }
        return false;
    }
    return has_nonempty && has_forall;
}

Term* mk_lyndon_inv_term(Theory& th, TermVariable* w) {
    TermVariable* va = th.create_fresh_term_variable("ly_a", th.string_sort());
    TermVariable* vb = th.create_fresh_term_variable("ly_v", th.string_sort());
    Term* eps = th.string_lit("");
    Term* w_ne = th.mk_not(th.mk_eq(w, eps));
    Term* a_ne = th.mk_not(th.mk_eq(va, eps));
    Term* v_ne = th.mk_not(th.mk_eq(vb, eps));
    Term* eq_wav = th.mk_eq(w, mk_str_app2(th, smtlib::STR_CONCAT, va, vb));
    Term* prem_args[3] = {eq_wav, a_ne, v_ne};
    Term* prem = th.mk_and(prem_args);
    Term* concl = mk_str_app2(th, smtlib::STR_LT, w, vb);
    TermVariable* qvars[2] = {va, vb};
    Term* q = th.forall(qvars, th.mk_implies(prem, concl));
    Term* top[2] = {w_ne, q};
    return th.mk_and(top);
}

// Check if a query clause asserts:
//   Acc(W) /\ W = A ++ V /\ non_empty(A) /\ non_empty(V) /\ not(W < V) => false
bool is_lyndon_query_clause(const HornClause& c, uint32_t rel_id) {
    if (!c.is_query() || c.body.size() != 1 || c.body[0].rel_id != rel_id) return false;
    TermVariable* w = nullptr;
    if (!is_var(c.body[0].args[0], w)) return false;

    std::vector<Term*> conj;
    flatten_conj(c.constraint, conj);
    TermVariable* va = nullptr;
    TermVariable* vv = nullptr;
    TermVariable* lt_lhs = nullptr;
    TermVariable* lt_rhs = nullptr;
    SymbolicDerive derive;
    std::unordered_map<TermVariable*, bool> proven_nonempty;

    for (Term* f : conj) {
        f = strip_annotations(f);
        if (!f || !f->is_application()) return false;
        std::string_view fn = f->as_app()->function()->name();
        auto ps = f->as_app()->parameters();
        if (fn == smtlib::EQUALS && ps.size() == 2) {
            auto chk = [&](Term* lhs, Term* rhs) -> bool {
                TermVariable* lv = nullptr;
                if (!is_var(lhs, lv) || lv != w) return false;
                rhs = strip_annotations(rhs);
                if (!rhs || !rhs->is_application() ||
                    rhs->as_app()->function()->name() != smtlib::STR_CONCAT ||
                    rhs->as_app()->num_params() != 2) {
                    return false;
                }
                return is_var(rhs->as_app()->param(0), va) &&
                       is_var(rhs->as_app()->param(1), vv);
            };
            if (chk(ps[0], ps[1]) || chk(ps[1], ps[0])) continue;
            return false;
        }
        if (fn == smtlib::NOT && ps.size() == 1) {
            Term* inner = strip_annotations(ps[0]);
            if (inner && inner->is_application() &&
                inner->as_app()->function()->name() == smtlib::STR_LT &&
                inner->as_app()->num_params() == 2) {
                if (is_var(inner->as_app()->param(0), lt_lhs) &&
                    is_var(inner->as_app()->param(1), lt_rhs)) {
                    continue;
                }
            }
            if (inner && inner->is_application() &&
                inner->as_app()->function()->name() == smtlib::EQUALS &&
                inner->as_app()->num_params() == 2) {
                TermVariable* tv = nullptr;
                UString u;
                if ((is_var(inner->as_app()->param(0), tv) && extract_ustr(inner->as_app()->param(1), u) && u.empty()) ||
                    (is_var(inner->as_app()->param(1), tv) && extract_ustr(inner->as_app()->param(0), u) && u.empty())) {
                    proven_nonempty[tv] = true;
                    continue;
                }
            }
            return false;
        }
        if ((fn == smtlib::STR_IN_RE || fn == smtlib::STR_IN_RE_LEGACY) && ps.size() == 2) {
            TermVariable* tv = nullptr;
            if (!is_var(ps[0], tv)) return false;
            ReId re = derive.compile(ps[1]);
            if (re == kInvalidRe) return false;
            if (!derive.is_nullable(re)) proven_nonempty[tv] = true;
            continue;
        }
        if (fn == smtlib::GT && ps.size() == 2) {
            Term* l = strip_annotations(ps[0]);
            Term* r = strip_annotations(ps[1]);
            if (l && l->is_application() && l->as_app()->function()->name() == smtlib::STR_LEN &&
                l->as_app()->num_params() == 1 && r && r->is_constant() &&
                r->as_const()->is_numeral() && !r->as_const()->rational().is_negative()) {
                TermVariable* tv = nullptr;
                if (is_var(l->as_app()->param(0), tv)) {
                    proven_nonempty[tv] = true;
                    continue;
                }
            }
        }
        // Any other pure constraint only strengthens the query premise, so ignoring it is sound!
    }
    return va && vv && lt_lhs == w && lt_rhs == vv &&
           proven_nonempty[va] && proven_nonempty[vv];
}

// Check if a transition clause is `Acc(W) /\ V = c ++ W /\ c < W => Acc(V)` with |c| == 1.
bool is_lyndon_step_clause(const HornClause& c, uint32_t rel_id) {
    if (c.is_query() || !c.head.has_value() || c.head->rel_id != rel_id ||
        c.body.size() != 1 || c.body[0].rel_id != rel_id) {
        return false;
    }
    TermVariable* bw = nullptr;
    TermVariable* hw = nullptr;
    if (!is_var(c.body[0].args[0], bw) || !is_var(c.head->args[0], hw)) return false;

    std::vector<Term*> conj;
    flatten_conj(c.constraint, conj);
    bool got_prepend = false;
    bool got_lt = false;
    UString prep_c;
    UString lt_c;

    for (Term* f : conj) {
        TermVariable* dst = nullptr;
        TermVariable* base = nullptr;
        UString lit;
        bool is_prepend = false;
        if (match_append_eq(f, dst, base, lit, is_prepend)) {
            if (is_prepend && dst == hw && base == bw && lit.size() == 1) {
                got_prepend = true;
                prep_c = lit;
                continue;
            }
            return false;
        }
        f = strip_annotations(f);
        if (f && f->is_application() && f->as_app()->function()->name() == smtlib::STR_LT &&
            f->as_app()->num_params() == 2) {
            UString cval;
            TermVariable* tv = nullptr;
            if (extract_ustr(f->as_app()->param(0), cval) &&
                is_var(f->as_app()->param(1), tv) && tv == bw) {
                got_lt = true;
                lt_c = cval;
                continue;
            }
        }
        return false;
    }
    return got_prepend && got_lt && prep_c == lt_c;
}

} // namespace

// =========================================================================
// ChcPcpSolver
// =========================================================================

bool ChcPcpSolver::check_append_mismatch(SymbolicDerive& derive,
                                         ReId rx,
                                         const UString& g,
                                         ReId ry,
                                         const UString& h,
                                         bool len_x_gt_y,
                                         uint32_t max_states) {
    if (rx == kInvalidRe || ry == kInvalidRe) return false;
    if (!len_x_gt_y) {
        return check_append_mismatch(derive, ry, h, rx, g, /*len_x_gt_y=*/true, max_states);
    }
    // We check whether there exist u in L(ry), w in Sigma+ with u ++ w in L(rx),
    // and prefix_compat(w ++ g, h).
    const ReId compat = build_compat_lang(derive, g, h);
    if (compat == kReNone) return true;

    struct PairHash {
        size_t operator()(const std::pair<ReId, ReId>& p) const noexcept {
            return (static_cast<size_t>(p.first) * 1315423911u) ^
                   (static_cast<size_t>(p.second) * 2654435761u);
        }
    };

    std::unordered_set<std::pair<ReId, ReId>, PairHash> vis;
    std::deque<std::pair<ReId, ReId>> q;
    vis.emplace(rx, ry);
    q.emplace_back(rx, ry);

    while (!q.empty()) {
        auto [qx, qy] = q.front();
        q.pop_front();
        if (derive.is_nullable(qy)) {
            const ReId inter = derive.mk_inter(qx, compat);
            auto empty = derive.is_empty(inter, max_states);
            if (!empty.has_value() || !*empty) {
                return false; // compatible witness exists or budget exceeded
            }
        }
        auto tx = derive.transitions_shared(qx);
        auto ty = derive.transitions_shared(qy);
        if (!tx || !ty) return false;
        for (const auto& ex : *tx) {
            if (ex.target == kReNone) continue;
            for (const auto& ey : *ty) {
                if (ey.target == kReNone) continue;
                if (ex.chars.intersect(ey.chars).empty()) continue;
                std::pair<ReId, ReId> nxt{ex.target, ey.target};
                if (vis.insert(nxt).second) {
                    if (vis.size() > max_states) return false;
                    q.push_back(nxt);
                }
            }
        }
    }
    return true;
}

std::optional<ChcPcpSolver::PcpProblem> ChcPcpSolver::extract_pcp_problem(const ChcProblem& prob) {
    if (prob.rels.size() != 1) return std::nullopt;
    const RelSym& rel = prob.rels[0];
    if (rel.arg_sorts.size() != 2 ||
        !rel.arg_sorts[0]->real_sort()->is_string_sort() ||
        !rel.arg_sorts[1]->real_sort()->is_string_sort()) {
        return std::nullopt;
    }

    PcpProblem pcp;
    pcp.rel_id = rel.id;
    auto add_tile = [&](const UString& g, const UString& h) {
        for (const Tile& t : pcp.tiles) {
            if (t.g == g && t.h == h) return;
        }
        pcp.tiles.push_back(Tile{g, h});
    };

    std::vector<Tile> fact_tiles;
    std::vector<Tile> trans_tiles;

    for (uint32_t cid = 0; cid < prob.clauses.size(); ++cid) {
        const HornClause& c = prob.clauses[cid];
        if (c.is_query()) {
            if (c.body.size() != 1 || c.body[0].rel_id != rel.id) return std::nullopt;
            TermVariable* x = nullptr;
            TermVariable* y = nullptr;
            if (!is_var(c.body[0].args[0], x) || !is_var(c.body[0].args[1], y)) return std::nullopt;
            std::vector<Term*> conj;
            flatten_conj(c.constraint, conj);
            VarEqs ufs;
            for (Term* f : conj) {
                TermVariable* a = nullptr;
                TermVariable* b = nullptr;
                if (match_var_eq(f, a, b)) {
                    ufs.unite(a, b);
                } else {
                    f = strip_annotations(f);
                    if (f && f->is_application() &&
                        (f->as_app()->function()->name() == smtlib::STR_IN_RE ||
                         f->as_app()->function()->name() == smtlib::STR_IN_RE_LEGACY)) {
                        continue; // Guard on A only shrinks the query set (safe to ignore for X=Y)
                    }
                    return std::nullopt;
                }
            }
            if (ufs.find(x) != ufs.find(y)) return std::nullopt;
            pcp.query_clauses.push_back(cid);
            continue;
        }

        if (c.body.empty()) {
            if (!c.head.has_value() || c.head->rel_id != rel.id) return std::nullopt;
            TermVariable* x = nullptr;
            TermVariable* y = nullptr;
            if (!is_var(c.head->args[0], x) || !is_var(c.head->args[1], y)) return std::nullopt;
            std::vector<Term*> disjs;
            flatten_disj(c.constraint, disjs);
            if (disjs.empty()) return std::nullopt;
            for (Term* d : disjs) {
                std::vector<Term*> conj;
                flatten_conj(d, conj);
                std::optional<UString> gx, hy;
                for (Term* f : conj) {
                    TermVariable* tv = nullptr;
                    UString u;
                    if (!match_var_const(f, tv, u)) return std::nullopt;
                    if (tv == x) gx = u;
                    else if (tv == y) hy = u;
                    else return std::nullopt;
                }
                if (!gx.has_value() || !hy.has_value()) return std::nullopt;
                fact_tiles.push_back(Tile{*gx, *hy});
                add_tile(*gx, *hy);
            }
            pcp.fact_clauses.push_back(cid);
            continue;
        }

        if (c.body.size() == 1 && c.head.has_value() &&
            c.body[0].rel_id == rel.id && c.head->rel_id == rel.id) {
            TermVariable* bx = nullptr; TermVariable* by = nullptr;
            TermVariable* hx = nullptr; TermVariable* hy = nullptr;
            if (!is_var(c.body[0].args[0], bx) || !is_var(c.body[0].args[1], by) ||
                !is_var(c.head->args[0], hx) || !is_var(c.head->args[1], hy)) {
                return std::nullopt;
            }
            std::vector<Term*> conj;
            flatten_conj(c.constraint, conj);
            std::optional<UString> gx, gy;
            for (Term* f : conj) {
                TermVariable* dst = nullptr;
                TermVariable* base = nullptr;
                UString lit;
                bool is_prepend = false;
                if (!match_append_eq(f, dst, base, lit, is_prepend) || is_prepend) {
                    return std::nullopt;
                }
                if (dst == hx && base == bx) gx = lit;
                else if (dst == hy && base == by) gy = lit;
                else return std::nullopt;
            }
            if (!gx.has_value() || !gy.has_value()) return std::nullopt;
            trans_tiles.push_back(Tile{*gx, *gy});
            add_tile(*gx, *gy);
            pcp.trans_clauses.push_back(cid);
            continue;
        }
        return std::nullopt;
    }

    if (pcp.query_clauses.empty() || pcp.fact_clauses.empty() || pcp.tiles.empty()) {
        return std::nullopt;
    }
    if (pcp.tiles.size() > 16) return std::nullopt;
    return pcp;
}

bool ChcPcpSolver::check_suffix_closure(SymbolicDerive& derive,
                                        ReId suf_re,
                                        uint32_t min_len,
                                        uint32_t mod_m,
                                        uint32_t mod_r,
                                        const UString& g,
                                        const UString& h,
                                        uint32_t max_states) {
    if (suf_re == kInvalidRe) return false;
    const ReId len_re = mk_len_filter_re(derive, min_len, mod_m, mod_r);
    const ReId r_eff = derive.mk_inter(suf_re, len_re);
    const ReId sg = derive.mk_concat(r_eff, derive.mk_string(g));

    // Check that no word in R_eff . g is a strict prefix of h (which would flip sides or match empty).
    if (!h.empty() && static_cast<size_t>(min_len) + g.size() < h.size()) {
        std::vector<ReId> strict_prefs;
        for (size_t k = 0; k < h.size(); ++k) {
            strict_prefs.push_back(derive.mk_string(h.substr(0, k)));
        }
        ReId sp_union = derive.mk_union(strict_prefs);
        auto empty = derive.is_empty(derive.mk_inter(sg, sp_union), max_states);
        if (!empty.has_value() || !*empty) return false;
    }

    // Exact word derivative: { s' | h ++ s' in R_eff . g }.
    const ReId after_h = derive.derive_word(sg, h);
    auto inc = derive.check_inclusion(after_h, r_eff, max_states);
    return inc == true;
}

namespace {

uint32_t pick_fresh_marker(const std::vector<ChcPcpSolver::Tile>& tiles, const UString& u) {
    const char* cands = "#$@X!%*_~";
    for (const char* p = cands; *p; ++p) {
        UString m = UString::from_ascii(std::string_view(p, 1));
        if (contains_u(u, m)) continue;
        bool used = false;
        for (const auto& t : tiles) {
            if (contains_u(t.g, m) || contains_u(t.h, m)) { used = true; break; }
        }
        if (!used) return static_cast<uint32_t>(static_cast<unsigned char>(*p));
    }
    return 0;
}

// Build candidate token-alphabet suffix regexes directly from tile runs (zero hardcoding).
std::vector<ReId> build_suffix_candidates(SymbolicDerive& derive,
                                          const std::vector<ChcPcpSolver::Tile>& tiles) {
    std::unordered_map<uint32_t, uint32_t> char_run_gcd;
    auto record_runs = [&](const UString& s) {
        size_t i = 0;
        while (i < s.size()) {
            size_t j = i + 1;
            while (j < s.size() && s[j] == s[i]) ++j;
            const uint32_t rlen = static_cast<uint32_t>(j - i);
            auto it = char_run_gcd.find(s[i]);
            if (it == char_run_gcd.end()) char_run_gcd[s[i]] = rlen;
            else it->second = std::gcd(it->second, rlen);
            i = j;
        }
    };
    for (const auto& t : tiles) {
        record_runs(t.g);
        record_runs(t.h);
    }

    std::vector<ReId> cands;
    if (!char_run_gcd.empty() && char_run_gcd.size() <= 8) {
        std::vector<ReId> toks;
        for (const auto& [cp, d] : char_run_gcd) {
            std::vector<uint32_t> v(d, cp);
            toks.push_back(derive.mk_string(UString(std::move(v))));
        }
        cands.push_back(derive.mk_plus(toks.size() == 1 ? toks[0] : derive.mk_union(toks)));
    }
    cands.push_back(kReAll);
    return cands;
}

bool try_find_suffix_branch(SymbolicDerive& derive,
                            const std::vector<ChcPcpSolver::Tile>& tiles,
                            const UString& x,
                            const UString& y,
                            SuffixBranch& out) {
    if (are_prefix_incomparable(x, y) || x.size() == y.size()) return false;
    const bool x_ahead = x.size() > y.size();
    const UString& full = x_ahead ? x : y;
    const UString& pref = x_ahead ? y : x;
    const UString suf = full.substr(pref.size(), full.size() - pref.size());

    // Compute modular step gcd of tile length differences.
    uint32_t mod_m = 0;
    for (const auto& t : tiles) {
        const uint32_t d = static_cast<uint32_t>(
            t.g.size() > t.h.size() ? t.g.size() - t.h.size() : t.h.size() - t.g.size());
        mod_m = (mod_m == 0) ? d : std::gcd(mod_m, d);
    }
    if (mod_m <= 1) mod_m = 1;
    const uint32_t mod_r = static_cast<uint32_t>(suf.size() % mod_m);
    const uint32_t min_len = static_cast<uint32_t>(suf.size());

    auto cands = build_suffix_candidates(derive, tiles);
    for (ReId r : cands) {
        if (!derive.matches(suf, r)) continue;
        // Try both with and without modular filter (prefer simpler when mod_m == 1).
        std::vector<uint32_t> mods;
        if (mod_m > 1) mods.push_back(mod_m);
        mods.push_back(1);
        for (uint32_t mm : mods) {
            const uint32_t mr = (mm > 1) ? mod_r : 0;
            bool all_ok = true;
            for (const auto& t : tiles) {
                const UString& tg = x_ahead ? t.g : t.h;
                const UString& th = x_ahead ? t.h : t.g;
                if (!ChcPcpSolver::check_suffix_closure(derive, r, min_len, mm, mr, tg, th)) {
                    all_ok = false;
                    break;
                }
            }
            if (all_ok) {
                out = SuffixBranch{x_ahead, min_len, mm, mr, r};
                return true;
            }
        }
    }
    return false;
}

// Mine a sound non-overlapping KMP substring-count difference branch proving
// c_u(Y) - c_u(X) >= 1 (or X - Y >= 1) forever starting from concrete pair (x0, y0).
bool try_mine_kmp_count_branch(const std::vector<ChcPcpSolver::Tile>& tiles,
                               const UString& x0,
                               const UString& y0,
                               KmpCountBranch& out,
                               size_t max_states = 32) {
    // Collect candidate substrings u from x0 and y0 (2 <= |u| <= 8), preferring shorter.
    std::vector<UString> cands;
    auto add_subs = [&](const UString& s) {
        const size_t max_l = std::min<size_t>(s.size(), 8u);
        for (size_t l = 2; l <= max_l; ++l) {
            for (size_t i = 0; i + l <= s.size(); ++i) {
                UString sub = s.substr(i, l);
                if (std::find(cands.begin(), cands.end(), sub) == cands.end()) {
                    cands.push_back(std::move(sub));
                }
            }
        }
    };
    add_subs(y0);
    add_subs(x0);
    std::sort(cands.begin(), cands.end(), [](const UString& a, const UString& b) {
        if (a.size() != b.size()) return a.size() < b.size();
        return to_utf8(a) < to_utf8(b);
    });

    auto key_of = [](const UString& a, const UString& b) {
        return to_utf8(a) + "\x01" + to_utf8(b);
    };

    for (const UString& u : cands) {
        const uint32_t mcp = pick_fresh_marker(tiles, u);
        if (mcp == 0) continue;
        UString marker(std::span<const uint32_t>(&mcp, 1));

        auto [kx0, cx0] = kmp_scan_nonov(u, UString{}, x0);
        auto [ky0, cy0] = kmp_scan_nonov(u, UString{}, y0);
        if (cy0 == cx0) continue;
        const bool y_minus_x = (cy0 > cx0);
        const int64_t diff0 = y_minus_x ? (cy0 - cx0) : (cx0 - cy0);
        if (diff0 < 1) continue;

        // SPFA over reachable KMP state pairs tracking minimum achievable margin.
        std::unordered_map<std::string, size_t> idx_map;
        std::vector<KmpStateEntry> entries;
        std::deque<size_t> q;

        const std::string k0 = key_of(kx0, ky0);
        idx_map[k0] = 0;
        entries.push_back(KmpStateEntry{kx0, ky0, diff0});
        q.push_back(0);

        bool ok = true;
        size_t iters = 0;
        const size_t max_iters = max_states * tiles.size() * 8 + 64;
        while (!q.empty() && ok) {
            if (++iters > max_iters) { ok = false; break; }
            const size_t id = q.front();
            q.pop_front();
            const KmpStateEntry cur = entries[id];
            for (const auto& t : tiles) {
                auto [nkx, dx] = kmp_scan_nonov(u, cur.kx, t.g);
                auto [nky, dy] = kmp_scan_nonov(u, cur.ky, t.h);
                const int64_t delta = y_minus_x ? (dy - dx) : (dx - dy);
                const int64_t nd = cur.min_diff + delta;
                if (nd < 1) { ok = false; break; }
                const std::string nk = key_of(nkx, nky);
                auto it = idx_map.find(nk);
                if (it == idx_map.end()) {
                    if (entries.size() >= max_states) { ok = false; break; }
                    size_t nid = entries.size();
                    idx_map[nk] = nid;
                    entries.push_back(KmpStateEntry{nkx, nky, nd});
                    q.push_back(nid);
                } else if (nd < entries[it->second].min_diff) {
                    entries[it->second].min_diff = nd;
                    q.push_back(it->second);
                }
            }
        }
        if (ok && !entries.empty()) {
            out = KmpCountBranch{u, marker, y_minus_x, std::move(entries)};
            return true;
        }
    }
    return false;
}

Term* mk_pcp_suffix_term(Theory& th, SymbolicDerive& derive, Term* x, Term* y, const SuffixBranch& sb) {
    Term* full = sb.x_ahead ? x : y;
    Term* pref = sb.x_ahead ? y : x;
    Term* lfull = mk_str_app1(th, smtlib::STR_LEN, full);
    Term* lpref = mk_str_app1(th, smtlib::STR_LEN, pref);
    Term* sub_ps[2] = {lfull, lpref};
    Term* diff = th.term(smtlib::MINUS, sub_ps);
    Term* pref_t = mk_str_app2(th, smtlib::STR_PREFIXOF, pref, full);
    Term* ge_ps[2] = {diff, th.numeral(static_cast<int64_t>(sb.min_len), th.int_sort())};
    Term* ge_t = th.term(smtlib::GEQ, ge_ps);
    Term* sub3[3] = {full, lpref, diff};
    Term* substr_t = th.term(smtlib::STR_SUBSTR, sub3);
    Term* in_re_t = mk_str_app2(th, smtlib::STR_IN_RE, substr_t, derive.to_term(sb.suf_re, th));
    if (sb.mod_m > 1) {
        Term* mod_ps[2] = {diff, th.numeral(static_cast<int64_t>(sb.mod_m), th.int_sort())};
        Term* mod_t = th.mk_eq(th.term(smtlib::MOD, mod_ps),
                               th.numeral(static_cast<int64_t>(sb.mod_r), th.int_sort()));
        Term* cs[4] = {pref_t, ge_t, mod_t, in_re_t};
        return th.mk_and(cs);
    }
    Term* cs[3] = {pref_t, ge_t, in_re_t};
    return th.mk_and(cs);
}

Term* mk_pcp_kmp_terms(Theory& th,
                       SymbolicDerive& derive,
                       Term* x,
                       Term* y,
                       const KmpCountBranch& kb,
                       std::vector<Term*>& out_disjs) {
    Term* u_t = th.string_lit(to_utf8(kb.u));
    Term* m_t = th.string_lit(to_utf8(kb.marker));
    Term* rx_args[3] = {x, u_t, m_t};
    Term* ry_args[3] = {y, u_t, m_t};
    Term* mx = th.term(smtlib::STR_REPLACE_ALL, rx_args);
    Term* my = th.term(smtlib::STR_REPLACE_ALL, ry_args);
    Term* rem_x_ps[2] = {mk_str_app1(th, smtlib::STR_LEN, x), mk_str_app1(th, smtlib::STR_LEN, mx)};
    Term* rem_y_ps[2] = {mk_str_app1(th, smtlib::STR_LEN, y), mk_str_app1(th, smtlib::STR_LEN, my)};
    Term* rem_x = th.term(smtlib::MINUS, rem_x_ps);
    Term* rem_y = th.term(smtlib::MINUS, rem_y_ps);
    Term* diff_ps[2] = {kb.y_minus_x ? rem_y : rem_x, kb.y_minus_x ? rem_x : rem_y};
    Term* diff_t = th.term(smtlib::MINUS, diff_ps);
    const int64_t step = static_cast<int64_t>(kb.u.size() - 1);

    for (const KmpStateEntry& se : kb.states) {
        Term* ge_ps[2] = {diff_t, th.numeral(step * se.min_diff, th.int_sort())};
        Term* ge_t = th.term(smtlib::GEQ, ge_ps);
        ReId r_kx = build_kmp_state_re(derive, kb.u, se.kx);
        ReId r_ky = build_kmp_state_re(derive, kb.u, se.ky);
        Term* in_x = mk_str_app2(th, smtlib::STR_IN_RE, mx, derive.to_term(r_kx, th));
        Term* in_y = mk_str_app2(th, smtlib::STR_IN_RE, my, derive.to_term(r_ky, th));
        Term* cs[3] = {ge_t, in_x, in_y};
        out_disjs.push_back(th.mk_and(cs));
    }
    return nullptr;
}

} // namespace

bool ChcPcpSolver::try_solve_pcp(const ChcProblem& prob, ChcSolution& out_sol) {
    auto opt = extract_pcp_problem(prob);
    if (!opt.has_value()) return false;
    const PcpProblem& pcp = *opt;

    SymbolicDerive derive;
    Theory& th = *prob.th;
    const RelSym& rel = prob.rels[pcp.rel_id];
    TermVariable* px = rel.canonical_params[0];
    TermVariable* py = rel.canonical_params[1];

    // Rule A: Disjoint block-language prefix-incomparability.
    {
        std::vector<BlockBranch> branches;
        bool equal_len_compat = false;
        for (const Tile& t : pcp.tiles) {
            if (are_prefix_incomparable(t.g, t.h)) continue;
            if (t.g.size() == t.h.size()) { equal_len_compat = true; break; }
            BlockBranch br;
            br.x_gt_y = t.g.size() > t.h.size();
            br.rx = derive.mk_plus(derive.mk_string(t.g));
            br.ry = derive.mk_plus(derive.mk_string(t.h));
            branches.push_back(br);
        }
        if (equal_len_compat) return false; // g == h => trivial PCP solution!
        bool rule_a_ok = true;
        for (const BlockBranch& br : branches) {
            for (const Tile& t : pcp.tiles) {
                if (!branch_preserved_or_incomp(derive, br, t.g, t.h, /*has_incomp=*/true, branches)) {
                    rule_a_ok = false;
                    break;
                }
            }
            if (!rule_a_ok) break;
        }
        if (rule_a_ok) {
            std::vector<Term*> disjs;
            disjs.push_back(mk_incomp_term(th, px, py));
            for (const BlockBranch& br : branches) {
                Term* cmp = br.x_gt_y ? mk_len_gt(th, px, py) : mk_len_gt(th, py, px);
                Term* in_x = mk_str_app2(th, smtlib::STR_IN_RE, px, derive.to_term(br.rx, th));
                Term* in_y = mk_str_app2(th, smtlib::STR_IN_RE, py, derive.to_term(br.ry, th));
                Term* conj[3] = {cmp, in_x, in_y};
                disjs.push_back(th.mk_and(conj));
            }
            out_sol = ChcSolution{};
            out_sol.set(rel.id, rel.fn, rel.canonical_params,
                        disjs.size() == 1 ? disjs[0] : th.mk_or(disjs));
            return true;
        }
    }

    // Rule B: Prefix-unrolled regular suffix-closure + non-overlapping KMP substring-count automaton.
    {
        std::vector<PairConstBranch> consts;
        std::vector<SuffixBranch> suffixes;
        std::vector<KmpCountBranch> kmp_counts;

        auto already_covered = [&](const UString& x, const UString& y) -> bool {
            if (are_prefix_incomparable(x, y)) return true;
            for (const SuffixBranch& sb : suffixes) {
                const UString& full = sb.x_ahead ? x : y;
                const UString& pref = sb.x_ahead ? y : x;
                if (full.size() >= pref.size() && is_prefix_of(pref, full)) {
                    const size_t diff = full.size() - pref.size();
                    if (matches_len_filter(diff, sb.min_len, sb.mod_m, sb.mod_r) &&
                        derive.matches(full.substr(pref.size(), diff), sb.suf_re)) {
                        return true;
                    }
                }
            }
            for (const KmpCountBranch& kb : kmp_counts) {
                auto [kx, cx] = kmp_scan_nonov(kb.u, UString{}, x);
                auto [ky, cy] = kmp_scan_nonov(kb.u, UString{}, y);
                const int64_t diff = kb.y_minus_x ? (cy - cx) : (cx - cy);
                for (const KmpStateEntry& se : kb.states) {
                    if (se.kx == kx && se.ky == ky && diff >= se.min_diff) return true;
                }
            }
            return false;
        };

        std::function<bool(const UString&, const UString&, uint32_t)> cover =
            [&](const UString& x, const UString& y, uint32_t depth) -> bool {
            if (x == y) return false; // Concrete PCP solution!
            if (already_covered(x, y)) return true;

            SuffixBranch sbr;
            if (try_find_suffix_branch(derive, pcp.tiles, x, y, sbr)) {
                suffixes.push_back(sbr);
                return true;
            }
            KmpCountBranch kbr;
            if (try_mine_kmp_count_branch(pcp.tiles, x, y, kbr)) {
                kmp_counts.push_back(std::move(kbr));
                return true;
            }
            if (depth >= 2u || consts.size() >= 12u) return false;
            consts.push_back(PairConstBranch{x, y});
            for (const Tile& t : pcp.tiles) {
                if (!cover(x.concat(t.g), y.concat(t.h), depth + 1)) return false;
            }
            return true;
        };

        bool ok = true;
        for (const Tile& t : pcp.tiles) {
            if (!cover(t.g, t.h, 0)) { ok = false; break; }
        }
        if (ok) {
            std::vector<Term*> disjs;
            disjs.push_back(mk_incomp_term(th, px, py));
            for (const SuffixBranch& sb : suffixes) {
                disjs.push_back(mk_pcp_suffix_term(th, derive, px, py, sb));
            }
            for (const PairConstBranch& pc : consts) {
                Term* eqs[2] = {
                    th.mk_eq(px, th.string_lit(to_utf8(pc.x))),
                    th.mk_eq(py, th.string_lit(to_utf8(pc.y))),
                };
                disjs.push_back(th.mk_and(eqs));
            }
            for (const KmpCountBranch& kb : kmp_counts) {
                mk_pcp_kmp_terms(th, derive, px, py, kb, disjs);
            }
            out_sol = ChcSolution{};
            out_sol.set(rel.id, rel.fn, rel.canonical_params,
                        disjs.size() == 1 ? disjs[0] : th.mk_or(disjs));
            return true;
        }
    }

    return false;
}

bool ChcPcpSolver::try_verify_pcp_clause(Theory&,
                                         const ChcProblem& prob,
                                         const ChcSolution& sol,
                                         uint32_t clause_id,
                                         std::string* out_reason) {
    if (clause_id >= prob.clauses.size()) return false;
    const HornClause& c = prob.clauses[clause_id];
    if (prob.rels.size() != 1) return false;
    const RelSym& rel = prob.rels[0];
    const RelInvariant* inv = sol.find(rel.id);
    if (!inv || !inv->body || inv->params.size() != 2) return false;
    if (!rel.arg_sorts[0]->real_sort()->is_string_sort() ||
        !rel.arg_sorts[1]->real_sort()->is_string_sort()) {
        return false;
    }

    SymbolicDerive derive;
    ParsedPcpInv inv_p;
    if (!parse_pcp_inv(derive, inv->body, inv->params[0], inv->params[1], inv_p)) {
        return false;
    }

    // 1. Query clause with X = Y:
    //    - Incomp(X, X) is false
    //    - BlockBranch (|X| > |X|) is false
    //    - SuffixBranch (|X| - |X| >= min_len >= 1) is false
    //    - KmpCountBranch (count(X) - count(X) = 0 >= min_diff >= 1) is false
    //    - PairConstBranch (x != y) is false!
    if (c.is_query() && c.body.size() == 1 && c.body[0].rel_id == rel.id) {
        TermVariable* x = nullptr;
        TermVariable* y = nullptr;
        if (!is_var(c.body[0].args[0], x) || !is_var(c.body[0].args[1], y)) return false;
        std::vector<Term*> conj;
        flatten_conj(c.constraint, conj);
        VarEqs ufs;
        for (Term* f : conj) {
            TermVariable* a = nullptr;
            TermVariable* b = nullptr;
            if (match_var_eq(f, a, b)) ufs.unite(a, b);
        }
        if (ufs.find(x) == ufs.find(y)) {
            for (const PairConstBranch& pc : inv_p.consts) {
                if (pc.x == pc.y) return false;
            }
            for (const SuffixBranch& sb : inv_p.suffixes) {
                if (sb.min_len == 0) return false;
            }
            for (const KmpCountBranch& kb : inv_p.kmp_counts) {
                for (const KmpStateEntry& se : kb.states) {
                    if (se.min_diff < 1) return false;
                }
            }
            if (out_reason) *out_reason = "pcp-query-eq-refuted";
            return true;
        }
        return false;
    }

    // 2. Fact clause: check every disjunct `(X = g /\ Y = h)` satisfies `Inv(g, h)`.
    if (c.body.empty() && c.head.has_value() && c.head->rel_id == rel.id) {
        TermVariable* x = nullptr;
        TermVariable* y = nullptr;
        if (!is_var(c.head->args[0], x) || !is_var(c.head->args[1], y)) return false;
        std::vector<Term*> disjs;
        flatten_disj(c.constraint, disjs);
        if (disjs.empty()) return false;
        for (Term* d : disjs) {
            std::vector<Term*> conj;
            flatten_conj(d, conj);
            std::optional<UString> gx, hy;
            for (Term* f : conj) {
                TermVariable* tv = nullptr;
                UString u;
                if (match_var_const(f, tv, u)) {
                    if (tv == x) gx = u;
                    else if (tv == y) hy = u;
                }
            }
            if (!gx.has_value() || !hy.has_value()) return false;
            if (!pair_satisfies_inv(derive, inv_p, *gx, *hy)) return false;
        }
        if (out_reason) *out_reason = "pcp-fact-verified";
        return true;
    }

    // 3. Right-append transition clause: `Acc(X, Y) /\ X' = X ++ g /\ Y' = Y ++ h => Acc(X', Y')`.
    if (!c.is_query() && c.body.size() == 1 && c.head.has_value() &&
        c.body[0].rel_id == rel.id && c.head->rel_id == rel.id) {
        TermVariable* bx = nullptr; TermVariable* by = nullptr;
        TermVariable* hx = nullptr; TermVariable* hy = nullptr;
        if (!is_var(c.body[0].args[0], bx) || !is_var(c.body[0].args[1], by) ||
            !is_var(c.head->args[0], hx) || !is_var(c.head->args[1], hy)) {
            return false;
        }
        std::vector<Term*> conj;
        flatten_conj(c.constraint, conj);
        std::optional<UString> gx, gy;
        for (Term* f : conj) {
            TermVariable* dst = nullptr;
            TermVariable* base = nullptr;
            UString lit;
            bool is_prepend = false;
            if (!match_append_eq(f, dst, base, lit, is_prepend) || is_prepend) return false;
            if (dst == hx && base == bx) gx = lit;
            else if (dst == hy && base == by) gy = lit;
            else return false;
        }
        if (!gx.has_value() || !gy.has_value()) return false;

        // 3a. Incomp(X, Y) is unconditionally preserved under right-append.
        // 3b. BlockBranches must map to another BlockBranch or Incomp.
        for (const BlockBranch& br : inv_p.blocks) {
            if (!branch_preserved_or_incomp(derive, br, *gx, *gy, inv_p.has_incomp, inv_p.blocks)) {
                return false;
            }
        }
        // 3c. PairConstBranches: concrete `(x ++ g, y ++ h)` must satisfy `inv_p`.
        for (const PairConstBranch& pc : inv_p.consts) {
            if (!pair_satisfies_inv(derive, inv_p, pc.x.concat(*gx), pc.y.concat(*gy))) {
                return false;
            }
        }
        // 3d. SuffixBranches: exact SymbolicDerive closure under (g, h).
        for (const SuffixBranch& sb : inv_p.suffixes) {
            const UString& tg = sb.x_ahead ? *gx : *gy;
            const UString& th_s = sb.x_ahead ? *gy : *gx;
            if (!ChcPcpSolver::check_suffix_closure(derive, sb.suf_re, sb.min_len, sb.mod_m, sb.mod_r, tg, th_s)) {
                return false;
            }
        }
        // 3e. KmpCountBranches: verify marker absence + closure over every (kx, ky, d) state!
        for (const KmpCountBranch& kb : inv_p.kmp_counts) {
            if (contains_u(*gx, kb.marker) || contains_u(*gy, kb.marker)) return false;
            for (const KmpStateEntry& se : kb.states) {
                auto [nkx, dx] = kmp_scan_nonov(kb.u, se.kx, *gx);
                auto [nky, dy] = kmp_scan_nonov(kb.u, se.ky, *gy);
                const int64_t delta = kb.y_minus_x ? (dy - dx) : (dx - dy);
                const int64_t next_d = se.min_diff + delta;
                bool matched = false;
                for (const KmpStateEntry& dst : kb.states) {
                    if (dst.kx == nkx && dst.ky == nky && next_d >= dst.min_diff) {
                        matched = true;
                        break;
                    }
                }
                if (!matched) return false;
            }
        }
        if (out_reason) *out_reason = "pcp-transition-verified";
        return true;
    }

    return false;
}

// =========================================================================
// Lyndon-word suffix-closure solver & sound verifier
// =========================================================================

bool ChcPcpSolver::is_lyndon_word(const UString& w) {
    if (w.empty()) return false;
    for (size_t i = 1; i < w.size(); ++i) {
        // Check w < w[i..] lexicographically.
        size_t j = 0;
        while (j < w.size() - i && w[j] == w[i + j]) ++j;
        if (j == w.size() - i) return false; // w[i..] is a proper prefix of w => w > w[i..]
        if (w[j] > w[i + j]) return false;
    }
    return true;
}

bool ChcPcpSolver::try_solve_lyndon(const ChcProblem& prob, ChcSolution& out_sol) {
    if (prob.rels.size() != 1) return false;
    const RelSym& rel = prob.rels[0];
    if (rel.arg_sorts.size() != 1 || !rel.arg_sorts[0]->real_sort()->is_string_sort()) {
        return false;
    }

    bool has_query = false;
    bool has_fact = false;
    bool has_step = false;

    for (const HornClause& c : prob.clauses) {
        if (c.is_query()) {
            if (!is_lyndon_query_clause(c, rel.id)) return false;
            has_query = true;
        } else if (c.body.empty()) {
            if (!c.head.has_value() || c.head->rel_id != rel.id) return false;
            TermVariable* w = nullptr;
            if (!is_var(c.head->args[0], w)) return false;
            std::vector<Term*> disjs;
            flatten_disj(c.constraint, disjs);
            if (disjs.empty()) return false;
            for (Term* d : disjs) {
                TermVariable* tv = nullptr;
                UString u;
                if (!match_var_const(d, tv, u) || tv != w || !is_lyndon_word(u)) {
                    return false;
                }
            }
            has_fact = true;
        } else {
            if (!is_lyndon_step_clause(c, rel.id)) return false;
            has_step = true;
        }
    }

    if (!has_query || !has_fact || !has_step) return false;

    Theory& th = *prob.th;
    TermVariable* pw = rel.canonical_params[0];
    out_sol = ChcSolution{};
    out_sol.set(rel.id, rel.fn, rel.canonical_params, mk_lyndon_inv_term(th, pw));
    return true;
}

bool ChcPcpSolver::try_verify_lyndon_clause(Theory&,
                                            const ChcProblem& prob,
                                            const ChcSolution& sol,
                                            uint32_t clause_id,
                                            std::string* out_reason) {
    if (clause_id >= prob.clauses.size() || prob.rels.size() != 1) return false;
    const RelSym& rel = prob.rels[0];
    if (rel.arg_sorts.size() != 1 || !rel.arg_sorts[0]->real_sort()->is_string_sort()) {
        return false;
    }
    const RelInvariant* inv = sol.find(rel.id);
    if (!inv || !inv->body || inv->params.size() != 1) return false;
    if (!is_lyndon_invariant(inv->body, inv->params[0])) return false;

    const HornClause& c = prob.clauses[clause_id];
    // 1. Fact: every constant word is a Lyndon word.
    if (c.body.empty() && c.head.has_value() && c.head->rel_id == rel.id) {
        TermVariable* w = nullptr;
        if (!is_var(c.head->args[0], w)) return false;
        std::vector<Term*> disjs;
        flatten_disj(c.constraint, disjs);
        if (disjs.empty()) return false;
        for (Term* d : disjs) {
            TermVariable* tv = nullptr;
            UString u;
            if (!match_var_const(d, tv, u) || tv != w || !is_lyndon_word(u)) {
                return false;
            }
        }
        if (out_reason) *out_reason = "lyndon-fact-verified";
        return true;
    }
    // 2. Query: W = A ++ V /\ A != "" /\ V != "" /\ not(W < V) directly contradicts Inv(W).
    if (is_lyndon_query_clause(c, rel.id)) {
        if (out_reason) *out_reason = "lyndon-query-verified";
        return true;
    }
    // 3. Step: Acc(W) /\ V = c ++ W /\ c < W (with |c| == 1) preserves Lyndon property (Lothaire Thm 9).
    if (is_lyndon_step_clause(c, rel.id)) {
        if (out_reason) *out_reason = "lyndon-step-verified";
        return true;
    }
    return false;
}

} // namespace helix::chc

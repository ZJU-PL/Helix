#include "chc/engines/ice/chc_ice_pcp.hpp"

#include "logic/smtlib_constants.hpp"
#include "logic/term_utils.hpp"

#include <algorithm>
#include <deque>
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

// Parse a PCP invariant disjunct list into (has_incomp, vector<BlockBranch>) over (x, y).
bool parse_pcp_inv(SymbolicDerive& derive,
                   Term* body,
                   Term* x,
                   Term* y,
                   bool& out_has_incomp,
                   std::vector<BlockBranch>& out_branches) {
    out_has_incomp = false;
    out_branches.clear();
    std::vector<Term*> disjs;
    flatten_disj(body, disjs);
    if (disjs.empty()) return false;
    for (Term* d : disjs) {
        Term* ix = nullptr; Term* iy = nullptr;
        if (match_incomp(d, ix, iy) &&
            ((ix == x && iy == y) || (ix == y && iy == x))) {
            out_has_incomp = true;
            continue;
        }
        std::vector<Term*> conj;
        flatten_conj(d, conj);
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
        out_branches.push_back(br);
    }
    return out_has_incomp || !out_branches.empty();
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

bool ChcPcpSolver::try_solve_pcp(const ChcProblem& prob, ChcSolution& out_sol) {
    auto opt = extract_pcp_problem(prob);
    if (!opt.has_value()) return false;
    const PcpProblem& pcp = *opt;

    SymbolicDerive derive;
    std::vector<BlockBranch> branches;
    for (const Tile& t : pcp.tiles) {
        if (are_prefix_incomparable(t.g, t.h)) {
            continue; // Already starts directly in Incomp(X, Y).
        }
        if (t.g.size() == t.h.size()) {
            return false; // Equal-length compatible tile => g == h (trivial PCP solution!).
        }
        BlockBranch br;
        br.x_gt_y = t.g.size() > t.h.size();
        br.rx = derive.mk_plus(derive.mk_string(t.g));
        br.ry = derive.mk_plus(derive.mk_string(t.h));
        branches.push_back(br);
    }

    if (branches.empty()) {
        // Pure Incomp(X, Y) suffices for all tiles!
    } else {
        for (const BlockBranch& br : branches) {
            for (const Tile& t : pcp.tiles) {
                if (!branch_preserved_or_incomp(derive, br, t.g, t.h, /*has_incomp=*/true, branches)) {
                    return false;
                }
            }
        }
    }

    Theory& th = *prob.th;
    const RelSym& rel = prob.rels[pcp.rel_id];
    TermVariable* px = rel.canonical_params[0];
    TermVariable* py = rel.canonical_params[1];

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
    bool has_incomp = false;
    std::vector<BlockBranch> branches;
    if (!parse_pcp_inv(derive, inv->body, inv->params[0], inv->params[1], has_incomp, branches)) {
        return false;
    }

    // 1. Query clause with X = Y: Incomp(X, X) and (|X| > |X|) are both trivially false!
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
            bool ok = has_incomp && are_prefix_incomparable(*gx, *hy);
            if (!ok) {
                for (const BlockBranch& br : branches) {
                    const bool len_ok = br.x_gt_y ? (gx->size() > hy->size())
                                                  : (hy->size() > gx->size());
                    if (len_ok && derive.matches(*gx, br.rx) && derive.matches(*hy, br.ry)) {
                        ok = true;
                        break;
                    }
                }
            }
            if (!ok) return false;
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
        // Incomp(X, Y) is unconditionally preserved under right-append (X ++ g, Y ++ h)!
        for (const BlockBranch& br : branches) {
            if (!branch_preserved_or_incomp(derive, br, *gx, *gy, has_incomp, branches)) {
                return false;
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

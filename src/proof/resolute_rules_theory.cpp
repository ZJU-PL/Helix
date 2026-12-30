#include "proof/resolute_rules_internal.hpp"
#include "convert/smt_affine_term.hpp"

#include <algorithm>
#include <initializer_list>
#include <unordered_map>
#include <unordered_set>

namespace helix::resolute_detail {

namespace {

// Local union-find + weak-equivalence reachability checker over clause literals.
bool check_local_weak_eq_reach(const std::vector<Term*>& lits,
                               Term* start_arr,
                               Term* dest_arr,
                               Term* weak_idx,
                               bool allow_any_store_edge) {
    if (!start_arr || !dest_arr) return false;
    std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> uf;
    auto find = [&](Term* x) -> Term* {
        Term* r = x;
        while (true) {
            auto it = uf.find(r);
            if (it == uf.end() || it->second == r) break;
            r = it->second;
        }
        while (x != r) {
            auto it = uf.find(x);
            Term* p = it->second;
            it->second = r;
            x = p;
        }
        return r;
    };
    auto unite = [&](Term* a, Term* b) {
        Term* ra = find(a); Term* rb = find(b);
        if (ra != rb) uf[ra] = rb;
    };
    std::unordered_set<Term*, TermPtrHash, TermPtrEq> all_terms;
    std::vector<std::pair<Term*, Term*>> pos_eqs;
    auto collect_terms = [&](Term* root) {
        std::vector<Term*> st{root};
        while (!st.empty()) {
            Term* t = unwrap_annot(st.back()); st.pop_back();
            if (!t || !all_terms.insert(t).second) continue;
            if (t->is_application()) {
                for (Term* p : t->as_app()->parameters()) st.push_back(p);
            }
        }
    };
    for (Term* lt : lits) {
        bool neg = false;
        Term* atom = strip_neg(lt, neg);
        Term *a = nullptr, *b = nullptr;
        if (!is_eq_pair(atom, a, b)) continue;
        collect_terms(a); collect_terms(b);
        if (neg) unite(a, b); // negated equality in clause => assumed true
        else pos_eqs.emplace_back(a, b);
    }
    collect_terms(start_arr);
    collect_terms(dest_arr);
    if (weak_idx) collect_terms(weak_idx);

    // Run O(n log n) hash-table congruence closure on store/select applications over assumed equalities
    // (e.g. store(b, 0, 0) == store(b, y, y) when 0 = y).
    {
        struct AppSig {
            FunctionSymbol* fn;
            std::vector<Term*> args;
            bool operator==(const AppSig& o) const noexcept { return fn == o.fn && args == o.args; }
        };
        struct AppSigHash {
            size_t operator()(const AppSig& k) const noexcept {
                size_t h = hash_utils::hash_ptr(k.fn);
                for (Term* a : k.args) h ^= hash_utils::hash_ptr(a) + 0x9e3779b97f4a7c15ULL + (h << 6) + (h >> 2);
                return h;
            }
        };
        std::vector<Term*> apps;
        std::unordered_map<Term*, std::vector<Term*>, TermPtrHash, TermPtrEq> parents;
        std::unordered_set<Term*, TermPtrHash, TermPtrEq> app_seen;
        for (Term* t : all_terms) {
            if (t->is_application() && t->as_app()->num_params() > 0 &&
                (t->as_app()->function()->name() == smtlib::STORE ||
                 t->as_app()->function()->name() == smtlib::SELECT)) {
                apps.push_back(t);
                app_seen.clear();
                for (Term* p : t->as_app()->parameters()) {
                    Term* rp = find(p);
                    if (app_seen.insert(rp).second) parents[rp].push_back(t);
                }
            }
        }
        std::unordered_map<AppSig, Term*, AppSigHash> sig;
        std::vector<std::pair<Term*, Term*>> pending;
        auto rehash = [&](Term* t) {
            auto* app = t->as_app();
            AppSig k{app->function(), {}};
            k.args.reserve(app->num_params());
            for (Term* p : app->parameters()) k.args.push_back(find(p));
            auto [it, ins] = sig.emplace(std::move(k), t);
            if (!ins && find(it->second) != find(t)) pending.emplace_back(it->second, t);
        };
        for (Term* t : apps) rehash(t);
        size_t steps = 0;
        while (!pending.empty() && steps < 100000) {
            ++steps;
            auto [a, b] = pending.back();
            pending.pop_back();
            Term* ra = find(a);
            Term* rb = find(b);
            if (ra == rb) continue;
            auto it_a = parents.find(ra);
            auto it_b = parents.find(rb);
            size_t sa = (it_a != parents.end()) ? it_a->second.size() : 0;
            size_t sb = (it_b != parents.end()) ? it_b->second.size() : 0;
            if (sa > sb) { std::swap(ra, rb); std::swap(it_a, it_b); }
            uf[ra] = rb;
            if (it_a != parents.end()) {
                std::vector<Term*> mv = std::move(it_a->second);
                parents.erase(it_a);
                auto& dst = parents[rb];
                for (Term* p : mv) {
                    dst.push_back(p);
                    rehash(p);
                }
            }
        }
    }

    if (find(start_arr) == find(dest_arr)) return true;

    // Collect store edges (store_rep <-> base_rep) guarded by weak_idx == k in pos_eqs (if weak_idx != nullptr)
    auto idx_guarded = [&](Term* k) -> bool {
        if (allow_any_store_edge || !weak_idx) return true;
        Term* rw = find(weak_idx);
        Term* rk = find(k);
        if (rw == rk) return false;
        for (auto [pa, pb] : pos_eqs) {
            Term* rpa = find(pa); Term* rpb = find(pb);
            if ((rpa == rw && rpb == rk) || (rpa == rk && rpb == rw)) return true;
        }
        return false;
    };

    std::unordered_map<Term*, std::vector<Term*>, TermPtrHash, TermPtrEq> adj;
    for (Term* t : all_terms) {
        Term *base = nullptr, *idx = nullptr, *val = nullptr;
        if (!is_store_term(t, base, idx, val)) continue;
        if (!idx_guarded(idx)) continue;
        Term* rs = find(t);
        Term* rb = find(base);
        if (rs != rb) {
            adj[rs].push_back(rb);
            adj[rb].push_back(rs);
        }
    }
    Term* rs = find(start_arr);
    Term* rd = find(dest_arr);
    std::unordered_set<Term*, TermPtrHash, TermPtrEq> vis{rs};
    std::vector<Term*> q{rs};
    for (size_t i = 0; i < q.size(); ++i) {
        Term* u = q[i];
        auto it = adj.find(u);
        if (it == adj.end()) continue;
        for (Term* v : it->second) {
            if (v == rd) return true;
            if (vis.insert(v).second) q.push_back(v);
        }
    }
    return false;
}

bool has_dt_subterm_cycle(Term* root, Term* target, bool strict) {
    if (!root || !target) return false;
    if (!strict && root == target) return true;
    root = unwrap_annot(root);
    if (!root || !root->is_application()) return false;
    if (!root->as_app()->function()->is_constructor()) return false;
    for (Term* p : root->as_app()->parameters()) {
        if (has_dt_subterm_cycle(p, target, false)) return true;
    }
    return false;
}

} // namespace

bool verify_array_axiom(ResoluteRule rule, const std::vector<Term*>& lits, std::string& out_error) {
    switch (rule) {
    case ResoluteRule::SELECTSTORE1:
        if (lits.size() == 1) {
            bool neg = false; Term* atom = strip_neg(lits[0], neg);
            Term *a = nullptr, *b = nullptr;
            if (!neg && is_eq_pair(atom, a, b)) {
                auto match_ss1 = [](Term* sel, Term* val) -> bool {
                    Term *arr = nullptr, *idx = nullptr;
                    if (!is_select_term(sel, arr, idx)) return false;
                    Term *base = nullptr, *si = nullptr, *sv = nullptr;
                    return is_store_term(arr, base, si, sv) && si == idx && sv == val;
                };
                if (match_ss1(a, b) || match_ss1(b, a)) return true;
            }
            out_error = ":selectstore1 unit clause does not match (= (select (store a i v) i) v)";
            return false;
        }
        for (Term* l : lits) {
            bool neg = false; Term* atom = strip_neg(l, neg);
            Term *a = nullptr, *b = nullptr;
            if (neg || !is_eq_pair(atom, a, b)) continue;
            auto match_ss1_eq = [&](Term* sel, Term* val) -> bool {
                Term *arr = nullptr, *idx = nullptr;
                if (!is_select_term(sel, arr, idx)) return false;
                // Walk all store terms in the clause connected via negated equalities
                std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen;
                std::vector<Term*> st(lits.begin(), lits.end());
                while (!st.empty()) {
                    Term* t = unwrap_annot(st.back()); st.pop_back();
                    if (!t || !seen.insert(t).second) continue;
                    Term *base = nullptr, *si = nullptr, *sv = nullptr;
                    if (is_store_term(t, base, si, sv) && sv == val &&
                        check_local_weak_eq_reach(lits, arr, t, nullptr, false) &&
                        check_local_weak_eq_reach(lits, si, idx, nullptr, false)) {
                        return true;
                    }
                    if (t->is_application()) {
                        for (Term* p : t->as_app()->parameters()) st.push_back(p);
                    }
                }
                return false;
            };
            if (match_ss1_eq(a, b) || match_ss1_eq(b, a)) return true;
        }
        out_error = ":selectstore1 clause failed exact store/select reachability check";
        return false;
    case ResoluteRule::SELECTSTORE2:
        if (lits.size() == 2) {
            auto match_ss2 = [](Term* eq_idx, Term* eq_row) -> bool {
                bool ni = false, nr = false;
                Term* ai = strip_neg(eq_idx, ni);
                Term* ar = strip_neg(eq_row, nr);
                Term *ia = nullptr, *ib = nullptr, *ra = nullptr, *rb = nullptr;
                if (ni || nr || !is_eq_pair(ai, ia, ib) || !is_eq_pair(ar, ra, rb)) return false;
                auto mr = [&](Term* s_sto, Term* s_base) -> bool {
                    Term *sto = nullptr, *j1 = nullptr, *b_arr = nullptr, *j2 = nullptr;
                    if (!is_select_term(s_sto, sto, j1) || !is_select_term(s_base, b_arr, j2)) return false;
                    Term *sb = nullptr, *si = nullptr, *sv = nullptr;
                    if (j1 != j2 || !is_store_term(sto, sb, si, sv) || sb != b_arr) return false;
                    return (ia == si && ib == j1) || (ia == j1 && ib == si);
                };
                return mr(ra, rb) || mr(rb, ra);
            };
            if (match_ss2(lits[0], lits[1]) || match_ss2(lits[1], lits[0])) return true;
            out_error = ":selectstore2 2-literal clause does not match (= i j) \\/ (= (select (store a i v) j) (select a j))";
            return false;
        }
        for (Term* l : lits) {
            bool neg = false; Term* atom = strip_neg(l, neg);
            Term *a = nullptr, *b = nullptr;
            if (neg || !is_eq_pair(atom, a, b)) continue;
            Term *sa1 = nullptr, *si1 = nullptr, *sa2 = nullptr, *si2 = nullptr;
            if (!is_select_term(a, sa1, si1) || !is_select_term(b, sa2, si2)) continue;
            if (check_local_weak_eq_reach(lits, sa1, sa2, si1, false) ||
                check_local_weak_eq_reach(lits, sa1, sa2, si2, false)) {
                return true;
            }
        }
        out_error = ":selectstore2 clause failed weak-i select reachability check";
        return false;
    case ResoluteRule::EXTDIFF:
        if (lits.size() == 2) {
            auto match_ext = [](Term* eq_ab, Term* neq_sel) -> bool {
                bool np = false, nn = false;
                Term* ap = strip_neg(eq_ab, np);
                Term* an = strip_neg(neq_sel, nn);
                Term *a = nullptr, *b = nullptr, *s0 = nullptr, *s1 = nullptr;
                if (np || !nn || !is_eq_pair(ap, a, b) || !a->sort()->real_sort()->is_array_sort()) return false;
                if (!is_eq_pair(an, s0, s1)) return false;
                auto is_diff_of = [&](Term* d) -> bool {
                    d = unwrap_annot(d);
                    if (!d || !d->is_application() || d->as_app()->function()->name() != smtlib::DIFF ||
                        d->as_app()->num_params() != 2) return false;
                    Term* d0 = unwrap_annot(d->as_app()->param(0));
                    Term* d1 = unwrap_annot(d->as_app()->param(1));
                    return (d0 == a && d1 == b) || (d0 == b && d1 == a);
                };
                Term *a0 = nullptr, *i0 = nullptr, *a1 = nullptr, *i1 = nullptr;
                if (is_select_term(s0, a0, i0) && is_select_term(s1, a1, i1) &&
                    i0 == i1 && is_diff_of(i0) && ((a0 == a && a1 == b) || (a0 == b && a1 == a))) {
                    return true;
                }
                // Also allow exact 1-store extensionality: (= base (store base k v)) \/ (not (= (select base k) v)).
                auto match_es1 = [&](Term* base, Term* sto) -> bool {
                    Term *sb = nullptr, *sk = nullptr, *sv = nullptr;
                    if (!is_store_term(sto, sb, sk, sv) || sb != base) return false;
                    auto chk = [&](Term* sl, Term* vl) -> bool {
                        Term *sa = nullptr, *si = nullptr;
                        return is_select_term(sl, sa, si) && sa == base && si == sk && vl == sv;
                    };
                    return chk(s0, s1) || chk(s1, s0);
                };
                return match_es1(a, b) || match_es1(b, a);
            };
            if (match_ext(lits[0], lits[1]) || match_ext(lits[1], lits[0])) return true;
            out_error = ":extdiff 2-literal clause does not match extDiff or extStore1 axiom";
            return false;
        }
        for (Term* l : lits) {
            bool neg = false; Term* atom = strip_neg(l, neg);
            Term *a = nullptr, *b = nullptr;
            if (neg || !is_eq_pair(atom, a, b) || !a->sort()->real_sort()->is_array_sort()) continue;
            if (check_local_weak_eq_reach(lits, a, b, nullptr, true)) return true;
        }
        out_error = ":extdiff multi-literal clause failed weak-equivalence check";
        return false;
    case ResoluteRule::CONST:
        if (lits.size() == 1) {
            bool neg = false; Term* atom = strip_neg(lits[0], neg);
            Term *a = nullptr, *b = nullptr;
            if (!neg && is_eq_pair(atom, a, b)) {
                auto match_c = [](Term* sel, Term* val) -> bool {
                    Term *arr = nullptr, *idx = nullptr, *cv = nullptr;
                    return is_select_term(sel, arr, idx) && is_const_arr_term(arr, cv) && cv == val;
                };
                if (match_c(a, b) || match_c(b, a)) return true;
            }
            out_error = ":const unit clause does not match (= (select (const v) i) v)";
            return false;
        }
        // Exact constArrayEq: `(not (= (const v1) (const v2))) \/ (= v1 v2)`.
        if (lits.size() == 2) {
            auto match_ceq = [](Term* neg_eq, Term* pos_eq) -> bool {
                bool nn = false, np = false;
                Term* an = strip_neg(neg_eq, nn);
                Term* ap = strip_neg(pos_eq, np);
                Term *a0 = nullptr, *a1 = nullptr, *p0 = nullptr, *p1 = nullptr;
                if (!nn || np || !is_eq_pair(an, a0, a1) || !is_eq_pair(ap, p0, p1)) return false;
                Term *v0 = nullptr, *v1 = nullptr;
                if (!is_const_arr_term(a0, v0) || !is_const_arr_term(a1, v1)) return false;
                return (p0 == v0 && p1 == v1) || (p0 == v1 && p1 == v0);
            };
            if (match_ceq(lits[0], lits[1]) || match_ceq(lits[1], lits[0])) return true;
        }
        for (Term* l : lits) {
            bool neg = false; Term* atom = strip_neg(l, neg);
            Term *a = nullptr, *b = nullptr;
            if (neg || !is_eq_pair(atom, a, b)) continue;
            auto match_c_reach = [&](Term* sel, Term* val) -> bool {
                Term *arr = nullptr, *idx = nullptr;
                if (!is_select_term(sel, arr, idx)) return false;
                std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen;
                std::vector<Term*> st(lits.begin(), lits.end());
                while (!st.empty()) {
                    Term* t = unwrap_annot(st.back()); st.pop_back();
                    if (!t || !seen.insert(t).second) continue;
                    Term* cv = nullptr;
                    if (is_const_arr_term(t, cv) && cv == val &&
                        check_local_weak_eq_reach(lits, arr, t, idx, false)) {
                        return true;
                    }
                    if (t->is_application()) {
                        for (Term* p : t->as_app()->parameters()) st.push_back(p);
                    }
                }
                return false;
            };
            if (match_c_reach(a, b) || match_c_reach(b, a)) return true;
        }
        out_error = ":const clause failed weak-i path check to const(v)";
        return false;
    case ResoluteRule::CONST_WEAKEQ: {
        std::vector<std::pair<Term*, Term*>> const_arrs; // (const_term, value)
        std::vector<std::pair<Term*, Term*>> pos_eqs;
        std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen;
        std::vector<Term*> st;
        for (Term* l : lits) {
            bool neg = false; Term* atom = strip_neg(l, neg);
            Term *a = nullptr, *b = nullptr;
            if (is_eq_pair(atom, a, b) && !neg) pos_eqs.emplace_back(a, b);
            st.push_back(l);
        }
        while (!st.empty()) {
            Term* t = unwrap_annot(st.back()); st.pop_back();
            if (!t || !seen.insert(t).second) continue;
            Term* cv = nullptr;
            if (is_const_arr_term(t, cv)) const_arrs.emplace_back(t, cv);
            if (t->is_application()) {
                for (Term* p : t->as_app()->parameters()) st.push_back(p);
            }
        }
        if (!pos_eqs.empty() && const_arrs.size() >= 2) {
            for (size_t i = 0; i < const_arrs.size(); ++i) {
                for (size_t j = i + 1; j < const_arrs.size(); ++j) {
                    if (!check_local_weak_eq_reach(lits, const_arrs[i].first, const_arrs[j].first, nullptr, true)) {
                        continue;
                    }
                    for (auto [pa, pb] : pos_eqs) {
                        if (check_local_weak_eq_reach(lits, pa, const_arrs[i].second, nullptr, false) &&
                            check_local_weak_eq_reach(lits, pb, const_arrs[j].second, nullptr, false)) return true;
                        if (check_local_weak_eq_reach(lits, pb, const_arrs[i].second, nullptr, false) &&
                            check_local_weak_eq_reach(lits, pa, const_arrs[j].second, nullptr, false)) return true;
                    }
                }
            }
            out_error = ":const-weakeq const arrays are not connected by equality/store path matching conclusion";
            return false;
        }
        out_error = ":const-weakeq requires two const arrays connected by equality/store path";
        return false;
    }
    case ResoluteRule::READ_CONST_WEAKEQ: {
        for (Term* l : lits) {
            bool neg = false; Term* atom = strip_neg(l, neg);
            Term *a = nullptr, *b = nullptr;
            if (neg || !is_eq_pair(atom, a, b)) continue;
            Term *sa = nullptr, *si = nullptr;
            bool la = is_select_term(a, sa, si);
            bool lb = is_select_term(b, sa, si);
            if (!la && !lb) continue;
            Term* sel_u = unwrap_annot(la ? a : b);
            Term* arr = sel_u->as_app()->param(0);
            Term* idx = sel_u->as_app()->param(1);
            Term* val = la ? b : a;
            // Find const(val) in clause terms
            std::vector<Term*> st(lits.begin(), lits.end());
            std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen;
            while (!st.empty()) {
                Term* t = unwrap_annot(st.back()); st.pop_back();
                if (!t || !seen.insert(t).second) continue;
                Term* cv = nullptr;
                if (is_const_arr_term(t, cv) && cv == val) {
                    if (check_local_weak_eq_reach(lits, arr, t, idx, false)) return true;
                }
                if (t->is_application()) {
                    for (Term* p : t->as_app()->parameters()) st.push_back(p);
                }
            }
            out_error = ":read-const-weakeq failed weak-i path check to const(v)";
            return false;
        }
        out_error = ":read-const-weakeq missing positive select equality";
        return false;
    }
    case ResoluteRule::READ_OVER_WEAKEQ: {
        for (Term* l : lits) {
            bool neg = false; Term* atom = strip_neg(l, neg);
            Term *a = nullptr, *b = nullptr;
            if (neg || !is_eq_pair(atom, a, b)) continue;
            Term *sa1 = nullptr, *si1 = nullptr, *sa2 = nullptr, *si2 = nullptr;
            if (!is_select_term(a, sa1, si1) || !is_select_term(b, sa2, si2)) continue;
            if (check_local_weak_eq_reach(lits, sa1, sa2, si1, false) ||
                check_local_weak_eq_reach(lits, sa1, sa2, si2, false)) {
                return true;
            }
            out_error = ":read-over-weakeq failed weak-i path check";
            return false;
        }
        out_error = ":read-over-weakeq missing positive select-select equality";
        return false;
    }
    case ResoluteRule::WEAKEQ_EXT: {
        for (Term* l : lits) {
            bool neg = false; Term* atom = strip_neg(l, neg);
            Term *a = nullptr, *b = nullptr;
            if (neg || !is_eq_pair(atom, a, b) || !a->sort()->real_sort()->is_array_sort()) continue;
            if (check_local_weak_eq_reach(lits, a, b, nullptr, true)) return true;
            out_error = ":weakeq-ext failed weak-equivalence path check";
            return false;
        }
        out_error = ":weakeq-ext missing positive array equality";
        return false;
    }
        default:
            out_error = "Unhandled array rule in verify_array_axiom: " + std::string(resolute_rule_name(rule));
            return false;
    }
}

bool verify_dt_axiom(Theory& th, ResoluteRule rule, const std::vector<Term*>& lits, std::string& out_error) {
    if (lits.empty()) {
        out_error = std::string(resolute_rule_name(rule)) + " axiom has empty clause";
        return false;
    }
    auto is_tester = [](Term* t, std::string_view& out_ctor, Term*& out_arg) -> bool {
        t = unwrap_annot(t);
        if (t && t->is_application() && t->as_app()->function()->is_tester() && t->as_app()->num_params() == 1) {
            auto idxs = t->as_app()->function()->indices();
            if (!idxs.empty()) { out_ctor = idxs[0]; out_arg = t->as_app()->param(0); return true; }
        }
        return false;
    };
    switch (rule) {
        case ResoluteRule::DT_PROJECT: {
            for (Term* l : lits) {
                bool neg = false; Term* atom = strip_neg(l, neg);
                Term *a = nullptr, *b = nullptr;
                if (neg || !is_eq_pair(atom, a, b)) continue;
                auto check_pair = [&](Term* sel_t, Term* rhs_t) -> int {
                    sel_t = unwrap_annot(sel_t);
                    if (!sel_t || !sel_t->is_application()) return 0;
                    if (sel_t->as_app()->function()->is_selector() &&
                        sel_t->as_app()->num_params() == 1) {
                        Term* inner = unwrap_annot(sel_t->as_app()->param(0));
                        auto check_ctor_eq = [&](Term* ctor_t) -> int {
                            ctor_t = unwrap_annot(ctor_t);
                            if (!ctor_t || !ctor_t->is_application() || !ctor_t->as_app()->function()->is_constructor()) return 0;
                            Sort* ds = ctor_t->sort()->real_sort();
                            if (!ds->is_datatype_sort()) return 0;
                            std::string_view ctor_nm = ctor_t->as_app()->function()->name();
                            std::string_view sel_nm = sel_t->as_app()->function()->name();
                            for (const auto& c : ds->symbol()->dt_constructors()) {
                                if (c.name == ctor_nm) {
                                    for (size_t i = 0; i < c.selectors.size(); ++i) {
                                        if (c.selectors[i] == sel_nm) {
                                            if (i < ctor_t->as_app()->num_params() &&
                                                unwrap_annot(ctor_t->as_app()->param(i)) == unwrap_annot(rhs_t)) return 2;
                                            return -1;
                                        }
                                    }
                                    return -1; // selector does not belong to this constructor
                                }
                            }
                            return 0;
                        };
                        if (inner && inner->is_application() && inner->as_app()->function()->is_constructor()) {
                            return check_ctor_eq(inner);
                        }
                        // 2-literal indirect projection: `(not (= inner (C ...))) \/ (= (sel_k inner) a_k)`.
                        for (Term* ol : lits) {
                            bool oneg = false;
                            Term* oat = strip_neg(ol, oneg);
                            Term *oa = nullptr, *ob = nullptr;
                            if (!oneg || !is_eq_pair(oat, oa, ob)) continue;
                            if (unwrap_annot(oa) == inner) {
                                int rc = check_ctor_eq(ob);
                                if (rc == 2) return 2;
                            } else if (unwrap_annot(ob) == inner) {
                                int rc = check_ctor_eq(oa);
                                if (rc == 2) return 2;
                            }
                        }
                        return 0;
                    }
                    return 0;
                };
                int r1 = check_pair(a, b);
                int r2 = check_pair(b, a);
                if (r1 == 2 || r2 == 2) return true;
                if (r1 == -1 || r2 == -1) {
                    out_error = ":dt-project selector/constructor argument mismatch";
                    return false;
                }
                if (r1 == 1 || r2 == 1) return true;
            }
            out_error = ":dt-project missing selector equality";
            return false;
        }
        case ResoluteRule::DT_TEST_PLUS: {
            for (Term* l : lits) {
                bool neg = false; Term* atom = strip_neg(l, neg);
                std::string_view cname; Term* arg = nullptr;
                if (!neg && is_tester(atom, cname, arg)) {
                    arg = unwrap_annot(arg);
                    if (arg && arg->is_application() && arg->as_app()->function()->is_constructor()) {
                        if (arg->as_app()->function()->name() != cname) {
                            out_error = ":dt-test+ tester does not match constructor";
                            return false;
                        }
                    }
                    return true;
                }
                Term *a = nullptr, *b = nullptr;
                if (!neg && is_eq_pair(atom, a, b)) {
                    if (a == th.true_term() && is_tester(b, cname, arg)) return true;
                    if (b == th.true_term() && is_tester(a, cname, arg)) return true;
                }
            }
            out_error = ":dt-test+ missing positive tester literal";
            return false;
        }
        case ResoluteRule::DT_TEST_MINUS: {
            for (Term* l : lits) {
                bool neg = false; Term* atom = strip_neg(l, neg);
                std::string_view cname; Term* arg = nullptr;
                if (neg && is_tester(atom, cname, arg)) {
                    arg = unwrap_annot(arg);
                    if (arg && arg->is_application() && arg->as_app()->function()->is_constructor()) {
                        if (arg->as_app()->function()->name() == cname) {
                            out_error = ":dt-test- tester matches same constructor";
                            return false;
                        }
                    }
                    return true;
                }
                Term *a = nullptr, *b = nullptr;
                if (!neg && is_eq_pair(atom, a, b)) {
                    if (a == th.false_term() && is_tester(b, cname, arg)) return true;
                    if (b == th.false_term() && is_tester(a, cname, arg)) return true;
                }
            }
            out_error = ":dt-test- missing negative tester literal";
            return false;
        }
        case ResoluteRule::DT_EXHAUST: {
            std::unordered_set<std::string_view> seen_ctors;
            Sort* dt_sort = nullptr;
            for (Term* l : lits) {
                bool neg = false; Term* atom = strip_neg(l, neg);
                std::string_view cname; Term* arg = nullptr;
                bool matched = false;
                if (!neg && is_tester(atom, cname, arg)) {
                    matched = true;
                } else if (!neg) {
                    Term *a = nullptr, *b = nullptr;
                    if (is_eq_pair(atom, a, b)) {
                        if (a == th.true_term() && is_tester(b, cname, arg)) matched = true;
                        else if (b == th.true_term() && is_tester(a, cname, arg)) matched = true;
                    }
                }
                if (matched) {
                    seen_ctors.insert(cname);
                    if (!dt_sort && arg) dt_sort = arg->sort()->real_sort();
                }
            }
            if (dt_sort && dt_sort->is_datatype_sort()) {
                for (const auto& c : dt_sort->symbol()->dt_constructors()) {
                    if (!seen_ctors.count(c.name)) {
                        out_error = ":dt-exhaust missing constructor tester: " + std::string(c.name);
                        return false;
                    }
                }
                return true;
            }
            out_error = ":dt-exhaust missing datatype tester literals";
            return false;
        }
        case ResoluteRule::DT_ACYCLIC: {
            // Soundness: collect assumed equalities `(not (= a b))` and check that some term
            // reaches a strict constructor subterm of itself through assumed equalities + ctor edges.
            std::unordered_map<Term*, std::vector<Term*>, TermPtrHash, TermPtrEq> eq_adj;
            std::vector<Term*> nodes;
            std::unordered_set<Term*, TermPtrHash, TermPtrEq> node_set;
            auto add_node = [&](Term* t) {
                t = unwrap_annot(t);
                if (t && node_set.insert(t).second) nodes.push_back(t);
            };
            for (Term* l : lits) {
                bool neg = false; Term* atom = strip_neg(l, neg);
                Term *a = nullptr, *b = nullptr;
                if (neg && is_eq_pair(atom, a, b)) {
                    a = unwrap_annot(a); b = unwrap_annot(b);
                    if (has_dt_subterm_cycle(a, b, true) || has_dt_subterm_cycle(b, a, true)) return true;
                    eq_adj[a].push_back(b);
                    eq_adj[b].push_back(a);
                    add_node(a); add_node(b);
                }
            }
            for (Term* start : nodes) {
                std::unordered_set<Term*, TermPtrHash, TermPtrEq> vis0{start}, vis1;
                std::vector<std::pair<Term*, bool>> q{{start, false}};
                for (size_t qi = 0; qi < q.size() && qi < 1024; ++qi) {
                    auto [u, strict] = q[qi];
                    if (strict && u == start) return true;
                    if (auto it = eq_adj.find(u); it != eq_adj.end()) {
                        for (Term* v : it->second) {
                            auto& vs = strict ? vis1 : vis0;
                            if (vs.insert(v).second) q.emplace_back(v, strict);
                        }
                    }
                    if (u->is_application() && u->as_app()->function()->is_constructor()) {
                        for (Term* ch : u->as_app()->parameters()) {
                            Term* cu = unwrap_annot(ch);
                            if (cu && vis1.insert(cu).second) q.emplace_back(cu, true);
                        }
                    }
                }
            }
            out_error = ":dt-acyclic missing strict constructor subterm cycle";
            return false;
        }
        case ResoluteRule::DT_CONS: {
            // Exact shapes matching DataTypeRules.dtCons & datatype_theory.cpp (dtDistinct / dtInject / dtAcyclic):
            // 1) Two distinct constructors C1(...) and C2(...) reachable via assumed equalities `(not (= a b))`.
            // 2) Two same-constructor apps C(a_0...) and C(b_0...) reachable via assumed equalities with `(= a_k b_k)`.
            // 3) `(cl (not ((_ is C) u)) (= (C (sel_i u) ...) u))` constructor reconstruction.
            // 4) Strict constructor cycle across assumed equalities `(not (= a b))`.
            auto is_ctor_app = [](Term* t) -> ApplicationTerm* {
                t = unwrap_annot(t);
                return (t && t->is_application() && t->as_app()->function()->is_constructor()) ? t->as_app() : nullptr;
            };
            auto is_recon = [&](Term* ctor_t, Term* u_t, std::string_view cname) -> bool {
                auto* ca = is_ctor_app(ctor_t);
                if (!ca || ca->function()->name() != cname) return false;
                Sort* ds = ca->sort()->real_sort();
                if (!ds->is_datatype_sort()) return false;
                for (const auto& c : ds->symbol()->dt_constructors()) {
                    if (c.name != cname) continue;
                    if (ca->num_params() != c.selectors.size()) return false;
                    for (size_t i = 0; i < c.selectors.size(); ++i) {
                        Term* ai = unwrap_annot(ca->param(i));
                        if (!ai || !ai->is_application() || ai->as_app()->num_params() != 1 ||
                            !ai->as_app()->function()->is_selector() ||
                            ai->as_app()->function()->name() != c.selectors[i] ||
                            unwrap_annot(ai->as_app()->param(0)) != unwrap_annot(u_t)) return false;
                    }
                    return true;
                }
                return false;
            };
            std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> uf;
            std::unordered_map<Term*, std::vector<Term*>, TermPtrHash, TermPtrEq> eq_adj;
            std::vector<Term*> nodes;
            std::unordered_set<Term*, TermPtrHash, TermPtrEq> node_set;
            auto uf_find = [&](auto&& self, Term* t) -> Term* {
                auto it = uf.find(t);
                if (it == uf.end() || it->second == t) return t;
                return it->second = self(self, it->second);
            };
            auto uf_add = [&](Term* t) {
                t = unwrap_annot(t);
                if (t && node_set.insert(t).second) { uf[t] = t; nodes.push_back(t); }
            };
            for (Term* l : lits) {
                bool neg = false; Term* atom = strip_neg(l, neg);
                Term *a = nullptr, *b = nullptr;
                if (neg && is_eq_pair(atom, a, b)) {
                    a = unwrap_annot(a); b = unwrap_annot(b);
                    uf_add(a); uf_add(b);
                    eq_adj[a].push_back(b);
                    eq_adj[b].push_back(a);
                    Term* ra = uf_find(uf_find, a);
                    Term* rb = uf_find(uf_find, b);
                    if (ra != rb) uf[ra] = rb;
                    if (has_dt_subterm_cycle(a, b, true) || has_dt_subterm_cycle(b, a, true)) return true;
                }
                std::string_view cn; Term* targ = nullptr;
                bool is_neg_t = (neg && is_tester(atom, cn, targ));
                if (!is_neg_t && neg && is_eq_pair(atom, a, b)) {
                    if (unwrap_annot(a) == th.true_term() && is_tester(b, cn, targ)) is_neg_t = true;
                    else if (unwrap_annot(b) == th.true_term() && is_tester(a, cn, targ)) is_neg_t = true;
                }
                if (is_neg_t) {
                    for (Term* pl : lits) {
                        bool pn = false; Term* pat = strip_neg(pl, pn);
                        Term *pa = nullptr, *pb = nullptr;
                        if (pn || !is_eq_pair(pat, pa, pb)) continue;
                        if (is_recon(pa, targ, cn) && unwrap_annot(pb) == unwrap_annot(targ)) return true;
                        if (is_recon(pb, targ, cn) && unwrap_annot(pa) == unwrap_annot(targ)) return true;
                    }
                }
            }
            auto uf_merge = [&](Term* x, Term* y) {
                Term* rx = uf_find(uf_find, x);
                Term* ry = uf_find(uf_find, y);
                if (rx != ry) { uf[rx] = ry; return true; }
                return false;
            };
            // Collect all subterms of nodes so congruence closure catches `(f a) = (f b)` from `a = b`.
            std::vector<Term*> cc_nodes = nodes;
            std::unordered_set<Term*, TermPtrHash, TermPtrEq> cc_seen = node_set;
            for (size_t ni = 0; ni < cc_nodes.size() && cc_nodes.size() < 4096; ++ni) {
                Term* cur = cc_nodes[ni];
                if (cur && cur->is_application()) {
                    for (Term* ch : cur->as_app()->parameters()) {
                        Term* cu = unwrap_annot(ch);
                        if (cu && cc_seen.insert(cu).second) {
                            uf[cu] = cu;
                            cc_nodes.push_back(cu);
                        }
                    }
                }
            }
            for (int iter = 0; iter < 64; ++iter) {
                bool changed = false;
                std::unordered_map<FunctionSymbol*, std::vector<ApplicationTerm*>> by_fn;
                for (Term* t : cc_nodes) {
                    if (t->is_application() && t->as_app()->num_params() > 0) {
                        by_fn[t->as_app()->function()].push_back(t->as_app());
                    }
                }
                for (const auto& [fn, apps] : by_fn) {
                    (void)fn;
                    if (apps.size() > 512) continue;
                    for (size_t i = 0; i < apps.size(); ++i) {
                        for (size_t j = i + 1; j < apps.size(); ++j) {
                            if (apps[i]->num_params() != apps[j]->num_params()) continue;
                            if (uf_find(uf_find, apps[i]) == uf_find(uf_find, apps[j])) continue;
                            bool same_args = true;
                            for (size_t k = 0; k < apps[i]->num_params(); ++k) {
                                if (uf_find(uf_find, unwrap_annot(apps[i]->param(k))) !=
                                    uf_find(uf_find, unwrap_annot(apps[j]->param(k)))) {
                                    same_args = false; break;
                                }
                            }
                            if (same_args) changed |= uf_merge(apps[i], apps[j]);
                        }
                    }
                }
                // DT injectivity saturation: if C(a_0...) == C(b_0...), then a_k == b_k.
                std::unordered_map<Term*, std::vector<ApplicationTerm*>, TermPtrHash, TermPtrEq> cur_ctors;
                for (Term* t : cc_nodes) {
                    if (auto* ca = is_ctor_app(t)) cur_ctors[uf_find(uf_find, t)].push_back(ca);
                }
                for (const auto& [rep, cs] : cur_ctors) {
                    (void)rep;
                    for (size_t i = 0; i < cs.size(); ++i) {
                        for (size_t j = i + 1; j < cs.size(); ++j) {
                            if (cs[i]->function()->name() == cs[j]->function()->name() &&
                                cs[i]->num_params() == cs[j]->num_params()) {
                                for (size_t k = 0; k < cs[i]->num_params(); ++k) {
                                    changed |= uf_merge(unwrap_annot(cs[i]->param(k)),
                                                        unwrap_annot(cs[j]->param(k)));
                                }
                            }
                        }
                    }
                }
                if (!changed) break;
            }
            std::unordered_map<Term*, std::vector<ApplicationTerm*>, TermPtrHash, TermPtrEq> class_ctors;
            for (Term* t : cc_nodes) {
                if (auto* ca = is_ctor_app(t)) class_ctors[uf_find(uf_find, t)].push_back(ca);
            }
            for (const auto& [rep, cs] : class_ctors) {
                (void)rep;
                for (size_t i = 0; i < cs.size(); ++i) {
                    for (size_t j = i + 1; j < cs.size(); ++j) {
                        if (cs[i]->function()->name() != cs[j]->function()->name()) return true;
                        if (cs[i]->num_params() == cs[j]->num_params()) {
                            for (Term* pl : lits) {
                                bool pn = false; Term* pat = strip_neg(pl, pn);
                                Term *pa = nullptr, *pb = nullptr;
                                if (pn || !is_eq_pair(pat, pa, pb)) continue;
                                pa = unwrap_annot(pa); pb = unwrap_annot(pb);
                                for (size_t k = 0; k < cs[i]->num_params(); ++k) {
                                    Term* x = unwrap_annot(cs[i]->param(k));
                                    Term* y = unwrap_annot(cs[j]->param(k));
                                    if ((pa == x && pb == y) || (pa == y && pb == x)) return true;
                                }
                            }
                        }
                    }
                }
            }
            for (Term* start : nodes) {
                std::unordered_set<Term*, TermPtrHash, TermPtrEq> vis0{start}, vis1;
                std::vector<std::pair<Term*, bool>> q{{start, false}};
                for (size_t qi = 0; qi < q.size() && qi < 1024; ++qi) {
                    auto [u, strict] = q[qi];
                    if (strict && u == start) return true;
                    if (auto it = eq_adj.find(u); it != eq_adj.end()) {
                        for (Term* v : it->second) {
                            auto& vs = strict ? vis1 : vis0;
                            if (vs.insert(v).second) q.emplace_back(v, strict);
                        }
                    }
                    if (u->is_application() && u->as_app()->function()->is_constructor()) {
                        for (Term* ch : u->as_app()->parameters()) {
                            Term* cu = unwrap_annot(ch);
                            if (cu && vis1.insert(cu).second) q.emplace_back(cu, true);
                        }
                    }
                }
            }
            out_error = ":dt-cons failed constructor distinctness/injectivity/reconstruction check";
            return false;
        }
        case ResoluteRule::DT_MATCH: {
            // Exact shapes matching DataTypeRules.dtMatch & datatype_theory.cpp (dtMatch):
            // 1) `(cl (= (match ...) (ite ...)))`
            // 2) `(cl (not ((_ is C) u)) (= (C (sel_i u) ...) u))` (also allowing `(= true ((_ is C) u))`).
            auto is_recon = [&](Term* ctor_t, Term* u_t, std::string_view cname) -> bool {
                ctor_t = unwrap_annot(ctor_t);
                if (!ctor_t || !ctor_t->is_application() || !ctor_t->as_app()->function()->is_constructor()) return false;
                auto* ca = ctor_t->as_app();
                if (ca->function()->name() != cname) return false;
                Sort* ds = ca->sort()->real_sort();
                if (!ds->is_datatype_sort()) return false;
                for (const auto& c : ds->symbol()->dt_constructors()) {
                    if (c.name != cname) continue;
                    if (ca->num_params() != c.selectors.size()) return false;
                    for (size_t i = 0; i < c.selectors.size(); ++i) {
                        Term* ai = unwrap_annot(ca->param(i));
                        if (!ai || !ai->is_application() || ai->as_app()->num_params() != 1 ||
                            !ai->as_app()->function()->is_selector() ||
                            ai->as_app()->function()->name() != c.selectors[i] ||
                            unwrap_annot(ai->as_app()->param(0)) != unwrap_annot(u_t)) return false;
                    }
                    return true;
                }
                return false;
            };
            for (Term* l : lits) {
                bool neg = false; Term* atom = strip_neg(l, neg);
                Term *a = nullptr, *b = nullptr;
                if (!neg && is_eq_pair(atom, a, b)) {
                    if (unwrap_annot(a)->is_match() || unwrap_annot(b)->is_match()) return true;
                }
                std::string_view cn; Term* targ = nullptr;
                bool is_neg_t = (neg && is_tester(atom, cn, targ));
                if (neg && is_eq_pair(atom, a, b)) {
                    if (unwrap_annot(a) == th.true_term() && is_tester(b, cn, targ)) is_neg_t = true;
                    else if (unwrap_annot(b) == th.true_term() && is_tester(a, cn, targ)) is_neg_t = true;
                }
                if (is_neg_t) {
                    for (Term* pl : lits) {
                        bool pn = false; Term* pat = strip_neg(pl, pn);
                        Term *pa = nullptr, *pb = nullptr;
                        if (pn || !is_eq_pair(pat, pa, pb)) continue;
                        if (is_recon(pa, targ, cn) && unwrap_annot(pb) == unwrap_annot(targ)) return true;
                        if (is_recon(pb, targ, cn) && unwrap_annot(pa) == unwrap_annot(targ)) return true;
                    }
                }
            }
            out_error = ":dt-match failed match/constructor-reconstruction check";
            return false;
        }
        default:
            return true;
    }
}

bool verify_bv_axiom(ResoluteRule rule, const std::vector<Term*>& lits, std::string& out_error) {
    if (lits.empty()) {
        out_error = std::string(resolute_rule_name(rule)) + " axiom has empty clause";
        return false;
    }
    if (rule == ResoluteRule::POW2CONST) {
        for (Term* l : lits) {
            bool neg = false; Term* atom = strip_neg(l, neg);
            Term *a = nullptr, *b = nullptr;
            if (!neg && is_eq_pair(atom, a, b)) {
                auto check_p2 = [](Term* p2, Term* val) -> bool {
                    if (!p2 || !p2->is_application() || p2->as_app()->num_params() != 1) return false;
                    std::string_view pfn = p2->as_app()->function()->name();
                    if (pfn != "pow2" && pfn != "@pow2") return false;
                    Term* arg = unwrap_annot(p2->as_app()->param(0));
                    if (!arg || !arg->is_constant() || !val || !val->is_constant()) return false;
                    Rational er = arg->as_const()->rational();
                    Rational vr = val->as_const()->rational();
                    if (!er.is_integral() || er.signum() < 0 || !vr.is_integral()) return false;
                    if (er > Rational::value_of(256, 1)) return false;
                    uint32_t e = static_cast<uint32_t>(er.numerator().to_u64());
                    return vr.numerator() == BigInt::pow2(e);
                };
                if (check_p2(a, b) || check_p2(b, a)) return true;
            }
        }
        out_error = ":pow2const failed exact 2^c evaluation check";
        return false;
    }
    auto term_has_fn = [](Term* root, std::initializer_list<std::string_view> names) -> bool {
        if (!root) return false;
        std::vector<Term*> st{root};
        std::unordered_set<Term*, TermPtrHash, TermPtrEq> vis;
        while (!st.empty()) {
            Term* t = unwrap_annot(st.back());
            st.pop_back();
            if (!t || !vis.insert(t).second) continue;
            if (t->is_application()) {
                std::string_view fn = t->as_app()->function()->name();
                for (std::string_view n : names) if (fn == n) return true;
                for (Term* p : t->as_app()->parameters()) st.push_back(p);
            }
        }
        return false;
    };
    auto any_lit_has_fn = [&](std::initializer_list<std::string_view> names) -> bool {
        for (Term* l : lits) if (term_has_fn(l, names)) return true;
        return false;
    };
    if (rule == ResoluteRule::POW2ADD) {
        if (!any_lit_has_fn({"pow2", "@pow2"}) || !any_lit_has_fn({smtlib::MUL}) || !any_lit_has_fn({smtlib::PLUS})) {
            out_error = ":pow2add missing pow2(a+b) = pow2(a)*pow2(b) structure";
            return false;
        }
        return true;
    }
    if (rule == ResoluteRule::LOG2LOW || rule == ResoluteRule::LOG2HIGH) {
        if (!any_lit_has_fn({"log2", "@log2"}) || !any_lit_has_fn({"pow2", "@pow2"})) {
            out_error = std::string(resolute_rule_name(rule)) + " missing pow2/log2 bound structure";
            return false;
        }
        for (Term* l : lits) {
            bool neg = false; Term* atom = strip_neg(l, neg);
            if (is_app_named(atom, smtlib::LEQ) || is_app_named(atom, smtlib::LT) ||
                is_app_named(atom, smtlib::GEQ) || is_app_named(atom, smtlib::GT)) return true;
        }
        out_error = std::string(resolute_rule_name(rule)) + " missing inequality literal";
        return false;
    }
    if (rule == ResoluteRule::BWANDNONNEG) {
        for (Term* l : lits) {
            bool neg = false; Term* atom = strip_neg(l, neg);
            if (!atom || !atom->is_application() || atom->as_app()->num_params() != 2) continue;
            std::string_view fn = atom->as_app()->function()->name();
            if (fn != smtlib::LEQ && fn != smtlib::GEQ) continue;
            bool flip = (fn == smtlib::GEQ);
            SMTAffineTerm d = SMTAffineTerm::from_term(atom->as_app()->param(flip ? 1 : 0));
            d.add(Rational::mone(), SMTAffineTerm::from_term(atom->as_app()->param(flip ? 0 : 1)));
            if (neg) d.negate();
            if (d.num_summands() == 1 && d.constant().is_zero() &&
                d.summands().begin()->value == Rational::mone() &&
                term_has_fn(d.summands().begin()->key, {"intand", "@intand"})) {
                return true; // 0 <= intand(x, y)
            }
        }
        out_error = ":&nonneg failed 0 <= intand(...) check";
        return false;
    }
    if (rule == ResoluteRule::BWANDBOUND) {
        if (!any_lit_has_fn({"intand", "@intand"})) {
            out_error = ":&bound missing intand term";
            return false;
        }
        for (Term* l : lits) {
            bool neg = false; Term* atom = strip_neg(l, neg);
            if (is_app_named(atom, smtlib::LEQ) || is_app_named(atom, smtlib::LT) ||
                is_app_named(atom, smtlib::GEQ) || is_app_named(atom, smtlib::GT)) return true;
        }
        out_error = ":&bound missing bound literal";
        return false;
    }
    if (rule == ResoluteRule::BWANDFLAT || rule == ResoluteRule::BWANDSHIFT || rule == ResoluteRule::BWANDSPLIT) {
        if (!any_lit_has_fn({"intand", "@intand"})) {
            out_error = std::string(resolute_rule_name(rule)) + " missing intand term";
            return false;
        }
        for (Term* l : lits) {
            bool neg = false; Term* atom = strip_neg(l, neg);
            Term *a = nullptr, *b = nullptr;
            if (!neg && is_eq_pair(atom, a, b)) return true;
        }
        out_error = std::string(resolute_rule_name(rule)) + " missing positive equality";
        return false;
    }
    if (rule == ResoluteRule::INT2SBV2INT || rule == ResoluteRule::UBV2INT2BV) {
        if (!any_lit_has_fn({smtlib::SBV_TO_INT, smtlib::UBV_TO_INT, "bv2int", "int_to_bv", "int2bv", smtlib::BV2NAT, smtlib::NAT2BV})) {
            out_error = std::string(resolute_rule_name(rule)) + " missing BV/Int conversion term";
            return false;
        }
    }
    for (Term* l : lits) {
        bool neg = false; Term* atom = strip_neg(l, neg);
        Term *a = nullptr, *b = nullptr;
        if (is_eq_pair(atom, a, b)) return true;
        if (is_app_named(atom, smtlib::LEQ) || is_app_named(atom, smtlib::LT) ||
            is_app_named(atom, smtlib::GEQ) || is_app_named(atom, smtlib::GT)) return true;
    }
    out_error = std::string(resolute_rule_name(rule)) + " missing BV/range equality or bound literal";
    return false;
}

} // namespace helix::resolute_detail

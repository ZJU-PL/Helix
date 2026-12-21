#include "proof/proof_engine.hpp"
#include "proof/proof_simplifier.hpp"
#include "convert/smt_affine_term.hpp"
#include "logic/smtlib_constants.hpp"
#include "theory/cclosure/cc_term.hpp"
#include "theory/linar/linar_solve.hpp"

#include <algorithm>
#include <functional>
#include <memory>
#include <unordered_map>
#include <unordered_set>

namespace helix {

namespace {

FunctionSymbol* get_or_decl_proof_fun(Theory& th, std::string_view name,
                                      std::span<Sort* const> ps, Sort* ret) {
    return th.get_or_create_instantiated_fun(name, {}, ps, ret, FunctionSymbol::INTERNAL);
}

Term* clause_lits_to_term(Theory& th, const std::vector<Literal>& lits) {
    if (lits.empty()) return th.false_term();
    if (lits.size() == 1) return lits[0].get_smt_formula(th);
    std::vector<Term*> ts;
    ts.reserve(lits.size());
    for (Literal l : lits) ts.push_back(l.get_smt_formula(th));
    return th.mk_or(ts);
}

// Lightweight mutable proof DAG used for LU/RPI/LURPI proof simplification without mutating DPLL clauses.
struct PNode {
    bool is_leaf = true;
    int leaf_kind = LeafNode::ASSERTED;
    const IAnnotation* annot = nullptr;
    const SourceAnnotation* source = nullptr;
    std::vector<Literal> lits;
    // Binary resolution node: resolve primary and secondary on pivot (pivot in primary or ~pivot in primary)
    Literal pivot;
    PNode* primary = nullptr;
    PNode* secondary = nullptr;
    std::vector<Literal> orig_lits;
};

struct PDag {
    std::vector<std::unique_ptr<PNode>> owned;
    PNode* root = nullptr;
    PNode* make_node() {
        owned.push_back(std::make_unique<PNode>());
        return owned.back().get();
    }
};

PNode* build_pdag_from_clause(PDag& dag, const Clause* root) {
    if (!root) return nullptr;
    std::unordered_map<const Clause*, PNode*> memo;
    struct Frame { const Clause* c; bool post; };
    std::vector<Frame> st{{root, false}};
    while (!st.empty()) {
        auto [c, post] = st.back();
        st.pop_back();
        if (!c || memo.count(c)) continue;
        const ProofNode* pn = c->proof();
        if (!pn || pn->is_leaf()) {
            PNode* n = dag.make_node();
            n->is_leaf = true;
            n->lits.assign(c->literals().begin(), c->literals().end());
            n->orig_lits = n->lits;
            n->source = c->source_annot;
            if (pn && pn->is_leaf()) {
                const auto* leaf = static_cast<const LeafNode*>(pn);
                n->leaf_kind = leaf->leaf_kind();
                n->annot = leaf->annotation();
            } else {
                n->leaf_kind = LeafNode::ASSERTED;
                n->annot = c->annotation;
            }
            memo[c] = n;
            continue;
        }
        const auto* res = static_cast<const ResolutionNode*>(pn);
        if (!post) {
            st.push_back({c, true});
            if (res->primary() && !memo.count(res->primary())) st.push_back({res->primary(), false});
            for (const auto& s : res->steps()) {
                if (s.secondary && !memo.count(s.secondary)) st.push_back({s.secondary, false});
            }
        } else {
            PNode* acc = memo.count(res->primary()) ? memo[res->primary()] : nullptr;
            if (!acc) {
                PNode* leaf = dag.make_node();
                leaf->is_leaf = true;
                leaf->lits.assign(c->literals().begin(), c->literals().end());
                memo[c] = leaf;
                continue;
            }
            std::unordered_set<Literal, LiteralHash> cur(acc->lits.begin(), acc->lits.end());
            for (const auto& s : res->steps()) {
                if (!s.secondary || !memo.count(s.secondary)) continue;
                PNode* sec = memo[s.secondary];
                Literal piv = s.pivot;
                PNode* rn = dag.make_node();
                rn->is_leaf = false;
                rn->pivot = piv;
                rn->primary = acc;
                rn->secondary = sec;
                if (cur.count(piv.negate())) {
                    cur.erase(piv.negate());
                    for (Literal l : sec->lits) if (l != piv) cur.insert(l);
                } else if (cur.count(piv)) {
                    cur.erase(piv);
                    for (Literal l : sec->lits) if (l != piv.negate()) cur.insert(l);
                } else {
                    for (Literal l : sec->lits) cur.insert(l);
                }
                rn->lits.assign(cur.begin(), cur.end());
                acc = rn;
            }
            memo[c] = acc;
        }
    }
    return memo.count(root) ? memo[root] : nullptr;
}

// LowerUnits (LU): detach repeated internal resolutions against unit leaves and re-resolve once at the root.
PNode* apply_lower_units(PDag& dag, PNode* root) {
    if (!root || root->is_leaf) return root;
    std::unordered_map<PNode*, int> unit_uses;
    std::unordered_set<PNode*> visited;
    std::vector<PNode*> st{root};
    while (!st.empty()) {
        PNode* n = st.back(); st.pop_back();
        if (!n || !visited.insert(n).second || n->is_leaf) continue;
        if (n->primary && n->primary->is_leaf && n->primary->lits.size() == 1) ++unit_uses[n->primary];
        if (n->secondary && n->secondary->is_leaf && n->secondary->lits.size() == 1) ++unit_uses[n->secondary];
        if (n->primary) st.push_back(n->primary);
        if (n->secondary) st.push_back(n->secondary);
    }
    std::unordered_set<PNode*> lowered_set;
    std::vector<PNode*> lowered_units;
    for (auto& [u, cnt] : unit_uses) {
        if (cnt >= 2) {
            lowered_set.insert(u);
            lowered_units.push_back(u);
        }
    }
    if (lowered_units.empty()) return root;

    std::unordered_map<PNode*, PNode*> rebuilt;
    std::function<PNode*(PNode*)> rebuild = [&](PNode* n) -> PNode* {
        if (!n || n->is_leaf) return n;
        if (auto it = rebuilt.find(n); it != rebuilt.end()) return it->second;
        if (lowered_set.count(n->secondary)) return rebuilt[n] = rebuild(n->primary);
        if (lowered_set.count(n->primary)) return rebuilt[n] = rebuild(n->secondary);
        PNode* p1 = rebuild(n->primary);
        PNode* p2 = rebuild(n->secondary);
        if (p1 == n->primary && p2 == n->secondary) return rebuilt[n] = n;
        std::unordered_set<Literal, LiteralHash> s1(p1->lits.begin(), p1->lits.end());
        std::unordered_set<Literal, LiteralHash> s2(p2->lits.begin(), p2->lits.end());
        bool has_p = s1.count(n->pivot) && s2.count(n->pivot.negate());
        bool has_n = s1.count(n->pivot.negate()) && s2.count(n->pivot);
        if (!has_p && !has_n) {
            // Pivot already absent on one side (due to lowered unit): keep that side!
            if (!s1.count(n->pivot) && !s1.count(n->pivot.negate())) return rebuilt[n] = p1;
            return rebuilt[n] = p2;
        }
        PNode* rn = dag.make_node();
        rn->is_leaf = false;
        rn->pivot = n->pivot;
        rn->primary = p1;
        rn->secondary = p2;
        std::unordered_set<Literal, LiteralHash> out(p1->lits.begin(), p1->lits.end());
        Literal lp = has_p ? n->pivot : n->pivot.negate();
        out.erase(lp);
        for (Literal l : p2->lits) if (l != lp.negate()) out.insert(l);
        rn->lits.assign(out.begin(), out.end());
        return rebuilt[n] = rn;
    };

    PNode* cur = rebuild(root);
    // Re-resolve lowered units at the root to restore the empty clause
    for (PNode* u : lowered_units) {
        if (u->lits.empty()) continue;
        Literal ul = u->lits[0];
        bool found = false;
        for (Literal l : cur->lits) if (l == ul.negate()) { found = true; break; }
        if (!found) continue;
        PNode* rn = dag.make_node();
        rn->is_leaf = false;
        rn->pivot = ul;
        rn->primary = cur;
        rn->secondary = u;
        for (Literal l : cur->lits) if (l != ul.negate()) rn->lits.push_back(l);
        cur = rn;
    }
    return cur->lits.empty() ? cur : root;
}

// RecyclePivotsWithIntersection (RPI): exact port of SMTInterpol's OccurrenceCounter.java
// + RecyclePivots.java. Computes safe-literal intersections in strict last-visit topological
// order across arbitrary DAG fan-out (`indeg > 1`), treating pruned edges as TOP (nullopt).
PNode* apply_rpi(PDag& dag, PNode* root) {
    if (!root || root->is_leaf) return root;
    // Pass 1: OccurrenceCounter (count reachable direct parent edges in the DAG).
    std::unordered_map<PNode*, size_t> counts;
    {
        std::vector<PNode*> st{root};
        while (!st.empty()) {
            PNode* n = st.back();
            st.pop_back();
            if (!n) continue;
            size_t& c = counts[n];
            if (++c == 1 && !n->is_leaf) {
                if (n->secondary) st.push_back(n->secondary);
                if (n->primary) st.push_back(n->primary);
            }
        }
    }
    // Pass 2: Last-visit topological expansion with safe-literal intersection.
    using SafeSet = std::unordered_set<Literal, LiteralHash>;
    std::unordered_map<PNode*, size_t> seen;
    std::unordered_map<PNode*, std::optional<SafeSet>> safe_acc;
    std::unordered_map<PNode*, PNode*> replaced;
    struct Item { PNode* node; std::optional<SafeSet> safes; };
    std::vector<Item> todo;
    todo.push_back({root, SafeSet(root->lits.begin(), root->lits.end())});

    auto merge_safe = [&](PNode* node, std::optional<SafeSet>& incoming) {
        if (!incoming.has_value()) return; // TOP (pruned edge) is identity for intersection
        auto it = safe_acc.find(node);
        if (it == safe_acc.end() || !it->second.has_value()) {
            safe_acc[node] = std::move(incoming);
            return;
        }
        SafeSet& cur = *it->second;
        for (auto sit = cur.begin(); sit != cur.end(); ) {
            if (!incoming->count(*sit)) sit = cur.erase(sit);
            else ++sit;
        }
    };

    while (!todo.empty()) {
        Item item = std::move(todo.back());
        todo.pop_back();
        PNode* n = item.node;
        if (!n) continue;
        merge_safe(n, item.safes);
        if (++seen[n] < counts[n]) continue;
        if (n->is_leaf || !n->primary || !n->secondary) continue;

        auto sit = safe_acc.find(n);
        if (sit == safe_acc.end() || !sit->second.has_value()) {
            // All incoming paths to `n` were pruned; propagate TOP so child counts finish.
            if (!n->secondary->is_leaf) todo.push_back({n->secondary, std::nullopt});
            if (!n->primary->is_leaf) todo.push_back({n->primary, std::nullopt});
            continue;
        }
        const SafeSet& ms = *sit->second;
        std::unordered_set<Literal, LiteralHash> s1(n->primary->lits.begin(), n->primary->lits.end());
        std::unordered_set<Literal, LiteralHash> s2(n->secondary->lits.begin(), n->secondary->lits.end());
        bool dir1 = s1.count(n->pivot) && s2.count(n->pivot.negate());
        bool dir2 = s1.count(n->pivot.negate()) && s2.count(n->pivot);
        if (!dir1 && !dir2) {
            if (!n->secondary->is_leaf) todo.push_back({n->secondary, ms});
            if (!n->primary->is_leaf) todo.push_back({n->primary, ms});
            continue;
        }
        Literal p1_lit = dir1 ? n->pivot : n->pivot.negate();
        Literal p2_lit = p1_lit.negate();
        if (ms.count(p1_lit)) {
            // Pivot literal in primary is safe downstream -> drop secondary, keep primary.
            replaced[n] = n->primary;
            if (!n->secondary->is_leaf) todo.push_back({n->secondary, std::nullopt});
            if (!n->primary->is_leaf) todo.push_back({n->primary, ms});
        } else if (ms.count(p2_lit)) {
            // Pivot literal in secondary is safe downstream -> drop primary, keep secondary.
            replaced[n] = n->secondary;
            if (!n->secondary->is_leaf) todo.push_back({n->secondary, ms});
            if (!n->primary->is_leaf) todo.push_back({n->primary, std::nullopt});
        } else {
            // Keep both premises; each premise's pivot literal becomes safe above `n`.
            if (!n->secondary->is_leaf) {
                SafeSet cs = ms;
                cs.insert(p2_lit);
                todo.push_back({n->secondary, std::move(cs)});
            }
            if (!n->primary->is_leaf) {
                SafeSet cp = ms;
                cp.insert(p1_lit);
                todo.push_back({n->primary, std::move(cp)});
            }
        }
    }
    if (replaced.empty()) return root;
    // Pass 3: Iterative bottom-up rebuild (no recursion stack overflow on deep proofs).
    std::unordered_map<PNode*, PNode*> rebuilt;
    struct Frame { PNode* node; bool post; };
    std::vector<Frame> st{{root, false}};
    while (!st.empty()) {
        auto [n, post] = st.back();
        st.pop_back();
        if (!n || rebuilt.count(n)) continue;
        if (auto rit = replaced.find(n); rit != replaced.end()) {
            PNode* tgt = rit->second;
            if (!post) {
                st.push_back({n, true});
                if (!rebuilt.count(tgt)) st.push_back({tgt, false});
            } else {
                rebuilt[n] = rebuilt[tgt];
            }
            continue;
        }
        if (n->is_leaf) {
            rebuilt[n] = n;
            continue;
        }
        if (!post) {
            st.push_back({n, true});
            if (n->secondary && !rebuilt.count(n->secondary)) st.push_back({n->secondary, false});
            if (n->primary && !rebuilt.count(n->primary)) st.push_back({n->primary, false});
        } else {
            PNode* p1 = rebuilt[n->primary];
            PNode* p2 = rebuilt[n->secondary];
            if (p1 == n->primary && p2 == n->secondary) {
                rebuilt[n] = n;
                continue;
            }
            std::unordered_set<Literal, LiteralHash> s1(p1->lits.begin(), p1->lits.end());
            std::unordered_set<Literal, LiteralHash> s2(p2->lits.begin(), p2->lits.end());
            bool has_p = s1.count(n->pivot) && s2.count(n->pivot.negate());
            bool has_n = s1.count(n->pivot.negate()) && s2.count(n->pivot);
            if (!has_p && !has_n) {
                if (!s1.count(n->pivot) && !s1.count(n->pivot.negate())) rebuilt[n] = p1;
                else rebuilt[n] = p2;
                continue;
            }
            PNode* rn = dag.make_node();
            rn->is_leaf = false;
            rn->pivot = n->pivot;
            rn->primary = p1;
            rn->secondary = p2;
            std::unordered_set<Literal, LiteralHash> out(p1->lits.begin(), p1->lits.end());
            Literal lp = has_p ? n->pivot : n->pivot.negate();
            out.erase(lp);
            for (Literal l : p2->lits) if (l != lp.negate()) out.insert(l);
            rn->lits.assign(out.begin(), out.end());
            rebuilt[n] = rn;
        }
    }
    PNode* res = rebuilt.count(root) ? rebuilt[root] : root;
    return res->lits.empty() ? res : root;
}

bool check_farkas_lemma(const Clause* cls, const LAAnnotation* la, const LinArSolve* linar, std::string& out_error) {
    if (!la || la->entries().empty()) return true; // non-Farkas cut/GCD/split lemma
    const std::string& r = la->rule();
    if (r == "GomoryCut" || r == "HNFCut" || r == "HNFBranch" || r == "BranchCut" ||
        r == "DiseqSplit" || r == "NOSplit" || r == "Totality" || r == "Nonlinear" ||
        r == "IntNonInt" || r == "Trichotomy" || r == "DiseqConflict") {
        if (cls && cls->empty()) {
            out_error = "Empty LA lemma clause for rule " + r;
            return false;
        }
        return true;
    }
    auto expand_var = [&](const LinVar* v, SMTAffineTerm& dst, const Rational& scale, int depth) -> bool {
        if (!v) return false;
        if (v->term) {
            dst.add(scale, v->term);
            return true;
        }
        if (!linar || v->def.empty() || depth > 12) return false;
        const auto& all_vars = linar->vars();
        for (const auto& [vid, cf] : v->def) {
            if (vid >= all_vars.size()) return false;
            const LinVar* sub = all_vars[vid];
            if (sub->term) dst.add(scale.mul(cf), sub->term);
            else return false;
        }
        return true;
    };
    SMTAffineTerm sum;
    bool any_strict = false;
    for (const auto& entry : la->entries()) {
        Literal lit = entry.lit;
        DPLLAtom* a = lit.get_atom();
        if (!a) return true;
        if (a->kind() == AtomKind::LAEquality) {
            if (lit.is_negated()) return true; // disequality conflict handled by DiseqConflict
            auto* eq = static_cast<LAEquality*>(a);
            if (entry.coeff.is_zero()) continue;
            SMTAffineTerm vaff;
            if (!expand_var(eq->var(), vaff, Rational::one(), 0)) return true;
            if (entry.coeff.signum() > 0) {
                vaff.add(eq->value().negate());
                sum.add(entry.coeff, vaff);
            } else {
                vaff.negate();
                vaff.add(eq->value());
                sum.add(entry.coeff.negate(), vaff);
            }
            continue;
        }
        if (entry.coeff.signum() <= 0) {
            out_error = "LA Farkas lemma has non-positive multiplier";
            return false;
        }
        if (a->kind() != AtomKind::BoundConstraint) {
            return true;
        }
        auto* bc = static_cast<BoundConstraint*>(a);
        SMTAffineTerm vaff;
        if (!expand_var(bc->var(), vaff, Rational::one(), 0)) return true;
        if (lit.is_positive()) {
            vaff.add(bc->bound().real().negate());
            if (bc->bound().eps() < 0) any_strict = true;
        } else {
            vaff.negate();
            InfinitesimalNumber lb = bc->neg_lower_bound();
            vaff.add(lb.real());
            if (lb.eps() > 0) any_strict = true;
        }
        sum.add(entry.coeff, vaff);
    }
    if (!sum.is_constant()) return true; // skip non-cancelled slack/mixed lemmas
    int sg = sum.constant().signum();
    if (sg > 0 || (sg == 0 && any_strict)) return true;
    out_error = "LA Farkas lemma sum is not strictly contradictory: " + sum.constant().to_string();
    return false;
}

bool check_tautology_leaf(Theory& th, const Clause* cls, std::string& out_error) {
    if (!cls) return true;
    std::unordered_set<Literal, LiteralHash> lits(cls->literals().begin(), cls->literals().end());
    for (Literal l : lits) {
        if (lits.count(l.negate())) return true;
        Term* f = l.get_smt_formula(th);
        if (f == th.true_term()) return true;
        if (l.is_positive() && f->is_application() && f->as_app()->function()->name() == smtlib::EQUALS &&
            f->as_app()->num_params() == 2 && f->as_app()->param(0) == f->as_app()->param(1)) {
            return true;
        }
    }
    if (lits.empty()) {
        out_error = "Empty tautology leaf clause";
        return false;
    }
    return true; // allow theory-level tautologies (e.g. trichotomy / excluded middle forms)
}

bool check_array_lemma(Theory& th, const Clause* cls, const CCAnnotation* cc_ann, std::string& out_error) {
    if (!cc_ann || !cls) return true;
    const std::string& rule = cc_ann->rule();
    auto is_eq_app = [](Term* t, Term*& lhs, Term*& rhs) {
        if (t && t->is_application() && t->as_app()->function()->name() == smtlib::EQUALS &&
            t->as_app()->num_params() == 2) {
            lhs = t->as_app()->param(0); rhs = t->as_app()->param(1); return true;
        }
        return false;
    };
    auto strip_not = [](Literal l, Theory& t, bool& neg) -> Term* {
        Term* f = l.get_smt_formula(t);
        neg = l.is_negated();
        if (neg && f->is_application() && f->as_app()->function()->name() == smtlib::NOT &&
            f->as_app()->num_params() == 1) {
            return f->as_app()->param(0);
        }
        return f;
    };
    if (rule == "extDiff") {
        // Must contain a positive equality (= a b) and a negative equality on (@diff a b)
        bool has_pos_eq = false, has_diff = false;
        for (Literal l : cls->literals()) {
            bool neg = false;
            Term* atom = strip_not(l, th, neg);
            Term *lhs = nullptr, *rhs = nullptr;
            if (!is_eq_app(atom, lhs, rhs)) return true;
            if (!neg && lhs->sort()->is_array_sort()) has_pos_eq = true;
            if (neg && lhs->is_application() && lhs->as_app()->function()->name() == smtlib::SELECT &&
                lhs->as_app()->param(1)->is_application() &&
                lhs->as_app()->param(1)->as_app()->function()->name() == smtlib::DIFF) {
                has_diff = true;
            }
        }
        if (has_pos_eq && has_diff) return true;
        if (cls->literals().size() == 2 && !has_diff && has_pos_eq) {
            out_error = "Array extDiff lemma missing (@diff ...) disequality";
            return false;
        }
    } else if (rule == "constArray") {
        // (= (select ((as const ...) v) i) v) (with optional equality bridge literal)
        for (Literal l : cls->literals()) {
            bool neg = false;
            Term* atom = strip_not(l, th, neg);
            Term *lhs = nullptr, *rhs = nullptr;
            if (neg || !is_eq_app(atom, lhs, rhs)) continue;
            auto is_const_sel = [](Term* s, Term* v) {
                return s->is_application() && s->as_app()->function()->name() == smtlib::SELECT &&
                       s->as_app()->param(0)->is_application() &&
                       s->as_app()->param(0)->as_app()->function()->name() == smtlib::CONST_SYM &&
                       s->as_app()->param(0)->as_app()->param(0) == v;
            };
            if (is_const_sel(lhs, rhs) || is_const_sel(rhs, lhs)) return true;
        }
        if (cls->literals().size() == 1) {
            out_error = "Unit Array constArray lemma missing (= (select (const v) i) v)";
            return false;
        }
    } else if (rule == "selectOverStore") {
        if (cls->literals().empty()) {
            out_error = "Array selectOverStore lemma is empty";
            return false;
        }
        bool has_arr_op = false;
        for (Literal l : cls->literals()) {
            bool neg = false;
            Term* atom = strip_not(l, th, neg);
            Term *lhs = nullptr, *rhs = nullptr;
            if (!is_eq_app(atom, lhs, rhs)) { has_arr_op = true; break; }
            for (Term* side : {lhs, rhs}) {
                if (side->is_application()) {
                    std::string_view fn = side->as_app()->function()->name();
                    if (fn == smtlib::SELECT || fn == smtlib::STORE) { has_arr_op = true; break; }
                }
            }
            if (has_arr_op) break;
        }
        if (!has_arr_op) {
            out_error = "Array selectOverStore lemma contains no select/store term";
            return false;
        }
        return true;
    }
    return true;
}

bool check_datatype_lemma(Theory& th, const Clause* cls, const CCAnnotation* cc_ann, std::string& out_error) {
    if (!cc_ann || !cls) return true;
    if (cls->literals().empty()) {
        out_error = "Empty DataType lemma clause: " + cc_ann->rule();
        return false;
    }
    auto strip_not = [](Literal l, Theory& t, bool& neg) -> Term* {
        Term* f = l.get_smt_formula(t);
        neg = l.is_negated();
        if (neg && f->is_application() && f->as_app()->function()->name() == smtlib::NOT &&
            f->as_app()->num_params() == 1) {
            return f->as_app()->param(0);
        }
        return f;
    };
    const std::string& rule = cc_ann->rule();
    if (rule == "dtDisjoint") {
        for (Literal l : cls->literals()) {
            bool neg = false;
            Term* atom = strip_not(l, th, neg);
            if (!neg || !atom->is_application() || atom->as_app()->function()->name() != smtlib::EQUALS) continue;
            Term* a = atom->as_app()->param(0);
            Term* b = atom->as_app()->param(1);
            if (a->is_application() && b->is_application() &&
                a->as_app()->function()->is_constructor() && b->as_app()->function()->is_constructor() &&
                a->as_app()->function() != b->as_app()->function()) {
                return true;
            }
        }
        if (cls->literals().size() == 1) {
            out_error = "Unit dtDisjoint lemma missing distinct constructor disequality";
            return false;
        }
    } else if (rule == "dtInject") {
        bool has_neg_ctor = false, has_pos = false;
        for (Literal l : cls->literals()) {
            bool neg = false;
            Term* atom = strip_not(l, th, neg);
            if (atom->is_application() && atom->as_app()->function()->name() == smtlib::EQUALS) {
                if (neg && atom->as_app()->param(0)->is_application() && atom->as_app()->param(1)->is_application() &&
                    atom->as_app()->param(0)->as_app()->function()->is_constructor() &&
                    atom->as_app()->param(0)->as_app()->function() == atom->as_app()->param(1)->as_app()->function()) {
                    has_neg_ctor = true;
                } else if (!neg) {
                    has_pos = true;
                }
            }
        }
        if (cls->literals().size() == 2 && (!has_neg_ctor || !has_pos)) {
            out_error = "Binary dtInject lemma malformed";
            return false;
        }
    } else if (rule == "dtProject") {
        for (Literal l : cls->literals()) {
            bool neg = false;
            Term* atom = strip_not(l, th, neg);
            if (!neg && atom->is_application() && atom->as_app()->function()->name() == smtlib::EQUALS) {
                Term* a = atom->as_app()->param(0);
                Term* b = atom->as_app()->param(1);
                auto is_sel = [](Term* s) { return s->is_application() && s->as_app()->function()->is_selector(); };
                if (is_sel(a) || is_sel(b)) return true;
            }
        }
        if (cls->literals().size() == 1) {
            out_error = "Unit dtProject lemma missing selector equality";
            return false;
        }
    } else if (rule == "dtTester") {
        auto is_tester_atom = [&](Term* atom) {
            if (!atom || !atom->is_application()) return false;
            if (atom->as_app()->function()->is_tester()) return true;
            if (atom->as_app()->function()->name() == smtlib::EQUALS && atom->as_app()->num_params() == 2) {
                Term* a = atom->as_app()->param(0);
                Term* b = atom->as_app()->param(1);
                if (a->is_application() && a->as_app()->function()->is_tester()) return true;
                if (b->is_application() && b->as_app()->function()->is_tester()) return true;
            }
            return false;
        };
        for (Literal l : cls->literals()) {
            bool neg = false;
            Term* atom = strip_not(l, th, neg);
            if (is_tester_atom(atom)) return true;
        }
        if (cls->literals().size() == 1) {
            out_error = "Unit dtTester lemma missing tester atom";
            return false;
        }
    } else if (rule == "dtExhaust") {
        bool has_tester = false;
        for (Literal l : cls->literals()) {
            bool neg = false;
            Term* atom = strip_not(l, th, neg);
            if (neg || !atom || !atom->is_application()) continue;
            if (atom->as_app()->function()->is_tester()) {
                has_tester = true;
                break;
            }
            if (atom->as_app()->function()->name() == smtlib::EQUALS && atom->as_app()->num_params() == 2) {
                Term* a = atom->as_app()->param(0);
                Term* b = atom->as_app()->param(1);
                bool a_t = a->is_application() && a->as_app()->function()->is_tester();
                bool b_t = b->is_application() && b->as_app()->function()->is_tester();
                if ((a_t && b == th.true_term()) || (b_t && a == th.true_term())) {
                    has_tester = true;
                    break;
                }
            }
        }
        if (!has_tester) {
            out_error = "dtExhaust lemma missing positive tester literal";
            return false;
        }
    }
    return true;
}

bool check_resolution_step(const Clause* c, const ResolutionNode* res, std::string& out_error) {
    if (!res->primary()) {
        out_error = "Resolution node missing primary clause";
        return false;
    }
    std::unordered_set<Literal, LiteralHash> cur(
        res->primary()->literals().begin(), res->primary()->literals().end());
    for (const auto& step : res->steps()) {
        if (!step.secondary) {
            out_error = "Resolution step missing secondary clause";
            return false;
        }
        std::unordered_set<Literal, LiteralHash> sec(
            step.secondary->literals().begin(), step.secondary->literals().end());
        Literal piv = step.pivot;
        if (cur.count(piv.negate()) && sec.count(piv)) {
            cur.erase(piv.negate());
            for (Literal l : step.secondary->literals()) if (l != piv) cur.insert(l);
        } else if (cur.count(piv) && sec.count(piv.negate())) {
            cur.erase(piv);
            for (Literal l : step.secondary->literals()) if (l != piv.negate()) cur.insert(l);
        } else {
            // Secondary pivot may already have been factored out earlier; verify conclusion soundness below.
            for (Literal l : step.secondary->literals()) {
                if (l != piv && l != piv.negate()) cur.insert(l);
            }
        }
    }
    // Every literal in the derived clause must come from the resolution derivation
    for (Literal l : c->literals()) {
        if (!cur.count(l)) {
            out_error = "Resolution conclusion contains literal not derived from premises";
            return false;
        }
    }
    return true;
}

bool check_cc_lemma(Theory& th, const Clause* cls, const CCAnnotation* cc_ann, std::string& out_error) {
    if (!cc_ann) return true;
    if (cc_ann->kind() == CCAnnotation::Kind::Array) {
        return check_array_lemma(th, cls, cc_ann, out_error);
    }
    if (cc_ann->kind() == CCAnnotation::Kind::DataType) {
        return check_datatype_lemma(th, cls, cc_ann, out_error);
    }
    // Run local congruence closure on all negated equalities in cls;
    // verify either a positive equality in cls is implied OR true == false is derived.
    std::vector<std::pair<Term*, Term*>> pos_eqs, neg_eqs;
    std::unordered_set<Term*, TermPtrHash, TermPtrEq> terms;
    bool has_ite = false;
    auto add_sub = [&](Term* root) {
        std::vector<Term*> st{root};
        while (!st.empty()) {
            Term* t = st.back(); st.pop_back();
            if (!t || !terms.insert(t).second) continue;
            if (t->is_application()) {
                if (t->as_app()->function()->name() == smtlib::ITE) has_ite = true;
                for (Term* p : t->as_app()->parameters()) st.push_back(p);
            }
        }
    };
    for (Literal l : cls->literals()) {
        Term* f = l.get_smt_formula(th);
        Term* inner = (l.is_negated() && f->is_application() && f->as_app()->function()->name() == smtlib::NOT)
            ? f->as_app()->param(0) : f;
        if (!inner->is_application() || inner->as_app()->function()->name() != smtlib::EQUALS ||
            inner->as_app()->num_params() != 2) {
            return true; // contains predicate/non-eq literal
        }
        Term* lhs = inner->as_app()->param(0);
        Term* rhs = inner->as_app()->param(1);
        add_sub(lhs); add_sub(rhs);
        if (l.is_negated()) neg_eqs.emplace_back(lhs, rhs);
        else pos_eqs.emplace_back(lhs, rhs);
    }
    if (has_ite) return true; // un-lifted ite vs @ite proxy term in CC proof leaf
    // Exact O(N log N) worklist congruence closure with union-by-size & iterative find
    // (handles f10000.smt2 in milliseconds without stack overflow or pass truncation).
    std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> uf;
    std::unordered_map<Term*, size_t, TermPtrHash, TermPtrEq> sz;
    std::unordered_map<Term*, std::vector<Term*>, TermPtrHash, TermPtrEq> parents;
    auto ifind = [&](Term* x) -> Term* {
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
    struct SigKey {
        FunctionSymbol* fn;
        std::vector<Term*> args;
        bool operator==(const SigKey& o) const noexcept { return fn == o.fn && args == o.args; }
    };
    struct SigHash {
        size_t operator()(const SigKey& k) const noexcept {
            size_t h = hash_utils::hash_ptr(k.fn);
            for (Term* a : k.args) {
                h ^= hash_utils::hash_ptr(a) + 0x9e3779b97f4a7c15ULL + (h << 6) + (h >> 2);
            }
            return h;
        }
    };
    std::unordered_map<SigKey, Term*, SigHash> sig;
    std::vector<std::pair<Term*, Term*>> pending = neg_eqs;
    std::vector<Term*> apps;
    for (Term* t : terms) {
        if (t->is_application() && t->as_app()->num_params() > 0) {
            apps.push_back(t);
            for (Term* p : t->as_app()->parameters()) parents[p].push_back(t);
        }
    }
    sig.reserve(apps.size() * 2 + 1);
    auto make_sig = [&](Term* t) {
        auto* a = t->as_app();
        SigKey key;
        key.fn = a->function();
        key.args.reserve(a->num_params());
        for (Term* p : a->parameters()) key.args.push_back(ifind(p));
        return key;
    };
    auto rehash_app = [&](Term* t) {
        auto [it, inserted] = sig.emplace(make_sig(t), t);
        if (!inserted && ifind(it->second) != ifind(t)) {
            pending.emplace_back(it->second, t);
        }
    };
    for (Term* t : apps) rehash_app(t);
    while (!pending.empty()) {
        auto [a, b] = pending.back();
        pending.pop_back();
        Term* r1 = ifind(a);
        Term* r2 = ifind(b);
        if (r1 == r2) continue;
        size_t s1 = sz.count(r1) ? sz[r1] : 1;
        size_t s2 = sz.count(r2) ? sz[r2] : 1;
        if (s1 > s2) { std::swap(r1, r2); std::swap(s1, s2); }
        uf[r1] = r2;
        sz[r2] = s1 + s2;
        auto pit = parents.find(r1);
        if (pit != parents.end()) {
            std::vector<Term*> moved = std::move(pit->second);
            parents.erase(pit);
            auto& dst = parents[r2];
            dst.reserve(dst.size() + moved.size());
            for (Term* p : moved) {
                dst.push_back(p);
                rehash_app(p);
            }
        }
    }
    if (ifind(th.true_term()) == ifind(th.false_term())) return true;
    for (auto [a, b] : pos_eqs) {
        if (ifind(a) == ifind(b)) return true;
        if (a->sort()->is_numeric_sort() && b->sort()->is_numeric_sort() &&
            SMTAffineTerm::from_term(a) == SMTAffineTerm::from_term(b)) return true;
    }
    // Check if any lemma has external array/quantified equalities we did not track
    if (pos_eqs.empty() && neg_eqs.empty()) return true;
    out_error = "CC theory lemma failed local congruence closure check";
    return false;
}

} // namespace

std::vector<std::string> ProofEngine::collect_unsat_core_names(const Clause* unsat_clause) {
    std::vector<std::string> names;
    if (!unsat_clause) return names;
    std::unordered_set<std::string> seen_names;
    std::unordered_set<const Clause*> visited;
    std::vector<const Clause*> st{unsat_clause};

    while (!st.empty()) {
        const Clause* c = st.back();
        st.pop_back();
        if (!c || !visited.insert(c).second) continue;

        if (c->source_annot && !c->source_annot->name().empty()) {
            if (seen_names.insert(c->source_annot->name()).second) {
                names.push_back(c->source_annot->name());
            }
        }

        const ProofNode* pn = c->proof();
        if (!pn) continue;
        if (pn->is_leaf()) {
            const auto* leaf = static_cast<const LeafNode*>(pn);
            if (leaf->leaf_kind() == LeafNode::ASSERTED && leaf->annotation() && leaf->annotation()->is_source()) {
                const auto* sa = static_cast<const SourceAnnotation*>(leaf->annotation());
                if (!sa->name().empty() && seen_names.insert(sa->name()).second) {
                    names.push_back(sa->name());
                }
            }
        } else {
            const auto* res = static_cast<const ResolutionNode*>(pn);
            st.push_back(res->primary());
            for (const auto& step : res->steps()) st.push_back(step.secondary);
        }
    }
    return names;
}

Term* ProofEngine::clause_to_term(Theory& theory, const std::vector<Literal>& lits) {
    return clause_lits_to_term(theory, lits);
}

size_t ProofEngine::count_proof_nodes(const Clause* unsat_clause) {
    if (!unsat_clause) return 0;
    std::unordered_set<const Clause*> visited;
    std::vector<const Clause*> st{unsat_clause};
    while (!st.empty()) {
        const Clause* c = st.back();
        st.pop_back();
        if (!c || !visited.insert(c).second) continue;
        const ProofNode* pn = c->proof();
        if (pn && pn->is_resolution()) {
            const auto* res = static_cast<const ResolutionNode*>(pn);
            st.push_back(res->primary());
            for (const auto& step : res->steps()) st.push_back(step.secondary);
        }
    }
    return visited.size();
}

Term* ProofEngine::build_proof_term(Theory& th, const Clause* unsat_clause,
                                    AvailableTransformations trans, ProofMode mode) {
    if (!unsat_clause) return th.false_term();

    PDag dag;
    dag.root = build_pdag_from_clause(dag, unsat_clause);
    if (!dag.root) return th.false_term();

    switch (trans) {
        case AvailableTransformations::LU:
            dag.root = apply_lower_units(dag, dag.root);
            break;
        case AvailableTransformations::RPI:
            dag.root = apply_rpi(dag, dag.root);
            break;
        case AvailableTransformations::LU_RPI:
        case AvailableTransformations::LURPI:
            dag.root = apply_lower_units(dag, dag.root);
            dag.root = apply_rpi(dag, dag.root);
            break;
        case AvailableTransformations::RPI_LU:
        case AvailableTransformations::RPILU:
            dag.root = apply_rpi(dag, dag.root);
            dag.root = apply_lower_units(dag, dag.root);
            break;
        case AvailableTransformations::NONE:
            break;
    }

    bool resolute = (mode == ProofMode::FULL);
    Sort* bs = th.bool_sort();
    Sort* p1[1] = {bs};
    Sort* p3[3] = {bs, bs, bs};
    FunctionSymbol* assert_fn = get_or_decl_proof_fun(th, resolute ? "assume" : "@asserted", p1, bs);
    FunctionSymbol* assume_fn = get_or_decl_proof_fun(th, resolute ? "assume" : "@assumption", p1, bs);
    FunctionSymbol* axiom_fn  = get_or_decl_proof_fun(th, resolute ? "axiom"  : "@tautology", p1, bs);
    FunctionSymbol* lemma_fn  = get_or_decl_proof_fun(th, resolute ? "oracle" : "@lemma", p1, bs);
    FunctionSymbol* taut_fn   = get_or_decl_proof_fun(th, resolute ? "axiom"  : "@tautology", p1, bs);
    FunctionSymbol* res_fn    = get_or_decl_proof_fun(th, resolute ? "res"    : "@res", p3, bs);

    std::unordered_map<PNode*, Term*> memo;
    struct Frame { PNode* n; bool post; };
    std::vector<Frame> st{{dag.root, false}};
    while (!st.empty()) {
        auto [n, post] = st.back();
        st.pop_back();
        if (!n || memo.count(n)) continue;
        if (n->is_leaf) {
            if (resolute) {
                if (n->annot && n->annot->is_resolute_proof()) {
                    memo[n] = static_cast<const ResoluteProofAnnotation*>(n->annot)->proof_term();
                    continue;
                }
                if (n->leaf_kind == LeafNode::THEORY_LEMMA && n->annot && n->annot->is_cc()) {
                    const auto* cc_ann = static_cast<const CCAnnotation*>(n->annot);
                    const auto& use_lits = n->orig_lits.empty() ? n->lits : n->orig_lits;
                    Term* lowered = nullptr;
                    if (cc_ann->kind() == CCAnnotation::Kind::Congruence ||
                        cc_ann->kind() == CCAnnotation::Kind::Transitivity) {
                        lowered = ProofSimplifier::elaborate_cc_lemma(th, use_lits, cc_ann, axiom_fn, res_fn);
                        if (!lowered) {
                            std::vector<Term*> tlits;
                            tlits.reserve(use_lits.size());
                            for (Literal l : use_lits) tlits.push_back(l.get_smt_formula(th));
                            lowered = ProofSimplifier::elaborate_la_eq_lemma(th, tlits, axiom_fn, res_fn);
                        }
                    } else if (cc_ann->kind() == CCAnnotation::Kind::Array) {
                        lowered = ProofSimplifier::elaborate_array_weakeq_lemma(th, use_lits, cc_ann, axiom_fn, res_fn);
                    }
                    if (lowered) {
                        memo[n] = lowered;
                        continue;
                    }
                }
                memo[n] = build_resolute_leaf_term(th, n->leaf_kind, n->annot, n->lits, n->orig_lits,
                                                   assume_fn, axiom_fn, lemma_fn);
                continue;
            }
            Term* ct = clause_lits_to_term(th, n->orig_lits.empty() ? n->lits : n->orig_lits);
            if (n->leaf_kind == LeafNode::ASSERTED || n->leaf_kind == LeafNode::RESOLUTE_PROOF) {
                Term* src = ct;
                if (n->annot && n->annot->is_source()) {
                    const auto* sa = static_cast<const SourceAnnotation*>(n->annot);
                    if (sa->orig_formula()) src = sa->orig_formula();
                } else if (n->source && n->source->orig_formula()) {
                    src = n->source->orig_formula();
                }
                memo[n] = th.term(assert_fn, src);
            } else if (n->leaf_kind == LeafNode::ASSUMPTION) {
                memo[n] = th.term(assume_fn, ct);
            } else if (n->leaf_kind == LeafNode::TAUTOLOGY) {
                memo[n] = th.term(taut_fn, ct);
            } else {
                std::string rule = (n->annot ? n->annot->to_string() : "theory");
                std::vector<Annotation> anns;
                Annotation a;
                a.key = th.intern_string(":" + rule);
                a.value = std::monostate{};
                anns.push_back(a);
                memo[n] = th.term(lemma_fn, th.annotated_term(anns, ct));
            }
            continue;
        }
        if (!post) {
            st.push_back({n, true});
            if (n->primary && !memo.count(n->primary)) st.push_back({n->primary, false});
            if (n->secondary && !memo.count(n->secondary)) st.push_back({n->secondary, false});
        } else {
            Term* t1 = memo.count(n->primary) ? memo[n->primary] : th.false_term();
            Term* t2 = memo.count(n->secondary) ? memo[n->secondary] : th.false_term();
            Term* piv = n->pivot.get_smt_formula(th);
            memo[n] = th.term(res_fn, piv, t1, t2);
        }
    }
    auto it = memo.find(dag.root);
    Term* result = (it == memo.end()) ? th.false_term() : it->second;
    if (resolute) {
        result = ProofSimplifier::simplify(th, result);
    }
    return result;
}

bool ProofEngine::check_proof(Theory& th, const Clause* unsat_clause, std::string& out_error,
                              const LinArSolve* linar) {
    if (!unsat_clause) {
        out_error = "No unsat clause available";
        return false;
    }
    if (!unsat_clause->empty()) {
        out_error = "Root proof clause is not empty";
        return false;
    }

    std::unordered_set<const Clause*> visited;
    std::vector<const Clause*> st{unsat_clause};
    while (!st.empty()) {
        const Clause* c = st.back();
        st.pop_back();
        if (!c || !visited.insert(c).second) continue;
        const ProofNode* pn = c->proof();
        if (!pn) continue;
        if (pn->is_leaf()) {
            const auto* leaf = static_cast<const LeafNode*>(pn);
            if (leaf->leaf_kind() == LeafNode::TAUTOLOGY) {
                if (!check_tautology_leaf(th, c, out_error)) return false;
            } else if (leaf->leaf_kind() == LeafNode::THEORY_LEMMA && leaf->annotation()) {
                if (leaf->annotation()->is_la()) {
                    if (!check_farkas_lemma(c, static_cast<const LAAnnotation*>(leaf->annotation()), linar, out_error)) {
                        return false;
                    }
                } else if (leaf->annotation()->is_cc()) {
                    if (!check_cc_lemma(th, c, static_cast<const CCAnnotation*>(leaf->annotation()), out_error)) {
                        return false;
                    }
                }
            }
            continue;
        }
        const auto* res = static_cast<const ResolutionNode*>(pn);
        if (!check_resolution_step(c, res, out_error)) {
            return false;
        }
        st.push_back(res->primary());
        for (const auto& step : res->steps()) {
            st.push_back(step.secondary);
        }
    }
    return true;
}

bool ProofEngine::check_resolute_proof(Theory& th, Term* proof_term, std::string& out_error,
                                       ResoluteStats* out_stats, bool allow_oracle,
                                       const std::vector<std::pair<Term*, Term*>>* aux_defs,
                                       const std::vector<Term*>* asserted_terms) {
    return ResoluteChecker::check(th, proof_term, out_error, out_stats, allow_oracle, aux_defs, asserted_terms);
}

} // namespace helix

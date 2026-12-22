#include "theory/cclosure/cclosure.hpp"
#include "theory/cclosure/cc_triggers.hpp"
#include "convert/smt_affine_term.hpp"
#include "logic/smtlib_constants.hpp"
#include "theory/cclosure/array_theory.hpp"
#include "theory/cclosure/datatype_theory.hpp"
#include "theory/linar/linar_solve.hpp"

#include <algorithm>
#include <cassert>

namespace helix {

namespace {

inline uint64_t unordered_pair_key(uint32_t a, uint32_t b) noexcept {
    if (a > b) std::swap(a, b);
    return (static_cast<uint64_t>(a) << 32) | static_cast<uint64_t>(b);
}

} // namespace

CClosure::CClosure(DPLLEngine& engine) : engine_(engine) {
    true_cc_ = create_base_term(engine_.smt_theory().true_term());
    false_cc_ = create_base_term(engine_.smt_theory().false_term());
    // true != false is always active as a permanent disequality
    diseq_stack_.push_back({true_cc_, false_cc_, Literal()});
}

CClosure::~CClosure() = default;

CCTerm* CClosure::get_cc_term(Term* t) const {
    auto it = term_map_.find(t);
    return it == term_map_.end() ? nullptr : it->second;
}

CCTerm* CClosure::create_base_term(Term* t) {
    if (CCTerm* existing = get_cc_term(t)) return existing;
    auto node = std::make_unique<CCBaseTerm>(static_cast<uint32_t>(terms_.size()), t, engine_.stack_level());
    CCTerm* raw = node.get();
    raw->members.push_back(raw);
    owned_terms_.push_back(std::move(node));
    terms_.push_back(raw);
    term_map_[t] = raw;
    if (offset_equalities_ && t->sort()->is_numeric_sort()) {
        if (t->is_constant()) {
            raw->affine_base = nullptr;
            raw->affine_offset = t->as_const()->rational();
        } else {
            raw->affine_base = raw;
            raw->affine_offset = Rational::zero();
        }
    }
    return raw;
}

CCAppTerm* CClosure::create_app_term(Term* t, FunctionSymbol* fn, std::vector<CCTerm*> args) {
    if (CCTerm* existing = get_cc_term(t)) return existing->as_app();
    auto node = std::make_unique<CCAppTerm>(static_cast<uint32_t>(terms_.size()), t, fn,
                                            std::move(args), engine_.stack_level());
    CCAppTerm* raw = node.get();
    raw->members.push_back(raw);
    owned_terms_.push_back(std::move(node));
    terms_.push_back(raw);
    term_map_[t] = raw;
    if (offset_equalities_ && t->sort()->is_numeric_sort() &&
        (fn->name() == smtlib::PLUS || fn->name() == smtlib::MINUS)) {
        SMTAffineTerm aff = SMTAffineTerm::from_term(t);
        if (aff.num_summands() == 1) {
            const auto& se = *aff.summands().begin();
            if (se.value.is_one()) {
                if (CCTerm* base = get_cc_term(se.key)) {
                    raw->affine_base = base;
                    raw->affine_offset = aff.constant();
                }
            }
        }
    }
    // Register parent links on argument representatives (and direct args for stability across backtrack)
    for (CCTerm* arg : raw->args()) {
        arg->rep()->parents.push_back(raw);
    }
    if (!sig_dirty_) {
        SigKey key;
        key.func = raw->func();
        key.arg_reps.reserve(raw->num_args());
        for (CCTerm* arg : raw->args()) key.arg_reps.push_back(arg->rep());
        auto [it, inserted] = sig_table_.emplace(std::move(key), raw);
        if (!inserted && it->second->rep() != raw->rep()) {
            merge_queue_.push_back({it->second, raw, Literal(), true, it->second, raw, {}});
        }
    }
    if (trigger_net_ && trigger_net_->has_triggers()) trigger_net_->on_app_term(raw);
    for (const auto& cb : app_listeners_) cb(raw);
    return raw;
}

CCEquality* CClosure::find_equality(CCTerm* lhs, CCTerm* rhs) const {
    if (lhs == rhs) return nullptr;
    uint64_t key = unordered_pair_key(lhs->id(), rhs->id());
    auto it = eq_map_.find(key);
    return it == eq_map_.end() ? nullptr : it->second;
}

CCEquality* CClosure::create_equality(CCTerm* lhs, CCTerm* rhs, Term* smt_term) {
    if (lhs == rhs) return nullptr;
    if (lhs->id() > rhs->id()) std::swap(lhs, rhs);
    uint64_t key = unordered_pair_key(lhs->id(), rhs->id());
    if (auto it = eq_map_.find(key); it != eq_map_.end()) return it->second;
    if (!smt_term) {
        smt_term = engine_.smt_theory().mk_eq(lhs->flat_term(), rhs->flat_term());
    }
    auto eq = std::make_unique<CCEquality>(lhs, rhs, engine_.stack_level(), smt_term);
    CCEquality* raw = eq.get();
    owned_eqs_.push_back(std::move(eq));
    eq_atoms_.push_back(raw);
    eq_map_[key] = raw;
    engine_.add_atom(raw);

    // Watch both endpoints' representatives for fast equality propagation
    if (!eq_watches_dirty_) {
        eq_watches_[lhs->rep()->id()].push_back(raw);
        eq_watches_[rhs->rep()->id()].push_back(raw);
    }

    // Also notify if already equal/disequal in current assignment
    if (lhs->rep() == rhs->rep() && raw->is_undecided()) {
        std::vector<Literal> reasons;
        explain_eq(lhs, rhs, reasons);
        enqueue_propagation(raw->get_pos_lit(), std::move(reasons),
                            engine_.own_annotation<CCAnnotation>(CCAnnotation::Kind::Transitivity, "CC"));
    }
    return raw;
}

void CClosure::add_shared_term(CCTerm* t) {
    if (t->is_shared) return;
    t->is_shared = true;
    shared_terms_.push_back(t);
    need_nelson_oppen_ = true;
}

void CClosure::add_diseq_constraint(CCTerm* a, CCTerm* b, Literal reason_lit) {
    diseq_stack_.push_back({a, b, reason_lit});
}

const std::vector<CCTerm*>& CClosure::representatives() const {
    reps_cache_.clear();
    for (CCTerm* t : terms_) {
        if (t->rep() == t) reps_cache_.push_back(t);
    }
    return reps_cache_;
}

bool CClosure::are_affine_equal(const CCTerm* a, const CCTerm* b, Rational& out_diff) const {
    if (!offset_equalities_ || !a || !b) return false;
    if (!a->sort()->is_numeric_sort() || !b->sort()->is_numeric_sort()) return false;
    const bool a_is_const = a->flat_term()->is_constant();
    const bool b_is_const = b->flat_term()->is_constant();
    if (a_is_const && b_is_const) {
        out_diff = a->flat_term()->as_const()->rational().sub(b->flat_term()->as_const()->rational());
        return true;
    }
    if (!a_is_const && !b_is_const) {
        const CCTerm* ba = a->affine_base ? a->affine_base : a;
        const CCTerm* bb = b->affine_base ? b->affine_base : b;
        if (ba->rep() == bb->rep()) {
            out_diff = (a->affine_offset == b->affine_offset)
                ? Rational::zero() : a->affine_offset.sub(b->affine_offset);
            return true;
        }
    }
    if (a->rep() == b->rep()) {
        out_diff = Rational::zero();
        return true;
    }
    return false;
}

bool CClosure::are_disequal(CCTerm* a, CCTerm* b) const {
    CCTerm* ra = a->rep();
    CCTerm* rb = b->rep();
    if (ra == rb) return false;
    for (const auto& d : diseq_stack_) {
        CCTerm* da = d.a->rep();
        CCTerm* db = d.b->rep();
        if ((da == ra && db == rb) || (da == rb && db == ra)) return true;
    }
    return false;
}

Literal CClosure::find_diseq_reason(CCTerm* a, CCTerm* b) const {
    CCTerm* ra = a->rep();
    CCTerm* rb = b->rep();
    for (const auto& d : diseq_stack_) {
        CCTerm* da = d.a->rep();
        CCTerm* db = d.b->rep();
        if ((da == ra && db == rb) || (da == rb && db == ra)) return d.reason;
    }
    return Literal();
}

bool CClosure::explain_diseq(CCTerm* a, CCTerm* b, std::vector<Literal>& out_true_reasons) {
    CCTerm* ra = a->rep();
    CCTerm* rb = b->rep();
    if (ra == rb) return false;
    for (const auto& d : diseq_stack_) {
        CCTerm* da = d.a->rep();
        CCTerm* db = d.b->rep();
        if (da == ra && db == rb) {
            if (!d.reason.is_null()) out_true_reasons.push_back(d.reason);
            explain_eq(a, d.a, out_true_reasons);
            explain_eq(b, d.b, out_true_reasons);
            return true;
        }
        if (da == rb && db == ra) {
            if (!d.reason.is_null()) out_true_reasons.push_back(d.reason);
            explain_eq(a, d.b, out_true_reasons);
            explain_eq(b, d.a, out_true_reasons);
            return true;
        }
    }
    return false;
}

void CClosure::deduplicate_lits(std::vector<Literal>& lits) {
    std::unordered_set<Literal, LiteralHash> seen;
    size_t w = 0;
    for (size_t i = 0; i < lits.size(); ++i) {
        if (!lits[i].is_null() && seen.insert(lits[i]).second) {
            lits[w++] = lits[i];
        }
    }
    lits.resize(w);
}

void CClosure::re_root_proof_tree(CCTerm* node, std::vector<std::pair<CCTerm*, CCProofEdge>>& saved) {
    // Collect path from node to its proof root
    std::vector<CCTerm*> path;
    CCTerm* cur = node;
    while (cur->has_proof_parent()) {
        path.push_back(cur);
        cur = cur->proof_parent.target;
    }
    if (path.empty()) return;
    // Save old edges before reversing
    for (CCTerm* p : path) {
        saved.push_back({p, p->proof_parent});
    }
    saved.push_back({cur, cur->proof_parent});
    // Reverse edges along the path so `node` becomes the new root
    for (size_t i = path.size(); i > 0; --i) {
        CCTerm* child = path[i - 1];
        CCTerm* parent = child->proof_parent.target;
        CCProofEdge rev = child->proof_parent;
        rev.target = child;
        if (rev.is_congruence) std::swap(rev.cong_a, rev.cong_b);
        parent->proof_parent = std::move(rev);
    }
    node->proof_parent = CCProofEdge{};
}

void CClosure::collect_ext_reasons_recursive(CCTerm* a, CCTerm* b,
                                             std::vector<Literal>& out,
                                             std::unordered_set<uint64_t>& seen_edges,
                                             std::unordered_set<Literal, LiteralHash>& seen_lits) {
    if (a == b) return;
    // Find LCA in proof tree using mark_ctr_
    uint32_t m = ++mark_ctr_;
    CCTerm* cur = a;
    while (cur) {
        cur->mark = m;
        cur = cur->proof_parent.target;
    }
    CCTerm* lca = b;
    while (lca && lca->mark != m) {
        lca = lca->proof_parent.target;
    }
    // Walk a -> lca and b -> lca
    std::vector<std::pair<CCTerm*, CCTerm*>> cong_pairs;
    auto walk = [&](CCTerm* start) {
        CCTerm* p = start;
        while (p && p != lca) {
            const CCProofEdge& e = p->proof_parent;
            if (!e.target) break;
            uint64_t ek = unordered_pair_key(p->id(), e.target->id());
            if (seen_edges.insert(ek).second) {
                if (!e.reason_lit.is_null()) {
                    if (seen_lits.insert(e.reason_lit).second) out.push_back(e.reason_lit);
                } else if (e.is_congruence) {
                    cong_pairs.push_back({e.cong_a, e.cong_b});
                } else {
                    for (Literal rl : e.ext_reasons) {
                        if (!rl.is_null() && seen_lits.insert(rl).second) out.push_back(rl);
                    }
                }
            }
            p = e.target;
        }
    };
    walk(a);
    walk(b);
    for (auto [ca, cb] : cong_pairs) {
        CCAppTerm* app_a = ca->as_app();
        CCAppTerm* app_b = cb->as_app();
        assert(app_a->func() == app_b->func() && app_a->num_args() == app_b->num_args());
        for (size_t i = 0; i < app_a->num_args(); ++i) {
            collect_ext_reasons_recursive(app_a->arg(i), app_b->arg(i), out, seen_edges, seen_lits);
        }
    }
}

void CClosure::explain_eq(CCTerm* a, CCTerm* b, std::vector<Literal>& out_true_reasons) {
    if (a == b) return;
    std::unordered_set<uint64_t> seen_edges;
    std::unordered_set<Literal, LiteralHash> seen_lits;
    collect_ext_reasons_recursive(a, b, out_true_reasons, seen_edges, seen_lits);
}

Clause* CClosure::make_conflict_from_reasons(const std::vector<Literal>& true_reasons,
                                             const IAnnotation* annot) {
    std::vector<Literal> lits;
    lits.reserve(true_reasons.size());
    std::unordered_set<Literal, LiteralHash> seen;
    for (Literal r : true_reasons) {
        if (r.is_null()) continue;
        Literal neg = r.negate();
        if (seen.insert(neg).second) lits.push_back(neg);
    }
    if (!annot) {
        annot = engine_.own_annotation<CCAnnotation>(CCAnnotation::Kind::Transitivity, "CC");
    }
    return engine_.make_theory_clause(std::move(lits), annot);
}

Clause* CClosure::make_conflict_from_eq(CCTerm* a, CCTerm* b, Literal diseq_lit,
                                        const IAnnotation* annot) {
    std::vector<Literal> reasons;
    explain_eq(a, b, reasons);
    if (!diseq_lit.is_null()) reasons.push_back(diseq_lit);
    return make_conflict_from_reasons(reasons, annot);
}

void CClosure::enqueue_propagation(Literal lit, std::vector<Literal> true_reasons,
                                   const IAnnotation* annot) {
    if (engine_.is_true(lit)) return;
    deduplicate_lits(true_reasons);
    prop_queue_.push_back({lit, std::move(true_reasons), annot});
}

void CClosure::enqueue_theory_lemma(Clause* cls) {
    if (cls) pending_lemmas_.push_back(cls);
}

Clause* CClosure::do_merge(const PendingMerge& pm) {
    CCTerm* ra = pm.a->rep();
    CCTerm* rb = pm.b->rep();
    if (ra == rb) return nullptr;

    // Union by size (keep larger representative as new_rep)
    CCTerm* old_rep = ra;
    CCTerm* new_rep = rb;
    CCTerm* from = pm.a;
    CCTerm* to = pm.b;
    if (ra->members.size() > rb->members.size()) {
        old_rep = rb;
        new_rep = ra;
        from = pm.b;
        to = pm.a;
    }

    // 1. Check for immediate disequality conflict BEFORE mutating reps (clean explanation!)
    for (const auto& d : diseq_stack_) {
        CCTerm* da = d.a->rep();
        CCTerm* db = d.b->rep();
        if ((da == old_rep && db == new_rep) || (da == new_rep && db == old_rep)) {
            std::vector<Literal> reasons;
            if (!d.reason.is_null()) reasons.push_back(d.reason);
            explain_eq(d.a, (da == old_rep ? from : to), reasons);
            explain_eq(d.b, (db == old_rep ? from : to), reasons);
            if (!pm.reason_lit.is_null()) {
                reasons.push_back(pm.reason_lit);
            } else if (pm.is_congruence) {
                CCAppTerm* ca = pm.cong_a->as_app();
                CCAppTerm* cb = pm.cong_b->as_app();
                for (size_t i = 0; i < ca->num_args(); ++i) {
                    explain_eq(ca->arg(i), cb->arg(i), reasons);
                }
            } else {
                for (Literal er : pm.ext_reasons) reasons.push_back(er);
            }
            return make_conflict_from_reasons(reasons,
                engine_.own_annotation<CCAnnotation>(CCAnnotation::Kind::Congruence, "CC"));
        }
    }

    // 2. Record undo frame & update proof forest
    UndoMerge undo;
    undo.old_rep = old_rep;
    undo.new_rep = new_rep;
    undo.old_new_members_size = new_rep->members.size();
    undo.old_new_parents_size = new_rep->parents.size();
    undo.old_new_has_array_idx = new_rep->class_has_array_idx;
    bool touches_array = old_rep->sort()->real_sort()->is_array_sort() ||
                         old_rep->class_has_array_idx || new_rep->class_has_array_idx;

    re_root_proof_tree(from, undo.saved_proof_edges);
    undo.saved_proof_edges.push_back({from, from->proof_parent});

    CCProofEdge edge;
    edge.target = to;
    edge.reason_lit = pm.reason_lit;
    edge.is_congruence = pm.is_congruence;
    edge.cong_a = pm.is_congruence ? (from == pm.a ? pm.cong_a : pm.cong_b) : nullptr;
    edge.cong_b = pm.is_congruence ? (from == pm.a ? pm.cong_b : pm.cong_a) : nullptr;
    edge.ext_reasons = pm.ext_reasons;
    edge.decide_level = static_cast<uint32_t>(engine_.get_decide_level());
    from->proof_parent = std::move(edge);

    // 3. Merge equivalence classes
    for (CCTerm* m : old_rep->members) {
        m->set_rep(new_rep);
        new_rep->members.push_back(m);
    }
    for (CCAppTerm* p : old_rep->parents) {
        new_rep->parents.push_back(p);
    }
    new_rep->class_has_array_idx = new_rep->class_has_array_idx || old_rep->class_has_array_idx;
    undo.trigger_undo_mark = trigger_net_ ? trigger_net_->undo_mark() : 0;
    merge_history_.push_back(std::move(undo));
    ++merge_epoch_;
    if (touches_array) ++array_merge_epoch_;

    // 4. Notify LinAr if both classes contain a shared numeric term!
    if (linar_) {
        need_nelson_oppen_ = true;
    }

    // 5. Propagate CCEquality atoms whose two endpoints are now equal
    check_equality_propagations(old_rep, new_rep);

    // 5b. Run two-level lazy reverse/compare/congruence trigger network & merge listeners
    if (trigger_net_ && trigger_net_->has_triggers()) trigger_net_->on_merge(old_rep, new_rep);
    for (const auto& cb : merge_listeners_) cb(old_rep, new_rep, pm.reason_lit);

    // 6. Enqueue congruence merges incrementally using ONLY old_rep->parents (O(N log N) total!)
    if (!sig_dirty_) {
        uint32_t pm = ++mark_ctr_;
        for (CCAppTerm* p : old_rep->parents) {
            if (p->mark == pm) continue;
            p->mark = pm;
            SigKey key;
            key.func = p->func();
            key.arg_reps.reserve(p->num_args());
            for (CCTerm* a : p->args()) key.arg_reps.push_back(a->rep());
            auto [it, inserted] = sig_table_.emplace(std::move(key), p);
            if (!inserted && it->second->rep() != p->rep()) {
                merge_queue_.push_back({it->second, p, Literal(), true, it->second, p, {}});
            }
        }
    }

    return nullptr;
}

void CClosure::ensure_eq_watches() {
    if (!eq_watches_dirty_) return;
    if (eq_watches_.size() > eq_atoms_.size() * 4 + 64) {
        eq_watches_.clear();
        eq_watches_.reserve(eq_atoms_.size() * 2 + 1);
    } else {
        for (auto& [_, vec] : eq_watches_) vec.clear();
    }
    for (CCEquality* eq : eq_atoms_) {
        uint32_t rl = eq->lhs()->rep()->id();
        uint32_t rr = eq->rhs()->rep()->id();
        eq_watches_[rl].push_back(eq);
        if (rr != rl) eq_watches_[rr].push_back(eq);
    }
    eq_watches_dirty_ = false;
}

void CClosure::check_equality_propagations(CCTerm* old_rep, CCTerm* new_rep) {
    ensure_eq_watches();
    auto it = eq_watches_.find(old_rep->id());
    if (it == eq_watches_.end() || it->second.empty()) return;
    std::vector<CCEquality*> moved = std::move(it->second);
    it->second.clear();
    auto& dest = eq_watches_[new_rep->id()];
    for (CCEquality* eq : moved) {
        if (eq->lhs()->rep() == eq->rhs()->rep()) {
            if (eq->is_undecided()) {
                std::vector<Literal> reasons;
                explain_eq(eq->lhs(), eq->rhs(), reasons);
                enqueue_propagation(eq->get_pos_lit(), std::move(reasons),
                    engine_.own_annotation<CCAnnotation>(CCAnnotation::Kind::Transitivity, "CC"));
            }
        }
        dest.push_back(eq);
    }
}

void CClosure::rebuild_signature_table() {
    if (parents_dirty_) {
        for (CCTerm* t : terms_) t->parents.clear();
        for (CCTerm* t : terms_) {
            if (!t->is_app()) continue;
            CCAppTerm* app = t->as_app();
            for (CCTerm* a : app->args()) {
                a->rep()->parents.push_back(app);
            }
        }
        parents_dirty_ = false;
    }
    sig_table_.clear();
    for (CCTerm* t : terms_) {
        if (!t->is_app()) continue;
        CCAppTerm* app = t->as_app();
        SigKey key;
        key.func = app->func();
        key.arg_reps.reserve(app->num_args());
        for (CCTerm* a : app->args()) key.arg_reps.push_back(a->rep());
        auto [it, inserted] = sig_table_.emplace(std::move(key), app);
        if (!inserted && it->second->rep() != app->rep()) {
            merge_queue_.push_back({it->second, app, Literal(), true, it->second, app, {}});
        }
    }
    sig_dirty_ = false;
}

Clause* CClosure::process_merge_queue() {
    if (sig_dirty_) rebuild_signature_table();
    size_t head = 0;
    while (head < merge_queue_.size()) {
        if ((head & 255u) == 0 && engine_.is_termination_requested()) {
            merge_queue_.clear();
            return nullptr;
        }
        PendingMerge pm = std::move(merge_queue_[head++]);
        if (Clause* conflict = do_merge(pm)) {
            merge_queue_.clear();
            return conflict;
        }
    }
    merge_queue_.clear();
    return nullptr;
}

Clause* CClosure::merge_with_external_reason(CCTerm* a, CCTerm* b,
                                             const std::vector<Literal>& true_reasons,
                                             const IAnnotation* /*annot*/) {
    if (a->rep() == b->rep()) return nullptr;
    merge_queue_.push_back({a, b, Literal(), false, nullptr, nullptr, true_reasons});
    return process_merge_queue();
}

Clause* CClosure::start_check() {
    return pending_conflict_;
}

void CClosure::end_check() {}

Clause* CClosure::set_literal(Literal lit) {
    literal_merge_marks_.push_back(merge_history_.size());
    literal_diseq_marks_.push_back(diseq_stack_.size());
    set_literals_.push_back(lit);

    DPLLAtom* atom = lit.get_atom();
    if (atom->kind() != AtomKind::CCEquality) return nullptr;
    CCEquality* eq = static_cast<CCEquality*>(atom);

    if (lit.is_positive()) {
        // Merge lhs and rhs
        if (eq->lhs()->rep() != eq->rhs()->rep()) {
            merge_queue_.push_back({eq->lhs(), eq->rhs(), lit, false, nullptr, nullptr, {}});
            if (Clause* c = process_merge_queue()) return c;
        }
    } else {
        // Assert disequality
        if (eq->lhs()->rep() == eq->rhs()->rep()) {
            return make_conflict_from_eq(eq->lhs(), eq->rhs(), lit);
        }
        diseq_stack_.push_back({eq->lhs(), eq->rhs(), lit});
    }
    return nullptr;
}

void CClosure::backtrack_literal(Literal /*lit*/) {
    if (literal_merge_marks_.empty()) return;
    size_t merge_mark = literal_merge_marks_.back();
    literal_merge_marks_.pop_back();
    size_t diseq_mark = literal_diseq_marks_.back();
    literal_diseq_marks_.pop_back();
    if (!set_literals_.empty()) set_literals_.pop_back();

    diseq_stack_.resize(diseq_mark);
    bool undid_merge = (merge_history_.size() > merge_mark);
    while (merge_history_.size() > merge_mark) {
        UndoMerge undo = std::move(merge_history_.back());
        merge_history_.pop_back();
        // Restore reps
        for (size_t i = undo.old_new_members_size; i < undo.new_rep->members.size(); ++i) {
            undo.new_rep->members[i]->set_rep(undo.old_rep);
        }
        undo.new_rep->members.resize(undo.old_new_members_size);
        undo.new_rep->parents.resize(undo.old_new_parents_size);
        undo.new_rep->class_has_array_idx = undo.old_new_has_array_idx;
        // Restore proof forest edges in reverse order
        for (size_t i = undo.saved_proof_edges.size(); i > 0; --i) {
            auto& [node, edge] = undo.saved_proof_edges[i - 1];
            node->proof_parent = std::move(edge);
        }
        if (trigger_net_) trigger_net_->undo_to(undo.trigger_undo_mark);
        sig_dirty_ = true;
        parents_dirty_ = true;
    }
    // Defer eq_watches_ rebuild until backtrack_complete() or next merge (avoids O(B * |eq_atoms_|) thrash!).
    if (undid_merge) {
        eq_watches_dirty_ = true;
        ++merge_epoch_;
        ++array_merge_epoch_;
    }
}

void CClosure::backtrack_start() {
    prop_queue_.clear();
    prop_head_ = 0;
    prop_reasons_.clear();
    merge_queue_.clear();
    pending_conflict_ = nullptr;
}

Clause* CClosure::backtrack_complete() {
    ensure_eq_watches();
    return nullptr;
}

void CClosure::backtrack_all() {
    prop_queue_.clear();
    prop_head_ = 0;
    prop_reasons_.clear();
    merge_queue_.clear();
    pending_lemmas_.clear();
    pending_conflict_ = nullptr;
    while (!merge_history_.empty()) {
        UndoMerge undo = std::move(merge_history_.back());
        merge_history_.pop_back();
        for (size_t i = undo.old_new_members_size; i < undo.new_rep->members.size(); ++i) {
            undo.new_rep->members[i]->set_rep(undo.old_rep);
        }
        undo.new_rep->members.resize(undo.old_new_members_size);
        undo.new_rep->parents.resize(undo.old_new_parents_size);
        undo.new_rep->class_has_array_idx = undo.old_new_has_array_idx;
        for (size_t i = undo.saved_proof_edges.size(); i > 0; --i) {
            auto& [node, edge] = undo.saved_proof_edges[i - 1];
            node->proof_parent = std::move(edge);
        }
        if (trigger_net_) trigger_net_->undo_to(undo.trigger_undo_mark);
    }
    literal_merge_marks_.clear();
    literal_diseq_marks_.clear();
    set_literals_.clear();
    // Keep permanent true != false disequality at index 0
    if (diseq_stack_.size() > 1) diseq_stack_.resize(1);
    sig_dirty_ = true;
    parents_dirty_ = true;
    eq_watches_dirty_ = true;
    ++merge_epoch_;
    ++array_merge_epoch_;
}

Literal CClosure::get_propagated_literal() {
    while (prop_head_ < prop_queue_.size()) {
        PendingProp pp = std::move(prop_queue_[prop_head_++]);
        if (engine_.is_true(pp.lit)) continue;
        prop_reasons_[pp.lit] = {std::move(pp.reasons), pp.annot};
        return pp.lit;
    }
    prop_queue_.clear();
    prop_head_ = 0;
    return Literal();
}

Clause* CClosure::get_unit_clause(Literal lit) {
    auto it = prop_reasons_.find(lit);
    if (it == prop_reasons_.end()) return nullptr;
    auto [reasons, annot] = std::move(it->second);
    prop_reasons_.erase(it);
    std::vector<Literal> lits;
    lits.reserve(reasons.size() + 1);
    lits.push_back(lit);
    for (Literal r : reasons) {
        if (!r.is_null() && r != lit && r != lit.negate()) {
            lits.push_back(r.negate());
        }
    }
    deduplicate_lits(lits);
    return engine_.make_theory_clause(std::move(lits), annot);
}

Clause* CClosure::checkpoint() {
    if (!merge_queue_.empty()) {
        if (Clause* c = process_merge_queue()) return c;
    }
    if (merge_epoch_ != last_cp_epoch_) {
        for (const auto& d : diseq_stack_) {
            if (d.a->rep() == d.b->rep()) {
                return make_conflict_from_eq(d.a, d.b, d.reason);
            }
        }
        last_cp_epoch_ = merge_epoch_;
    }
    if (eq_atoms_.size() < last_cp_eq_atoms_) last_cp_eq_atoms_ = 0;
    for (size_t i = last_cp_eq_atoms_; i < eq_atoms_.size(); ++i) {
        CCEquality* eq = eq_atoms_[i];
        if (engine_.is_false(eq->get_pos_lit()) && eq->lhs()->rep() == eq->rhs()->rep()) {
            return make_conflict_from_eq(eq->lhs(), eq->rhs(), eq->get_neg_lit());
        }
    }
    last_cp_eq_atoms_ = eq_atoms_.size();
    return nullptr;
}

Clause* CClosure::final_check() {
    if (sig_dirty_ || !merge_queue_.empty()) {
        if (Clause* c = process_merge_queue()) return c;
    }
    // Check all active disequalities
    for (const auto& d : diseq_stack_) {
        if (d.a->rep() == d.b->rep()) {
            return make_conflict_from_eq(d.a, d.b, d.reason);
        }
    }
    return nullptr;
}

Literal CClosure::get_suggestion() {
    return Literal();
}

void CClosure::increased_decide_level(int) {}
void CClosure::decreased_decide_level(int) {}

void CClosure::remove_atom(DPLLAtom* atom) {
    if (atom->kind() == AtomKind::CCEquality) {
        CCEquality* eq = static_cast<CCEquality*>(atom);
        uint64_t key = unordered_pair_key(eq->lhs()->id(), eq->rhs()->id());
        eq_map_.erase(key);
    }
}

CCTriggerNetwork& CClosure::trigger_network() {
    if (!trigger_net_) {
        trigger_net_ = std::make_unique<CCTriggerNetwork>(*this);
        // Backfill scope depth so subsequent push()/pop() align with CClosure assertion stack.
        for (size_t i = 0; i < term_marks_.size(); ++i) trigger_net_->push();
    }
    return *trigger_net_;
}

void CClosure::push() {
    term_marks_.push_back(terms_.size());
    eq_marks_.push_back(eq_atoms_.size());
    shared_marks_.push_back(shared_terms_.size());
    if (trigger_net_) trigger_net_->push();
}

void CClosure::pop() {
    backtrack_all();
    if (trigger_net_) trigger_net_->pop();
    size_t sm = shared_marks_.back(); shared_marks_.pop_back();
    while (shared_terms_.size() > sm) {
        shared_terms_.back()->is_shared = false;
        shared_terms_.pop_back();
    }
    size_t em = eq_marks_.back(); eq_marks_.pop_back();
    while (eq_atoms_.size() > em) {
        CCEquality* eq = eq_atoms_.back();
        eq_atoms_.pop_back();
        eq_map_.erase(unordered_pair_key(eq->lhs()->id(), eq->rhs()->id()));
    }
    size_t tm = term_marks_.back(); term_marks_.pop_back();
    while (terms_.size() > tm) {
        CCTerm* t = terms_.back();
        terms_.pop_back();
        term_map_.erase(t->flat_term());
        if (t->is_app()) {
            for (CCTerm* a : t->as_app()->args()) {
                auto& ps = a->parents;
                ps.erase(std::remove(ps.begin(), ps.end(), t->as_app()), ps.end());
            }
        }
    }
    eq_watches_dirty_ = true;
    ++merge_epoch_;
    ++array_merge_epoch_;
    sig_dirty_ = true;
    parents_dirty_ = true;
}

} // namespace helix

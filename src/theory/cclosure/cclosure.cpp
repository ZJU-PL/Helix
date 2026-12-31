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

constexpr size_t kNegPropEqWatchCap = 512;
constexpr size_t kNegPropDiseqWatchCap = 256;
constexpr size_t kNegPropDistinctWatchCap = 32;

inline void pop_watch_u32(std::vector<uint32_t>& vec, uint32_t val) noexcept {
    if (!vec.empty() && vec.back() == val) {
        vec.pop_back();
        return;
    }
    for (size_t i = vec.size(); i > 0; --i) {
        if (vec[i - 1] == val) {
            vec.erase(vec.begin() + static_cast<ptrdiff_t>(i - 1));
            return;
        }
    }
}

} // namespace

CClosure::CClosure(DPLLEngine& engine) : engine_(engine) {
    sig_dirty_ = false;
    true_cc_ = create_base_term(engine_.smt_theory().true_term());
    false_cc_ = create_base_term(engine_.smt_theory().false_term());
    // true != false is always active as a permanent disequality at index 0
    push_diseq_entry(true_cc_, false_cc_, Literal());
}

CClosure::~CClosure() = default;

void CClosure::ensure_term_watch_slots(uint32_t id) {
    if (id >= eq_watches_.size()) {
        const size_t n = static_cast<size_t>(id) + 1;
        eq_watches_.resize(n);
        diseq_watches_.resize(n);
        distinct_watches_.resize(n);
    }
}

CCTerm* CClosure::get_cc_term(Term* t) const {
    auto it = term_map_.find(t);
    return it == term_map_.end() ? nullptr : it->second;
}

CCTerm* CClosure::create_base_term(Term* t) {
    if (CCTerm* existing = get_cc_term(t)) return existing;
    const uint32_t id = static_cast<uint32_t>(terms_.size());
    auto node = std::make_unique<CCBaseTerm>(id, t, engine_.stack_level());
    CCTerm* raw = node.get();
    raw->members.push_back(raw);
    owned_terms_.push_back(std::move(node));
    terms_.push_back(raw);
    term_map_[t] = raw;
    ensure_term_watch_slots(id);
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
    const uint32_t id = static_cast<uint32_t>(terms_.size());
    auto node = std::make_unique<CCAppTerm>(id, t, fn, std::move(args), engine_.stack_level());
    CCAppTerm* raw = node.get();
    raw->members.push_back(raw);
    owned_terms_.push_back(std::move(node));
    terms_.push_back(raw);
    term_map_[t] = raw;
    ensure_term_watch_slots(id);
    if (!merge_history_.empty()) {
        has_midsearch_apps_ = true;
    }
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
    // Register parent links on argument representatives
    if (!parents_dirty_) {
        for (CCTerm* arg : raw->args()) {
            arg->rep()->parents.push_back(raw);
        }
    }
    if (!sig_dirty_) {
        bool inserted = false;
        CCAppTerm* existing = sig_table_.insert_or_find(raw, inserted);
        if (!inserted && existing->rep() != raw->rep()) {
            merge_queue_.push_back({existing, raw, Literal(), existing, raw, 0, 0, true});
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

    if (!merge_history_.empty()) {
        has_midsearch_eqs_ = true;
    }

    // Watch both endpoints' representatives for fast equality propagation
    if (!eq_watches_dirty_) {
        const uint32_t rl = lhs->rep()->id();
        const uint32_t rr = rhs->rep()->id();
        eq_watches_[rl].push_back(raw);
        if (rr != rl) eq_watches_[rr].push_back(raw);
    }

    // Lazily propagate if already equal or disequal in current assignment
    if (raw->is_undecided()) {
        CCTerm* rl = lhs->rep();
        CCTerm* rr = rhs->rep();
        if (rl == rr) {
            enqueue_lazy_pos_prop(raw);
        } else {
            if (!engine_.has_strings()) {
                const uint32_t di = find_diseq_index(rl, rr);
                if (di != UINT32_MAX) {
                    const bool swapped = (diseq_stack_[di].a->rep() != rl);
                    enqueue_lazy_neg_prop_diseq(raw, di, swapped);
                    return raw;
                }
            }
            CCTerm* da = nullptr;
            CCTerm* db = nullptr;
            if (find_distinct_conflict(rl, rr, da, db)) {
                enqueue_lazy_neg_prop_distinct(raw, da, db);
            }
        }
    }
    return raw;
}

void CClosure::add_shared_term(CCTerm* t) {
    if (t->is_shared) return;
    t->is_shared = true;
    shared_terms_.push_back(t);
    need_nelson_oppen_ = true;
}

void CClosure::push_diseq_entry(CCTerm* a, CCTerm* b, Literal reason_lit) {
    const uint32_t idx = static_cast<uint32_t>(diseq_stack_.size());
    const uint32_t ra_id = a->rep()->id();
    const uint32_t rb_id = b->rep()->id();
    diseq_stack_.push_back({a, b, reason_lit});
    diseq_push_undo_.push_back({ra_id, rb_id});
    diseq_watches_[ra_id].push_back(idx);
    if (rb_id != ra_id) {
        diseq_watches_[rb_id].push_back(idx);
    }
}

void CClosure::add_diseq_constraint(CCTerm* a, CCTerm* b, Literal reason_lit) {
    push_diseq_entry(a, b, reason_lit);
}

Clause* CClosure::add_distinct_group(std::vector<CCTerm*> members) {
    if (members.size() < 2) return nullptr;
    uint32_t g = ++cur_diseq_partner_gen_;
    if (g == 0) {
        std::fill(diseq_partner_gen_.begin(), diseq_partner_gen_.end(), 0u);
        g = ++cur_diseq_partner_gen_;
    }
    if (diseq_partner_gen_.size() < terms_.size()) {
        diseq_partner_gen_.resize(terms_.size(), 0u);
        diseq_partner_idx_.resize(terms_.size(), 0u);
    }

    CCTerm* conflict_a = nullptr;
    CCTerm* conflict_b = nullptr;
    for (uint32_t i = 0; i < members.size(); ++i) {
        const uint32_t rid = members[i]->rep()->id();
        if (diseq_partner_gen_[rid] == g) {
            conflict_a = members[diseq_partner_idx_[rid]];
            conflict_b = members[i];
            break;
        }
        diseq_partner_gen_[rid] = g;
        diseq_partner_idx_[rid] = i;
    }

    const uint32_t gid = static_cast<uint32_t>(distinct_groups_.size());
    distinct_groups_.push_back({std::move(members), engine_.stack_level()});
    const auto& grp = distinct_groups_.back().members;
    for (uint32_t i = 0; i < grp.size(); ++i) {
        distinct_watches_[grp[i]->rep()->id()].push_back({gid, i});
    }

    if (conflict_a != nullptr) {
        if (conflict_a == conflict_b) {
            return make_conflict_from_reasons(
                {}, engine_.own_annotation<CCAnnotation>(CCAnnotation::Kind::Transitivity, "CC"));
        }
        return make_conflict_from_eq(conflict_a, conflict_b, Literal());
    }

    // Lazily propagate any pre-existing undecided CCEqualities between group members.
    if (!eq_watches_dirty_) {
        for (uint32_t i = 0; i < grp.size(); ++i) {
            const uint32_t rid = grp[i]->rep()->id();
            const auto& eqs = eq_watches_[rid];
            if (eqs.size() > kNegPropEqWatchCap) continue;
            for (CCEquality* eq : eqs) {
                if (!eq->is_undecided()) continue;
                const uint32_t rl = eq->lhs()->rep()->id();
                const uint32_t rr = eq->rhs()->rep()->id();
                if (rl == rr) continue;
                if (rl < diseq_partner_gen_.size() && rr < diseq_partner_gen_.size() &&
                    diseq_partner_gen_[rl] == g && diseq_partner_gen_[rr] == g) {
                    enqueue_lazy_neg_prop_distinct(
                        eq, grp[diseq_partner_idx_[rl]], grp[diseq_partner_idx_[rr]]);
                }
            }
        }
    }
    return nullptr;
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

uint32_t CClosure::find_diseq_index(CCTerm* ra, CCTerm* rb) const noexcept {
    if (ra == rb) return UINT32_MAX;
    const auto& wa = diseq_watches_[ra->id()];
    const auto& wb = diseq_watches_[rb->id()];
    if (wa.empty() || wb.empty()) return UINT32_MAX;
    const auto& scan = (wa.size() <= wb.size()) ? wa : wb;
    for (uint32_t di : scan) {
        const DiseqEntry& d = diseq_stack_[di];
        CCTerm* da = d.a->rep();
        CCTerm* db = d.b->rep();
        if ((da == ra && db == rb) || (da == rb && db == ra)) {
            return di;
        }
    }
    return UINT32_MAX;
}

bool CClosure::find_distinct_conflict(CCTerm* ra, CCTerm* rb,
                                      CCTerm*& out_a, CCTerm*& out_b) const {
    if (ra == rb || distinct_groups_.empty()) return false;
    const auto& wa = distinct_watches_[ra->id()];
    const auto& wb = distinct_watches_[rb->id()];
    if (wa.empty() || wb.empty()) return false;

    uint32_t g = ++cur_distinct_gen_;
    if (g == 0) {
        std::fill(distinct_mark_gen_.begin(), distinct_mark_gen_.end(), 0u);
        g = ++cur_distinct_gen_;
    }
    if (distinct_mark_gen_.size() < distinct_groups_.size()) {
        distinct_mark_gen_.resize(distinct_groups_.size(), 0u);
        distinct_mark_member_.resize(distinct_groups_.size(), nullptr);
    }

    if (wa.size() <= wb.size()) {
        for (const DistinctWatch& w : wa) {
            distinct_mark_gen_[w.group_id] = g;
            distinct_mark_member_[w.group_id] = distinct_groups_[w.group_id].members[w.member_idx];
        }
        for (const DistinctWatch& w : wb) {
            if (distinct_mark_gen_[w.group_id] == g) {
                out_a = distinct_mark_member_[w.group_id];
                out_b = distinct_groups_[w.group_id].members[w.member_idx];
                return true;
            }
        }
    } else {
        for (const DistinctWatch& w : wb) {
            distinct_mark_gen_[w.group_id] = g;
            distinct_mark_member_[w.group_id] = distinct_groups_[w.group_id].members[w.member_idx];
        }
        for (const DistinctWatch& w : wa) {
            if (distinct_mark_gen_[w.group_id] == g) {
                out_a = distinct_groups_[w.group_id].members[w.member_idx];
                out_b = distinct_mark_member_[w.group_id];
                return true;
            }
        }
    }
    return false;
}

bool CClosure::are_disequal(CCTerm* a, CCTerm* b) const {
    CCTerm* ra = a->rep();
    CCTerm* rb = b->rep();
    if (ra == rb) return false;
    if (find_diseq_index(ra, rb) != UINT32_MAX) return true;
    CCTerm* da = nullptr;
    CCTerm* db = nullptr;
    return find_distinct_conflict(ra, rb, da, db);
}

Literal CClosure::find_diseq_reason(CCTerm* a, CCTerm* b) const {
    CCTerm* ra = a->rep();
    CCTerm* rb = b->rep();
    const uint32_t di = find_diseq_index(ra, rb);
    return di != UINT32_MAX ? diseq_stack_[di].reason : Literal();
}

bool CClosure::explain_diseq(CCTerm* a, CCTerm* b, std::vector<Literal>& out_true_reasons) {
    CCTerm* ra = a->rep();
    CCTerm* rb = b->rep();
    if (ra == rb) return false;

    const uint32_t di = find_diseq_index(ra, rb);
    if (di != UINT32_MAX) {
        uint32_t edge_gen = ++cur_edge_gen_;
        if (edge_gen == 0) {
            std::fill(edge_seen_gen_.begin(), edge_seen_gen_.end(), 0u);
            edge_gen = ++cur_edge_gen_;
        }
        if (edge_seen_gen_.size() < terms_.size()) edge_seen_gen_.resize(terms_.size(), 0u);
        uint32_t lit_gen = ++cur_lit_gen_;
        if (lit_gen == 0) {
            std::fill(lit_seen_gen_.begin(), lit_seen_gen_.end(), 0u);
            lit_gen = ++cur_lit_gen_;
        }
        std::unordered_set<Literal, LiteralHash> fallback_lits;
        const DiseqEntry& d = diseq_stack_[di];
        if (!d.reason.is_null() && mark_lit_seen(d.reason, lit_gen, fallback_lits)) {
            out_true_reasons.push_back(d.reason);
        }
        if (d.a->rep() == ra) {
            explain_eq_impl(a, d.a, out_true_reasons, edge_gen, lit_gen, fallback_lits);
            explain_eq_impl(b, d.b, out_true_reasons, edge_gen, lit_gen, fallback_lits);
        } else {
            explain_eq_impl(a, d.b, out_true_reasons, edge_gen, lit_gen, fallback_lits);
            explain_eq_impl(b, d.a, out_true_reasons, edge_gen, lit_gen, fallback_lits);
        }
        return true;
    }

    CCTerm* da = nullptr;
    CCTerm* db = nullptr;
    if (find_distinct_conflict(ra, rb, da, db)) {
        uint32_t edge_gen = ++cur_edge_gen_;
        if (edge_gen == 0) {
            std::fill(edge_seen_gen_.begin(), edge_seen_gen_.end(), 0u);
            edge_gen = ++cur_edge_gen_;
        }
        if (edge_seen_gen_.size() < terms_.size()) edge_seen_gen_.resize(terms_.size(), 0u);
        uint32_t lit_gen = ++cur_lit_gen_;
        if (lit_gen == 0) {
            std::fill(lit_seen_gen_.begin(), lit_seen_gen_.end(), 0u);
            lit_gen = ++cur_lit_gen_;
        }
        std::unordered_set<Literal, LiteralHash> fallback_lits;
        explain_eq_impl(a, da, out_true_reasons, edge_gen, lit_gen, fallback_lits);
        explain_eq_impl(b, db, out_true_reasons, edge_gen, lit_gen, fallback_lits);
        return true;
    }
    return false;
}

bool CClosure::mark_lit_seen(Literal lit, uint32_t lit_gen,
                             std::unordered_set<Literal, LiteralHash>& fallback_lits) {
    if (lit.is_null()) return false;
    const int32_t idx = lit.get_atom()->index_in_engine;
    if (idx >= 0) {
        const size_t key = (static_cast<size_t>(idx) << 1) | static_cast<size_t>(lit.is_negated());
        if (key >= lit_seen_gen_.size()) {
            lit_seen_gen_.resize(key + 1, 0u);
        }
        if (lit_seen_gen_[key] == lit_gen) return false;
        lit_seen_gen_[key] = lit_gen;
        return true;
    }
    return fallback_lits.insert(lit).second;
}

void CClosure::deduplicate_lits(std::vector<Literal>& lits) {
    if (lits.empty()) return;
    uint32_t lit_gen = ++cur_lit_gen_;
    if (lit_gen == 0) {
        std::fill(lit_seen_gen_.begin(), lit_seen_gen_.end(), 0u);
        lit_gen = ++cur_lit_gen_;
    }
    std::unordered_set<Literal, LiteralHash> fallback_lits;
    size_t w = 0;
    for (size_t i = 0; i < lits.size(); ++i) {
        if (!lits[i].is_null() && mark_lit_seen(lits[i], lit_gen, fallback_lits)) {
            lits[w++] = lits[i];
        }
    }
    lits.resize(w);
}

void CClosure::re_root_proof_tree(CCTerm* node) {
    reroot_path_buf_.clear();
    CCTerm* cur = node;
    while (cur->has_proof_parent()) {
        reroot_path_buf_.push_back(cur);
        cur = cur->proof_parent.target;
    }
    if (reroot_path_buf_.empty()) return;
    // Save old edges onto flat undo arena before reversing
    for (CCTerm* p : reroot_path_buf_) {
        proof_undo_stack_.push_back({p, p->proof_parent});
    }
    proof_undo_stack_.push_back({cur, cur->proof_parent});
    // Reverse edges along the path so `node` becomes the new root
    for (size_t i = reroot_path_buf_.size(); i > 0; --i) {
        CCTerm* child = reroot_path_buf_[i - 1];
        CCTerm* parent = child->proof_parent.target;
        CCProofEdge rev = child->proof_parent;
        rev.target = child;
        if (rev.is_congruence) std::swap(rev.cong_a, rev.cong_b);
        parent->proof_parent = rev;
    }
    node->proof_parent = CCProofEdge{};
}

void CClosure::explain_eq_impl(CCTerm* a, CCTerm* b, std::vector<Literal>& out,
                               uint32_t edge_gen, uint32_t lit_gen,
                               std::unordered_set<Literal, LiteralHash>& fallback_lits) {
    if (a == b) return;
    explain_pair_buf_.clear();
    explain_pair_buf_.emplace_back(a, b);
    while (!explain_pair_buf_.empty()) {
        auto [x, y] = explain_pair_buf_.back();
        explain_pair_buf_.pop_back();
        if (x == y) continue;

        uint32_t m = ++mark_ctr_;
        if (m == 0) {
            for (CCTerm* t : terms_) t->mark = 0;
            m = ++mark_ctr_;
        }
        CCTerm* cur = x;
        while (cur) {
            cur->mark = m;
            cur = cur->proof_parent.target;
        }
        CCTerm* lca = y;
        while (lca && lca->mark != m) {
            lca = lca->proof_parent.target;
        }

        auto walk = [&](CCTerm* start) {
            CCTerm* p = start;
            while (p && p != lca) {
                const CCProofEdge& e = p->proof_parent;
                if (!e.target) break;
                const uint32_t pid = p->id();
                if (edge_seen_gen_[pid] != edge_gen) {
                    edge_seen_gen_[pid] = edge_gen;
                    if (!e.reason_lit.is_null()) {
                        if (mark_lit_seen(e.reason_lit, lit_gen, fallback_lits)) {
                            out.push_back(e.reason_lit);
                        }
                    } else if (e.is_congruence) {
                        CCAppTerm* app_a = e.cong_a->as_app();
                        CCAppTerm* app_b = e.cong_b->as_app();
                        assert(app_a->func() == app_b->func() &&
                               app_a->num_args() == app_b->num_args());
                        for (size_t i = 0; i < app_a->num_args(); ++i) {
                            CCTerm* ai = app_a->arg(i);
                            CCTerm* bi = app_b->arg(i);
                            if (ai != bi) explain_pair_buf_.emplace_back(ai, bi);
                        }
                    } else {
                        for (uint32_t k = 0; k < e.ext_len; ++k) {
                            Literal rl = ext_reasons_arena_[e.ext_begin + k];
                            if (!rl.is_null() && mark_lit_seen(rl, lit_gen, fallback_lits)) {
                                out.push_back(rl);
                            }
                        }
                    }
                }
                p = e.target;
            }
        };
        walk(x);
        walk(y);
    }
}

void CClosure::explain_eq(CCTerm* a, CCTerm* b, std::vector<Literal>& out_true_reasons) {
    if (a == b) return;
    uint32_t edge_gen = ++cur_edge_gen_;
    if (edge_gen == 0) {
        std::fill(edge_seen_gen_.begin(), edge_seen_gen_.end(), 0u);
        edge_gen = ++cur_edge_gen_;
    }
    if (edge_seen_gen_.size() < terms_.size()) edge_seen_gen_.resize(terms_.size(), 0u);
    uint32_t lit_gen = ++cur_lit_gen_;
    if (lit_gen == 0) {
        std::fill(lit_seen_gen_.begin(), lit_seen_gen_.end(), 0u);
        lit_gen = ++cur_lit_gen_;
    }
    std::unordered_set<Literal, LiteralHash> fallback_lits;
    explain_eq_impl(a, b, out_true_reasons, edge_gen, lit_gen, fallback_lits);
}

Clause* CClosure::make_conflict_from_reasons(const std::vector<Literal>& true_reasons,
                                             const IAnnotation* annot) {
    std::vector<Literal> lits;
    lits.reserve(true_reasons.size());
    uint32_t lit_gen = ++cur_lit_gen_;
    if (lit_gen == 0) {
        std::fill(lit_seen_gen_.begin(), lit_seen_gen_.end(), 0u);
        lit_gen = ++cur_lit_gen_;
    }
    std::unordered_set<Literal, LiteralHash> fallback_lits;
    for (Literal r : true_reasons) {
        if (r.is_null()) continue;
        Literal neg = r.negate();
        if (mark_lit_seen(neg, lit_gen, fallback_lits)) {
            lits.push_back(neg);
        }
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
    PendingProp pp;
    pp.lit = lit;
    pp.reasons = std::move(true_reasons);
    pp.annot = annot;
    pp.is_lazy = false;
    prop_queue_.push_back(std::move(pp));
}

void CClosure::enqueue_lazy_pos_prop(CCEquality* eq) {
    if (!eq->is_undecided()) return;
    PendingProp pp;
    pp.lit = eq->get_pos_lit();
    pp.is_lazy = true;
    prop_queue_.push_back(std::move(pp));
}

void CClosure::enqueue_lazy_neg_prop_diseq(CCEquality* eq, uint32_t diseq_idx, bool swapped) {
    if (!eq->is_undecided()) return;
    // Skip when StringTheory is active (str.len equalities have Int sort and string
    // predicates have Bool sort) or on String/RegLan sorts to preserve StringTheory's
    // split heuristics and avoid triggering redundant length-disequality lemmas.
    if (engine_.has_strings()) return;
    Sort* rs = eq->lhs()->sort()->real_sort();
    if (rs->is_string_sort() || rs->is_reglan_sort()) return;
    PendingProp pp;
    pp.lit = eq->get_neg_lit();
    pp.diseq_idx = diseq_idx;
    pp.diseq_swapped = swapped;
    pp.is_lazy = true;
    prop_queue_.push_back(std::move(pp));
}

void CClosure::enqueue_lazy_neg_prop_distinct(CCEquality* eq, CCTerm* da, CCTerm* db) {
    if (!eq->is_undecided()) return;
    PendingProp pp;
    pp.lit = eq->get_neg_lit();
    pp.distinct_a = da;
    pp.distinct_b = db;
    pp.is_lazy = true;
    prop_queue_.push_back(std::move(pp));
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

    auto append_pm_reasons = [&](std::vector<Literal>& reasons, uint32_t edge_gen, uint32_t lit_gen,
                                 std::unordered_set<Literal, LiteralHash>& fallback_lits) {
        if (!pm.reason_lit.is_null()) {
            if (mark_lit_seen(pm.reason_lit, lit_gen, fallback_lits)) {
                reasons.push_back(pm.reason_lit);
            }
        } else if (pm.is_congruence) {
            CCAppTerm* ca = pm.cong_a->as_app();
            CCAppTerm* cb = pm.cong_b->as_app();
            for (size_t i = 0; i < ca->num_args(); ++i) {
                explain_eq_impl(ca->arg(i), cb->arg(i), reasons, edge_gen, lit_gen, fallback_lits);
            }
        } else {
            for (uint32_t k = 0; k < pm.ext_len; ++k) {
                Literal er = pending_ext_arena_[pm.ext_begin + k];
                if (!er.is_null() && mark_lit_seen(er, lit_gen, fallback_lits)) {
                    reasons.push_back(er);
                }
            }
        }
    };

    // 1a. O(min) disequality conflict check BEFORE mutating reps, preferring lowest decide_level!
    {
        const auto& w_old = diseq_watches_[old_rep->id()];
        const auto& w_new = diseq_watches_[new_rep->id()];
        if (!w_old.empty() && !w_new.empty()) {
            const auto& scan = (w_old.size() <= w_new.size()) ? w_old : w_new;
            uint32_t best_di = UINT32_MAX;
            int best_lv = INT32_MAX;
            for (uint32_t di : scan) {
                const DiseqEntry& d = diseq_stack_[di];
                CCTerm* da = d.a->rep();
                CCTerm* db = d.b->rep();
                if ((da == old_rep && db == new_rep) || (da == new_rep && db == old_rep)) {
                    const int lv = d.reason.is_null() ? -1 : d.reason.get_atom()->decide_level;
                    if (lv < best_lv) {
                        best_lv = lv;
                        best_di = di;
                        if (lv <= 0) break;
                    }
                }
            }
            if (best_di != UINT32_MAX) {
                const DiseqEntry& d = diseq_stack_[best_di];
                CCTerm* da = d.a->rep();
                CCTerm* db = d.b->rep();
                uint32_t edge_gen = ++cur_edge_gen_;
                if (edge_gen == 0) {
                    std::fill(edge_seen_gen_.begin(), edge_seen_gen_.end(), 0u);
                    edge_gen = ++cur_edge_gen_;
                }
                if (edge_seen_gen_.size() < terms_.size()) edge_seen_gen_.resize(terms_.size(), 0u);
                uint32_t lit_gen = ++cur_lit_gen_;
                if (lit_gen == 0) {
                    std::fill(lit_seen_gen_.begin(), lit_seen_gen_.end(), 0u);
                    lit_gen = ++cur_lit_gen_;
                }
                std::unordered_set<Literal, LiteralHash> fallback_lits;
                std::vector<Literal> reasons;
                if (!d.reason.is_null() && mark_lit_seen(d.reason, lit_gen, fallback_lits)) {
                    reasons.push_back(d.reason);
                }
                explain_eq_impl(d.a, (da == old_rep ? from : to), reasons, edge_gen, lit_gen, fallback_lits);
                explain_eq_impl(d.b, (db == old_rep ? from : to), reasons, edge_gen, lit_gen, fallback_lits);
                append_pm_reasons(reasons, edge_gen, lit_gen, fallback_lits);
                return make_conflict_from_reasons(
                    reasons, engine_.own_annotation<CCAnnotation>(CCAnnotation::Kind::Congruence, "CC"));
            }
        }
    }

    // 1b. O(min) DistinctGroup collision check BEFORE mutating reps
    {
        CCTerm* da_term = nullptr;
        CCTerm* db_term = nullptr;
        if (find_distinct_conflict(old_rep, new_rep, da_term, db_term)) {
            uint32_t edge_gen = ++cur_edge_gen_;
            if (edge_gen == 0) {
                std::fill(edge_seen_gen_.begin(), edge_seen_gen_.end(), 0u);
                edge_gen = ++cur_edge_gen_;
            }
            if (edge_seen_gen_.size() < terms_.size()) edge_seen_gen_.resize(terms_.size(), 0u);
            uint32_t lit_gen = ++cur_lit_gen_;
            if (lit_gen == 0) {
                std::fill(lit_seen_gen_.begin(), lit_seen_gen_.end(), 0u);
                lit_gen = ++cur_lit_gen_;
            }
            std::unordered_set<Literal, LiteralHash> fallback_lits;
            std::vector<Literal> reasons;
            explain_eq_impl(da_term, from, reasons, edge_gen, lit_gen, fallback_lits);
            explain_eq_impl(db_term, to, reasons, edge_gen, lit_gen, fallback_lits);
            append_pm_reasons(reasons, edge_gen, lit_gen, fallback_lits);
            return make_conflict_from_reasons(
                reasons, engine_.own_annotation<CCAnnotation>(CCAnnotation::Kind::Congruence, "CC"));
        }
    }

    ensure_eq_watches();

    // 2. Record pure-POD undo frame & update proof forest
    UndoMerge undo;
    undo.old_rep = old_rep;
    undo.new_rep = new_rep;
    undo.old_new_members_size = new_rep->members.size();
    undo.old_new_parents_size = new_rep->parents.size();
    undo.old_new_eq_watches_size = eq_watches_[new_rep->id()].size();
    undo.old_new_diseq_watches_size = diseq_watches_[new_rep->id()].size();
    undo.old_new_distinct_watches_size = distinct_watches_[new_rep->id()].size();
    undo.proof_undo_mark = proof_undo_stack_.size();
    undo.sig_undo_mark = sig_undo_stack_.size();
    undo.ext_arena_mark = ext_reasons_arena_.size();
    undo.trigger_undo_mark = trigger_net_ ? trigger_net_->undo_mark() : 0;
    undo.old_new_has_array_idx = new_rep->class_has_array_idx;

    const bool touches_array = old_rep->sort()->real_sort()->is_array_sort() ||
                               old_rep->class_has_array_idx || new_rep->class_has_array_idx;

    re_root_proof_tree(from);
    proof_undo_stack_.push_back({from, from->proof_parent});

    CCProofEdge edge;
    edge.target = to;
    edge.reason_lit = pm.reason_lit;
    edge.is_congruence = pm.is_congruence;
    edge.cong_a = pm.is_congruence ? (from == pm.a ? pm.cong_a : pm.cong_b) : nullptr;
    edge.cong_b = pm.is_congruence ? (from == pm.a ? pm.cong_b : pm.cong_a) : nullptr;
    if (pm.ext_len > 0) {
        edge.ext_begin = static_cast<uint32_t>(ext_reasons_arena_.size());
        edge.ext_len = pm.ext_len;
        ext_reasons_arena_.insert(
            ext_reasons_arena_.end(),
            pending_ext_arena_.begin() + static_cast<ptrdiff_t>(pm.ext_begin),
            pending_ext_arena_.begin() + static_cast<ptrdiff_t>(pm.ext_begin + pm.ext_len));
    }
    edge.decide_level = static_cast<uint32_t>(engine_.get_decide_level());
    from->proof_parent = edge;

    // 3. Erase affected parent apps from FlatSigTable BEFORE mutating reps (for O(Δ) undo!)
    const bool track_sig = !sig_dirty_;
    const bool record_sig_undo = track_sig && !has_midsearch_apps_;
    if (track_sig) {
        affected_parents_buf_.clear();
        uint32_t pm_mark = ++mark_ctr_;
        if (pm_mark == 0) {
            for (CCTerm* t : terms_) t->mark = 0;
            pm_mark = ++mark_ctr_;
        }
        for (CCAppTerm* p : old_rep->parents) {
            if (p->mark == pm_mark) continue;
            p->mark = pm_mark;
            affected_parents_buf_.push_back(p);
            if (sig_table_.erase_exact(p) && record_sig_undo) {
                sig_undo_stack_.push_back({p, false});
            }
        }
    }

    // 4. Merge equivalence classes (preserve old_rep's vectors intact for O(Δ) backtrack!)
    for (CCTerm* m : old_rep->members) {
        m->set_rep(new_rep);
        new_rep->members.push_back(m);
    }
    if (!old_rep->parents.empty()) {
        new_rep->parents.insert(new_rep->parents.end(),
                                old_rep->parents.begin(), old_rep->parents.end());
    }
    {
        const auto& dw_src = diseq_watches_[old_rep->id()];
        if (!dw_src.empty()) {
            auto& dw_dst = diseq_watches_[new_rep->id()];
            dw_dst.insert(dw_dst.end(), dw_src.begin(), dw_src.end());
        }
    }
    {
        const auto& dist_src = distinct_watches_[old_rep->id()];
        if (!dist_src.empty()) {
            auto& dist_dst = distinct_watches_[new_rep->id()];
            dist_dst.insert(dist_dst.end(), dist_src.begin(), dist_src.end());
        }
    }
    new_rep->class_has_array_idx = new_rep->class_has_array_idx || old_rep->class_has_array_idx;

    // 5. Re-insert affected parent apps under updated reps & enqueue congruences
    if (track_sig) {
        for (CCAppTerm* p : affected_parents_buf_) {
            bool inserted = false;
            CCAppTerm* existing = sig_table_.insert_or_find(p, inserted);
            if (inserted) {
                if (record_sig_undo) sig_undo_stack_.push_back({p, true});
            } else if (existing->rep() != p->rep()) {
                merge_queue_.push_back({existing, p, Literal(), existing, p, 0, 0, true});
            }
        }
    }

    merge_history_.push_back(undo);
    ++merge_epoch_;
    if (touches_array) ++array_merge_epoch_;

    // 6. Notify LinAr if numeric classes merged
    if (linar_) {
        need_nelson_oppen_ = true;
    }

    // 7. Positive & bounded negative equality propagation (all lazy!)
    check_equality_propagations(old_rep, new_rep,
                                undo.old_new_eq_watches_size,
                                undo.old_new_diseq_watches_size,
                                undo.old_new_distinct_watches_size);

    // 8. Run trigger network & merge listeners
    if (trigger_net_ && trigger_net_->has_triggers()) trigger_net_->on_merge(old_rep, new_rep);
    for (const auto& cb : merge_listeners_) cb(old_rep, new_rep, pm.reason_lit);

    return nullptr;
}

void CClosure::ensure_eq_watches() {
    if (!eq_watches_dirty_) return;
    if (eq_watches_.size() < terms_.size()) {
        eq_watches_.resize(terms_.size());
    }
    for (auto& vec : eq_watches_) vec.clear();
    for (CCEquality* eq : eq_atoms_) {
        const uint32_t rl = eq->lhs()->rep()->id();
        const uint32_t rr = eq->rhs()->rep()->id();
        eq_watches_[rl].push_back(eq);
        if (rr != rl) eq_watches_[rr].push_back(eq);
    }
    if (!merge_history_.empty()) {
        has_midsearch_eqs_ = true;
    }
    eq_watches_dirty_ = false;
}

void CClosure::check_equality_propagations(CCTerm* old_rep, CCTerm* new_rep,
                                           size_t old_new_eq_size,
                                           size_t old_new_diseq_size,
                                           size_t old_new_distinct_size) {
    const uint32_t old_id = old_rep->id();
    const uint32_t new_id = new_rep->id();
    const auto& old_eqs = eq_watches_[old_id];
    auto& dest_eqs = eq_watches_[new_id];

    // 1. Copy old_rep's eq watches into new_rep (keep old_rep intact for O(Δ) backtrack)
    //    and lazily propagate any CCEquality whose two endpoints are now equal.
    if (!old_eqs.empty()) {
        dest_eqs.reserve(dest_eqs.size() + old_eqs.size());
        for (CCEquality* eq : old_eqs) {
            if (eq->lhs()->rep() == eq->rhs()->rep()) {
                if (eq->is_undecided()) enqueue_lazy_pos_prop(eq);
            }
            dest_eqs.push_back(eq);
        }
    }

    // 2. Bounded O(1)-lookup negative equality propagation via diseq_watches_:
    //    Skip when StringTheory is active to avoid disrupting string split/length heuristics.
    if (!engine_.has_strings()) {
    //    (a) old_rep's eq_watches vs new_rep's pre-existing diseq_watches
    if (!old_eqs.empty() && old_new_diseq_size > 0 &&
        old_new_diseq_size <= kNegPropDiseqWatchCap && old_eqs.size() <= kNegPropEqWatchCap) {
        uint32_t g = ++cur_diseq_partner_gen_;
        if (g == 0) {
            std::fill(diseq_partner_gen_.begin(), diseq_partner_gen_.end(), 0u);
            g = ++cur_diseq_partner_gen_;
        }
        if (diseq_partner_gen_.size() < terms_.size()) {
            diseq_partner_gen_.resize(terms_.size(), 0u);
            diseq_partner_idx_.resize(terms_.size(), 0u);
        }
        const auto& dw_new = diseq_watches_[new_id];
        for (size_t i = 0; i < old_new_diseq_size; ++i) {
            const uint32_t di = dw_new[i];
            const DiseqEntry& d = diseq_stack_[di];
            CCTerm* da = d.a->rep();
            CCTerm* db = d.b->rep();
            CCTerm* other = (da == new_rep) ? db : ((db == new_rep) ? da : nullptr);
            if (!other || other == new_rep) continue;
            const uint32_t oid = other->id();
            diseq_partner_gen_[oid] = g;
            diseq_partner_idx_[oid] = di;
        }
        for (CCEquality* eq : old_eqs) {
            if (!eq->is_undecided()) continue;
            CCTerm* rl = eq->lhs()->rep();
            CCTerm* rr = eq->rhs()->rep();
            if (rl == rr) continue;
            CCTerm* other = (rl == new_rep) ? rr : rl;
            const uint32_t oid = other->id();
            if (diseq_partner_gen_[oid] == g) {
                const uint32_t di = diseq_partner_idx_[oid];
                const bool swapped = (diseq_stack_[di].a->rep() != rl);
                enqueue_lazy_neg_prop_diseq(eq, di, swapped);
            }
        }
    }

    //    (b) old_rep's diseq_watches vs new_rep's pre-existing eq_watches
    const auto& old_diseqs = diseq_watches_[old_id];
    if (!old_diseqs.empty() && old_new_eq_size > 0 &&
        old_diseqs.size() <= kNegPropDiseqWatchCap && old_new_eq_size <= kNegPropEqWatchCap) {
        uint32_t g = ++cur_diseq_partner_gen_;
        if (g == 0) {
            std::fill(diseq_partner_gen_.begin(), diseq_partner_gen_.end(), 0u);
            g = ++cur_diseq_partner_gen_;
        }
        if (diseq_partner_gen_.size() < terms_.size()) {
            diseq_partner_gen_.resize(terms_.size(), 0u);
            diseq_partner_idx_.resize(terms_.size(), 0u);
        }
        for (uint32_t di : old_diseqs) {
            const DiseqEntry& d = diseq_stack_[di];
            CCTerm* da = d.a->rep();
            CCTerm* db = d.b->rep();
            CCTerm* other = (da == new_rep) ? db : ((db == new_rep) ? da : nullptr);
            if (!other || other == new_rep) continue;
            const uint32_t oid = other->id();
            diseq_partner_gen_[oid] = g;
            diseq_partner_idx_[oid] = di;
        }
        for (size_t i = 0; i < old_new_eq_size; ++i) {
            CCEquality* eq = dest_eqs[i];
            if (!eq->is_undecided()) continue;
            CCTerm* rl = eq->lhs()->rep();
            CCTerm* rr = eq->rhs()->rep();
            if (rl == rr) continue;
            CCTerm* other = (rl == new_rep) ? rr : rl;
            const uint32_t oid = other->id();
            if (diseq_partner_gen_[oid] == g) {
                const uint32_t di = diseq_partner_idx_[oid];
                const bool swapped = (diseq_stack_[di].a->rep() != rl);
                enqueue_lazy_neg_prop_diseq(eq, di, swapped);
            }
        }
    }
    } // !engine_.has_strings()

    // 3. Bounded negative equality propagation via distinct_watches_
    if (!distinct_groups_.empty()) {
        if (!old_eqs.empty() && old_new_distinct_size > 0 &&
            old_new_distinct_size <= kNegPropDistinctWatchCap && old_eqs.size() <= kNegPropEqWatchCap) {
            for (CCEquality* eq : old_eqs) {
                if (!eq->is_undecided()) continue;
                CCTerm* rl = eq->lhs()->rep();
                CCTerm* rr = eq->rhs()->rep();
                if (rl == rr) continue;
                CCTerm* da = nullptr;
                CCTerm* db = nullptr;
                if (find_distinct_conflict(rl, rr, da, db)) {
                    enqueue_lazy_neg_prop_distinct(eq, da, db);
                }
            }
        }
        const auto& old_distinct = distinct_watches_[old_id];
        if (!old_distinct.empty() && old_new_eq_size > 0 &&
            old_distinct.size() <= kNegPropDistinctWatchCap && old_new_eq_size <= kNegPropEqWatchCap) {
            for (size_t i = 0; i < old_new_eq_size; ++i) {
                CCEquality* eq = dest_eqs[i];
                if (!eq->is_undecided()) continue;
                CCTerm* rl = eq->lhs()->rep();
                CCTerm* rr = eq->rhs()->rep();
                if (rl == rr) continue;
                CCTerm* da = nullptr;
                CCTerm* db = nullptr;
                if (find_distinct_conflict(rl, rr, da, db)) {
                    enqueue_lazy_neg_prop_distinct(eq, da, db);
                }
            }
        }
    }
}

void CClosure::check_neg_prop_for_diseq(uint32_t diseq_idx, CCTerm* ra, CCTerm* rb) {
    if (engine_.has_strings()) return;
    ensure_eq_watches();
    const auto& wa = eq_watches_[ra->id()];
    const auto& wb = eq_watches_[rb->id()];
    if (wa.empty() || wb.empty()) return;
    const auto& scan = (wa.size() <= wb.size()) ? wa : wb;
    if (scan.size() > kNegPropEqWatchCap) return;
    for (CCEquality* eq : scan) {
        if (!eq->is_undecided()) continue;
        CCTerm* rl = eq->lhs()->rep();
        CCTerm* rr = eq->rhs()->rep();
        if (rl == ra && rr == rb) {
            enqueue_lazy_neg_prop_diseq(eq, diseq_idx, false);
        } else if (rl == rb && rr == ra) {
            enqueue_lazy_neg_prop_diseq(eq, diseq_idx, true);
        }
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
    if (merge_history_.empty()) {
        sig_undo_stack_.clear();
        has_midsearch_apps_ = false;
    } else {
        has_midsearch_apps_ = true;
    }
    for (CCTerm* t : terms_) {
        if (!t->is_app()) continue;
        CCAppTerm* app = t->as_app();
        bool inserted = false;
        CCAppTerm* existing = sig_table_.insert_or_find(app, inserted);
        if (!inserted && existing->rep() != app->rep()) {
            merge_queue_.push_back({existing, app, Literal(), existing, app, 0, 0, true});
        }
    }
    sig_dirty_ = false;
}

void CClosure::rebuild_diseq_and_distinct_watches() {
    if (diseq_watches_.size() < terms_.size()) {
        diseq_watches_.resize(terms_.size());
    }
    if (distinct_watches_.size() < terms_.size()) {
        distinct_watches_.resize(terms_.size());
    }
    for (auto& vec : diseq_watches_) vec.clear();
    for (auto& vec : distinct_watches_) vec.clear();
    diseq_push_undo_.clear();
    diseq_push_undo_.reserve(diseq_stack_.size());
    for (uint32_t i = 0; i < diseq_stack_.size(); ++i) {
        const uint32_t ra_id = diseq_stack_[i].a->rep()->id();
        const uint32_t rb_id = diseq_stack_[i].b->rep()->id();
        diseq_push_undo_.push_back({ra_id, rb_id});
        diseq_watches_[ra_id].push_back(i);
        if (rb_id != ra_id) diseq_watches_[rb_id].push_back(i);
    }
    for (uint32_t gid = 0; gid < distinct_groups_.size(); ++gid) {
        const auto& grp = distinct_groups_[gid].members;
        for (uint32_t mi = 0; mi < grp.size(); ++mi) {
            distinct_watches_[grp[mi]->rep()->id()].push_back({gid, mi});
        }
    }
}

Clause* CClosure::process_merge_queue() {
    if (sig_dirty_) rebuild_signature_table();
    size_t head = 0;
    while (head < merge_queue_.size()) {
        if ((head & 255u) == 0 && engine_.is_termination_requested()) {
            if (engine_.get_decide_level() == 0) {
                // Preserve unprocessed level-0 merges so a later check-sat resumes them cleanly.
                if (head > 0) {
                    merge_queue_.erase(merge_queue_.begin(),
                                       merge_queue_.begin() + static_cast<ptrdiff_t>(head));
                }
            } else {
                merge_queue_.clear();
                pending_ext_arena_.clear();
            }
            return nullptr;
        }
        const PendingMerge pm = merge_queue_[head++];
        if (Clause* conflict = do_merge(pm)) {
            merge_queue_.clear();
            pending_ext_arena_.clear();
            return conflict;
        }
    }
    merge_queue_.clear();
    pending_ext_arena_.clear();
    return nullptr;
}

Clause* CClosure::merge_with_external_reason(CCTerm* a, CCTerm* b,
                                             const std::vector<Literal>& true_reasons,
                                             const IAnnotation* /*annot*/) {
    if (a->rep() == b->rep()) return nullptr;
    const uint32_t begin = static_cast<uint32_t>(pending_ext_arena_.size());
    pending_ext_arena_.insert(pending_ext_arena_.end(), true_reasons.begin(), true_reasons.end());
    merge_queue_.push_back({a, b, Literal(), nullptr, nullptr, begin,
                            static_cast<uint32_t>(true_reasons.size()), false});
    return process_merge_queue();
}

Clause* CClosure::start_check() {
    return pending_conflict_;
}

void CClosure::end_check() {}

Clause* CClosure::set_literal(Literal lit) {
    literal_merge_marks_.push_back(merge_history_.size());
    literal_diseq_marks_.push_back(diseq_stack_.size());

    DPLLAtom* atom = lit.get_atom();
    if (atom->kind() != AtomKind::CCEquality) return nullptr;
    CCEquality* eq = static_cast<CCEquality*>(atom);

    if (lit.is_positive()) {
        if (eq->lhs()->rep() != eq->rhs()->rep()) {
            merge_queue_.push_back({eq->lhs(), eq->rhs(), lit, nullptr, nullptr, 0, 0, false});
            if (Clause* c = process_merge_queue()) return c;
        }
    } else {
        CCTerm* rl = eq->lhs()->rep();
        CCTerm* rr = eq->rhs()->rep();
        if (rl == rr) {
            return make_conflict_from_eq(eq->lhs(), eq->rhs(), lit);
        }
        // If CClosure itself lazily propagated this disequality from an already-live
        // disequality / DistinctGroup between (rl, rr), avoid pushing a duplicate entry.
        if (eq->lazy_theory != this) {
            const uint32_t di = static_cast<uint32_t>(diseq_stack_.size());
            push_diseq_entry(eq->lhs(), eq->rhs(), lit);
            check_neg_prop_for_diseq(di, rl, rr);
        }
    }
    return nullptr;
}

void CClosure::backtrack_literal(Literal /*lit*/) {
    if (literal_merge_marks_.empty()) return;
    const size_t merge_mark = literal_merge_marks_.back();
    literal_merge_marks_.pop_back();
    const size_t diseq_mark = literal_diseq_marks_.back();
    literal_diseq_marks_.pop_back();

    // 1. Undo merges FIRST (strict LIFO: downstream external merges occur after diseq push on same literal)
    const bool undid_merge = (merge_history_.size() > merge_mark);
    while (merge_history_.size() > merge_mark) {
        const UndoMerge undo = merge_history_.back();
        merge_history_.pop_back();

        const bool inc_sig = (!has_midsearch_apps_ && !sig_dirty_);
        if (inc_sig) {
            // Pass 1 (BEFORE restoring reps): erase entries inserted during this merge
            for (size_t i = sig_undo_stack_.size(); i > undo.sig_undo_mark; --i) {
                if (sig_undo_stack_[i - 1].was_insert) {
                    sig_table_.erase_exact(sig_undo_stack_[i - 1].app);
                }
            }
        }

        // Restore representatives
        for (size_t i = undo.old_new_members_size; i < undo.new_rep->members.size(); ++i) {
            undo.new_rep->members[i]->set_rep(undo.old_rep);
        }
        undo.new_rep->members.resize(undo.old_new_members_size);
        undo.new_rep->parents.resize(undo.old_new_parents_size);
        const uint32_t new_id = undo.new_rep->id();
        if (!eq_watches_dirty_) {
            eq_watches_[new_id].resize(undo.old_new_eq_watches_size);
        }
        diseq_watches_[new_id].resize(undo.old_new_diseq_watches_size);
        distinct_watches_[new_id].resize(undo.old_new_distinct_watches_size);
        undo.new_rep->class_has_array_idx = undo.old_new_has_array_idx;

        // Restore proof forest edges in reverse order from flat undo stack
        while (proof_undo_stack_.size() > undo.proof_undo_mark) {
            auto [node, edge] = proof_undo_stack_.back();
            proof_undo_stack_.pop_back();
            node->proof_parent = edge;
        }
        ext_reasons_arena_.resize(undo.ext_arena_mark);
        if (trigger_net_) trigger_net_->undo_to(undo.trigger_undo_mark);

        if (inc_sig) {
            // Pass 2 (AFTER restoring reps): re-insert entries erased during this merge
            for (size_t i = undo.sig_undo_mark; i < sig_undo_stack_.size(); ++i) {
                if (!sig_undo_stack_[i].was_insert) {
                    bool ins = false;
                    sig_table_.insert_or_find(sig_undo_stack_[i].app, ins);
                }
            }
            sig_undo_stack_.resize(undo.sig_undo_mark);
        } else {
            sig_undo_stack_.resize(undo.sig_undo_mark);
            sig_dirty_ = true;
            parents_dirty_ = true;
        }
        if (has_midsearch_eqs_) {
            eq_watches_dirty_ = true;
        }
    }

    if (undid_merge) {
        ++merge_epoch_;
        ++array_merge_epoch_;
        if (merge_history_.empty()) {
            if (has_midsearch_apps_) {
                sig_dirty_ = true;
                parents_dirty_ = true;
                has_midsearch_apps_ = false;
            }
            if (has_midsearch_eqs_) {
                eq_watches_dirty_ = true;
                has_midsearch_eqs_ = false;
            }
        }
    }

    // 2. Undo disequalities SECOND (strict LIFO matching diseq_push_undo_)
    while (diseq_stack_.size() > diseq_mark) {
        const uint32_t di = static_cast<uint32_t>(diseq_stack_.size() - 1);
        diseq_stack_.pop_back();
        const DiseqPushUndo du = diseq_push_undo_.back();
        diseq_push_undo_.pop_back();
        pop_watch_u32(diseq_watches_[du.rep_a_id], di);
        if (du.rep_b_id != du.rep_a_id) {
            pop_watch_u32(diseq_watches_[du.rep_b_id], di);
        }
    }
}

void CClosure::backtrack_start() {
    prop_queue_.clear();
    prop_head_ = 0;
    last_prop_lit_ = Literal();
    last_prop_was_lazy_ = false;
    prop_reasons_.clear();
    merge_queue_.clear();
    pending_ext_arena_.clear();
    pending_conflict_ = nullptr;
}

Clause* CClosure::backtrack_complete() {
    ensure_eq_watches();
    return nullptr;
}

void CClosure::backtrack_all() {
    prop_queue_.clear();
    prop_head_ = 0;
    last_prop_lit_ = Literal();
    last_prop_was_lazy_ = false;
    prop_reasons_.clear();
    merge_queue_.clear();
    pending_ext_arena_.clear();
    pending_lemmas_.clear();
    pending_conflict_ = nullptr;

    while (!merge_history_.empty()) {
        const UndoMerge undo = merge_history_.back();
        merge_history_.pop_back();
        for (size_t i = undo.old_new_members_size; i < undo.new_rep->members.size(); ++i) {
            undo.new_rep->members[i]->set_rep(undo.old_rep);
        }
        undo.new_rep->members.resize(undo.old_new_members_size);
        undo.new_rep->parents.resize(undo.old_new_parents_size);
        undo.new_rep->class_has_array_idx = undo.old_new_has_array_idx;
        while (proof_undo_stack_.size() > undo.proof_undo_mark) {
            auto [node, edge] = proof_undo_stack_.back();
            proof_undo_stack_.pop_back();
            node->proof_parent = edge;
        }
        if (trigger_net_) trigger_net_->undo_to(undo.trigger_undo_mark);
    }
    proof_undo_stack_.clear();
    ext_reasons_arena_.clear();
    sig_undo_stack_.clear();
    literal_merge_marks_.clear();
    literal_diseq_marks_.clear();
    // Keep permanent true != false disequality at index 0
    if (diseq_stack_.size() > 1) diseq_stack_.resize(1);
    rebuild_diseq_and_distinct_watches();
    has_midsearch_apps_ = false;
    has_midsearch_eqs_ = false;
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
        last_prop_lit_ = pp.lit;
        last_prop_was_lazy_ = pp.is_lazy;
        if (pp.is_lazy) {
            if (pp.lit.is_negated() && pp.lit.get_atom()->kind() == AtomKind::CCEquality) {
                auto* eq = static_cast<CCEquality*>(pp.lit.get_atom());
                eq->prop_diseq_idx = pp.diseq_idx;
                eq->prop_diseq_swapped = pp.diseq_swapped;
                eq->prop_distinct_a = pp.distinct_a;
                eq->prop_distinct_b = pp.distinct_b;
            }
        } else {
            prop_reasons_[pp.lit] = {std::move(pp.reasons), pp.annot};
        }
        return pp.lit;
    }
    prop_queue_.clear();
    prop_head_ = 0;
    last_prop_lit_ = Literal();
    last_prop_was_lazy_ = false;
    return Literal();
}

Clause* CClosure::get_unit_clause(Literal lit) {
    if (auto it = prop_reasons_.find(lit); it != prop_reasons_.end()) {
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

    // Lazy explanation for native CC positive/negative equality propagations
    DPLLAtom* atom = lit.get_atom();
    if (!atom || atom->kind() != AtomKind::CCEquality) return nullptr;
    CCEquality* eq = static_cast<CCEquality*>(atom);
    std::vector<Literal> reasons;
    if (lit.is_positive()) {
        if (eq->lhs()->rep() != eq->rhs()->rep()) return nullptr;
        explain_eq(eq->lhs(), eq->rhs(), reasons);
    } else {
        uint32_t edge_gen = ++cur_edge_gen_;
        if (edge_gen == 0) {
            std::fill(edge_seen_gen_.begin(), edge_seen_gen_.end(), 0u);
            edge_gen = ++cur_edge_gen_;
        }
        if (edge_seen_gen_.size() < terms_.size()) edge_seen_gen_.resize(terms_.size(), 0u);
        uint32_t lit_gen = ++cur_lit_gen_;
        if (lit_gen == 0) {
            std::fill(lit_seen_gen_.begin(), lit_seen_gen_.end(), 0u);
            lit_gen = ++cur_lit_gen_;
        }
        std::unordered_set<Literal, LiteralHash> fallback_lits;
        if (eq->prop_diseq_idx < diseq_stack_.size()) {
            const DiseqEntry& d = diseq_stack_[eq->prop_diseq_idx];
            if (!d.reason.is_null() && mark_lit_seen(d.reason, lit_gen, fallback_lits)) {
                reasons.push_back(d.reason);
            }
            if (!eq->prop_diseq_swapped) {
                explain_eq_impl(eq->lhs(), d.a, reasons, edge_gen, lit_gen, fallback_lits);
                explain_eq_impl(eq->rhs(), d.b, reasons, edge_gen, lit_gen, fallback_lits);
            } else {
                explain_eq_impl(eq->lhs(), d.b, reasons, edge_gen, lit_gen, fallback_lits);
                explain_eq_impl(eq->rhs(), d.a, reasons, edge_gen, lit_gen, fallback_lits);
            }
        } else if (eq->prop_distinct_a && eq->prop_distinct_b) {
            explain_eq_impl(eq->lhs(), eq->prop_distinct_a, reasons, edge_gen, lit_gen, fallback_lits);
            explain_eq_impl(eq->rhs(), eq->prop_distinct_b, reasons, edge_gen, lit_gen, fallback_lits);
        } else {
            if (!explain_diseq(eq->lhs(), eq->rhs(), reasons)) return nullptr;
        }
    }

    std::vector<Literal> lits;
    lits.reserve(reasons.size() + 1);
    lits.push_back(lit);
    for (Literal r : reasons) {
        if (!r.is_null() && r != lit && r != lit.negate()) {
            lits.push_back(r.negate());
        }
    }
    deduplicate_lits(lits);
    return engine_.make_theory_clause(
        std::move(lits),
        engine_.own_annotation<CCAnnotation>(CCAnnotation::Kind::Transitivity, "CC"));
}

Clause* CClosure::checkpoint() {
    // Only eagerly rebuild sig_table_ at checkpoint when no mid-search CCAppTerms
    // exist (e.g., pure UF/UFLIA after push/pop); when mid-search terms exist,
    // backtrack sets sig_dirty_ on every merge undo, so deferring rebuild until
    // the next CC merge or final_check avoids O(|terms|) thrash per conflict.
    if ((!has_midsearch_apps_ && sig_dirty_) || !merge_queue_.empty()) {
        if (Clause* c = process_merge_queue()) return c;
    }
    if (eq_atoms_.size() < last_cp_eq_atoms_) last_cp_eq_atoms_ = 0;
    for (size_t i = last_cp_eq_atoms_; i < eq_atoms_.size(); ++i) {
        CCEquality* eq = eq_atoms_[i];
        if (engine_.is_false(eq->get_pos_lit()) && eq->lhs()->rep() == eq->rhs()->rep()) {
            return make_conflict_from_eq(eq->lhs(), eq->rhs(), eq->get_neg_lit());
        }
    }
    last_cp_eq_atoms_ = eq_atoms_.size();
    last_cp_epoch_ = merge_epoch_;
    return nullptr;
}

Clause* CClosure::final_check() {
    if (sig_dirty_ || !merge_queue_.empty()) {
        if (Clause* c = process_merge_queue()) return c;
    }
    // Final soundness check over active disequalities and distinct groups
    for (const auto& d : diseq_stack_) {
        if (d.a->rep() == d.b->rep()) {
            return make_conflict_from_eq(d.a, d.b, d.reason);
        }
    }
    if (!distinct_groups_.empty()) {
        if (diseq_partner_gen_.size() < terms_.size()) {
            diseq_partner_gen_.resize(terms_.size(), 0u);
            diseq_partner_idx_.resize(terms_.size(), 0u);
        }
        for (const auto& grp : distinct_groups_) {
            uint32_t g = ++cur_diseq_partner_gen_;
            if (g == 0) {
                std::fill(diseq_partner_gen_.begin(), diseq_partner_gen_.end(), 0u);
                g = ++cur_diseq_partner_gen_;
            }
            for (uint32_t i = 0; i < grp.members.size(); ++i) {
                const uint32_t rid = grp.members[i]->rep()->id();
                if (diseq_partner_gen_[rid] == g) {
                    return make_conflict_from_eq(
                        grp.members[diseq_partner_idx_[rid]], grp.members[i], Literal());
                }
                diseq_partner_gen_[rid] = g;
                diseq_partner_idx_[rid] = i;
            }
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
    distinct_group_marks_.push_back(distinct_groups_.size());
    if (trigger_net_) trigger_net_->push();
}

void CClosure::pop() {
    backtrack_all();
    if (trigger_net_) trigger_net_->pop();
    const size_t dm = distinct_group_marks_.back(); distinct_group_marks_.pop_back();
    distinct_groups_.resize(dm);

    const size_t sm = shared_marks_.back(); shared_marks_.pop_back();
    while (shared_terms_.size() > sm) {
        shared_terms_.back()->is_shared = false;
        shared_terms_.pop_back();
    }
    const size_t em = eq_marks_.back(); eq_marks_.pop_back();
    while (eq_atoms_.size() > em) {
        CCEquality* eq = eq_atoms_.back();
        eq_atoms_.pop_back();
        eq_map_.erase(unordered_pair_key(eq->lhs()->id(), eq->rhs()->id()));
    }
    const size_t tm = term_marks_.back(); term_marks_.pop_back();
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
    eq_watches_.resize(tm);
    diseq_watches_.resize(tm);
    distinct_watches_.resize(tm);
    rebuild_diseq_and_distinct_watches();
    sig_table_.clear();
    eq_watches_dirty_ = true;
    ++merge_epoch_;
    ++array_merge_epoch_;
    sig_dirty_ = true;
    parents_dirty_ = true;
}

} // namespace helix

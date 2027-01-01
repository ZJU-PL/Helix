#include "dpll/dpll_engine.hpp"
#include "logic/print_term.hpp"

#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <cstddef>
#include <cstring>
#include <limits>
#include <new>

namespace helix {

namespace {

constexpr std::array<double, 21> make_jw_weights() noexcept {
    std::array<double, 21> w{};
    double v = 1.0;
    for (size_t i = 0; i < w.size(); ++i) {
        w[i] = v;
        v *= 0.5;
    }
    return w;
}

constexpr std::array<double, 21> kJwWeights = make_jw_weights();

inline int8_t lit_want_status(Literal lit) noexcept {
    return static_cast<int8_t>(1 - (static_cast<int>(lit.raw() & 1ULL) << 1));
}

} // namespace

std::string DPLLAtom::to_string() const {
    return "atom#" + std::to_string(index_in_engine);
}

Term* Clause::to_smt_formula(Theory& theory) const {
    const size_t sz = size_;
    const Literal* p = lits_data();
    if (sz == 0) return theory.false_term();
    if (sz == 1) return p[0].get_smt_formula(theory);
    std::vector<Term*> args;
    args.reserve(sz);
    for (size_t i = 0; i < sz; ++i) args.push_back(p[i].get_smt_formula(theory));
    return theory.mk_or(args);
}

std::string Clause::to_string() const {
    const size_t sz = size_;
    const Literal* p = lits_data();
    std::string s = "(";
    for (size_t i = 0; i < sz; ++i) {
        if (i > 0) s.push_back(' ');
        if (p[i].is_negated()) s.push_back('~');
        s.append(p[i].get_atom()->to_string());
    }
    s.push_back(')');
    return s;
}

DPLLEngine::DPLLEngine(Theory& smt_theory, LogProxy& logger, TerminationRequest* term_req)
    : smt_theory_(smt_theory), logger_(logger), term_req_(term_req) {}

DPLLEngine::~DPLLEngine() = default;

bool DPLLEngine::is_termination_requested() const {
    if (stop_requested_) [[unlikely]] return true;
    if (resource_limit_ > 0 && resource_used_ >= resource_limit_) [[unlikely]] return true;
    return term_req_ && term_req_->is_termination_requested();
}

uint32_t DPLLEngine::next_mark() noexcept {
    if (++mark_ctr_ == 0) [[unlikely]] {
        for (DPLLAtom* a : atoms_) a->mark = 0;
        mark_ctr_ = 1;
    }
    return mark_ctr_;
}

uint32_t DPLLEngine::next_dedup_mark() noexcept {
    if (++dedup_mark_ctr_ >= (1u << 28)) [[unlikely]] {
        for (DPLLAtom* a : atoms_) a->dedup_mark = 0;
        dedup_mark_ctr_ = 1;
    }
    return dedup_mark_ctr_;
}

uint32_t DPLLEngine::next_level_mark() {
    if (++level_mark_ctr_ == 0) [[unlikely]] {
        std::fill(level_seen_.begin(), level_seen_.end(), 0u);
        level_mark_ctr_ = 1;
    }
    return level_mark_ctr_;
}

uint32_t DPLLEngine::next_min_mark() {
    if (++min_mark_ctr_ >= (1u << 30)) [[unlikely]] {
        std::fill(min_state_.begin(), min_state_.end(), 0u);
        min_mark_ctr_ = 1;
    }
    return min_mark_ctr_;
}

uint32_t DPLLEngine::next_core_mark() {
    if (++core_mark_ctr_ == 0) [[unlikely]] {
        std::fill(core_seen_.begin(), core_seen_.end(), 0u);
        core_mark_ctr_ = 1;
    }
    return core_mark_ctr_;
}

uint32_t DPLLEngine::mark_assumptions_in_dedup() noexcept {
    const uint32_t m_a = next_dedup_mark() << 4;
    for (Literal l : assumptions_) {
        DPLLAtom* a = l.get_atom();
        const uint32_t bit = l.is_negated() ? 2u : 1u;
        if ((a->dedup_mark & ~0xfu) != m_a) {
            a->dedup_mark = m_a | bit;
        } else {
            a->dedup_mark |= bit;
        }
    }
    return m_a;
}

std::span<const uint32_t> DPLLEngine::core_ids_of(const Clause* c) const noexcept {
    if (!c || !c->has_core()) return {};
    auto it = clause_core_ids_.find(c);
    return it == clause_core_ids_.end() ? std::span<const uint32_t>{} : it->second;
}

void DPLLEngine::set_core_ids(Clause* c, std::span<const uint32_t> ids) {
    if (!c || ids.empty()) return;
    uint32_t* buf = clause_arena_.allocate_array<uint32_t>(ids.size());
    std::memcpy(buf, ids.data(), ids.size() * sizeof(uint32_t));
    clause_core_ids_[c] = {buf, ids.size()};
    c->set_has_core(true);
}

void DPLLEngine::reset_core_acc() {
    next_core_mark();
    if (core_seen_.size() < core_id_to_name_.size()) {
        core_seen_.resize(core_id_to_name_.size(), 0u);
    }
    core_buf_.clear();
}

void DPLLEngine::acc_core_ids(std::span<const uint32_t> ids) {
    if (ids.empty()) return;
    const uint32_t cm = core_mark_ctr_;
    for (uint32_t id : ids) {
        if (id < core_seen_.size() && core_seen_[id] != cm) {
            core_seen_[id] = cm;
            core_buf_.push_back(id);
        }
    }
}

void DPLLEngine::finalize_core_ids(Clause* c) {
    if (!c || core_buf_.empty()) return;
    if (core_buf_.size() > 1) {
        std::sort(core_buf_.begin(), core_buf_.end());
    }
    set_core_ids(c, core_buf_);
}

Clause* DPLLEngine::alloc_clause(std::span<const Literal> lits, uint32_t stack_level,
                                 bool is_learnt, const ProofNode* proof) {
    Clause* mem = clause_arena_.allocate_flex<Clause, Literal>(lits.size());
    Clause* cls = ::new (mem) Clause(static_cast<uint32_t>(lits.size()), stack_level, is_learnt, proof);
    if (!lits.empty()) {
        std::memcpy(cls->data(), lits.data(), lits.size() * sizeof(Literal));
    }
    return cls;
}

void DPLLEngine::add_atom(DPLLAtom* atom) {
    if (atom->index_in_engine >= 0) return;
    const int32_t idx = static_cast<int32_t>(atoms_.size());
    atom->index_in_engine = idx;
    atom->decide_status = 0;
    atom->decide_level = -1;
    atom->stack_position = -1;
    atom->explanation = nullptr;
    atom->lazy_theory = nullptr;
    atoms_.push_back(atom);
    bin_watches_.emplace_back();
    bin_watches_.emplace_back();
    watches_.emplace_back();
    watches_.emplace_back();
    atom_queue_.add(idx, atom->activity);
}

BooleanVarAtom* DPLLEngine::create_bool_var(Term* term) {
    BooleanVarAtom& ref = owned_bool_vars_.emplace_back(next_bool_id_++, stack_level_, term);
    add_atom(&ref);
    return &ref;
}

LeafNode* DPLLEngine::make_leaf(int leaf_kind, const IAnnotation* annot, std::vector<Literal> lits) {
    auto n = std::make_unique<LeafNode>(leaf_kind, annot, std::move(lits));
    LeafNode* raw = n.get();
    owned_proofs_.push_back(std::move(n));
    return raw;
}

ResolutionNode* DPLLEngine::make_resolution(Clause* primary, std::vector<ResolutionStep> steps) {
    auto n = std::make_unique<ResolutionNode>(primary, std::move(steps));
    ResolutionNode* raw = n.get();
    owned_proofs_.push_back(std::move(n));
    return raw;
}

Clause* DPLLEngine::make_theory_clause(std::vector<Literal> lits, const IAnnotation* annot) {
    const ProofNode* pn = produce_proofs_
        ? make_leaf(LeafNode::THEORY_LEMMA, annot, lits)
        : nullptr;
    Clause* cls = alloc_clause(lits, stack_level_, false, pn);
    cls->annotation = annot;
    return cls;
}

Clause* DPLLEngine::make_temp_clause(std::vector<Literal> lits, const ProofNode* proof) {
    return alloc_clause(lits, stack_level_, false, proof);
}

void DPLLEngine::attach_clause(Clause* cls) {
    const size_t sz = cls->size();
    if (sz == 2) {
        const Literal l0 = (*cls)[0];
        const Literal l1 = (*cls)[1];
        bin_watches_[lit_watch_idx(l0)].push_back({l1, cls});
        bin_watches_[lit_watch_idx(l1)].push_back({l0, cls});
    } else if (sz > 2) {
        const Literal l0 = cls->watcher0();
        const Literal l1 = cls->watcher1();
        watches_[lit_watch_idx(l0)].push_back({l1, cls});
        watches_[lit_watch_idx(l1)].push_back({l0, cls});
    }
}

void DPLLEngine::detach_clause(Clause* cls) {
    cls->set_deleted(true);
    if (cls->has_core()) {
        clause_core_ids_.erase(cls);
        cls->set_has_core(false);
    }
    const size_t sz = cls->size();
    if (sz == 2) {
        auto remove_bin = [cls](std::vector<BinWatch>& w) {
            for (size_t i = 0; i < w.size(); ++i) {
                if (w[i].cls == cls) {
                    w[i] = w.back();
                    w.pop_back();
                    return;
                }
            }
        };
        remove_bin(bin_watches_[lit_watch_idx((*cls)[0])]);
        remove_bin(bin_watches_[lit_watch_idx((*cls)[1])]);
    } else if (sz > 2) {
        // Lazy deletion for non-binary clauses: compacted in BCP and swept on pop().
        deleted_non_bin_watches_ += 2;
    }
}

void DPLLEngine::sweep_deleted_watches() {
    for (auto& w : watches_) {
        if (w.empty()) continue;
        size_t j = 0;
        for (size_t i = 0; i < w.size(); ++i) {
            if (!w[i].cls->is_deleted()) {
                w[j++] = w[i];
            }
        }
        w.resize(j);
    }
    deleted_non_bin_watches_ = 0;
}

uint32_t DPLLEngine::intern_core_name(std::string_view name) {
    if (auto it = core_name_to_id_.find(name); it != core_name_to_id_.end()) {
        return it->second;
    }
    const uint32_t id = static_cast<uint32_t>(core_id_to_name_.size());
    std::string key(name);
    core_id_to_name_.push_back(key);
    core_name_to_id_.emplace(std::move(key), id);
    return id;
}

std::vector<std::string> DPLLEngine::get_unsat_core_names() const {
    std::vector<std::string> names;
    if (!unsat_clause_) return names;
    const auto ids = core_ids_of(unsat_clause_);
    names.reserve(ids.size());
    for (uint32_t id : ids) {
        if (id < core_id_to_name_.size()) names.push_back(core_id_to_name_[id]);
    }
    return names;
}

bool DPLLEngine::dedup_and_register_lits(std::vector<Literal>& lits) {
    const uint32_t m = next_dedup_mark() << 4;
    size_t write = 0;
    for (size_t i = 0; i < lits.size(); ++i) {
        const Literal l = lits[i];
        DPLLAtom* a = l.get_atom();
        if (a->index_in_engine < 0) [[unlikely]] add_atom(a);
        const uint32_t bit = l.is_negated() ? 2u : 1u;
        if ((a->dedup_mark & ~0xfu) != m) {
            a->dedup_mark = m | bit;
            if (write != i) lits[write] = l;
            ++write;
        } else if ((a->dedup_mark & 3u) != bit) {
            return false; // tautology
        }
    }
    lits.resize(write);
    return true;
}

Clause* DPLLEngine::add_formula_clause(std::vector<Literal> lits, const IAnnotation* annot,
                                       const SourceAnnotation* source, Term* proof_term) {
    if (!dedup_and_register_lits(lits)) return nullptr;
    const ProofNode* pn = nullptr;
    if (produce_proofs_) {
        if (annot && annot->is_resolute_proof()) {
            pn = make_leaf(LeafNode::RESOLUTE_PROOF, annot, lits);
        } else if (annot && annot->is_tautology()) {
            pn = make_leaf(LeafNode::TAUTOLOGY, annot, lits);
        } else {
            pn = make_leaf(source ? LeafNode::ASSERTED : LeafNode::THEORY_LEMMA,
                           source ? static_cast<const IAnnotation*>(source) : annot, lits);
        }
    }
    Clause* cls = add_formula_clause_deduped(lits, pn);
    if (cls) {
        cls->annotation = annot;
        cls->source_annot = source;
        cls->proof_term = proof_term;
        if (produce_unsat_cores_ && source && !source->name().empty()) {
            const uint32_t id = intern_core_name(source->name());
            set_core_ids(cls, std::span<const uint32_t>(&id, 1));
        }
    }
    return cls;
}

Clause* DPLLEngine::add_formula_clause(std::vector<Literal> raw_lits, const ProofNode* proof) {
    if (!dedup_and_register_lits(raw_lits)) return nullptr;
    return add_formula_clause_deduped(raw_lits, proof);
}

Clause* DPLLEngine::add_formula_clause_deduped(std::span<const Literal> lits, const ProofNode* proof) {
    Clause* cls = alloc_clause(lits, stack_level_, false, proof);

    // Initial phase bias (simplified Jeroslow-Wang)
    if (cls->size() > 0) {
        const double w = kJwWeights[std::min<size_t>(cls->size(), kJwWeights.size() - 1)];
        for (Literal l : cls->literals()) {
            DPLLAtom* a = l.get_atom();
            if (a->decide_status == 0 && a->activity == 0.0) {
                a->preferred_sign = l.is_negated();
            }
            a->activity += w;
            atom_queue_.increased_activity_lazy(a->index_in_engine, a->activity);
        }
    }

    clauses_.push_back(cls);
    if (cls->empty()) {
        handle_unsat_clause(cls);
        return cls;
    }
    if (cls->size() == 1) {
        pending_units_.push_back(cls);
        const Literal ulit = (*cls)[0];
        if (decide_level_ > 0) pending_units_needs_sync_ = true;
        if (!conflict_clause_) {
            if (!set_literal_internal(ulit, cls)) {
                pending_units_needs_sync_ = true;
                conflict_clause_ = cls;
            }
        } else {
            pending_units_needs_sync_ = true;
        }
        return cls;
    }

    // Ensure watchers are valid AND detect immediately falsified or unit clauses!
    {
        const size_t sz = cls->size();
        size_t best0 = 0, best1 = 1;
        int lvl0 = -1, lvl1 = -1;
        size_t unassigned_count = 0;
        bool has_true = false;
        size_t best_true = 0;
        int best_true_lvl = std::numeric_limits<int>::max();
        size_t first_un = 0;
        for (size_t i = 0; i < sz; ++i) {
            const Literal l = (*cls)[i];
            if (is_true(l)) {
                const int lv = l.get_atom()->decide_level;
                if (!has_true || lv < best_true_lvl) {
                    has_true = true;
                    best_true = i;
                    best_true_lvl = lv;
                }
            } else if (is_undecided(l)) {
                if (unassigned_count == 0) { first_un = i; best0 = i; }
                else if (unassigned_count == 1) { best1 = i; }
                ++unassigned_count;
            }
        }
        if (has_true) {
            // 2WL invariant: place the lowest-level TRUE literal at slot 0 so backtracking
            // below a higher-level false literal can never leave both watchers false while
            // the clause's true literal is silently un-watched!
            if (best_true != 0) cls->swap_lits(0, best_true);
            size_t slot1 = 1;
            int hi_lv = -1;
            bool other_non_false = false;
            for (size_t i = 1; i < sz; ++i) {
                const Literal l = (*cls)[i];
                if (is_true(l) || is_undecided(l)) {
                    slot1 = i;
                    other_non_false = true;
                    break;
                }
                const int lv = l.get_atom()->decide_level;
                if (lv > hi_lv) { hi_lv = lv; slot1 = i; }
            }
            if (slot1 != 1) cls->swap_lits(1, slot1);
            if (!other_non_false && hi_lv >= 0 && hi_lv < best_true_lvl) {
                if (hi_lv == 0) {
                    pending_units_.push_back(cls);
                    pending_units_needs_sync_ = true;
                } else {
                    deferred_asserting_.emplace_back(hi_lv, cls);
                }
            }
        } else {
            if (unassigned_count == 0) {
                // Find two highest-level false literals
                for (size_t i = 0; i < sz; ++i) {
                    const int lv = (*cls)[i].get_atom()->decide_level;
                    if (lv > lvl0) {
                        best1 = best0; lvl1 = lvl0;
                        best0 = i; lvl0 = lv;
                    } else if (lv > lvl1) {
                        best1 = i; lvl1 = lv;
                    }
                }
                if (best0 != 0) cls->swap_lits(0, best0);
                if (best1 == 0) best1 = best0;
                if (best1 != 1) cls->swap_lits(1, best1);
                attach_clause(cls);
                if (lvl1 >= 0 && lvl1 < lvl0) {
                    if (lvl1 == 0) {
                        pending_units_.push_back(cls);
                        pending_units_needs_sync_ = true;
                    } else {
                        deferred_asserting_.emplace_back(lvl1, cls);
                    }
                }
                if (!conflict_clause_) conflict_clause_ = cls;
                return cls;
            }
            if (unassigned_count == 1) {
                // Put the sole unassigned literal at slot 0 and highest-level false literal at slot 1
                if (first_un != 0) cls->swap_lits(0, first_un);
                size_t hi_idx = 1;
                int hi_lv = -1;
                for (size_t i = 1; i < sz; ++i) {
                    const int lv = (*cls)[i].get_atom()->decide_level;
                    if (lv > hi_lv) { hi_lv = lv; hi_idx = i; }
                }
                if (hi_idx != 1) cls->swap_lits(1, hi_idx);
                attach_clause(cls);
                if (hi_lv >= 0 && hi_lv < decide_level_) {
                    if (hi_lv == 0) {
                        pending_units_.push_back(cls);
                        pending_units_needs_sync_ = true;
                    } else {
                        deferred_asserting_.emplace_back(hi_lv, cls);
                    }
                }
                if (!conflict_clause_) set_literal_internal((*cls)[0], cls);
                return cls;
            }
            if (best1 == best0) best1 = (best0 == 0) ? 1 : 0;
            if (best0 != 0) cls->swap_lits(0, best0);
            if (best1 == 0) best1 = best0;
            if (best1 != 1) cls->swap_lits(1, best1);
        }
    }
    attach_clause(cls);
    return cls;
}

void DPLLEngine::handle_unsat_clause(Clause* cls) {
    if (!unsat_) {
        unsat_ = true;
        unsat_clause_ = cls;
        // Collect unsat assumptions if active (unless analyze_conflict already computed exact transitive set).
        // At decide_level_ == 0 no assumptions have been asserted, so unsat_assumptions_ must remain empty.
        if (!assumptions_.empty() && !unsat_from_assumptions_) {
            unsat_assumptions_.clear();
            if (decide_level_ == 0) return;
            const uint32_t m_a = mark_assumptions_in_dedup();
            visited_clauses_buf_.clear();
            clause_stack_buf_.clear();
            clause_stack_buf_.push_back(cls);
            unsat_assumptions_.clear();
            auto try_record = [&](Literal lit) {
                DPLLAtom* a = lit.get_atom();
                const uint32_t bit = lit.is_negated() ? 2u : 1u;
                if ((a->dedup_mark & ~0xfu) == m_a &&
                    (a->dedup_mark & bit) != 0 &&
                    (a->dedup_mark & (bit << 2)) == 0) {
                    a->dedup_mark |= (bit << 2);
                    unsat_assumptions_.push_back(lit);
                }
            };
            while (!clause_stack_buf_.empty()) {
                const Clause* cur = clause_stack_buf_.back();
                clause_stack_buf_.pop_back();
                if (!cur || !visited_clauses_buf_.insert(cur).second) continue;
                const ProofNode* pn = cur->proof();
                if (!pn) {
                    for (Literal l : cur->literals()) {
                        try_record(l.negate());
                    }
                    continue;
                }
                if (pn->is_leaf()) {
                    const auto* leaf = static_cast<const LeafNode*>(pn);
                    if (leaf->leaf_kind() == LeafNode::ASSUMPTION) {
                        for (Literal l : leaf->literals()) {
                            try_record(l);
                        }
                    }
                } else {
                    const auto* res = static_cast<const ResolutionNode*>(pn);
                    clause_stack_buf_.push_back(res->primary());
                    for (const auto& step : res->steps()) clause_stack_buf_.push_back(step.secondary);
                }
            }
        }
    }
}

void DPLLEngine::set_assumptions(std::vector<Literal> assumptions) {
    clear_assumptions();
    assumptions_ = std::move(assumptions);
    for (Literal l : assumptions_) {
        if (l.get_atom()->index_in_engine < 0) add_atom(l.get_atom());
    }
}

void DPLLEngine::clear_assumptions() {
    if (decide_level_ > 0) {
        backtrack_all();
    }
    base_level_ = 0;
    num_solved_atoms_ = static_cast<int>(trail_.size());
    assumptions_.clear();
    unsat_assumptions_.clear();
    // Preserve any level-0 conflict_clause_ discovered during incremental add_formula_clause()!
    // (backtrack_all() already cleared conflict_clause_ when decide_level_ > 0.)
    // Note: if previous unsat was caused by assumptions, reset unsat_ flag!
    if (unsat_ && (saved_unsat_flag_.empty() || !saved_unsat_flag_.back())) {
        if (unsat_from_assumptions_) {
            unsat_ = false;
            unsat_clause_ = nullptr;
            unsat_from_assumptions_ = false;
        } else {
            // Check if level-0 unsat exists without assumptions
            bool has_empty = false;
            for (Clause* c : clauses_) {
                if (!c->is_deleted() && c->empty()) { has_empty = true; break; }
            }
            if (!has_empty && unsat_clause_ && unsat_clause_->proof()) {
                // Re-check if unsat_clause_ depended on assumptions
                bool dep_assump = false;
                visited_clauses_buf_.clear();
                clause_stack_buf_.clear();
                clause_stack_buf_.push_back(unsat_clause_);
                while (!clause_stack_buf_.empty() && !dep_assump) {
                    const Clause* cur = clause_stack_buf_.back();
                    clause_stack_buf_.pop_back();
                    if (!cur || !visited_clauses_buf_.insert(cur).second) continue;
                    const ProofNode* pn = cur->proof();
                    if (!pn) continue;
                    if (pn->is_leaf()) {
                        if (static_cast<const LeafNode*>(pn)->leaf_kind() == LeafNode::ASSUMPTION) {
                            dep_assump = true;
                        }
                    } else {
                        const auto* res = static_cast<const ResolutionNode*>(pn);
                        clause_stack_buf_.push_back(res->primary());
                        for (const auto& step : res->steps()) clause_stack_buf_.push_back(step.secondary);
                    }
                }
                if (dep_assump) {
                    unsat_ = false;
                    unsat_clause_ = nullptr;
                }
            }
        }
    }
    // Re-propagate level-0 pending units if needed (do NOT bypass analyze_conflict on conflict!)
    if (!conflict_clause_) {
        bool had_conflict = false;
        for (Clause* u : pending_units_) {
            if (u->is_deleted() || u->empty()) continue;
            bool all_rest_false = true;
            for (size_t j = 1; j < u->size(); ++j) {
                if (!is_false((*u)[j])) { all_rest_false = false; break; }
            }
            if (!all_rest_false) continue;
            const Literal l = (*u)[0];
            if (is_undecided(l)) {
                if (!set_literal_internal(l, u)) {
                    had_conflict = true;
                    if (!conflict_clause_) conflict_clause_ = u;
                    break;
                }
            } else if (is_false(l)) {
                had_conflict = true;
                conflict_clause_ = u;
                break;
            }
        }
        pending_units_needs_sync_ = had_conflict;
    }
}

std::vector<Literal> DPLLEngine::get_unsat_assumptions() const {
    return unsat_assumptions_;
}

void DPLLEngine::push() {
    clear_assumptions();
    for (ITheory* th : theories_) th->push();
    saved_unsat_flag_.push_back(unsat_);
    saved_unsat_clause_.push_back(unsat_clause_);
    atom_marks_.push_back(atoms_.size());
    clause_marks_.push_back(clauses_.size());
    learnt_marks_.push_back(learnts_.size());
    pending_unit_marks_.push_back(pending_units_.size());
    ++stack_level_;
}

void DPLLEngine::set_preferred_literals(std::vector<Literal> lits) {
    preferred_lits_ = std::move(lits);
    pref_head_ = 0;
    pref_head_marks_.clear();
    for (Literal pl : preferred_lits_) {
        if (pl.is_null()) continue;
        DPLLAtom* a = pl.get_atom();
        if (a->index_in_engine < 0) add_atom(a);
        a->preferred_sign = pl.is_negated();
        a->has_saved_phase = true;
    }
}

void DPLLEngine::clear_preferred_literals() noexcept {
    preferred_lits_.clear();
    pref_head_ = 0;
    pref_head_marks_.clear();
}

void DPLLEngine::pop(uint32_t levels) {
    for (uint32_t k = 0; k < levels; ++k) {
        if (stack_level_ == 0) break;
        clear_assumptions();
        clear_preferred_literals();
        backtrack_all();
        for (ITheory* th : theories_) th->pop();
        --stack_level_;

        // Detach and remove formula clauses and pending units created at popped level.
        learnt_marks_.pop_back();
        const size_t cmark = clause_marks_.back(); clause_marks_.pop_back();
        while (clauses_.size() > cmark) {
            detach_clause(clauses_.back());
            clauses_.pop_back();
        }
        const size_t pmark = pending_unit_marks_.back(); pending_unit_marks_.pop_back();
        pending_units_.resize(pmark);

        // Detach and remove all learnt clauses created at popped level (> stack_level_)
        // or referencing popped atoms (>= amark). Filtering the entire vector is required
        // because reduce_learnts() may reorder/shrink learnts_ across learnt_marks_.
        const size_t amark = atom_marks_.back(); atom_marks_.pop_back();
        auto has_removed_atom = [amark](const Clause* cls) {
            for (Literal l : cls->literals()) {
                if (l.get_atom()->index_in_engine >= static_cast<int32_t>(amark)) return true;
            }
            return false;
        };
        size_t write = 0;
        for (size_t i = 0; i < learnts_.size(); ++i) {
            if (learnts_[i]->stack_level() > stack_level_ || has_removed_atom(learnts_[i])) {
                detach_clause(learnts_[i]);
            } else {
                learnts_[write++] = learnts_[i];
            }
        }
        learnts_.resize(write);

        // Notify theories & remove atoms
        while (atoms_.size() > amark) {
            DPLLAtom* a = atoms_.back();
            atoms_.pop_back();
            atom_queue_.remove(a->index_in_engine);
            for (ITheory* th : theories_) th->remove_atom(a);
            a->index_in_engine = -1;
        }
        bin_watches_.resize(amark * 2);
        watches_.resize(amark * 2);
        if (deleted_non_bin_watches_ > 0) {
            sweep_deleted_watches();
        }

        unsat_ = saved_unsat_flag_.back(); saved_unsat_flag_.pop_back();
        unsat_from_assumptions_ = false;
        unsat_clause_ = saved_unsat_clause_.back(); saved_unsat_clause_.pop_back();
        conflict_clause_ = nullptr;
        // Re-assert level-0 pending units
        bool had_conflict = false;
        for (Clause* u : pending_units_) {
            if (u->is_deleted() || u->empty()) continue;
            bool all_rest_false = true;
            for (size_t j = 1; j < u->size(); ++j) {
                if (!is_false((*u)[j])) { all_rest_false = false; break; }
            }
            if (!all_rest_false) continue;
            const Literal l = (*u)[0];
            if (is_undecided(l)) {
                if (!set_literal_internal(l, u)) had_conflict = true;
            } else if (is_false(l)) {
                had_conflict = true;
            }
        }
        pending_units_needs_sync_ = had_conflict;
    }
}

Clause* DPLLEngine::resolve_explanation(DPLLAtom* a) {
    if (a->explanation) return a->explanation;
    if (!a->lazy_theory) return nullptr;
    ITheory* th = a->lazy_theory;
    a->lazy_theory = nullptr;
    const Literal prop(a, a->decide_status < 0);
    Clause* unit = th->get_unit_clause(prop);
    if (unit) {
        Literal* const ulits = unit->data();
        const size_t usz = unit->size();
        for (size_t k = 0; k < usz; ++k) {
            if (ulits[k] == prop) {
                if (k != 0) std::swap(ulits[0], ulits[k]);
                break;
            }
        }
        a->explanation = unit;
    }
    return a->explanation;
}

void DPLLEngine::assign_undecided_unchecked(Literal lit, DPLLAtom* a, Clause* reason,
                                            ITheory* lazy_th) noexcept {
    const bool neg = (lit.raw() & 1ULL) != 0;
    a->decide_status = neg ? int8_t{-1} : int8_t{1};
    a->decide_level = decide_level_;
    a->stack_position = static_cast<int32_t>(trail_.size());
    a->explanation = reason;
    a->lazy_theory = lazy_th;
    a->preferred_sign = neg;
    if (!reason && !lazy_th) a->has_saved_phase = true;
    trail_.push_back(lit);
    ++num_propagations_;
    if (decide_level_ <= base_level_) {
        ++num_solved_atoms_;
    }
}

bool DPLLEngine::set_literal_internal(Literal lit, Clause* reason, ITheory* lazy_th) {
    DPLLAtom* a = lit.get_atom();
    if (a->decide_status != 0) {
        if (a->is_true(lit)) return true;
        // Conflict with existing assignment!
        if (reason) {
            conflict_clause_ = reason;
        } else {
            // Assumption conflict against trail assignment
            const Literal cl[2] = {lit, lit.negate()};
            conflict_clause_ = alloc_clause(
                cl, stack_level_, false,
                produce_proofs_ ? make_leaf(LeafNode::TAUTOLOGY, nullptr, {cl[0], cl[1]}) : nullptr);
        }
        return false;
    }
    assign_undecided_unchecked(lit, a, reason, lazy_th);
    return true;
}

void DPLLEngine::decide(Literal lit) {
    level_limits_.push_back(trail_.size());
    pref_head_marks_.push_back(pref_head_);
    ++decide_level_;
    for (ITheory* th : theories_) th->increased_decide_level(decide_level_);
    ++num_decisions_;
    assign_undecided_unchecked(lit, lit.get_atom(), nullptr);
}

void DPLLEngine::backtrack_one_literal() {
    const Literal lit = trail_.back();
    trail_.pop_back();
    DPLLAtom* a = lit.get_atom();
    // Notify theories strictly in reverse order of set_literal if it was already pushed
    if (trail_.size() < theory_prop_head_) {
        for (size_t i = theories_.size(); i > 0; --i) {
            theories_[i - 1]->backtrack_literal(lit);
        }
        theory_prop_head_ = trail_.size();
    }
    a->decide_status = 0;
    a->decide_level = -1;
    a->stack_position = -1;
    a->explanation = nullptr;
    a->lazy_theory = nullptr;
    atom_queue_.add(a->index_in_engine, a->activity);
}

void DPLLEngine::backtrack_to(int target_level) {
    if (target_level < 0) target_level = 0;
    while (decide_level_ > target_level) {
        const size_t limit = level_limits_.back();
        level_limits_.pop_back();
        if (!pref_head_marks_.empty()) {
            pref_head_ = pref_head_marks_.back();
            pref_head_marks_.pop_back();
        }
        if (theories_.empty()) {
            while (trail_.size() > limit) {
                const Literal lit = trail_.back();
                trail_.pop_back();
                DPLLAtom* a = lit.get_atom();
                a->decide_status = 0;
                a->decide_level = -1;
                a->stack_position = -1;
                a->explanation = nullptr;
                a->lazy_theory = nullptr;
                atom_queue_.add(a->index_in_engine, a->activity);
            }
            if (trail_.size() < theory_prop_head_) theory_prop_head_ = trail_.size();
        } else {
            while (trail_.size() > limit) {
                backtrack_one_literal();
            }
        }
        --decide_level_;
        for (ITheory* th : theories_) th->decreased_decide_level(decide_level_);
    }
    if (trail_.size() < prop_head_) prop_head_ = trail_.size();
    num_solved_atoms_ = std::min<int>(num_solved_atoms_, static_cast<int>(trail_.size()));
    conflict_clause_ = nullptr;
    // Only scan pending_units_ when a unit (or effective level-0 unit) clause may have been added
    // above level 0 or left unsynced.
    // Note: size >= 2 effective level-0 units are ONLY promoted at level <= base_level_ so we
    // never assign a level-0 implied literal at an intermediate level bt > 0 (which would fool
    // 1UIP conflict analysis into thinking it depends on decision level bt and ruin backjumping!).
    if (pending_units_needs_sync_) [[unlikely]] {
        bool had_conflict = false;
        bool any_unsynced = false;
        const bool at_base = (decide_level_ <= base_level_);
        for (Clause* u : pending_units_) {
            if (u->is_deleted() || u->empty()) continue;
            if (u->size() == 1) {
                const Literal ul = (*u)[0];
                if (is_undecided(ul)) {
                    if (!set_literal_internal(ul, u)) {
                        had_conflict = true;
                        break;
                    }
                } else if (is_false(ul)) {
                    conflict_clause_ = u;
                    had_conflict = true;
                    break;
                }
                continue;
            }
            if (!at_base) {
                any_unsynced = true;
                continue;
            }
            size_t non_false_cnt = 0;
            size_t non_false_idx = 0;
            bool already_true = false;
            for (size_t j = 0; j < u->size(); ++j) {
                const Literal lj = (*u)[j];
                if (is_true(lj)) { already_true = true; break; }
                if (is_undecided(lj)) {
                    non_false_idx = j;
                    if (++non_false_cnt > 1) break;
                }
            }
            if (already_true) continue;
            if (non_false_cnt > 1) { any_unsynced = true; continue; }
            if (non_false_cnt == 0) {
                conflict_clause_ = u;
                had_conflict = true;
                break;
            }
            const Literal ul = (*u)[non_false_idx];
            if (!set_literal_internal(ul, u)) {
                had_conflict = true;
                break;
            }
        }
        if (decide_level_ == 0 && !had_conflict && !any_unsynced) {
            pending_units_needs_sync_ = false;
        }
    }
    // Promote dynamically added asserting clauses strictly when decide_level_ == hi_lv
    // (their exact true implication level — never at decide_level_ > hi_lv, which would
    // poison 1UIP conflict analysis with a stale decision level!).
    if (!deferred_asserting_.empty()) [[unlikely]] {
        size_t write = 0;
        for (size_t i = 0; i < deferred_asserting_.size(); ++i) {
            const int hi_lv = deferred_asserting_[i].first;
            Clause* cls = deferred_asserting_[i].second;
            if (cls->is_deleted() || hi_lv > decide_level_) {
                continue; // Backtracked below hi_lv: watched literal cls[1] is undecided, 2WL restored!
            }
            if (hi_lv < decide_level_) {
                // Assert at decide_level_ while keeping pending until we return to hi_lv.
            }
            size_t non_false_cnt = 0;
            size_t non_false_idx = 0;
            bool already_true = false;
            for (size_t j = 0; j < cls->size(); ++j) {
                const Literal lj = (*cls)[j];
                if (is_true(lj)) { already_true = true; break; }
                if (is_undecided(lj)) {
                    non_false_idx = j;
                    if (++non_false_cnt > 1) break;
                }
            }
            if (already_true || non_false_cnt > 1) continue;
            if (!conflict_clause_) {
                if (non_false_cnt == 0) {
                    conflict_clause_ = cls;
                } else {
                    set_literal_internal((*cls)[non_false_idx], cls);
                }
            }
            if (conflict_clause_ || decide_level_ > hi_lv) {
                deferred_asserting_[write++] = {hi_lv, cls};
            }
        }
        deferred_asserting_.resize(write);
    }
}

void DPLLEngine::backtrack_all() {
    while (!trail_.empty()) {
        backtrack_one_literal();
    }
    level_limits_.clear();
    pref_head_ = 0;
    pref_head_marks_.clear();
    deferred_asserting_.clear();
    decide_level_ = 0;
    base_level_ = 0;
    prop_head_ = 0;
    theory_prop_head_ = 0;
    num_solved_atoms_ = 0;
    conflict_clause_ = nullptr;
    if (!pending_units_.empty()) pending_units_needs_sync_ = true;
    for (ITheory* th : theories_) th->backtrack_all();
}

Clause* DPLLEngine::propagate_unit_watches(Literal false_lit) {
    const uint32_t widx = lit_watch_idx(false_lit);

    // Fast path: flat binary clause lists (no deleted entries, no swapping or compaction)
    {
        const auto& bin_watchers = bin_watches_[widx];
        for (const BinWatch& bw : bin_watchers) {
            DPLLAtom* other_atom = bw.other.get_atom();
            const int8_t st = other_atom->decide_status;
            const int8_t want = lit_want_status(bw.other);
            if (st == want) continue;
            if (st != 0) [[unlikely]] return bw.cls;
            assign_undecided_unchecked(bw.other, other_atom, bw.cls);
        }
    }

    auto& watchers = watches_[widx];
    // Safe to cache data/size: replacement pushes only happen on cand != false_lit
    // because is_false(false_lit) is true and !is_false(cand) is checked first.
    Watch* const wdata = watchers.data();
    const size_t n = watchers.size();
    size_t i = 0;
    size_t j = 0;
    Clause* conflict = nullptr;
    while (i < n) {
        const Watch w = wdata[i++];
        if (w.blocker.get_atom()->is_true(w.blocker)) {
            wdata[j++] = w;
            continue;
        }
        Clause* const cls = w.cls;
        if (cls->is_deleted()) [[unlikely]] continue;
        Literal* const lits = cls->data();
        const size_t sz = cls->size();
        // Make sure watcher1 is the falsified literal
        if (lits[0] == false_lit) {
            std::swap(lits[0], lits[1]);
        }
        const Literal w0 = lits[0];
        DPLLAtom* const w0_atom = w0.get_atom();
        const int8_t w0_st = w0_atom->decide_status;
        const int8_t w0_want = lit_want_status(w0);
        if (w0_st == w0_want) {
            wdata[j++] = {w0, cls};
            continue;
        }
        // Look for a replacement literal in [2..size-1]
        bool found_new = false;
        for (size_t k = 2; k < sz; ++k) {
            const Literal cand = lits[k];
            if (!cand.get_atom()->is_false(cand)) {
                lits[1] = cand;
                lits[k] = false_lit;
                watches_[lit_watch_idx(cand)].push_back({w0, cls});
                found_new = true;
                break;
            }
        }
        if (found_new) continue;

        // No replacement found: keep watcher with refreshed blocker
        wdata[j++] = {w0, cls};
        if (w0_st != 0) [[unlikely]] {
            conflict = cls;
            while (i < n) wdata[j++] = wdata[i++];
            break;
        }
        assign_undecided_unchecked(w0, w0_atom, cls);
    }
    watchers.resize(j);
    return conflict;
}

Clause* DPLLEngine::query_theories_for_propagations() {
    bool any = true;
    while (any) {
        any = false;
        for (ITheory* th : theories_) {
            while (true) {
                Literal prop = th->get_propagated_literal();
                if (prop.is_null()) break;
                if (prop.get_atom()->index_in_engine < 0) [[unlikely]] add_atom(prop.get_atom());
                if (is_true(prop)) continue;
                if (th->supports_lazy_explanation() && th->is_lazy_propagation(prop) && !is_false(prop)) {
                    ++num_theory_props_;
                    set_literal_internal(prop, nullptr, th);
                    any = true;
                    return nullptr; // re-run BCP immediately on the newly propagated literal
                }
                Clause* unit = th->get_unit_clause(prop);
                if (!unit) continue;
                ++num_theory_props_;
                // Ensure prop is at position 0 of unit clause (if present)
                Literal* const ulits = unit->data();
                const size_t usz = unit->size();
                for (size_t k = 0; k < usz; ++k) {
                    if (ulits[k] == prop) {
                        if (k != 0) std::swap(ulits[0], ulits[k]);
                        break;
                    }
                }
                if (is_false(prop)) {
                    ++num_theory_conflicts_;
                    return unit;
                }
                set_literal_internal(prop, unit);
                any = true;
                return nullptr; // re-run BCP immediately on the newly propagated literal
            }
        }
    }
    return nullptr;
}

Clause* DPLLEngine::propagate_all() {
    // Pure SAT fast path (no theories registered).
    if (theories_.empty()) {
        while (prop_head_ < trail_.size()) {
            const Literal lit = trail_[prop_head_++];
            if (Clause* c = propagate_unit_watches(lit.negate())) {
                conflict_clause_ = c;
                return c;
            }
        }
        theory_prop_head_ = trail_.size();
        return nullptr;
    }

    while (true) {
        // 1. Boolean unit propagation
        while (prop_head_ < trail_.size()) {
            const Literal lit = trail_[prop_head_++];
            if (Clause* c = propagate_unit_watches(lit.negate())) {
                conflict_clause_ = c;
                return c;
            }
        }
        // 2. Push propagated literals to theories (strictly keeping all theories in lockstep with trail_[0..theory_prop_head_-1]!)
        ITheory* const* th_data = theories_.data();
        const size_t th_count = theories_.size();
        while (theory_prop_head_ < trail_.size()) {
            const Literal lit = trail_[theory_prop_head_];
            for (size_t ti = 0; ti < th_count; ++ti) {
                if (Clause* c = th_data[ti]->set_literal(lit)) {
                    // Roll back the theories that already received `lit` (ti down to 0)
                    for (size_t j = ti + 1; j > 0; --j) {
                        th_data[j - 1]->backtrack_literal(lit);
                    }
                    ++num_theory_conflicts_;
                    conflict_clause_ = c;
                    return c;
                }
            }
            ++theory_prop_head_;
            // Pull theory propagations eagerly
            const size_t before = trail_.size();
            if (Clause* c = query_theories_for_propagations()) {
                conflict_clause_ = c;
                return c;
            }
            if (trail_.size() > before) break; // back to BCP!
        }
        if (prop_head_ < trail_.size()) continue;
        // 3. Drain remaining theory propagations
        const size_t before = trail_.size();
        if (Clause* c = query_theories_for_propagations()) {
            conflict_clause_ = c;
            return c;
        }
        if (trail_.size() == before && prop_head_ == trail_.size() && theory_prop_head_ == trail_.size()) {
            return nullptr;
        }
    }
}

Clause* DPLLEngine::check_theories_checkpoint() {
    for (ITheory* th : theories_) {
        if (Clause* c = th->checkpoint()) {
            ++num_theory_conflicts_;
            conflict_clause_ = nullptr;
            return c;
        }
        if (conflict_clause_) {
            ++num_theory_conflicts_;
            Clause* c = conflict_clause_;
            conflict_clause_ = nullptr;
            return c;
        }
    }
    return nullptr;
}

Clause* DPLLEngine::check_theories_final() {
    for (ITheory* th : theories_) {
        if (Clause* c = th->final_check()) {
            ++num_theory_conflicts_;
            conflict_clause_ = nullptr;
            return c;
        }
        if (conflict_clause_) {
            ++num_theory_conflicts_;
            Clause* c = conflict_clause_;
            conflict_clause_ = nullptr;
            return c;
        }
    }
    return nullptr;
}

void DPLLEngine::bump_atom_activity(DPLLAtom* a) {
    a->activity += atom_inc_;
    if (a->activity > ACTIVITY_LIMIT) [[unlikely]] {
        rescale_atom_activities();
    }
    atom_queue_.increased_activity(a->index_in_engine, a->activity);
}

void DPLLEngine::bump_clause_activity(Clause* cls) {
    if (!cls->is_learnt()) return;
    cls->activity += cls_inc_;
    if (cls->activity > ACTIVITY_LIMIT) [[unlikely]] {
        rescale_clause_activities();
    }
}

void DPLLEngine::decay_activities() {
    atom_inc_ *= ATOM_ACTIVITY_FACTOR;
    cls_inc_ *= CLS_ACTIVITY_FACTOR;
    if (atom_inc_ > ACTIVITY_LIMIT) [[unlikely]] rescale_atom_activities();
    if (cls_inc_ > ACTIVITY_LIMIT) [[unlikely]] rescale_clause_activities();
}

void DPLLEngine::rescale_atom_activities() {
    const double inv = 1.0 / ACTIVITY_LIMIT;
    for (DPLLAtom* a : atoms_) a->activity *= inv;
    atom_queue_.rescale(inv);
    atom_inc_ *= inv;
}

void DPLLEngine::rescale_clause_activities() {
    const double inv = 1.0 / ACTIVITY_LIMIT;
    for (Clause* c : learnts_) c->activity *= inv;
    cls_inc_ *= inv;
}

Clause* DPLLEngine::analyze_conflict(Clause* conflict, int& out_bt_level) {
    for (ITheory* th : theories_) th->backtrack_start();
    ++num_conflicts_;
    record_clause_la(conflict);

    // Handle conflict at level 0
    if (decide_level_ == 0) {
        out_bt_level = -1;
        // Resolve remaining level-0 units for complete proof DAG, sparse unsat-core, or Farkas LA tracking
        if (produce_proofs_ || produce_unsat_cores_ || record_la_annots_) {
            steps_buf_.clear();
            if (produce_unsat_cores_) {
                reset_core_acc();
                acc_core_ids(core_ids_of(conflict));
            }
            const uint32_t m = next_mark();
            int max_l0_pos = -1;
            for (Literal l : conflict->literals()) {
                DPLLAtom* a = l.get_atom();
                if (a->mark != m && has_explanation(a)) {
                    a->mark = m;
                    if (a->stack_position > max_l0_pos) max_l0_pos = a->stack_position;
                }
            }
            // Walk trail backwards to resolve out level-0 unit clauses in strict topological order
            for (int i = max_l0_pos; i >= 0; --i) {
                const Literal tlit = trail_[static_cast<size_t>(i)];
                DPLLAtom* a = tlit.get_atom();
                if (a->mark == m && has_explanation(a)) {
                    Clause* exp = resolve_explanation(a);
                    if (!exp) continue;
                    record_clause_la(exp);
                    if (produce_proofs_) steps_buf_.push_back({tlit, exp});
                    if (produce_unsat_cores_) acc_core_ids(core_ids_of(exp));
                    for (Literal rl : exp->literals()) {
                        DPLLAtom* ra = rl.get_atom();
                        if (ra != a && ra->mark != m && has_explanation(ra)) {
                            ra->mark = m;
                        }
                    }
                }
            }
            if (produce_proofs_ && !steps_buf_.empty()) {
                Clause* emp = alloc_clause({}, stack_level_, false, make_resolution(conflict, steps_buf_));
                if (produce_unsat_cores_) finalize_core_ids(emp);
                return emp;
            }
            if (produce_unsat_cores_ && !produce_proofs_) {
                Clause* emp = alloc_clause({}, stack_level_, false, nullptr);
                finalize_core_ids(emp);
                return emp;
            }
        }
        return conflict;
    }

    // Standard 1-UIP conflict analysis!
    const uint32_t m = next_mark();
    learnt_buf_.clear();
    learnt_buf_.push_back(Literal()); // slot 0 reserved for asserting literal (negation of UIP)
    if (produce_proofs_) steps_buf_.clear();
    if (produce_unsat_cores_) {
        reset_core_acc();
        acc_core_ids(core_ids_of(conflict));
    }

    int counter = 0;
    Clause* current = conflict;
    Literal pivot;
    int max_level = decide_level_;

    // Handle conflict that happened completely below decide_level_ (e.g. theory conflict after backtrack or assumptions)
    int highest = 0;
    for (Literal l : conflict->literals()) {
        const int lv = l.get_atom()->decide_level;
        if (lv > highest) highest = lv;
    }
    if (highest < decide_level_) {
        max_level = highest;
        if (max_level == 0) {
            out_bt_level = -1;
            // Walk level-0 trail for proof, sparse unsat-core, or Farkas LA tracking
            if (produce_proofs_ || produce_unsat_cores_ || record_la_annots_) {
                const uint32_t m0 = next_mark();
                int max_l0_pos = -1;
                for (Literal l : conflict->literals()) {
                    DPLLAtom* a = l.get_atom();
                    if (has_explanation(a)) {
                        a->mark = m0;
                        if (a->stack_position > max_l0_pos) max_l0_pos = a->stack_position;
                    }
                }
                for (int i = max_l0_pos; i >= 0; --i) {
                    const Literal tlit = trail_[static_cast<size_t>(i)];
                    DPLLAtom* a = tlit.get_atom();
                    if (a->mark == m0 && has_explanation(a)) {
                        Clause* exp = resolve_explanation(a);
                        if (!exp) continue;
                        record_clause_la(exp);
                        if (produce_proofs_) steps_buf_.push_back({tlit, exp});
                        if (produce_unsat_cores_) acc_core_ids(core_ids_of(exp));
                        for (Literal rl : exp->literals()) {
                            DPLLAtom* ra = rl.get_atom();
                            if (ra != a && has_explanation(ra)) {
                                ra->mark = m0;
                            }
                        }
                    }
                }
                if (produce_proofs_ && !steps_buf_.empty()) {
                    Clause* emp = alloc_clause({}, stack_level_, false, make_resolution(conflict, steps_buf_));
                    if (produce_unsat_cores_) finalize_core_ids(emp);
                    return emp;
                }
                if (produce_unsat_cores_ && !produce_proofs_) {
                    Clause* emp = alloc_clause({}, stack_level_, false, nullptr);
                    finalize_core_ids(emp);
                    return emp;
                }
            }
            return conflict;
        }
    }

    int max_l0_pos = -1;
    const size_t level_end = (max_level >= 0 && static_cast<size_t>(max_level) < level_limits_.size())
        ? level_limits_[static_cast<size_t>(max_level)]
        : trail_.size();
    ptrdiff_t trail_idx = static_cast<ptrdiff_t>(level_end) - 1;
    while (true) {
        if (current) {
            record_clause_la(current);
            bump_clause_activity(current);
            if (current->is_learnt() && current->used_times < 3) {
                ++current->used_times;
            }
            for (Literal l : current->literals()) {
                DPLLAtom* a = l.get_atom();
                if (!pivot.is_null() && a == pivot.get_atom()) continue;
                if (a->mark == m) continue;
                a->mark = m;
                bump_atom_activity(a);
                const int lv = a->decide_level;
                if (lv == 0) {
                    if ((produce_proofs_ || produce_unsat_cores_) && has_explanation(a)) {
                        if (a->stack_position > max_l0_pos) max_l0_pos = a->stack_position;
                    }
                } else if (lv == max_level) {
                    ++counter;
                } else {
                    learnt_buf_.push_back(l);
                }
            }
        }

        // Advance backward on trail to next marked atom at max_level
        while (trail_idx >= 0) {
            DPLLAtom* a = trail_[static_cast<size_t>(trail_idx)].get_atom();
            if (a->mark == m && a->decide_level == max_level) break;
            --trail_idx;
        }
        if (trail_idx < 0) {
            // Shouldn't happen unless conflict had no literals at max_level
            break;
        }
        pivot = trail_[static_cast<size_t>(trail_idx)];
        DPLLAtom* pa = pivot.get_atom();
        --counter;
        if (counter <= 0) {
            learnt_buf_[0] = pivot.negate();
            break;
        }
        current = resolve_explanation(pa);
        if (!current) {
            learnt_buf_[0] = pivot.negate();
            break;
        }
        if (produce_proofs_) {
            steps_buf_.push_back({pivot, current});
        }
        if (produce_unsat_cores_) {
            acc_core_ids(core_ids_of(current));
        }
        --trail_idx;
    }

    // Note: if conflict involved only assumptions (levels 1..base_level_), check if unsat under assumptions
    if (max_level <= base_level_) {
        unsat_from_assumptions_ = true;
        unsat_assumptions_.clear();
        const size_t base_end = (base_level_ >= 0 && static_cast<size_t>(base_level_) < level_limits_.size())
            ? level_limits_[static_cast<size_t>(base_level_)]
            : trail_.size();
        if (!assumptions_.empty()) {
            const uint32_t m_a = mark_assumptions_in_dedup();
            const uint32_t m_ua = next_mark();
            for (Literal l : learnt_buf_) {
                if (!l.is_null()) {
                    DPLLAtom* la = l.get_atom();
                    if (la->decide_level > 0 && la->decide_level <= base_level_) {
                        la->mark = m_ua;
                    }
                }
            }
            for (size_t i = base_end; i > 0; --i) {
                const Literal tlit = trail_[i - 1];
                DPLLAtom* ta = tlit.get_atom();
                if (ta->mark == m_ua && ta->decide_level > 0 && ta->decide_level <= base_level_) {
                    if (Clause* exp = resolve_explanation(ta)) {
                        for (Literal rl : exp->literals()) {
                            DPLLAtom* ra = rl.get_atom();
                            if (ra != ta && ra->decide_level > 0 && ra->decide_level <= base_level_) {
                                ra->mark = m_ua;
                            }
                        }
                    } else {
                        const uint32_t bit = tlit.is_negated() ? 2u : 1u;
                        if ((ta->dedup_mark & ~0xfu) == m_a &&
                            (ta->dedup_mark & bit) != 0 &&
                            (ta->dedup_mark & (bit << 2)) == 0) {
                            ta->dedup_mark |= (bit << 2);
                            unsat_assumptions_.push_back(tlit);
                        }
                    }
                }
            }
        }
        // Resolve out remaining decision literals at levels 1..base_level_ if we want unsat_clause_
        if (produce_proofs_ || produce_unsat_cores_) {
            // Collect all remaining literals in `learnt_buf_` as targets so propagated literals
            // at levels 1..base_level_ (e.g. assumption bridges) are resolved down to true
            // assumption leaves (explanation == nullptr) rather than being mis-tagged as assumptions.
            for (Literal l : learnt_buf_) {
                DPLLAtom* la = l.get_atom();
                if (la->mark != m) la->mark = m;
            }
            std::vector<Literal> true_assumps;
            for (size_t i = base_end; i > 0; --i) {
                const Literal tlit = trail_[i - 1];
                DPLLAtom* a = tlit.get_atom();
                if (a->mark != m) continue;
                if (Clause* exp = resolve_explanation(a)) {
                    if (produce_proofs_) steps_buf_.push_back({tlit, exp});
                    if (produce_unsat_cores_) acc_core_ids(core_ids_of(exp));
                    for (Literal rl : exp->literals()) {
                        if (rl.get_atom() != a && rl.get_atom()->mark != m) {
                            rl.get_atom()->mark = m;
                        }
                    }
                } else if (a->decide_level > 0) {
                    true_assumps.push_back(tlit);
                }
            }
            if (produce_proofs_) {
                for (Literal pos : true_assumps) {
                    Clause* ac = alloc_clause(
                        std::span<const Literal>(&pos, 1), stack_level_, false,
                        make_leaf(LeafNode::ASSUMPTION, nullptr, {pos}));
                    steps_buf_.push_back({pos, ac});
                }
                Clause* empty = alloc_clause({}, stack_level_, false, make_resolution(conflict, steps_buf_));
                if (produce_unsat_cores_) finalize_core_ids(empty);
                out_bt_level = -1;
                return empty;
            }
            Clause* empty = alloc_clause({}, stack_level_, false, nullptr);
            finalize_core_ids(empty);
            out_bt_level = -1;
            return empty;
        }
        out_bt_level = -1;
        return alloc_clause({}, stack_level_, false, nullptr);
    }

    // Resolve level-0 literals out of proof DAG and/or sparse unsat-core tracking
    if ((produce_proofs_ || produce_unsat_cores_) && max_l0_pos >= 0) {
        for (int i = max_l0_pos; i >= 0; --i) {
            const Literal tlit = trail_[static_cast<size_t>(i)];
            DPLLAtom* a = tlit.get_atom();
            if (a->mark == m && a->decide_level == 0 && has_explanation(a)) {
                Clause* exp = resolve_explanation(a);
                if (!exp) continue;
                if (produce_proofs_) steps_buf_.push_back({tlit, exp});
                if (produce_unsat_cores_) acc_core_ids(core_ids_of(exp));
                for (Literal rl : exp->literals()) {
                    DPLLAtom* ra = rl.get_atom();
                    if (ra != a && ra->mark != m && ra->decide_level == 0 && has_explanation(ra)) {
                        ra->mark = m;
                    }
                }
            }
        }
    }

    // Iterative learnt-clause literal minimization (Sörensson–Biere) when proof DAG is disabled.
    // Explicit DFS stack avoids stack overflow on deep BMC implication chains (e.g. cpachecker-bmc).
    if (!produce_proofs_ && learnt_buf_.size() > 2 && max_level > base_level_) {
        if (min_state_.size() < atoms_.size()) {
            min_state_.resize(atoms_.size(), 0u);
        }
        const uint32_t m_min = next_min_mark() << 2;
        constexpr uint32_t kRedundant = 1u;
        constexpr uint32_t kKept = 2u;
        constexpr uint32_t kActive = 3u;
        auto get_state = [&](int32_t idx) noexcept -> uint32_t {
            const uint32_t v = min_state_[static_cast<size_t>(idx)];
            return ((v & ~3u) == m_min) ? (v & 3u) : 0u;
        };
        auto set_state = [&](int32_t idx, uint32_t st) noexcept {
            min_state_[static_cast<size_t>(idx)] = m_min | st;
        };

        min_dfs_buf_.clear();
        if (produce_unsat_cores_) {
            min_local_l0_buf_.clear();
            min_extra_l0_buf_.clear();
            min_extra_core_buf_.clear();
        }
        auto fail_stack = [&]() noexcept {
            for (const MinFrame& f : min_dfs_buf_) {
                set_state(f.atom->index_in_engine, kKept);
            }
            min_dfs_buf_.clear();
            if (produce_unsat_cores_) min_local_l0_buf_.clear();
        };
        auto is_redundant = [&](DPLLAtom* root) -> bool {
            const uint32_t rs = get_state(root->index_in_engine);
            if (rs != 0u) return rs == kRedundant;
            if (!has_explanation(root) || root->decide_level == 0) {
                set_state(root->index_in_engine, kKept);
                return false;
            }
            min_dfs_buf_.clear();
            if (produce_unsat_cores_) min_local_l0_buf_.clear();
            set_state(root->index_in_engine, kActive);
            min_dfs_buf_.push_back({root, 0, 0});
            while (!min_dfs_buf_.empty()) {
                MinFrame& cur = min_dfs_buf_.back();
                Clause* const reason = resolve_explanation(cur.atom);
                if (!reason) {
                    fail_stack();
                    return false;
                }
                const Literal* const rlits = reason->data();
                const size_t rsz = reason->size();
                if (cur.next_idx >= rsz) {
                    set_state(cur.atom->index_in_engine, kRedundant);
                    if (produce_unsat_cores_) {
                        const auto rcore = core_ids_of(reason);
                        if (!rcore.empty()) {
                            min_extra_core_buf_.insert(min_extra_core_buf_.end(), rcore.begin(), rcore.end());
                        }
                        if (cur.l0_begin < min_local_l0_buf_.size()) {
                            min_extra_l0_buf_.insert(min_extra_l0_buf_.end(),
                                                     min_local_l0_buf_.begin() + static_cast<ptrdiff_t>(cur.l0_begin),
                                                     min_local_l0_buf_.end());
                            min_local_l0_buf_.resize(cur.l0_begin);
                        }
                    }
                    min_dfs_buf_.pop_back();
                    continue;
                }
                DPLLAtom* const ra = rlits[cur.next_idx++].get_atom();
                if (ra == cur.atom) continue;
                if (ra->decide_level == 0) {
                    if (produce_unsat_cores_ && has_explanation(ra) && ra->mark != m) {
                        min_local_l0_buf_.push_back(ra);
                    }
                    continue;
                }
                if (ra->mark == m) continue;
                const uint32_t st = get_state(ra->index_in_engine);
                if (st != 0u) {
                    if (st == kRedundant) continue;
                    // Either proven non-redundant (kKept) or unexpected cycle (kActive).
                    fail_stack();
                    return false;
                }
                if (!has_explanation(ra)) {
                    set_state(ra->index_in_engine, kKept);
                    fail_stack();
                    return false;
                }
                set_state(ra->index_in_engine, kActive);
                min_dfs_buf_.push_back({ra, 0, produce_unsat_cores_ ? min_local_l0_buf_.size() : 0});
            }
            return true;
        };

        size_t write = 1;
        const size_t lsz = learnt_buf_.size();
        for (size_t i = 1; i < lsz; ++i) {
            DPLLAtom* const la = learnt_buf_[i].get_atom();
            bool drop = false;
            if (has_explanation(la) && la->decide_level > 0) {
                drop = is_redundant(la);
            }
            if (!drop) {
                learnt_buf_[write++] = learnt_buf_[i];
            }
        }
        if (write < lsz) {
            learnt_buf_.resize(write);
            if (produce_unsat_cores_) {
                acc_core_ids(min_extra_core_buf_);
                if (!min_extra_l0_buf_.empty()) {
                    const uint32_t m_l0 = next_mark();
                    int min_max_l0_pos = -1;
                    for (DPLLAtom* la0 : min_extra_l0_buf_) {
                        if (has_explanation(la0)) {
                            la0->mark = m_l0;
                            if (la0->stack_position > min_max_l0_pos) {
                                min_max_l0_pos = la0->stack_position;
                            }
                        }
                    }
                    for (int i = min_max_l0_pos; i >= 0; --i) {
                        DPLLAtom* a = trail_[static_cast<size_t>(i)].get_atom();
                        if (a->mark == m_l0 && a->decide_level == 0 && has_explanation(a)) {
                            Clause* exp = resolve_explanation(a);
                            if (!exp) continue;
                            acc_core_ids(core_ids_of(exp));
                            for (Literal rl : exp->literals()) {
                                DPLLAtom* ra = rl.get_atom();
                                if (ra != a && ra->mark != m_l0 && ra->decide_level == 0 && has_explanation(ra)) {
                                    ra->mark = m_l0;
                                }
                            }
                        }
                    }
                }
            }
        }
    }

    // Determine backtrack level & put highest-level non-UIP literal at index 1
    out_bt_level = base_level_;
    if (learnt_buf_.size() >= 2) {
        size_t best_idx = 1;
        int best_lv = learnt_buf_[1].get_atom()->decide_level;
        for (size_t i = 2; i < learnt_buf_.size(); ++i) {
            const int lv = learnt_buf_[i].get_atom()->decide_level;
            if (lv > best_lv) {
                best_lv = lv;
                best_idx = i;
            }
        }
        if (best_idx != 1) std::swap(learnt_buf_[1], learnt_buf_[best_idx]);
        if (best_lv > base_level_) out_bt_level = best_lv;
        // Note: if best_lv <= base_level_, backtracking to base_level_ preserves assumptions and asserts learnt_buf_[0]!
    }

    // Compute LBD using a zero-allocation generation-stamped array
    uint32_t lbd = 0;
    {
        const uint32_t lm = next_level_mark();
        if (level_seen_.size() <= static_cast<size_t>(decide_level_)) {
            level_seen_.resize(static_cast<size_t>(decide_level_) + 1, 0u);
        }
        for (Literal l : learnt_buf_) {
            const int lv = l.get_atom()->decide_level;
            if (lv >= 0) {
                const size_t ulv = static_cast<size_t>(lv);
                if (ulv >= level_seen_.size()) level_seen_.resize(ulv + 1, 0u);
                if (level_seen_[ulv] != lm) {
                    level_seen_[ulv] = lm;
                    ++lbd;
                }
            }
        }
    }

    const ProofNode* pn = nullptr;
    if (produce_proofs_) {
        pn = steps_buf_.empty() ? conflict->proof() : make_resolution(conflict, steps_buf_);
    }

    Clause* res = alloc_clause(learnt_buf_, stack_level_, true, pn);
    res->lbd = lbd;
    res->activity = cls_inc_;
    if (produce_unsat_cores_) finalize_core_ids(res);

    // Only attach non-unit learnt clauses (unit clauses handled at backtrack level)
    if (res->size() >= 2) {
        learnts_.push_back(res);
        attach_clause(res);
    } else if (res->size() == 1 && out_bt_level == 0) {
        clauses_.push_back(res);
        pending_units_.push_back(res);
        pending_units_needs_sync_ = true;
    } else if (res->size() == 1) {
        learnts_.push_back(res); // keep alive for explanation pointer
    }

    if (on_clause_cb_) {
        on_clause_cb_(res->literals(), produce_unsat_cores_ ? core_ids_of(res) : std::span<const uint32_t>{});
    }

    decay_activities();
    return res;
}

void DPLLEngine::reduce_learnts() {
    if (learnts_.size() <= max_learnts_) return;
    // Mark active reason clauses so we never detach/delete them
    for (Literal l : trail_) {
        if (Clause* r = l.get_atom()->explanation) {
            r->set_kept(true);
        }
    }
    // In-place partition: [0, keep_end) kept, [keep_end, cand_end) removable candidates.
    size_t keep_end = 0;
    size_t cand_end = learnts_.size();
    size_t i = 0;
    while (i < cand_end) {
        Clause* c = learnts_[i];
        if (c->is_deleted()) {
            learnts_[i] = learnts_[--cand_end];
            continue;
        }
        if (c->size() <= 2 || c->lbd <= 2 || c->is_kept() || c->stack_level() < stack_level_) {
            std::swap(learnts_[keep_end++], learnts_[i++]);
        } else if (c->used_times > 0) {
            --c->used_times;
            std::swap(learnts_[keep_end++], learnts_[i++]);
        } else {
            ++i;
        }
    }
    for (Literal l : trail_) {
        if (Clause* r = l.get_atom()->explanation) {
            r->set_kept(false);
        }
    }
    learnts_.resize(cand_end);
    const size_t cand_count = cand_end - keep_end;
    const size_t to_remove = cand_count / 2;
    if (to_remove > 0) {
        auto begin = learnts_.begin() + static_cast<ptrdiff_t>(keep_end);
        auto mid = begin + static_cast<ptrdiff_t>(to_remove);
        auto end = learnts_.end();
        std::nth_element(begin, mid, end, [](const Clause* a, const Clause* b) {
            return a->activity < b->activity;
        });
        for (auto it = begin; it != mid; ++it) {
            detach_clause(*it);
        }
        std::move(mid, end, begin);
        learnts_.resize(cand_end - to_remove);
    }
    max_learnts_ = static_cast<uint64_t>(std::max<size_t>(2000, learnts_.size() * 3 / 2));
}

void DPLLEngine::partial_restart() {
    // Partial restart: retain the decision prefix whose decision
    // atoms still outrank the highest-activity undecided variable in atom_queue_.
    if (decide_level_ <= base_level_) return;
    DPLLAtom* top = nullptr;
    while (!atom_queue_.empty()) {
        const int32_t idx = atom_queue_.peek();
        if (idx >= 0 && static_cast<size_t>(idx) < atoms_.size()) {
            DPLLAtom* cand = atoms_[static_cast<size_t>(idx)];
            if (cand->index_in_engine >= 0 && cand->is_undecided()) {
                top = cand;
                break;
            }
        }
        atom_queue_.pop();
    }
    if (!top) {
        backtrack_to(base_level_);
        return;
    }
    const double ax = top->activity;
    for (int lv = base_level_ + 1; lv <= decide_level_; ++lv) {
        const size_t pos = level_limits_[static_cast<size_t>(lv - 1)];
        const DPLLAtom* dec_atom = trail_[pos].get_atom();
        if (dec_atom->activity < ax) {
            if (lv - 1 > base_level_) ++num_partial_restarts_;
            backtrack_to(lv - 1);
            return;
        }
    }
    // All active decision levels outrank top undecided variable: keep prefix.
    ++num_partial_restarts_;
}

uint32_t DPLLEngine::luby(uint32_t i) noexcept {
    // 1-indexed Luby sequence: 1, 1, 2, 1, 1, 2, 4, ...
    uint32_t x = i > 0 ? i - 1 : 0;
    uint32_t size = 1, seq = 0;
    while (size < x + 1) {
        ++seq;
        size = 2 * size + 1;
    }
    while (size - 1 != x) {
        size = (size - 1) >> 1;
        --seq;
        x %= size;
    }
    return 1u << seq;
}

bool DPLLEngine::apply_assumptions() {
    base_level_ = 0;
    for (Literal assump : assumptions_) {
        if (is_true(assump)) continue;
        if (is_false(assump)) {
            // Assumption conflicts with level-0 assignment or earlier assumption!
            DPLLAtom* a = assump.get_atom();
            Clause* reason = resolve_explanation(a);
            if (produce_proofs_ || produce_unsat_cores_ || record_la_annots_) {
                steps_buf_.clear();
                if (produce_unsat_cores_) reset_core_acc();
                Clause* ac = produce_proofs_
                    ? alloc_clause(std::span<const Literal>(&assump, 1), stack_level_, false,
                                   make_leaf(LeafNode::ASSUMPTION, nullptr, {assump}))
                    : nullptr;
                if (reason) {
                    record_clause_la(reason);
                    if (produce_proofs_) steps_buf_.push_back({assump.negate(), reason});
                    if (produce_unsat_cores_) acc_core_ids(core_ids_of(reason));
                }
                // Walk all trail explanations (including level > 0 propagations from earlier assumptions)
                const uint32_t m = next_mark();
                int max_pos = -1;
                if (reason) {
                    for (Literal rl : reason->literals()) {
                        DPLLAtom* ra = rl.get_atom();
                        if (ra != a) {
                            ra->mark = m;
                            if (ra->stack_position > max_pos) max_pos = ra->stack_position;
                        }
                    }
                }
                for (int i = max_pos; i >= 0; --i) {
                    const Literal tlit = trail_[static_cast<size_t>(i)];
                    DPLLAtom* ta = tlit.get_atom();
                    if (ta->mark != m) continue;
                    if (Clause* exp = resolve_explanation(ta)) {
                        record_clause_la(exp);
                        if (produce_proofs_) steps_buf_.push_back({tlit, exp});
                        if (produce_unsat_cores_) acc_core_ids(core_ids_of(exp));
                        for (Literal rl : exp->literals()) {
                            if (rl.get_atom() != ta) {
                                rl.get_atom()->mark = m;
                            }
                        }
                    } else if (produce_proofs_ && ta->decide_level > 0) {
                        Clause* ac2 = alloc_clause(
                            std::span<const Literal>(&tlit, 1), stack_level_, false,
                            make_leaf(LeafNode::ASSUMPTION, nullptr, {tlit}));
                        steps_buf_.push_back({tlit, ac2});
                    }
                }
                unsat_clause_ = produce_proofs_
                    ? alloc_clause({}, stack_level_, false, make_resolution(ac, steps_buf_))
                    : alloc_clause({}, stack_level_, false, nullptr);
                if (produce_unsat_cores_) finalize_core_ids(unsat_clause_);
            } else {
                unsat_clause_ = alloc_clause({}, stack_level_, false, nullptr);
            }
            unsat_ = true;
            unsat_from_assumptions_ = true;
            unsat_assumptions_.clear();
            {
                const uint32_t m_a = mark_assumptions_in_dedup();
                auto try_record = [&](Literal lit) {
                    DPLLAtom* la = lit.get_atom();
                    const uint32_t bit = lit.is_negated() ? 2u : 1u;
                    if ((la->dedup_mark & ~0xfu) == m_a &&
                        (la->dedup_mark & bit) != 0 &&
                        (la->dedup_mark & (bit << 2)) == 0) {
                        la->dedup_mark |= (bit << 2);
                        unsat_assumptions_.push_back(lit);
                    }
                };
                if (reason) {
                    const uint32_t m_ua = next_mark();
                    int max_pos = -1;
                    for (Literal rl : reason->literals()) {
                        DPLLAtom* ra = rl.get_atom();
                        if (ra != a && ra->decide_level > 0) {
                            ra->mark = m_ua;
                            if (ra->stack_position > max_pos) max_pos = ra->stack_position;
                        }
                    }
                    for (int i = max_pos; i >= 0; --i) {
                        const Literal tlit = trail_[static_cast<size_t>(i)];
                        DPLLAtom* ta = tlit.get_atom();
                        if (ta->mark == m_ua && ta->decide_level > 0) {
                            if (Clause* exp = resolve_explanation(ta)) {
                                for (Literal rl : exp->literals()) {
                                    DPLLAtom* ra = rl.get_atom();
                                    if (ra != ta && ra->decide_level > 0) {
                                        ra->mark = m_ua;
                                    }
                                }
                            } else {
                                try_record(tlit);
                            }
                        }
                    }
                } else if (a->decide_level > 0) {
                    try_record(assump.negate());
                }
                try_record(assump);
            }
            return false;
        }
        level_limits_.push_back(trail_.size());
        pref_head_marks_.push_back(pref_head_);
        ++decide_level_;
        base_level_ = decide_level_;
        for (ITheory* th : theories_) th->increased_decide_level(decide_level_);
        assign_undecided_unchecked(assump, assump.get_atom(), nullptr);
        if (Clause* conflict = propagate_all()) {
            int bt = -1;
            Clause* learnt = analyze_conflict(conflict, bt);
            if (bt < 0) {
                handle_unsat_clause(learnt);
                return false;
            }
            backtrack_to(bt);
            if (learnt->size() >= 1) {
                set_literal_internal((*learnt)[0], learnt);
            }
        }
    }
    return true;
}

Literal DPLLEngine::pick_branch_literal() {
    for (ITheory* th : theories_) {
        Literal sugg = th->get_suggestion();
        if (!sugg.is_null()) {
            if (sugg.get_atom()->index_in_engine < 0) [[unlikely]] add_atom(sugg.get_atom());
            if (is_undecided(sugg)) return sugg;
        }
    }
    while (pref_head_ < preferred_lits_.size()) {
        Literal pl = preferred_lits_[pref_head_];
        if (!pl.is_null() && pl.get_atom()->index_in_engine >= 0 && is_undecided(pl)) {
            Literal chosen = pl;
            for (ITheory* th : theories_) {
                Literal orig = chosen;
                if (th->select_decision(chosen) && !chosen.is_null()) {
                    if (chosen.get_atom()->index_in_engine < 0) [[unlikely]] {
                        add_atom(chosen.get_atom());
                    }
                    if (is_undecided(chosen)) return chosen;
                    chosen = orig;
                }
            }
            return chosen;
        }
        ++pref_head_;
    }
    while (!atom_queue_.empty()) {
        const int32_t idx = atom_queue_.pop();
        if (idx >= 0 && static_cast<size_t>(idx) < atoms_.size()) {
            DPLLAtom* a = atoms_[static_cast<size_t>(idx)];
            if (a->index_in_engine >= 0 && a->is_undecided()) {
                Literal chosen(a, a->preferred_sign);
                if (theory_aware_branching_) {
                    for (ITheory* th : theories_) {
                        Literal p = th->select_polarity(chosen);
                        if (!p.is_null() && p.get_atom() == a) chosen = p;
                    }
                }
                for (ITheory* th : theories_) {
                    Literal orig = chosen;
                    if (th->select_decision(chosen) && !chosen.is_null()) {
                        if (chosen.get_atom()->index_in_engine < 0) [[unlikely]] {
                            add_atom(chosen.get_atom());
                        }
                        if (is_undecided(chosen)) return chosen;
                        chosen = orig;
                    }
                }
                return chosen;
            }
        }
    }
    return Literal();
}

bool DPLLEngine::propagate() {
    if (unsat_) return false;
    if (simplify_check_type_ != CHECK_QUICK) {
        for (ITheory* th : theories_) {
            if (Clause* c = th->start_check()) {
                int bt = -1;
                Clause* learnt = analyze_conflict(c, bt);
                if (bt < 0) { handle_unsat_clause(learnt); return false; }
            }
        }
    }
    if (Clause* c = propagate_all()) {
        int bt = -1;
        Clause* learnt = analyze_conflict(c, bt);
        if (bt < 0) { handle_unsat_clause(learnt); return false; }
    }
    if (simplify_check_type_ == CHECK_FULL) {
        if (Clause* c = check_theories_checkpoint()) {
            int bt = -1;
            Clause* learnt = analyze_conflict(c, bt);
            if (bt < 0) { handle_unsat_clause(learnt); return false; }
        }
    }
    return !unsat_;
}

bool DPLLEngine::solve() {
    stop_requested_ = false;
    resource_used_ = 0;
    if (unsat_) return false;

    // 1. Start check hooks
    for (ITheory* th : theories_) {
        if (Clause* c = th->start_check()) {
            int bt = -1;
            Clause* learnt = analyze_conflict(c, bt);
            if (bt < 0) {
                handle_unsat_clause(learnt);
                for (ITheory* t2 : theories_) t2->end_check();
                return false;
            }
        }
    }

    // 2. Ensure level-0 pending units are asserted
    bool any_unsynced_l0 = false;
    for (Clause* u : pending_units_) {
        if (u->is_deleted() || u->empty()) continue;
        bool all_rest_false = true;
        for (size_t j = 1; j < u->size(); ++j) {
            if (!is_false((*u)[j])) { all_rest_false = false; break; }
        }
        if (!all_rest_false) { any_unsynced_l0 = true; continue; }
        const Literal l = (*u)[0];
        if (is_undecided(l)) {
            set_literal_internal(l, u);
        } else if (is_false(l)) {
            int bt = -1;
            Clause* learnt = analyze_conflict(u, bt);
            handle_unsat_clause(learnt);
            for (ITheory* t2 : theories_) t2->end_check();
            return false;
        }
    }
    if (decide_level_ == 0 && !any_unsynced_l0) pending_units_needs_sync_ = false;

    // 3. Initial level-0 propagation (or conflict discovered during add_formula_clause)
    if (Clause* c = conflict_clause_ ? conflict_clause_ : propagate_all()) {
        conflict_clause_ = nullptr;
        int bt = -1;
        Clause* learnt = analyze_conflict(c, bt);
        handle_unsat_clause(learnt);
        for (ITheory* t2 : theories_) t2->end_check();
        return false;
    }
    if (simplify_check_type_ == CHECK_FULL) {
        if (Clause* c = check_theories_checkpoint()) {
            int bt = -1;
            Clause* learnt = analyze_conflict(c, bt);
            if (bt < 0) {
                handle_unsat_clause(learnt);
                for (ITheory* t2 : theories_) t2->end_check();
                return false;
            }
        }
    }

    // 4. Apply assumptions (check-sat-assuming)
    if (!assumptions_.empty()) {
        if (!apply_assumptions()) {
            for (ITheory* t2 : theories_) t2->end_check();
            return false;
        }
    }

    // 5. Main CDCL(T) loop
    auto abort_on_termination = [&]() -> bool {
        if (!is_termination_requested()) [[likely]] return false;
        const bool cancelled = stop_requested_ || (term_req_ && term_req_->is_cancelled());
        completeness_ = cancelled ? INCOMPLETE_CANCELLED : INCOMPLETE_TIMEOUT;
        for (ITheory* th : theories_) th->end_check();
        return true;
    };

    Clause* pending_conflict = nullptr;
    while (true) {
        ++resource_used_;
        if (abort_on_termination()) [[unlikely]] return true;

        Clause* conflict = pending_conflict;
        pending_conflict = nullptr;
        if (!conflict && conflict_clause_) {
            conflict = conflict_clause_;
            conflict_clause_ = nullptr;
        }
        if (!conflict) conflict = propagate_all();
        if (!conflict) {
            const bool run_ckpt = (check_type_ == CHECK_FULL) ||
                                  (check_type_ == CHECK_PROPAGATION && decide_level_ <= base_level_);
            if (run_ckpt) {
                conflict = check_theories_checkpoint();
                if (!conflict && conflict_clause_) {
                    conflict = conflict_clause_;
                    conflict_clause_ = nullptr;
                }
            }
        }
        if (!conflict && abort_on_termination()) [[unlikely]] return true;

        if (conflict) {
            int bt = -1;
            Clause* learnt = analyze_conflict(conflict, bt);
            if (bt < 0) {
                handle_unsat_clause(learnt);
                for (ITheory* th : theories_) th->end_check();
                return false;
            }
            backtrack_to(bt);
            // Notify theories that backtrack completed
            Clause* bt_conflict = nullptr;
            for (ITheory* th : theories_) {
                if (Clause* c = th->backtrack_complete()) {
                    bt_conflict = c;
                    break;
                }
            }
            if (!learnt->empty()) {
                const Literal asserting = (*learnt)[0];
                if (is_undecided(asserting)) {
                    set_literal_internal(asserting, learnt);
                } else if (is_false(asserting)) {
                    pending_conflict = learnt;
                }
            }
            if (!pending_conflict && bt_conflict) {
                pending_conflict = bt_conflict;
            }
            // Restart policy (never restart while pending_conflict or conflict_clause_ is active at bt,
            // since backtracking below bt turns its false literals back to undecided!)
            if (!pending_conflict && !conflict_clause_ && num_conflicts_ >= next_restart_) {
                ++num_restarts_;
                ++restart_idx_;
                next_restart_ = num_conflicts_ + static_cast<uint64_t>(luby(restart_idx_)) * RESTART_FACTOR;
                if (partial_restarts_) {
                    partial_restart();
                } else {
                    backtrack_to(base_level_);
                }
                for (ITheory* th : theories_) th->restart(static_cast<int>(num_restarts_));
                reduce_learnts();
            }
            continue;
        }

        // Branch
        const Literal dec = pick_branch_literal();
        if (!dec.is_null()) {
            decide(dec);
            continue;
        }

        // All Boolean atoms assigned — final theory check!
        const size_t trail_before = trail_.size();
        const size_t atoms_before = atoms_.size();
        Clause* final_conflict = check_theories_final();
        if (!final_conflict && conflict_clause_) {
            final_conflict = conflict_clause_;
            conflict_clause_ = nullptr;
        }
        if (!final_conflict && abort_on_termination()) [[unlikely]] return true;
        if (final_conflict) {
            int bt = -1;
            Clause* learnt = analyze_conflict(final_conflict, bt);
            if (bt < 0) {
                handle_unsat_clause(learnt);
                for (ITheory* th : theories_) th->end_check();
                return false;
            }
            backtrack_to(bt);
            for (ITheory* th : theories_) th->backtrack_complete();
            if (!learnt->empty()) {
                const Literal asserting = (*learnt)[0];
                if (is_undecided(asserting)) {
                    set_literal_internal(asserting, learnt);
                } else if (is_false(asserting)) {
                    pending_conflict = learnt;
                }
            }
            continue;
        }
        // Did final_check introduce new atoms/propagations or pending unit clauses?
        if (trail_.size() != trail_before || atoms_.size() != atoms_before ||
            prop_head_ < trail_.size() || theory_prop_head_ < trail_.size()) {
            continue;
        }
        // Check if any theory has pending propagations or suggestions
        bool more = false;
        for (ITheory* th : theories_) {
            Literal p = th->get_propagated_literal();
            if (!p.is_null()) {
                if (p.get_atom()->index_in_engine < 0) [[unlikely]] add_atom(p.get_atom());
                if (is_true(p)) {
                    more = true;
                    break;
                }
                if (th->supports_lazy_explanation() && th->is_lazy_propagation(p) && !is_false(p)) {
                    ++num_theory_props_;
                    set_literal_internal(p, nullptr, th);
                    more = true;
                    break;
                }
                Clause* u = th->get_unit_clause(p);
                if (u) {
                    if (is_false(p)) {
                        int bt = -1;
                        Clause* l = analyze_conflict(u, bt);
                        if (bt < 0) {
                            handle_unsat_clause(l);
                            for (ITheory* t2 : theories_) t2->end_check();
                            return false;
                        }
                        backtrack_to(bt);
                        for (ITheory* t2 : theories_) t2->backtrack_complete();
                        if (!l->empty() && is_undecided((*l)[0])) set_literal_internal((*l)[0], l);
                    } else if (is_undecided(p)) {
                        set_literal_internal(p, u);
                    }
                    more = true;
                    break;
                }
            }
            Literal s = th->get_suggestion();
            if (!s.is_null() && is_undecided(s)) {
                decide(s);
                more = true;
                break;
            }
        }
        if (more) continue;

        // Absolute soundness barrier: never declare SAT if termination (timeout/cancel/rlimit)
        // fired during final theory checks, since theories abort early returning nullptr.
        if (abort_on_termination()) [[unlikely]] return true;

        // Satisfiable (or incomplete)!
        int comp = COMPLETE;
        for (ITheory* th : theories_) {
            const int tc = th->check_completeness();
            if (tc != COMPLETE) comp = tc;
        }
        if (completeness_ == COMPLETE) completeness_ = comp;
        for (ITheory* th : theories_) th->end_check();
        return true;
    }
}

} // namespace helix

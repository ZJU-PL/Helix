#include "dpll/dpll_engine.hpp"
#include "logic/print_term.hpp"

#include <algorithm>
#include <cassert>
#include <cmath>
#include <functional>
#include <unordered_set>

namespace helix {

std::string DPLLAtom::to_string() const {
    return "atom#" + std::to_string(index_in_engine);
}

Term* Clause::to_smt_formula(Theory& theory) const {
    if (lits_.empty()) return theory.false_term();
    if (lits_.size() == 1) return lits_[0].get_smt_formula(theory);
    std::vector<Term*> args;
    args.reserve(lits_.size());
    for (Literal l : lits_) args.push_back(l.get_smt_formula(theory));
    return theory.mk_or(args);
}

std::string Clause::to_string() const {
    std::string s = "(";
    for (size_t i = 0; i < lits_.size(); ++i) {
        if (i > 0) s.push_back(' ');
        if (lits_[i].is_negated()) s.push_back('~');
        s.append(lits_[i].get_atom()->to_string());
    }
    s.push_back(')');
    return s;
}

DPLLEngine::DPLLEngine(Theory& smt_theory, LogProxy& logger, TerminationRequest* term_req)
    : smt_theory_(smt_theory), logger_(logger), term_req_(term_req) {}

DPLLEngine::~DPLLEngine() = default;

bool DPLLEngine::is_termination_requested() const {
    if (stop_requested_) return true;
    if (resource_limit_ > 0 && resource_used_ >= resource_limit_) return true;
    return term_req_ && term_req_->is_termination_requested();
}

void DPLLEngine::add_atom(DPLLAtom* atom) {
    if (atom->index_in_engine >= 0) return;
    atom->index_in_engine = static_cast<int32_t>(atoms_.size());
    atom->decide_status = 0;
    atom->decide_level = -1;
    atom->stack_position = -1;
    atom->explanation = nullptr;
    atom->in_queue = false;
    atom->heap_index = -1;
    atoms_.push_back(atom);
    atom_queue_.add(atom);
}

BooleanVarAtom* DPLLEngine::create_bool_var(Term* term) {
    auto v = std::make_unique<BooleanVarAtom>(next_bool_id_++, stack_level_, term);
    BooleanVarAtom* raw = v.get();
    owned_bool_vars_.push_back(std::move(v));
    add_atom(raw);
    return raw;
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
    auto c = std::make_unique<Clause>(std::move(lits), stack_level_, false, pn);
    c->annotation = annot;
    Clause* raw = c.get();
    owned_clauses_.push_back(std::move(c));
    return raw;
}

Clause* DPLLEngine::make_temp_clause(std::vector<Literal> lits, const ProofNode* proof) {
    auto c = std::make_unique<Clause>(std::move(lits), stack_level_, false, proof);
    Clause* raw = c.get();
    owned_clauses_.push_back(std::move(c));
    return raw;
}

void DPLLEngine::attach_clause(Clause* cls) {
    if (cls->size() == 2) {
        Literal l0 = (*cls)[0];
        Literal l1 = (*cls)[1];
        l0.get_atom()->bin_watchers_for_false_lit(l0).push_back({l1, cls});
        l1.get_atom()->bin_watchers_for_false_lit(l1).push_back({l0, cls});
    } else if (cls->size() > 2) {
        cls->watcher0().get_atom()->watchers_for_false_lit(cls->watcher0()).push_back(cls);
        cls->watcher1().get_atom()->watchers_for_false_lit(cls->watcher1()).push_back(cls);
    }
}

void DPLLEngine::detach_clause(Clause* cls) {
    cls->set_deleted(true);
    if (cls->size() == 2) {
        auto remove_bin = [cls](std::vector<DPLLAtom::BinWatch>& w) {
            for (size_t i = 0; i < w.size(); ++i) {
                if (w[i].cls == cls) {
                    w[i] = w.back();
                    w.pop_back();
                    return;
                }
            }
        };
        remove_bin((*cls)[0].get_atom()->bin_watchers_for_false_lit((*cls)[0]));
        remove_bin((*cls)[1].get_atom()->bin_watchers_for_false_lit((*cls)[1]));
    } else if (cls->size() > 2) {
        auto remove_from = [cls](std::vector<Clause*>& w) {
            for (size_t i = 0; i < w.size(); ++i) {
                if (w[i] == cls) {
                    w[i] = w.back();
                    w.pop_back();
                    return;
                }
            }
        };
        remove_from(cls->watcher0().get_atom()->watchers_for_false_lit(cls->watcher0()));
        remove_from(cls->watcher1().get_atom()->watchers_for_false_lit(cls->watcher1()));
    }
}

uint32_t DPLLEngine::intern_core_name(std::string_view name) {
    std::string key(name);
    auto it = core_name_to_id_.find(key);
    if (it != core_name_to_id_.end()) return it->second;
    uint32_t id = static_cast<uint32_t>(core_id_to_name_.size());
    core_id_to_name_.push_back(key);
    core_name_to_id_.emplace(std::move(key), id);
    return id;
}

void DPLLEngine::merge_core_ids(std::vector<uint32_t>& dst, const std::vector<uint32_t>& src) {
    if (src.empty()) return;
    if (dst.empty()) { dst = src; return; }
    std::vector<uint32_t> merged;
    merged.reserve(dst.size() + src.size());
    size_t i = 0, j = 0;
    while (i < dst.size() && j < src.size()) {
        if (dst[i] < src[j]) merged.push_back(dst[i++]);
        else if (src[j] < dst[i]) merged.push_back(src[j++]);
        else { merged.push_back(dst[i]); ++i; ++j; }
    }
    while (i < dst.size()) merged.push_back(dst[i++]);
    while (j < src.size()) merged.push_back(src[j++]);
    dst = std::move(merged);
}

std::vector<std::string> DPLLEngine::get_unsat_core_names() const {
    std::vector<std::string> names;
    if (!unsat_clause_) return names;
    names.reserve(unsat_clause_->core_ids.size());
    for (uint32_t id : unsat_clause_->core_ids) {
        if (id < core_id_to_name_.size()) names.push_back(core_id_to_name_[id]);
    }
    return names;
}

Clause* DPLLEngine::add_formula_clause(std::vector<Literal> lits, const IAnnotation* annot,
                                       const SourceAnnotation* source, Term* proof_term) {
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
    Clause* cls = add_formula_clause(std::move(lits), pn);
    if (cls) {
        cls->annotation = annot;
        cls->source_annot = source;
        cls->proof_term = proof_term;
        if (produce_unsat_cores_ && source && !source->name().empty()) {
            cls->core_ids.push_back(intern_core_name(source->name()));
        }
    }
    return cls;
}

Clause* DPLLEngine::add_formula_clause(std::vector<Literal> raw_lits, const ProofNode* proof) {
    // Ensure all atoms are registered
    for (Literal l : raw_lits) {
        if (l.get_atom()->index_in_engine < 0) add_atom(l.get_atom());
    }
    // Check for duplicate literals / tautology
    std::vector<Literal> lits;
    lits.reserve(raw_lits.size());
    uint32_t m = ++dedup_mark_ctr_;
    bool taut = false;
    for (Literal l : raw_lits) {
        DPLLAtom* a = l.get_atom();
        uint32_t bit = l.is_negated() ? 2u : 1u;
        if ((a->dedup_mark & ~3u) != (m << 2)) {
            a->dedup_mark = (m << 2) | bit;
            lits.push_back(l);
        } else if ((a->dedup_mark & 3u) != bit) {
            taut = true;
            break;
        }
    }
    if (taut) return nullptr;

    auto c = std::make_unique<Clause>(std::move(lits), stack_level_, false, proof);
    Clause* cls = c.get();
    owned_clauses_.push_back(std::move(c));

    // Initial phase bias (simplified Jeroslow-Wang)
    if (cls->size() > 0) {
        double w = std::ldexp(1.0, -static_cast<int>(std::min<size_t>(cls->size(), 20)));
        for (Literal l : cls->literals()) {
            DPLLAtom* a = l.get_atom();
            if (a->decide_status == 0 && a->activity == 0.0) {
                a->preferred_sign = l.is_negated();
            }
            a->activity += w;
            atom_queue_.increased_activity(a);
        }
    }

    clauses_.push_back(cls);
    if (cls->empty()) {
        handle_unsat_clause(cls);
        return cls;
    }
    if (cls->size() == 1) {
        pending_units_.push_back(cls);
        Literal ulit = cls->literals()[0];
        if (!set_literal_internal(ulit, cls)) {
            if (!conflict_clause_) conflict_clause_ = cls;
        }
        return cls;
    }

    // Ensure watchers are valid AND detect immediately falsified or unit clauses!
    if (cls->size() >= 2) {
        size_t best0 = 0, best1 = 1;
        int lvl0 = -1, lvl1 = -1;
        size_t unassigned_count = 0;
        bool has_true = false;
        size_t best_true = 0;
        int best_true_lvl = INT32_MAX;
        size_t first_un = 0;
        for (size_t i = 0; i < cls->size(); ++i) {
            Literal l = (*cls)[i];
            if (is_true(l)) {
                int lv = l.get_atom()->decide_level;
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
            bool found_un = false;
            for (size_t i = 1; i < cls->size(); ++i) {
                Literal l = (*cls)[i];
                if (is_true(l) || is_undecided(l)) {
                    slot1 = i;
                    found_un = true;
                    break;
                }
                int lv = l.get_atom()->decide_level;
                if (lv > hi_lv) { hi_lv = lv; slot1 = i; }
            }
            (void)found_un;
            if (slot1 != 1) cls->swap_lits(1, slot1);
        } else {
            if (unassigned_count == 0) {
                // Find two highest-level false literals
                for (size_t i = 0; i < cls->size(); ++i) {
                    int lv = (*cls)[i].get_atom()->decide_level;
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
                conflict_clause_ = cls;
                return cls;
            }
            if (unassigned_count == 1) {
                // Put the sole unassigned literal at slot 0 and highest-level false literal at slot 1
                if (first_un != 0) cls->swap_lits(0, first_un);
                size_t hi_idx = 1;
                int hi_lv = -1;
                for (size_t i = 1; i < cls->size(); ++i) {
                    int lv = (*cls)[i].get_atom()->decide_level;
                    if (lv > hi_lv) { hi_lv = lv; hi_idx = i; }
                }
                if (hi_idx != 1) cls->swap_lits(1, hi_idx);
                attach_clause(cls);
                set_literal_internal((*cls)[0], cls);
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
        // Collect unsat assumptions if active (unless analyze_conflict already computed exact transitive set)
        if (!assumptions_.empty() && !unsat_from_assumptions_) {
            std::unordered_set<Literal, LiteralHash> assump_set(assumptions_.begin(), assumptions_.end());
            std::unordered_set<const Clause*> visited;
            std::vector<const Clause*> st{cls};
            unsat_assumptions_.clear();
            std::unordered_set<Literal, LiteralHash> found;
            while (!st.empty()) {
                const Clause* cur = st.back();
                st.pop_back();
                if (!cur || !visited.insert(cur).second) continue;
                const ProofNode* pn = cur->proof();
                if (!pn) {
                    for (Literal l : cur->literals()) {
                        Literal neg = l.negate();
                        if (assump_set.count(neg) && found.insert(neg).second) {
                            unsat_assumptions_.push_back(neg);
                        }
                    }
                    continue;
                }
                if (pn->is_leaf()) {
                    const auto* leaf = static_cast<const LeafNode*>(pn);
                    if (leaf->leaf_kind() == LeafNode::ASSUMPTION) {
                        for (Literal l : leaf->literals()) {
                            if (assump_set.count(l) && found.insert(l).second) {
                                unsat_assumptions_.push_back(l);
                            }
                        }
                    }
                } else {
                    const auto* res = static_cast<const ResolutionNode*>(pn);
                    st.push_back(res->primary());
                    for (const auto& step : res->steps()) st.push_back(step.secondary);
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
                std::unordered_set<const Clause*> vis;
                std::vector<const Clause*> st{unsat_clause_};
                while (!st.empty() && !dep_assump) {
                    const Clause* cur = st.back(); st.pop_back();
                    if (!cur || !vis.insert(cur).second) continue;
                    const ProofNode* pn = cur->proof();
                    if (!pn) continue;
                    if (pn->is_leaf()) {
                        if (static_cast<const LeafNode*>(pn)->leaf_kind() == LeafNode::ASSUMPTION) {
                            dep_assump = true;
                        }
                    } else {
                        const auto* res = static_cast<const ResolutionNode*>(pn);
                        st.push_back(res->primary());
                        for (const auto& step : res->steps()) st.push_back(step.secondary);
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
        for (Clause* u : pending_units_) {
            if (!u->is_deleted() && u->size() == 1) {
                Literal l = (*u)[0];
                if (is_undecided(l)) {
                    if (!set_literal_internal(l, u)) {
                        if (!conflict_clause_) conflict_clause_ = u;
                        break;
                    }
                } else if (is_false(l)) {
                    conflict_clause_ = u;
                    break;
                }
            }
        }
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

void DPLLEngine::pop(uint32_t levels) {
    for (uint32_t k = 0; k < levels; ++k) {
        if (stack_level_ == 0) break;
        clear_assumptions();
        backtrack_all();
        for (ITheory* th : theories_) th->pop();
        --stack_level_;

        // Detach and remove learnt clauses created at popped level (or referencing popped atoms)
        size_t lmark = learnt_marks_.back(); learnt_marks_.pop_back();
        while (learnts_.size() > lmark) {
            detach_clause(learnts_.back());
            learnts_.pop_back();
        }
        size_t cmark = clause_marks_.back(); clause_marks_.pop_back();
        while (clauses_.size() > cmark) {
            detach_clause(clauses_.back());
            clauses_.pop_back();
        }
        size_t pmark = pending_unit_marks_.back(); pending_unit_marks_.pop_back();
        pending_units_.resize(pmark);

        // Also remove any surviving learnt clauses that contain atoms >= amark
        size_t amark = atom_marks_.back(); atom_marks_.pop_back();
        auto has_removed_atom = [amark](Clause* cls) {
            for (Literal l : cls->literals()) {
                if (l.get_atom()->index_in_engine >= static_cast<int32_t>(amark)) return true;
            }
            return false;
        };
        size_t write = 0;
        for (size_t i = 0; i < learnts_.size(); ++i) {
            if (has_removed_atom(learnts_[i])) {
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
            atom_queue_.remove(a);
            a->pos_bin_watchers.clear();
            a->neg_bin_watchers.clear();
            a->pos_watchers.clear();
            a->neg_watchers.clear();
            for (ITheory* th : theories_) th->remove_atom(a);
            a->index_in_engine = -1;
        }

        unsat_ = saved_unsat_flag_.back(); saved_unsat_flag_.pop_back();
        unsat_from_assumptions_ = false;
        unsat_clause_ = saved_unsat_clause_.back(); saved_unsat_clause_.pop_back();
        conflict_clause_ = nullptr;
        // Re-assert level-0 pending units
        for (Clause* u : pending_units_) {
            if (!u->is_deleted() && u->size() == 1 && is_undecided((*u)[0])) {
                set_literal_internal((*u)[0], u);
            }
        }
    }
}

bool DPLLEngine::set_literal_internal(Literal lit, Clause* reason) {
    DPLLAtom* a = lit.get_atom();
    if (a->decide_status != 0) {
        if (a->is_true(lit)) return true;
        // Conflict with existing assignment!
        if (reason) {
            conflict_clause_ = reason;
        } else {
            // Assumption conflict against trail assignment
            std::vector<Literal> cl{lit, lit.negate()};
            conflict_clause_ = make_temp_clause(cl, produce_proofs_ ? make_leaf(LeafNode::TAUTOLOGY, nullptr, cl) : nullptr);
        }
        return false;
    }
    a->decide_status = lit.is_negated() ? -1 : 1;
    a->decide_level = decide_level_;
    a->stack_position = static_cast<int32_t>(trail_.size());
    a->explanation = reason;
    a->preferred_sign = lit.is_negated();
    trail_.push_back(lit);
    ++num_propagations_;
    if (decide_level_ <= base_level_) {
        ++num_solved_atoms_;
    }
    return true;
}

void DPLLEngine::decide(Literal lit) {
    level_limits_.push_back(trail_.size());
    ++decide_level_;
    for (ITheory* th : theories_) th->increased_decide_level(decide_level_);
    ++num_decisions_;
    set_literal_internal(lit, nullptr);
}

void DPLLEngine::backtrack_one_literal() {
    Literal lit = trail_.back();
    trail_.pop_back();
    DPLLAtom* a = lit.get_atom();
    // Notify theories strictly in reverse order of set_literal if it was already pushed
    if (trail_.size() < theory_prop_head_) {
        for (size_t i = theories_.size(); i > 0; --i) {
            theories_[i - 1]->backtrack_literal(lit);
        }
        theory_prop_head_ = trail_.size();
    }
    if (trail_.size() < prop_head_) {
        prop_head_ = trail_.size();
    }
    a->decide_status = 0;
    a->decide_level = -1;
    a->stack_position = -1;
    a->explanation = nullptr;
    atom_queue_.add(a);
}

void DPLLEngine::backtrack_to(int target_level) {
    if (target_level < 0) target_level = 0;
    while (decide_level_ > target_level) {
        size_t limit = level_limits_.back();
        level_limits_.pop_back();
        while (trail_.size() > limit) {
            backtrack_one_literal();
        }
        --decide_level_;
        for (ITheory* th : theories_) th->decreased_decide_level(decide_level_);
    }
    num_solved_atoms_ = std::min<int>(num_solved_atoms_, static_cast<int>(trail_.size()));
    conflict_clause_ = nullptr;
    // Re-assert any global level-0 unit clauses that were backtracked over!
    for (Clause* u : pending_units_) {
        if (!u->is_deleted() && u->size() == 1) {
            Literal ul = (*u)[0];
            if (is_undecided(ul)) {
                set_literal_internal(ul, u);
            } else if (is_false(ul)) {
                conflict_clause_ = u;
                break;
            }
        }
    }
}

void DPLLEngine::backtrack_all() {
    while (!trail_.empty()) {
        backtrack_one_literal();
    }
    level_limits_.clear();
    decide_level_ = 0;
    base_level_ = 0;
    prop_head_ = 0;
    theory_prop_head_ = 0;
    num_solved_atoms_ = 0;
    conflict_clause_ = nullptr;
    for (ITheory* th : theories_) th->backtrack_all();
}

Clause* DPLLEngine::propagate_unit_watches(Literal false_lit) {
    // Fast path: flat binary clause lists (no swapping or compaction)
    const auto& bin_watchers = false_lit.get_atom()->bin_watchers_for_false_lit(false_lit);
    for (const auto& bw : bin_watchers) {
        if (is_true(bw.other)) continue;
        if (is_false(bw.other)) return bw.cls;
        if (!set_literal_internal(bw.other, bw.cls)) {
            return conflict_clause_ ? conflict_clause_ : bw.cls;
        }
    }

    std::vector<Clause*>& watchers = false_lit.get_atom()->watchers_for_false_lit(false_lit);
    size_t i = 0;
    size_t j = 0;
    Clause* conflict = nullptr;
    while (i < watchers.size()) {
        Clause* cls = watchers[i++];
        if (cls->is_deleted()) continue;
        // Make sure watcher1 is the falsified literal
        if (cls->watcher0() == false_lit) {
            cls->swap_lits(0, 1);
        }
        Literal w0 = cls->watcher0();
        if (is_true(w0)) {
            watchers[j++] = cls;
            continue;
        }
        // Look for a replacement literal in [2..size-1]
        bool found_new = false;
        for (size_t k = 2; k < cls->size(); ++k) {
            Literal cand = (*cls)[k];
            if (!is_false(cand)) {
                cls->swap_lits(1, k);
                cand.get_atom()->watchers_for_false_lit(cand).push_back(cls);
                found_new = true;
                break;
            }
        }
        if (found_new) continue;

        // No replacement found: keep watcher
        watchers[j++] = cls;
        if (is_false(w0)) {
            conflict = cls;
            // Copy remaining watchers untouched
            while (i < watchers.size()) watchers[j++] = watchers[i++];
            break;
        } else {
            // Unit propagation!
            if (!set_literal_internal(w0, cls)) {
                conflict = conflict_clause_ ? conflict_clause_ : cls;
                while (i < watchers.size()) watchers[j++] = watchers[i++];
                break;
            }
        }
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
                if (prop.get_atom()->index_in_engine < 0) add_atom(prop.get_atom());
                if (is_true(prop)) continue;
                Clause* unit = th->get_unit_clause(prop);
                if (!unit) continue;
                ++num_theory_props_;
                // Ensure prop is at position 0 of unit clause (if present)
                for (size_t k = 0; k < unit->size(); ++k) {
                    if ((*unit)[k] == prop) {
                        if (k != 0) unit->swap_lits(0, k);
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
    while (true) {
        // 1. Boolean unit propagation
        while (prop_head_ < trail_.size()) {
            Literal lit = trail_[prop_head_++];
            if (Clause* c = propagate_unit_watches(lit.negate())) {
                conflict_clause_ = c;
                return c;
            }
        }
        // 2. Push propagated literals to theories (strictly keeping all theories in lockstep with trail_[0..theory_prop_head_-1]!)
        while (theory_prop_head_ < trail_.size()) {
            Literal lit = trail_[theory_prop_head_];
            for (size_t ti = 0; ti < theories_.size(); ++ti) {
                if (Clause* c = theories_[ti]->set_literal(lit)) {
                    // Roll back the theories that already received `lit` (ti down to 0)
                    for (size_t j = ti + 1; j > 0; --j) {
                        theories_[j - 1]->backtrack_literal(lit);
                    }
                    ++num_theory_conflicts_;
                    conflict_clause_ = c;
                    return c;
                }
            }
            ++theory_prop_head_;
            // Pull theory propagations eagerly
            size_t before = trail_.size();
            if (Clause* c = query_theories_for_propagations()) {
                conflict_clause_ = c;
                return c;
            }
            if (trail_.size() > before) break; // back to BCP!
        }
        if (prop_head_ < trail_.size()) continue;
        // 3. Drain remaining theory propagations
        size_t before = trail_.size();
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
    if (a->activity > ACTIVITY_LIMIT) {
        rescale_atom_activities();
    }
    atom_queue_.increased_activity(a);
}

void DPLLEngine::bump_clause_activity(Clause* cls) {
    if (!cls->is_learnt()) return;
    cls->activity += cls_inc_;
    if (cls->activity > ACTIVITY_LIMIT) {
        rescale_clause_activities();
    }
}

void DPLLEngine::decay_activities() {
    atom_inc_ *= ATOM_ACTIVITY_FACTOR;
    cls_inc_ *= CLS_ACTIVITY_FACTOR;
    if (atom_inc_ > ACTIVITY_LIMIT) rescale_atom_activities();
    if (cls_inc_ > ACTIVITY_LIMIT) rescale_clause_activities();
}

void DPLLEngine::rescale_atom_activities() {
    double inv = 1.0 / ACTIVITY_LIMIT;
    for (DPLLAtom* a : atoms_) a->activity *= inv;
    atom_inc_ *= inv;
}

void DPLLEngine::rescale_clause_activities() {
    double inv = 1.0 / ACTIVITY_LIMIT;
    for (Clause* c : learnts_) c->activity *= inv;
    cls_inc_ *= inv;
}

Clause* DPLLEngine::analyze_conflict(Clause* conflict, int& out_bt_level) {
    for (ITheory* th : theories_) th->backtrack_start();
    ++num_conflicts_;

    // Handle conflict at level 0
    if (decide_level_ == 0) {
        out_bt_level = -1;
        // Resolve remaining level-0 units for complete proof DAG and/or sparse unsat-core tracking
        if (produce_proofs_ || produce_unsat_cores_) {
            std::vector<ResolutionStep> steps;
            std::vector<uint32_t> core_acc;
            if (produce_unsat_cores_) merge_core_ids(core_acc, conflict->core_ids);
            uint32_t m = ++mark_ctr_;
            for (Literal l : conflict->literals()) {
                DPLLAtom* a = l.get_atom();
                if (a->mark != m && a->explanation) {
                    a->mark = m;
                }
            }
            // Walk trail backwards to resolve out level-0 unit clauses in strict topological order
            for (size_t i = trail_.size(); i > 0; --i) {
                Literal tlit = trail_[i - 1];
                DPLLAtom* a = tlit.get_atom();
                if (a->mark == m && a->explanation) {
                    if (produce_proofs_) steps.push_back({tlit, a->explanation});
                    if (produce_unsat_cores_) merge_core_ids(core_acc, a->explanation->core_ids);
                    for (Literal rl : a->explanation->literals()) {
                        DPLLAtom* ra = rl.get_atom();
                        if (ra != a && ra->mark != m && ra->explanation) {
                            ra->mark = m;
                        }
                    }
                }
            }
            if (produce_proofs_ && !steps.empty()) {
                Clause* emp = make_temp_clause({}, make_resolution(conflict, std::move(steps)));
                emp->core_ids = std::move(core_acc);
                return emp;
            }
            if (produce_unsat_cores_ && !produce_proofs_) {
                Clause* emp = make_temp_clause({});
                emp->core_ids = std::move(core_acc);
                return emp;
            }
        }
        return conflict;
    }

    // Standard 1-UIP conflict analysis!
    uint32_t m = ++mark_ctr_;
    std::vector<Literal> learnt;
    learnt.push_back(Literal()); // slot 0 reserved for asserting literal (negation of UIP)
    std::vector<ResolutionStep> steps;
    std::vector<uint32_t> core_acc;
    if (produce_unsat_cores_) merge_core_ids(core_acc, conflict->core_ids);

    int counter = 0;
    Clause* current = conflict;
    Literal pivot;
    int max_level = decide_level_;

    // Handle conflict that happened completely below decide_level_ (e.g. theory conflict after backtrack or assumptions)
    int highest = 0;
    for (Literal l : conflict->literals()) {
        if (l.get_atom()->decide_level > highest) highest = l.get_atom()->decide_level;
    }
    if (highest < decide_level_) {
        max_level = highest;
        if (max_level == 0) {
            out_bt_level = -1;
            // Walk level-0 trail for proof and/or sparse unsat-core tracking
            if (produce_proofs_ || produce_unsat_cores_) {
                uint32_t m0 = ++mark_ctr_;
                for (Literal l : conflict->literals()) {
                    if (l.get_atom()->explanation) l.get_atom()->mark = m0;
                }
                for (size_t i = trail_.size(); i > 0; --i) {
                    Literal tlit = trail_[i - 1];
                    DPLLAtom* a = tlit.get_atom();
                    if (a->mark == m0 && a->explanation) {
                        if (produce_proofs_) steps.push_back({tlit, a->explanation});
                        if (produce_unsat_cores_) merge_core_ids(core_acc, a->explanation->core_ids);
                        for (Literal rl : a->explanation->literals()) {
                            if (rl.get_atom() != a && rl.get_atom()->explanation) {
                                rl.get_atom()->mark = m0;
                            }
                        }
                    }
                }
                if (produce_proofs_ && !steps.empty()) {
                    Clause* emp = make_temp_clause({}, make_resolution(conflict, std::move(steps)));
                    emp->core_ids = std::move(core_acc);
                    return emp;
                }
                if (produce_unsat_cores_ && !produce_proofs_) {
                    Clause* emp = make_temp_clause({});
                    emp->core_ids = std::move(core_acc);
                    return emp;
                }
            }
            return conflict;
        }
    }

    // Track level-0 literals to resolve out cleanly for proof generation
    std::vector<DPLLAtom*> level0_atoms;

    int trail_idx = static_cast<int>(trail_.size()) - 1;
    while (true) {
        if (current) {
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
                int lv = a->decide_level;
                if (lv == 0) {
                    if ((produce_proofs_ || produce_unsat_cores_) && a->explanation) {
                        level0_atoms.push_back(a);
                    }
                } else if (lv == max_level) {
                    ++counter;
                } else {
                    learnt.push_back(l);
                }
            }
        }

        // Advance backward on trail to next marked atom at max_level
        while (trail_idx >= 0) {
            DPLLAtom* a = trail_[trail_idx].get_atom();
            if (a->mark == m && a->decide_level == max_level) break;
            --trail_idx;
        }
        if (trail_idx < 0) {
            // Shouldn't happen unless conflict had no literals at max_level
            break;
        }
        pivot = trail_[trail_idx];
        DPLLAtom* pa = pivot.get_atom();
        --counter;
        if (counter <= 0) {
            learnt[0] = pivot.negate();
            break;
        }
        current = pa->explanation;
        if (!current) {
            learnt[0] = pivot.negate();
            break;
        }
        if (produce_proofs_) {
            steps.push_back({pivot, current});
        }
        if (produce_unsat_cores_) {
            merge_core_ids(core_acc, current->core_ids);
        }
        --trail_idx;
    }

    // Note: if conflict involved only assumptions (levels 1..base_level_), check if unsat under assumptions
    if (max_level <= base_level_) {
        unsat_from_assumptions_ = true;
        unsat_assumptions_.clear();
        if (!assumptions_.empty()) {
            std::unordered_set<Literal, LiteralHash> aset(assumptions_.begin(), assumptions_.end());
            std::unordered_set<Literal, LiteralHash> seen_ua;
            uint32_t m_ua = ++mark_ctr_;
            for (Literal l : learnt) {
                if (!l.is_null() && l.get_atom()->decide_level > 0 && l.get_atom()->decide_level <= base_level_) {
                    l.get_atom()->mark = m_ua;
                }
            }
            for (size_t i = trail_.size(); i > 0; --i) {
                Literal tlit = trail_[i - 1];
                DPLLAtom* ta = tlit.get_atom();
                if (ta->mark == m_ua && ta->decide_level > 0 && ta->decide_level <= base_level_) {
                    if (ta->explanation) {
                        for (Literal rl : ta->explanation->literals()) {
                            DPLLAtom* ra = rl.get_atom();
                            if (ra != ta && ra->decide_level > 0 && ra->decide_level <= base_level_) {
                                ra->mark = m_ua;
                            }
                        }
                    } else if (aset.count(tlit) && seen_ua.insert(tlit).second) {
                        unsat_assumptions_.push_back(tlit);
                    }
                }
            }
        }
        // Resolve out remaining decision literals at levels 1..base_level_ if we want unsat_clause_
        if (produce_proofs_ || produce_unsat_cores_) {
            // Collect all remaining literals in `learnt` as targets so propagated literals
            // at levels 1..base_level_ (e.g. assumption bridges) are resolved down to true
            // assumption leaves (explanation == nullptr) rather than being mis-tagged as assumptions.
            for (Literal l : learnt) {
                DPLLAtom* la = l.get_atom();
                if (la->mark != m) la->mark = m;
            }
            std::vector<Literal> true_assumps;
            for (size_t i = trail_.size(); i > 0; --i) {
                Literal tlit = trail_[i - 1];
                DPLLAtom* a = tlit.get_atom();
                if (a->mark != m) continue;
                if (a->explanation) {
                    if (produce_proofs_) steps.push_back({tlit, a->explanation});
                    if (produce_unsat_cores_) merge_core_ids(core_acc, a->explanation->core_ids);
                    for (Literal rl : a->explanation->literals()) {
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
                    Clause* ac = make_temp_clause({pos}, make_leaf(LeafNode::ASSUMPTION, nullptr, {pos}));
                    steps.push_back({pos, ac});
                }
                Clause* empty = make_temp_clause({}, make_resolution(conflict, std::move(steps)));
                empty->core_ids = std::move(core_acc);
                out_bt_level = -1;
                return empty;
            }
            Clause* empty = make_temp_clause({});
            empty->core_ids = std::move(core_acc);
            out_bt_level = -1;
            return empty;
        }
        out_bt_level = -1;
        return make_temp_clause({});
    }

    // Resolve level-0 literals out of proof DAG and/or sparse unsat-core tracking
    if ((produce_proofs_ || produce_unsat_cores_) && !level0_atoms.empty()) {
        for (size_t i = trail_.size(); i > 0; --i) {
            Literal tlit = trail_[i - 1];
            DPLLAtom* a = tlit.get_atom();
            if (a->mark == m && a->decide_level == 0 && a->explanation) {
                if (produce_proofs_) steps.push_back({tlit, a->explanation});
                if (produce_unsat_cores_) merge_core_ids(core_acc, a->explanation->core_ids);
                for (Literal rl : a->explanation->literals()) {
                    DPLLAtom* ra = rl.get_atom();
                    if (ra != a && ra->mark != m && ra->decide_level == 0 && ra->explanation) {
                        ra->mark = m;
                    }
                }
            }
        }
    }

    // Iterative learnt-clause literal minimization (Sörensson–Biere) when proof DAG is disabled.
    // Explicit DFS stack avoids stack overflow on deep BMC implication chains (e.g. cpachecker-bmc).
    if (!produce_proofs_ && learnt.size() > 2 && max_level > base_level_) {
        std::vector<uint32_t> extra_core_ids;
        std::vector<DPLLAtom*> extra_l0_atoms;
        std::unordered_map<DPLLAtom*, int8_t> min_state; // 1 = redundant, -1 = kept, 2 = active
        struct MinFrame {
            DPLLAtom* atom;
            size_t next_idx;
            std::vector<DPLLAtom*> local_l0;
        };
        std::vector<MinFrame> dfs;
        auto is_redundant = [&](DPLLAtom* root) -> bool {
            if (auto it = min_state.find(root); it != min_state.end()) return it->second == 1;
            if (!root->explanation || root->decide_level == 0) {
                min_state[root] = -1;
                return false;
            }
            dfs.clear();
            min_state[root] = 2;
            dfs.push_back({root, 0, {}});
            auto fail_stack = [&]() {
                for (const auto& f : dfs) min_state[f.atom] = -1;
                dfs.clear();
            };
            while (!dfs.empty()) {
                MinFrame& cur = dfs.back();
                Clause* reason = cur.atom->explanation;
                const auto& rlits = reason->literals();
                if (cur.next_idx >= rlits.size()) {
                    min_state[cur.atom] = 1;
                    if (produce_unsat_cores_) {
                        merge_core_ids(extra_core_ids, reason->core_ids);
                        extra_l0_atoms.insert(extra_l0_atoms.end(), cur.local_l0.begin(), cur.local_l0.end());
                    }
                    dfs.pop_back();
                    continue;
                }
                DPLLAtom* ra = rlits[cur.next_idx++].get_atom();
                if (ra == cur.atom) continue;
                if (ra->decide_level == 0) {
                    if (produce_unsat_cores_ && ra->explanation && ra->mark != m) {
                        cur.local_l0.push_back(ra);
                    }
                    continue;
                }
                if (ra->mark == m) continue;
                if (auto it = min_state.find(ra); it != min_state.end()) {
                    if (it->second == 1) continue;
                    // Either proven non-redundant (-1) or unexpected cycle (2).
                    fail_stack();
                    return false;
                }
                if (!ra->explanation) {
                    min_state[ra] = -1;
                    fail_stack();
                    return false;
                }
                min_state[ra] = 2;
                dfs.push_back({ra, 0, {}});
            }
            return true;
        };
        size_t write = 1;
        for (size_t i = 1; i < learnt.size(); ++i) {
            DPLLAtom* la = learnt[i].get_atom();
            bool drop = false;
            if (la->explanation && la->decide_level > 0) {
                drop = is_redundant(la);
            }
            if (!drop) learnt[write++] = learnt[i];
        }
        if (write < learnt.size()) {
            learnt.resize(write);
            if (produce_unsat_cores_) {
                merge_core_ids(core_acc, extra_core_ids);
                if (!extra_l0_atoms.empty()) {
                    uint32_t m_l0 = ++mark_ctr_;
                    for (DPLLAtom* la0 : extra_l0_atoms) {
                        if (la0->explanation) la0->mark = m_l0;
                    }
                    for (size_t i = trail_.size(); i > 0; --i) {
                        DPLLAtom* a = trail_[i - 1].get_atom();
                        if (a->mark == m_l0 && a->decide_level == 0 && a->explanation) {
                            merge_core_ids(core_acc, a->explanation->core_ids);
                            for (Literal rl : a->explanation->literals()) {
                                DPLLAtom* ra = rl.get_atom();
                                if (ra != a && ra->mark != m_l0 && ra->decide_level == 0 && ra->explanation) {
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
    if (learnt.size() >= 2) {
        size_t best_idx = 1;
        int best_lv = learnt[1].get_atom()->decide_level;
        for (size_t i = 2; i < learnt.size(); ++i) {
            int lv = learnt[i].get_atom()->decide_level;
            if (lv > best_lv) {
                best_lv = lv;
                best_idx = i;
            }
        }
        if (best_idx != 1) std::swap(learnt[1], learnt[best_idx]);
        if (best_lv > base_level_) out_bt_level = best_lv;
        // Note: if best_lv <= base_level_, backtracking to base_level_ preserves assumptions and asserts learnt[0]!
    }

    // Compute LBD
    uint32_t lbd = 0;
    {
        std::unordered_set<int> levels;
        for (Literal l : learnt) levels.insert(l.get_atom()->decide_level);
        lbd = static_cast<uint32_t>(levels.size());
    }

    const ProofNode* pn = nullptr;
    if (produce_proofs_) {
        pn = steps.empty() ? conflict->proof() : make_resolution(conflict, std::move(steps));
    }

    auto c = std::make_unique<Clause>(std::move(learnt), stack_level_, true, pn);
    c->lbd = lbd;
    c->activity = cls_inc_;
    if (produce_unsat_cores_) c->core_ids = std::move(core_acc);
    Clause* res = c.get();
    owned_clauses_.push_back(std::move(c));

    // Only attach non-unit learnt clauses (unit clauses handled at backtrack level)
    if (res->size() >= 2) {
        learnts_.push_back(res);
        attach_clause(res);
    } else if (res->size() == 1 && out_bt_level == 0) {
        clauses_.push_back(res);
        pending_units_.push_back(res);
    } else if (res->size() == 1) {
        learnts_.push_back(res); // keep alive for explanation pointer
    }

    decay_activities();
    return res;
}

void DPLLEngine::reduce_learnts() {
    if (learnts_.size() <= max_learnts_) return;
    // Mark active reason clauses so we never detach/delete them
    uint32_t m = ++mark_ctr_;
    for (Literal l : trail_) {
        if (l.get_atom()->explanation) {
            l.get_atom()->explanation->set_kept(true);
            (void)m;
        }
    }
    // Sort removable learnts by (LBD desc, activity asc)
    std::vector<Clause*> keep;
    std::vector<Clause*> candidates;
    keep.reserve(learnts_.size());
    for (Clause* c : learnts_) {
        if (c->is_deleted()) continue;
        if (c->size() <= 2 || c->lbd <= 2 || c->is_kept() || c->stack_level() < stack_level_) {
            keep.push_back(c);
        } else if (c->used_times > 0) {
            --c->used_times;
            keep.push_back(c);
        } else {
            candidates.push_back(c);
        }
    }
    for (Literal l : trail_) {
        if (l.get_atom()->explanation) l.get_atom()->explanation->set_kept(false);
    }
    std::stable_sort(candidates.begin(), candidates.end(), [](const Clause* a, const Clause* b) {
        return a->activity < b->activity;
    });
    size_t to_remove = candidates.size() / 2;
    for (size_t i = 0; i < candidates.size(); ++i) {
        if (i < to_remove) {
            detach_clause(candidates[i]);
        } else {
            keep.push_back(candidates[i]);
        }
    }
    learnts_ = std::move(keep);
    max_learnts_ = static_cast<uint64_t>(std::max<size_t>(2000, learnts_.size() * 3 / 2));
}

void DPLLEngine::partial_restart() {
    // Partial restart: retain the decision prefix whose decision
    // atoms still outrank the highest-activity undecided variable in atom_queue_.
    if (decide_level_ <= base_level_) return;
    DPLLAtom* top = nullptr;
    while (!atom_queue_.empty()) {
        DPLLAtom* cand = atom_queue_.peek();
        if (cand->index_in_engine >= 0 && cand->is_undecided()) {
            top = cand;
            break;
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
            Clause* reason = a->explanation;
            if (produce_proofs_ || produce_unsat_cores_) {
                std::vector<ResolutionStep> steps;
                std::vector<uint32_t> core_acc;
                Clause* ac = produce_proofs_
                    ? make_temp_clause({assump}, make_leaf(LeafNode::ASSUMPTION, nullptr, {assump}))
                    : nullptr;
                if (reason) {
                    if (produce_proofs_) steps.push_back({assump.negate(), reason});
                    if (produce_unsat_cores_) merge_core_ids(core_acc, reason->core_ids);
                }
                // Walk all trail explanations (including level > 0 propagations from earlier assumptions)
                uint32_t m = ++mark_ctr_;
                if (reason) {
                    for (Literal rl : reason->literals()) {
                        if (rl.get_atom() != a) {
                            rl.get_atom()->mark = m;
                        }
                    }
                }
                for (size_t i = trail_.size(); i > 0; --i) {
                    Literal tlit = trail_[i - 1];
                    DPLLAtom* ta = tlit.get_atom();
                    if (ta->mark != m) continue;
                    if (ta->explanation) {
                        if (produce_proofs_) steps.push_back({tlit, ta->explanation});
                        if (produce_unsat_cores_) merge_core_ids(core_acc, ta->explanation->core_ids);
                        for (Literal rl : ta->explanation->literals()) {
                            if (rl.get_atom() != ta) {
                                rl.get_atom()->mark = m;
                            }
                        }
                    } else if (produce_proofs_ && ta->decide_level > 0) {
                        Clause* ac2 = make_temp_clause({tlit}, make_leaf(LeafNode::ASSUMPTION, nullptr, {tlit}));
                        steps.push_back({tlit, ac2});
                    }
                }
                unsat_clause_ = produce_proofs_
                    ? make_temp_clause({}, make_resolution(ac, std::move(steps)))
                    : make_temp_clause({});
                if (produce_unsat_cores_) unsat_clause_->core_ids = std::move(core_acc);
            } else {
                unsat_clause_ = make_temp_clause({});
            }
            unsat_ = true;
            unsat_from_assumptions_ = true;
            unsat_assumptions_.clear();
            {
                std::unordered_set<Literal, LiteralHash> aset(assumptions_.begin(), assumptions_.end());
                std::unordered_set<Literal, LiteralHash> seen_ua;
                if (reason) {
                    uint32_t m_ua = ++mark_ctr_;
                    for (Literal rl : reason->literals()) {
                        DPLLAtom* ra = rl.get_atom();
                        if (ra != a && ra->decide_level > 0) ra->mark = m_ua;
                    }
                    for (size_t i = trail_.size(); i > 0; --i) {
                        Literal tlit = trail_[i - 1];
                        DPLLAtom* ta = tlit.get_atom();
                        if (ta->mark == m_ua && ta->decide_level > 0) {
                            if (ta->explanation) {
                                for (Literal rl : ta->explanation->literals()) {
                                    DPLLAtom* ra = rl.get_atom();
                                    if (ra != ta && ra->decide_level > 0) ra->mark = m_ua;
                                }
                            } else if (aset.count(tlit) && seen_ua.insert(tlit).second) {
                                unsat_assumptions_.push_back(tlit);
                            }
                        }
                    }
                } else if (a->decide_level > 0 && aset.count(assump.negate()) &&
                           seen_ua.insert(assump.negate()).second) {
                    unsat_assumptions_.push_back(assump.negate());
                }
                if (seen_ua.insert(assump).second) unsat_assumptions_.push_back(assump);
            }
            return false;
        }
        level_limits_.push_back(trail_.size());
        ++decide_level_;
        base_level_ = decide_level_;
        for (ITheory* th : theories_) th->increased_decide_level(decide_level_);
        set_literal_internal(assump, nullptr);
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
            if (sugg.get_atom()->index_in_engine < 0) add_atom(sugg.get_atom());
            if (is_undecided(sugg)) return sugg;
        }
    }
    while (!atom_queue_.empty()) {
        DPLLAtom* a = atom_queue_.pop();
        if (a->index_in_engine >= 0 && a->is_undecided()) {
            return Literal(a, a->preferred_sign);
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
    for (Clause* u : pending_units_) {
        if (!u->is_deleted() && u->size() == 1) {
            Literal l = (*u)[0];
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
    }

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
    Clause* pending_conflict = nullptr;
    while (true) {
        ++resource_used_;
        if (is_termination_requested()) {
            bool cancelled = stop_requested_ || (term_req_ && term_req_->is_cancelled());
            completeness_ = cancelled ? INCOMPLETE_CANCELLED : INCOMPLETE_TIMEOUT;
            for (ITheory* th : theories_) th->end_check();
            return true;
        }

        Clause* conflict = pending_conflict;
        pending_conflict = nullptr;
        if (!conflict && conflict_clause_) {
            conflict = conflict_clause_;
            conflict_clause_ = nullptr;
        }
        if (!conflict) conflict = propagate_all();
        if (!conflict) {
            bool run_ckpt = (check_type_ == CHECK_FULL) ||
                            (check_type_ == CHECK_PROPAGATION && decide_level_ <= base_level_);
            if (run_ckpt) {
                conflict = check_theories_checkpoint();
                if (!conflict && conflict_clause_) {
                    conflict = conflict_clause_;
                    conflict_clause_ = nullptr;
                }
            }
        }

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
                Literal asserting = (*learnt)[0];
                if (is_undecided(asserting)) {
                    set_literal_internal(asserting, learnt);
                } else if (is_false(asserting)) {
                    pending_conflict = learnt;
                }
            }
            if (!pending_conflict && bt_conflict) {
                pending_conflict = bt_conflict;
            }
            // Restart policy (never restart while pending_conflict is active at bt,
            // since backtracking below bt turns its false literals back to undecided!)
            if (!pending_conflict && num_conflicts_ >= next_restart_) {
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
        Literal dec = pick_branch_literal();
        if (!dec.is_null()) {
            decide(dec);
            continue;
        }

        // All Boolean atoms assigned — final theory check!
        size_t trail_before = trail_.size();
        size_t atoms_before = atoms_.size();
        Clause* final_conflict = check_theories_final();
        if (!final_conflict && conflict_clause_) {
            final_conflict = conflict_clause_;
            conflict_clause_ = nullptr;
        }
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
                Literal asserting = (*learnt)[0];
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

        // Satisfiable (or incomplete)!
        int comp = COMPLETE;
        for (ITheory* th : theories_) {
            int tc = th->check_completeness();
            if (tc != COMPLETE) comp = tc;
        }
        if (completeness_ == COMPLETE) completeness_ = comp;
        for (ITheory* th : theories_) th->end_check();
        return true;
    }
}

} // namespace helix

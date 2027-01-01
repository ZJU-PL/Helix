#include "dpll/dpll_engine.hpp"

#include "logic/smtlib_constants.hpp"
#include "logic/term_utils.hpp"

#include <algorithm>
#include <cstdint>
#include <unordered_map>
#include <unordered_set>
#include <vector>

namespace helix {

namespace {

// Compact bitset of assumption indices supporting arbitrary assumption counts.
struct AntSet {
    std::vector<uint64_t> words;

    explicit AntSet(size_t num_words = 0) : words(num_words, 0ULL) {}

    void set(uint32_t idx) {
        const size_t w = idx >> 6;
        if (w >= words.size()) words.resize(w + 1, 0ULL);
        words[w] |= (1ULL << (idx & 63u));
    }

    void union_with(const AntSet& other) {
        if (other.words.size() > words.size()) words.resize(other.words.size(), 0ULL);
        for (size_t i = 0; i < other.words.size(); ++i) {
            words[i] |= other.words[i];
        }
    }

    void set_all(size_t n) {
        words.assign((n + 63u) >> 6, ~0ULL);
        if ((n & 63u) != 0 && !words.empty()) {
            words.back() = (1ULL << (n & 63u)) - 1ULL;
        }
    }

    std::vector<uint32_t> to_indices() const {
        std::vector<uint32_t> out;
        for (size_t w = 0; w < words.size(); ++w) {
            uint64_t x = words[w];
            while (x) {
                uint32_t bit = static_cast<uint32_t>(__builtin_ctzll(x));
                out.push_back(static_cast<uint32_t>((w << 6) + bit));
                x &= (x - 1ULL);
            }
        }
        return out;
    }
};

// Check if `fn` is a datatype tester matching 0-ary constructor `ctor_fn`.
bool is_tester_for_zero_ary_ctor(FunctionSymbol* tester_fn, Term* ref_val) {
    if (!tester_fn || !tester_fn->is_tester() || !ref_val || !ref_val->is_application()) {
        return false;
    }
    auto* rapp = ref_val->as_app();
    if (rapp->num_params() != 0 || !rapp->function()->is_constructor()) return false;
    const std::string_view cname = rapp->function()->name();
    if (!tester_fn->indices().empty()) {
        return tester_fn->indices()[0] == cname;
    }
    const std::string_view tname = tester_fn->name();
    return tname.size() > 3 && tname.starts_with("is-") && tname.substr(3) == cname;
}

} // namespace

DPLLEngine::ConsequenceStatus DPLLEngine::run_consequences(
    std::vector<ConsequenceCandidate>& candidates,
    const ConsequenceCallbacks& callbacks,
    std::vector<FixedConsequence>& out_fixed,
    uint32_t chunk_size) {

    out_fixed.clear();
    if (candidates.empty()) return ConsequenceStatus::Done;
    if (unsat_) return ConsequenceStatus::Unknown;
    if (chunk_size == 0) chunk_size = 100;

    // Temporarily suspend user preference literals so they never override consequence refutations.
    std::vector<Literal> saved_prefs;
    saved_prefs.swap(preferred_lits_);
    const size_t saved_pref_head = pref_head_;
    std::vector<size_t> saved_pref_marks;
    saved_pref_marks.swap(pref_head_marks_);
    pref_head_ = 0;
    struct RestorePrefs {
        std::vector<Literal>& dst_lits;
        size_t& dst_head;
        std::vector<size_t>& dst_marks;
        std::vector<Literal>& src_lits;
        size_t src_head;
        std::vector<size_t>& src_marks;
        ~RestorePrefs() {
            dst_lits.swap(src_lits);
            dst_head = src_head;
            dst_marks.swap(src_marks);
        }
    } pref_guard{preferred_lits_, pref_head_, pref_head_marks_, saved_prefs, saved_pref_head, saved_pref_marks};

    const size_t num_assumps = assumptions_.size();
    const size_t num_ant_words = (num_assumps + 63u) >> 6;

    // Map assumption literal -> index in assumptions_.
    std::unordered_map<uintptr_t, uint32_t> assump_lit_to_idx;
    assump_lit_to_idx.reserve(num_assumps * 2 + 1);
    for (uint32_t i = 0; i < num_assumps; ++i) {
        assump_lit_to_idx.emplace(assumptions_[i].raw(), i);
    }

    // Active candidate indices & lookup maps.
    std::vector<uint8_t> active(candidates.size(), 1u);
    size_t num_active = candidates.size();
    std::unordered_map<Term*, size_t> var_to_cand;
    std::unordered_map<DPLLAtom*, size_t> bool_atom_to_cand;
    std::unordered_map<DPLLAtom*, size_t> diseq_atom_to_cand;
    var_to_cand.reserve(candidates.size() * 2 + 1);

    for (size_t i = 0; i < candidates.size(); ++i) {
        auto& c = candidates[i];
        var_to_cand[c.canon_var] = i;
        if (c.is_bool && !c.bool_lit.is_null()) {
            bool_atom_to_cand[c.bool_lit.get_atom()] = i;
            if (!c.diseq_lit.is_null()) {
                diseq_atom_to_cand[c.diseq_lit.get_atom()] = i;
            }
        }
    }

    auto deactivate = [&](size_t idx) {
        if (active[idx]) {
            active[idx] = 0u;
            --num_active;
        }
    };

    // Memoized antecedents for atoms currently assigned at decide_level <= base_level_.
    std::unordered_map<DPLLAtom*, AntSet> antecedents;
    std::unordered_set<DPLLAtom*> visiting;

    auto compute_ant = [&](auto&& self, DPLLAtom* atom) -> const AntSet& {
        if (auto it = antecedents.find(atom); it != antecedents.end()) {
            return it->second;
        }
        AntSet res(num_ant_words);
        if (!atom || atom->decide_level <= 0) {
            return antecedents.emplace(atom, std::move(res)).first->second;
        }
        // Check if this trail assignment is an assumption decision.
        Literal tlit = (atom->decide_status > 0) ? atom->get_pos_lit() : atom->get_neg_lit();
        if (auto ait = assump_lit_to_idx.find(tlit.raw()); ait != assump_lit_to_idx.end() &&
            !has_explanation(atom)) {
            res.set(ait->second);
            return antecedents.emplace(atom, std::move(res)).first->second;
        }
        if (!visiting.insert(atom).second) {
            res.set_all(num_assumps);
            return antecedents.emplace(atom, std::move(res)).first->second;
        }
        Clause* exp = resolve_explanation(atom);
        if (!exp) {
            // Assumption decision or missing reason: check assumption map first, else conservative all.
            if (auto ait = assump_lit_to_idx.find(tlit.raw()); ait != assump_lit_to_idx.end()) {
                res.set(ait->second);
            } else {
                res.set_all(num_assumps);
            }
        } else {
            for (Literal rl : exp->literals()) {
                DPLLAtom* ra = rl.get_atom();
                if (ra == atom) continue;
                if (ra->decide_level <= 0) continue;
                res.union_with(self(self, ra));
            }
        }
        visiting.erase(atom);
        return antecedents.emplace(atom, std::move(res)).first->second;
    };

    auto emit_fixed = [&](size_t idx, const AntSet& ant) {
        if (!active[idx]) return;
        const auto& c = candidates[idx];
        out_fixed.push_back(FixedConsequence{
            c.orig_var, c.ref_val, c.is_bool, ant.to_indices()
        });
        deactivate(idx);
    };

    // Extract fixed consequences from trail_[start_idx .. trail_.size()] at decide_level_ == base_level_.
    auto extract_fixed_consequences = [&](size_t& start_idx) {
        if (decide_level_ > base_level_) {
            backtrack_to(base_level_);
            for (ITheory* th : theories_) th->backtrack_complete();
        }
        const size_t sz = trail_.size();
        for (size_t i = start_idx; i < sz; ++i) {
            const Literal lit = trail_[i];
            DPLLAtom* atom = lit.get_atom();
            if (!atom || atom->decide_level > base_level_) continue;

            // Compute & memoize antecedents in trail order.
            const AntSet& ant = compute_ant(compute_ant, atom);

            // 1. Direct Bool candidate match.
            if (auto it = bool_atom_to_cand.find(atom); it != bool_atom_to_cand.end()) {
                const size_t cid = it->second;
                if (active[cid] && lit == candidates[cid].diseq_lit.negate()) {
                    emit_fixed(cid, ant);
                    continue;
                }
            }

            // 2. Direct internalized diseq_lit match (~diseq_lit means var == ref_val!).
            if (auto it = diseq_atom_to_cand.find(atom); it != diseq_atom_to_cand.end()) {
                const size_t cid = it->second;
                if (active[cid] && lit == candidates[cid].diseq_lit.negate()) {
                    emit_fixed(cid, ant);
                    continue;
                }
            }

            // 3. Structural equality `(= var val)` or 0-ary DT recognizer `(is-C var)` on trail.
            if (!lit.is_negated() && num_active > 0) {
                Term* raw_f = atom->get_smt_formula(smt_theory_);
                Term* f = raw_f ? strip_annotations(raw_f) : nullptr;
                if (f && f->is_application()) {
                    auto* app = f->as_app();
                    std::string_view fn = app->function()->name();
                    if (fn == smtlib::EQUALS && app->num_params() == 2) {
                        Term* e0 = strip_annotations(app->param(0));
                        Term* e1 = strip_annotations(app->param(1));
                        auto same_val = [&](Term* a, Term* b) {
                            return a == b || (callbacks.values_equal && callbacks.values_equal(a, b));
                        };
                        if (auto it = var_to_cand.find(e0); it != var_to_cand.end()) {
                            const size_t cid = it->second;
                            if (active[cid] && !candidates[cid].is_bool && same_val(candidates[cid].ref_val, e1)) {
                                emit_fixed(cid, ant);
                                continue;
                            }
                        }
                        if (auto it = var_to_cand.find(e1); it != var_to_cand.end()) {
                            const size_t cid = it->second;
                            if (active[cid] && !candidates[cid].is_bool && same_val(candidates[cid].ref_val, e0)) {
                                emit_fixed(cid, ant);
                                continue;
                            }
                        }
                    } else if (app->function()->is_tester() && app->num_params() == 1) {
                        Term* arg = strip_annotations(app->param(0));
                        if (auto it = var_to_cand.find(arg); it != var_to_cand.end()) {
                            const size_t cid = it->second;
                            if (active[cid] && !candidates[cid].is_bool &&
                                is_tester_for_zero_ary_ctor(app->function(), candidates[cid].ref_val)) {
                                emit_fixed(cid, ant);
                                continue;
                            }
                        }
                    }
                }
            }
        }
        start_idx = sz;
    };

    // Extract equalities congruent in CC at base_level_ + add short-circuit clause (Z3 extract_fixed_eqs).
    auto extract_fixed_eqs = [&]() {
        if (!callbacks.cc_check_and_explain_eq || num_active == 0) return;
        std::vector<Literal> reasons;
        for (size_t i = 0; i < candidates.size(); ++i) {
            if (!active[i] || candidates[i].is_bool) continue;
            reasons.clear();
            if (!callbacks.cc_check_and_explain_eq(candidates[i].canon_var, candidates[i].ref_val, reasons)) {
                continue;
            }
            bool all_at_base = true;
            AntSet ant(num_ant_words);
            for (Literal rl : reasons) {
                DPLLAtom* ra = rl.get_atom();
                if (!ra || !is_true(rl) || ra->decide_level > base_level_) {
                    all_at_base = false;
                    break;
                }
                if (ra->decide_level > 0) {
                    ant.union_with(compute_ant(compute_ant, ra));
                }
            }
            if (!all_at_base) continue;

            // Add short-circuit learnt clause `(~r_1 \/ ... \/ ~r_m \/ ~diseq_lit)` when safe.
            if (!produce_proofs_ && !candidates[i].diseq_lit.is_null() &&
                is_undecided(candidates[i].diseq_lit)) {
                std::vector<Literal> sc;
                sc.reserve(reasons.size() + 1);
                sc.push_back(candidates[i].diseq_lit.negate());
                for (Literal rl : reasons) {
                    if (rl.get_atom()->decide_level > 0) {
                        sc.push_back(rl.negate());
                    }
                }
                Clause* cls = alloc_clause(sc, stack_level_, true, nullptr);
                if (cls->size() >= 2) {
                    learnts_.push_back(cls);
                    attach_clause(cls);
                } else {
                    learnts_.push_back(cls);
                }
                set_literal_internal(candidates[i].diseq_lit.negate(), cls);
            }
            emit_fixed(i, ant);
        }
    };

    // Delete variables disproved by the current SAT model + force opposite phase on Bool candidates.
    auto delete_unfixed = [&]() {
        std::vector<size_t> rem_non_bool_ids;
        std::vector<std::pair<Term*, Term*>> rem_non_bool_pairs;
        for (size_t i = 0; i < candidates.size(); ++i) {
            if (!active[i]) continue;
            auto& c = candidates[i];
            if (c.is_bool) {
                if (c.bool_lit.is_null()) {
                    deactivate(i);
                    continue;
                }
                if (is_true(c.diseq_lit) || is_undecided(c.bool_lit)) {
                    deactivate(i);
                } else {
                    // Z3 force_phase: steer next SAT model opposite to reference value!
                    set_preferred_sign(c.bool_lit.get_atom(), c.diseq_lit.is_negated());
                }
            } else {
                if (!c.diseq_lit.is_null() && is_true(c.diseq_lit)) {
                    deactivate(i);
                } else if (callbacks.cc_is_definitely_diseq &&
                           callbacks.cc_is_definitely_diseq(c.canon_var, c.ref_val)) {
                    deactivate(i);
                } else {
                    rem_non_bool_ids.push_back(i);
                    rem_non_bool_pairs.emplace_back(c.canon_var, c.ref_val);
                }
            }
        }
        if (!rem_non_bool_ids.empty() && callbacks.prune_unfixed_via_model) {
            std::vector<uint8_t> changed;
            callbacks.prune_unfixed_via_model(rem_non_bool_pairs, changed);
            for (size_t k = 0; k < rem_non_bool_ids.size() && k < changed.size(); ++k) {
                if (changed[k]) {
                    deactivate(rem_non_bool_ids[k]);
                }
            }
        }
    };

    // Helper: run one CDCL(T) search round from current decide_level_ >= base_level_
    // WITHOUT restarts back to base_level_, prioritizing undecided chunk diseq literals
    // whenever search returns to base_level_ (strict progress guarantee).
    enum class RoundOutcome : uint8_t { Sat, UnsatBase, Unknown };
    auto solve_consequence_round = [&](const std::vector<Literal>& chunk_lits) -> RoundOutcome {
        completeness_ = COMPLETE;
        for (ITheory* th : theories_) {
            if (Clause* c = th->start_check()) {
                int bt = -1;
                Clause* learnt = analyze_conflict(c, bt);
                if (bt < 0) {
                    for (ITheory* t2 : theories_) t2->end_check();
                    return RoundOutcome::UnsatBase;
                }
                backtrack_to(bt);
                for (ITheory* t2 : theories_) t2->backtrack_complete();
                if (!learnt->empty() && is_undecided((*learnt)[0])) {
                    set_literal_internal((*learnt)[0], learnt);
                }
            }
        }
        struct EndCheckGuard {
            std::vector<ITheory*>& ths;
            ~EndCheckGuard() {
                for (ITheory* th : ths) th->end_check();
            }
        } guard{theories_};

        auto abort_check = [&]() -> bool {
            if (!is_termination_requested()) [[likely]] return false;
            const bool cancelled = stop_requested_ || (term_req_ && term_req_->is_cancelled());
            completeness_ = cancelled ? INCOMPLETE_CANCELLED : INCOMPLETE_TIMEOUT;
            return true;
        };

        Clause* pending_conflict = nullptr;
        while (true) {
            ++resource_used_;
            if (abort_check()) [[unlikely]] return RoundOutcome::Unknown;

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
            if (!conflict && abort_check()) [[unlikely]] return RoundOutcome::Unknown;

            if (conflict) {
                int bt = -1;
                Clause* learnt = analyze_conflict(conflict, bt);
                if (bt < 0) {
                    return RoundOutcome::UnsatBase;
                }
                backtrack_to(bt);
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
                continue;
            }

            // Branch: if back at base_level_, prioritize undecided chunk diseq literals!
            Literal dec;
            if (decide_level_ == base_level_) {
                for (Literal cl : chunk_lits) {
                    if (!cl.is_null() && is_undecided(cl)) {
                        dec = cl;
                        break;
                    }
                }
            }
            if (dec.is_null()) {
                dec = pick_branch_literal();
            }
            if (!dec.is_null()) {
                decide(dec);
                continue;
            }

            // Final theory check!
            const size_t trail_before = trail_.size();
            const size_t atoms_before = atoms_.size();
            Clause* final_conflict = check_theories_final();
            if (!final_conflict && conflict_clause_) {
                final_conflict = conflict_clause_;
                conflict_clause_ = nullptr;
            }
            if (!final_conflict && abort_check()) [[unlikely]] return RoundOutcome::Unknown;
            if (final_conflict) {
                int bt = -1;
                Clause* learnt = analyze_conflict(final_conflict, bt);
                if (bt < 0) {
                    return RoundOutcome::UnsatBase;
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
            if (trail_.size() != trail_before || atoms_.size() != atoms_before ||
                prop_head_ < trail_.size() || theory_prop_head_ < trail_.size()) {
                continue;
            }

            bool more = false;
            for (ITheory* th : theories_) {
                Literal p = th->get_propagated_literal();
                if (!p.is_null()) {
                    if (p.get_atom()->index_in_engine < 0) [[unlikely]] add_atom(p.get_atom());
                    if (is_true(p)) { more = true; break; }
                    if (th->supports_lazy_explanation() && th->is_lazy_propagation(p) && !is_false(p)) {
                        ++num_theory_props_;
                        set_literal_internal(p, nullptr, th);
                        more = true;
                        break;
                    }
                    if (Clause* u = th->get_unit_clause(p)) {
                        if (is_false(p)) {
                            int bt = -1;
                            Clause* l = analyze_conflict(u, bt);
                            if (bt < 0) return RoundOutcome::UnsatBase;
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

            if (abort_check()) [[unlikely]] return RoundOutcome::Unknown;

            int comp = COMPLETE;
            for (ITheory* th : theories_) {
                const int tc = th->check_completeness();
                if (tc != COMPLETE) comp = tc;
            }
            if (completeness_ == COMPLETE) completeness_ = comp;
            if (completeness_ != COMPLETE) return RoundOutcome::Unknown;
            return RoundOutcome::Sat;
        }
    };

    // Initial pass: pop search decisions to base_level_, extract already-propagated consequences & CC eqs!
    size_t num_units = 0;
    extract_fixed_consequences(num_units);
    extract_fixed_eqs();

    // Main chunked backbone loop (Z3 smt_consequences.cpp lines 390-445).
    uint32_t cur_chunk_size = chunk_size;
    while (num_active > 0) {
        if (is_termination_requested()) {
            backtrack_to(base_level_);
            for (ITheory* th : theories_) th->backtrack_complete();
            return ConsequenceStatus::Unknown;
        }

        const size_t active_before = num_active;

        // Ensure strictly at base_level_ before lazily internalizing new diseq_lits.
        if (decide_level_ > base_level_) {
            backtrack_to(base_level_);
            for (ITheory* th : theories_) th->backtrack_complete();
        }

        // Select up to cur_chunk_size active candidates & lazily materialize their diseq_lits.
        std::vector<Literal> chunk_lits;
        chunk_lits.reserve(std::min<size_t>(cur_chunk_size, num_active));
        for (size_t i = 0; i < candidates.size() && chunk_lits.size() < cur_chunk_size; ++i) {
            if (!active[i]) continue;
            auto& c = candidates[i];
            if (!c.is_bool && c.diseq_lit.is_null() && callbacks.mk_diseq_lit) {
                bool always_true = false;
                Literal dl = callbacks.mk_diseq_lit(c.canon_var, c.ref_val, always_true);
                if (always_true) {
                    AntSet empty_ant(num_ant_words);
                    emit_fixed(i, empty_ant);
                    continue;
                }
                if (dl.is_null()) {
                    deactivate(i);
                    continue;
                }
                if (dl.get_atom()->index_in_engine < 0) add_atom(dl.get_atom());
                c.diseq_lit = dl;
                diseq_atom_to_cand[dl.get_atom()] = i;
            }
            if (c.diseq_lit.is_null()) {
                deactivate(i);
                continue;
            }
            if (is_false(c.diseq_lit)) {
                // Already fixed at <= base_level_!
                const AntSet& ant = compute_ant(compute_ant, c.diseq_lit.get_atom());
                emit_fixed(i, ant);
                continue;
            }
            if (is_true(c.diseq_lit)) {
                // Already disproved at <= base_level_!
                deactivate(i);
                continue;
            }
            // Bias phase opposite to reference value.
            set_preferred_sign(c.diseq_lit.get_atom(), c.diseq_lit.is_negated());
            chunk_lits.push_back(c.diseq_lit);
        }

        if (chunk_lits.empty()) {
            // All scanned candidates were already resolved above!
            if (num_active == active_before) return ConsequenceStatus::Unknown;
            continue;
        }

        // Propagate any unit clauses introduced while lazily internalizing chunk diseq_lits.
        if (Clause* c = conflict_clause_ ? conflict_clause_ : propagate_all()) {
            conflict_clause_ = nullptr;
            int bt = -1;
            Clause* learnt = analyze_conflict(c, bt);
            if (bt < 0) {
                backtrack_to(base_level_);
                for (ITheory* th : theories_) th->backtrack_complete();
                return ConsequenceStatus::Unknown;
            }
            backtrack_to(bt);
            for (ITheory* th : theories_) th->backtrack_complete();
            if (!learnt->empty() && is_undecided((*learnt)[0])) {
                set_literal_internal((*learnt)[0], learnt);
            }
            extract_fixed_consequences(num_units);
            extract_fixed_eqs();
            continue;
        }

        // Push chunk decisions with immediate propagation & conflict resolution (Z3 lines 404-420).
        for (Literal lit : chunk_lits) {
            if (is_termination_requested()) {
                backtrack_to(base_level_);
                for (ITheory* th : theories_) th->backtrack_complete();
                return ConsequenceStatus::Unknown;
            }
            if (!is_undecided(lit)) continue;
            decide(lit);
            while (true) {
                Clause* conflict = conflict_clause_;
                conflict_clause_ = nullptr;
                if (!conflict) conflict = propagate_all();
                if (!conflict) break;
                int bt = -1;
                Clause* learnt = analyze_conflict(conflict, bt);
                if (bt < 0) {
                    backtrack_to(base_level_);
                    for (ITheory* th : theories_) th->backtrack_complete();
                    return ConsequenceStatus::Unknown;
                }
                backtrack_to(bt);
                for (ITheory* th : theories_) th->backtrack_complete();
                if (!learnt->empty() && is_undecided((*learnt)[0])) {
                    set_literal_internal((*learnt)[0], learnt);
                }
            }
        }

        // Complete the CDCL(T) search round to either refute remaining chunk diseqs or get a SAT model.
        RoundOutcome ro = solve_consequence_round(chunk_lits);
        if (ro != RoundOutcome::Sat) {
            backtrack_to(base_level_);
            for (ITheory* th : theories_) th->backtrack_complete();
            return ConsequenceStatus::Unknown;
        }

        // Prune all unfixed candidates disproved by the new SAT model + force opposite phases.
        delete_unfixed();

        // Backtrack to base_level_ and extract all newly derived fixed consequences & CC equalities.
        extract_fixed_consequences(num_units);
        extract_fixed_eqs();

        if (num_active == active_before) {
            // Defensive progress guard: shrink chunk to 1 or abort cleanly (prevents any stall).
            if (cur_chunk_size > 1) {
                cur_chunk_size = 1;
            } else {
                return ConsequenceStatus::Unknown;
            }
        }
    }

    if (decide_level_ > base_level_) {
        backtrack_to(base_level_);
        for (ITheory* th : theories_) th->backtrack_complete();
    }
    return ConsequenceStatus::Done;
}

} // namespace helix

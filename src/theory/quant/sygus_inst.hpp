#pragma once

#include "dpll/dpll_engine.hpp"
#include "logic/function_symbol.hpp"
#include "logic/term.hpp"
#include "option/option_map.hpp"
#include "sygus/sygus_enumerator.hpp"
#include "sygus/sygus_rewriter.hpp"
#include "theory/cclosure/cclosure.hpp"
#include "theory/linar/linar_solve.hpp"

#include <cstdint>
#include <memory>
#include <unordered_set>
#include <vector>

namespace helix {

class Clausifier;
class QuantifierTheory;

struct SygusInstConfig {
    SygusInstSetting setting = SygusInstSetting::AUTO;
    SygusInstMode mode = SygusInstMode::PRIORITY_INST;
    SygusInstScope scope = SygusInstScope::IN;
    SygusInstTermSel term_sel = SygusInstTermSel::MIN;
    bool active = false;
    bool only = false;
    uint32_t max_rounds = 64;
    uint32_t max_inst_per_quant = 256;
    uint32_t max_enum_per_round = 128;
};

// SyGuS-driven quantifier instantiation engine hooked into QuantifierTheory::final_check().
// Supports incremental push()/pop(), per-quantifier ground grammar synthesis, counterexample
// literal (~ce_lit) sound SAT termination, and model-guided instantiation across NIA, FP,
// BV, LIA, Arrays, Datatypes, Strings, and UF.
class SygusInstEngine {
public:
    SygusInstEngine(QuantifierTheory& qt, DPLLEngine& engine, CClosure& cc,
                    LinArSolve& linar, Clausifier& clausifier);
    ~SygusInstEngine();

    SygusInstEngine(const SygusInstEngine&) = delete;
    SygusInstEngine& operator=(const SygusInstEngine&) = delete;

    SygusInstConfig& config() noexcept { return cfg_; }
    const SygusInstConfig& config() const noexcept { return cfg_; }

    bool is_active() const noexcept { return cfg_.active; }
    bool is_only() const noexcept { return cfg_.only; }
    bool is_verified() const noexcept;
    void invalidate_verified() noexcept;

    bool is_sygus_inst_skolem(const FunctionSymbol* fn) const noexcept;
    bool term_contains_sygus_inst_skolem(const Term* t) const;

    // Runs one SyGuS-Inst pass during QuantifierTheory::final_check().
    // Sets out_added_inst = true when any instantiation, ce clause, or eval-unfolding lemma is added.
    // Returns true iff every active quantifier is currently proven satisfied via ~ce_lit.
    bool final_check(bool& out_added_inst);

    // Suggests an undecided counterexample literal ce_lit (polarity true) so DPLL immediately
    // tests ~P(k_1..k_n) before considering termination.
    Literal get_suggestion() const noexcept;

    // Incremental scope management.
    void start_check() noexcept;
    void push();
    void pop(size_t new_num_quants);
    void backtrack_all();

    uint32_t rounds() const noexcept { return rounds_; }
    uint64_t total_instantiations() const noexcept { return total_insts_; }

private:
    struct QuantInstEntry {
        bool initialized = false;
        bool skipped_non_wf = false;
        bool has_ce_lit = false;
        bool body_is_small_tree = true;
        Literal ce_lit;
        Term* ce_term = nullptr;
        FunctionSymbol* ce_fun = nullptr;
        std::vector<Term*> skolems;
        std::vector<FunctionSymbol*> skolem_funs;
        // One shared grammar enumerator per unique bound-variable sort.
        std::vector<std::unique_ptr<sygus::SygusEnumerator>> sort_enums;
        std::vector<std::vector<Term*>> sort_terms;
        std::vector<size_t> var_sort_idx;
        uint32_t window_budget = 12;
        uint32_t inst_count = 0;
        bool satisfied = false;
        std::unordered_set<Term*, TermPtrHash, TermPtrEq> inst_seen;
        std::unordered_set<Term*, TermPtrHash, TermPtrEq> eval_blocked_seen;

        void reset() {
            initialized = false;
            skipped_non_wf = false;
            has_ce_lit = false;
            body_is_small_tree = true;
            ce_lit = Literal();
            ce_term = nullptr;
            ce_fun = nullptr;
            skolems.clear();
            skolem_funs.clear();
            sort_enums.clear();
            sort_terms.clear();
            var_sort_idx.clear();
            window_budget = 12;
            inst_count = 0;
            satisfied = false;
            inst_seen.clear();
            eval_blocked_seen.clear();
        }
    };

    void ensure_entry_slot(size_t qidx);
    bool ensure_initialized(size_t qidx);
    void snapshot_user_aux_funs();
    void record_ce_created_atoms_and_aux(size_t atoms_before);
    void collect_grammar_seeds(Term* body,
                               const std::vector<TermVariable*>& vars,
                               std::vector<Term*>& out_terms,
                               std::vector<FunctionSymbol*>& out_funs) const;
    int32_t compute_first_skolem_decision_level() const;
    bool is_ce_lit_soundly_falsified(Literal ce_lit, int32_t first_skolem_dec_level) const noexcept;
    bool emit_eval_unfolding(Literal guard_lit, Literal ce_lit,
                             const std::vector<Term*>& skolems,
                             const std::vector<Term*>& tuple,
                             const SourceAnnotation* source,
                             QuantInstEntry& entry);

    QuantifierTheory& qt_;
    DPLLEngine& engine_;
    Theory& th_;
    CClosure& cc_;
    LinArSolve& linar_;
    Clausifier& clausifier_;
    sygus::SygusRewriter rewriter_;

    SygusInstConfig cfg_;
    std::vector<std::unique_ptr<QuantInstEntry>> entries_;

    // Trailed Skolem / CE / initialization markers for exact incremental push()/pop().
    std::unordered_set<const FunctionSymbol*> sygus_inst_skolems_;
    std::vector<const FunctionSymbol*> skolem_trail_;
    std::vector<size_t> skolem_marks_;

    std::unordered_set<const FunctionSymbol*> sygus_inst_ce_funs_;
    std::vector<const FunctionSymbol*> ce_fun_trail_;
    std::vector<size_t> ce_fun_marks_;

    std::unordered_set<const DPLLAtom*> ce_created_atoms_;
    std::vector<const DPLLAtom*> ce_atom_trail_;
    std::vector<size_t> ce_atom_marks_;

    // Amortized O(1) tracker of pre-existing non-Skolem theory aux symbols.
    std::unordered_set<const FunctionSymbol*> user_aux_funs_;
    size_t scanned_user_atoms_ = 0;

    std::vector<size_t> init_trail_;
    std::vector<size_t> init_marks_;

    Literal pending_ce_suggestion_;
    bool verified_ = false;
    size_t verified_trail_ = 0;
    size_t verified_atoms_ = 0;
    uint64_t verified_epoch_ = UINT64_MAX;
    uint32_t rounds_ = 0;
    uint64_t total_insts_ = 0;
};

} // namespace helix

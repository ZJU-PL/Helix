#pragma once

#include "dpll/dpll_engine.hpp"
#include "dpll/i_theory.hpp"
#include "option/option_map.hpp"
#include "theory/cclosure/cclosure.hpp"
#include "theory/linar/linar_solve.hpp"
#include "theory/quant/dawg.hpp"
#include "theory/quant/ematching.hpp"
#include "util/uint_learner.hpp"

#include <memory>
#include <unordered_map>
#include <unordered_set>
#include <vector>

namespace helix {

class CegqiEngine;
class Clausifier;
class SygusInstEngine;

// Quantifier instantiation theory using E-matching over CClosure equivalence classes
// with explicit :pattern support, compiled bytecode caching, term generation & matching-loop
// throttling, two-phase conflict-first scheduling, UNSAT-only CEGQI, and MBQI.
class QuantifierTheory : public ITheory {
public:
    QuantifierTheory(DPLLEngine& engine, CClosure& cc, LinArSolve& linar, Clausifier& clausifier);
    ~QuantifierTheory() override;

    void register_quantified(Literal guard_lit, QuantifiedFormula* q, bool positive,
                             const std::vector<std::vector<Term*>>& user_patterns,
                             const SourceAnnotation* source,
                             Term* guard_pf = nullptr);

    static constexpr uint8_t INST_AUF_CONFLICT = 0;
    static constexpr uint8_t INST_EMATCHING_CONFLICT = 1;
    static constexpr uint8_t INST_EMATCHING_EAGER = 2;
    static constexpr uint8_t INST_EMATCHING_LAZY = 3;

    void set_max_rounds(uint32_t r) noexcept { max_rounds_ = r; }
    void set_unknown_term_dawgs(bool v) noexcept { unknown_term_dawgs_ = v; }
    void set_propagate_unknown_terms(bool v) noexcept { propagate_unknown_terms_ = v; }
    void set_propagate_unknown_aux(bool v) noexcept { propagate_unknown_aux_ = v; }
    void set_instantiation_method(uint8_t m) noexcept { inst_method_ = m; }
    uint8_t instantiation_method() const noexcept { return inst_method_; }
    void set_rl_order(bool enabled) noexcept { rl_order_ = enabled; }
    bool rl_order() const noexcept { return rl_order_; }
    void set_enum_inst(bool enabled) noexcept { enum_inst_ = enabled; }
    bool enum_inst() const noexcept { return enum_inst_; }
    void set_enum_inst_limit(uint32_t limit) noexcept { enum_inst_limit_ = limit; }
    void set_sygus_inst_setting(SygusInstSetting setting);
    void set_sygus_inst_mode(SygusInstMode mode);
    void set_sygus_inst_scope(SygusInstScope scope);
    void set_sygus_inst_term_sel(SygusInstTermSel sel);
    void set_sygus_inst_active(bool active);
    void set_sygus_inst_only(bool only);
    bool is_sygus_inst_active() const noexcept;
    bool is_sygus_inst_only() const noexcept;
    bool is_sygus_inst_verified() const noexcept;
    bool is_sygus_inst_skolem(const FunctionSymbol* fn) const noexcept;
    bool term_contains_sygus_inst_skolem(const Term* t) const;
    const UintLearner& cnstr_learner() const noexcept { return cnstr_learner_; }
    const UintLearner& term_learner() const noexcept { return term_learner_; }

    // 4-valued DAWG instantiation lattice
    static constexpr uint8_t DAWG_SKIP = 0;
    static constexpr uint8_t DAWG_EMITTED = 1;
    static constexpr uint8_t DAWG_UNKNOWN_TERM = 2;
    static constexpr uint8_t DAWG_CONFLICT = 3;

    // Structured event-driven CC trigger descriptors.
    struct CCTrigger {
        enum class Kind : uint8_t { SIGNATURE, COMPARE, CONGRUENCE, DT_REVERSE };
        Kind kind;
        FunctionSymbol* func = nullptr;
        size_t qidx = 0;
    };
    size_t num_triggers() const noexcept { return triggers_.size(); }

    // ITheory interface
    Clause* start_check() override;
    Clause* set_literal(Literal) override { invalidate_mbqi(); return nullptr; }
    void backtrack_literal(Literal) override { branch_flipped_ = true; invalidate_mbqi(); }
    Clause* checkpoint() override;
    Clause* final_check() override;
    Literal get_propagated_literal() override { return Literal(); }
    Clause* get_unit_clause(Literal) override { return nullptr; }
    Literal get_suggestion() override;
    int check_completeness() override;
    void increased_decide_level(int level) override { last_decide_level_ = level; }
    void decreased_decide_level(int level) override {
        if (level < last_decide_level_) {
            branch_flipped_ = true;
            if (rl_order_) {
                double r = static_cast<double>(last_decide_level_ - level) * 15.0;
                cnstr_learner_.add_reward(r);
                term_learner_.add_reward(r);
            }
            invalidate_mbqi();
        }
        last_decide_level_ = level;
    }
    void push() override;
    void pop() override;
    void backtrack_all() override;
    std::string name() const override { return "QuantifierTheory"; }

    bool has_active_quantifiers() const noexcept;
    bool is_mbqi_verified() const noexcept { return mbqi_verified_; }
    const std::unordered_map<FunctionSymbol*, Term*>& mbqi_fun_defaults() const noexcept {
        return mbqi_fun_defaults_;
    }
    bool is_verified() const noexcept { return mbqi_verified_ || is_sygus_inst_verified(); }

    // UserPropagator on_binding callback: invoked before emitting a quantifier instantiation.
    // Returning false suppresses that instantiation (matching Z3 Z3_solver_propagate_on_binding).
    using OnBindingCallback = std::function<bool(Term* quant, Term* inst)>;
    void set_on_binding_cb(OnBindingCallback cb) { on_binding_cb_ = std::move(cb); }

private:
    friend class CegqiEngine;
    friend class SygusInstEngine;

    bool allow_binding(Term* quant, Term* inst) {
        if (!on_binding_cb_) return true;
        if (!on_binding_cb_(quant, inst)) {
            hit_incomplete_ = true;
            return false;
        }
        return true;
    }

    // Quantified linear bound constraint: `c * var + rest <= 0` (or `< 0`).
    struct QuantBoundConstraint {
        TermVariable* var = nullptr;
        SMTAffineTerm aff;
        bool strict = false;
        bool is_int = false;
        bool is_lower = false; // true: var >= bound; false: var <= bound
        Term* bound_term = nullptr;
    };

    // Quantified equality / auxiliary equality descriptors
    struct QuantEquality {
        Term* lhs = nullptr;
        Term* rhs = nullptr;
        bool positive = true; // true: (= lhs rhs) clause literal, false: (not (= lhs rhs))
        bool is_aux = false;  // true: involves arithmetic/select/store/DT aux wrapper
    };

    struct QuantEntry {
        Literal guard_lit;
        QuantifiedFormula* formula = nullptr;
        bool positive = true;
        Term* guard_pf = nullptr; // proof of `formula` (pos) or `(not formula)` (neg) when guard_lit == true_lit_
        std::unordered_map<TermVariable*, Term*> der_subst; // accumulated DER substitutions over formula->variables()
        Term* body = nullptr; // normalized body (negated if !positive)
        std::vector<TermVariable*> vars;
        std::vector<std::vector<Term*>> patterns;
        bool has_user_patterns = false;
        bool has_looping_pattern = false;
        std::vector<EMatchingProgram> compiled_patterns;
        bool patterns_compiled = false;
        std::vector<QuantBoundConstraint> bound_constraints;
        std::vector<QuantEquality> quant_equalities;
        const SourceAnnotation* source = nullptr;
        uint32_t inst_count = 0;
        const Dawg<CCTerm*, uint8_t>::Node* emitted_dawg = nullptr;
        uint64_t dawg_epoch = UINT64_MAX;
        bool evaluated_once = false;
        bool unknown_dawg_pending = false;
        bool has_branch_skipped = false;
        // Per-quantifier generation & matching-loop guard
        uint16_t gen_cap = 8;
        uint16_t max_seen_gen = 0;
        uint32_t non_conflict_streak = 0;
        uint32_t loop_strikes = 0;
        bool is_throttled = false;
        bool hit_gen_cap = false;
    };

    struct PendingUnknownMatch {
        size_t qidx = 0;
        uint16_t match_gen = 0;
        uint16_t rank_in_q = 0;
        uint8_t branch_cost = 1; // 0 = propagating/unit (no new Boolean splits), 1 = mild, 2 = heavy
        bool has_user_patterns = false;
        uint32_t q_inst_count = 0;
        std::vector<CCTerm*> rep_tuple;
        std::vector<uint32_t> matched_term_ids;
        std::unordered_map<TermVariable*, Term*> subst;
    };

    struct OrigPatternCache {
        std::unordered_map<Term*, std::vector<std::vector<Term*>>, TermPtrHash, TermPtrEq> exact;
        struct NestedTemplate {
            QuantifiedFormula* stripped_q = nullptr;
            std::vector<std::vector<Term*>> patterns;
        };
        std::vector<NestedTemplate> nested;
    };

    std::vector<std::vector<Term*>> extract_user_patterns_from_source(QuantifiedFormula* q,
                                                                      const SourceAnnotation* source);
    void ensure_patterns_compiled(size_t qidx);
    uint16_t get_term_gen(Term* t) const noexcept;
    uint16_t compute_subst_gen(const std::unordered_map<TermVariable*, Term*>& subst) const noexcept;
    void mark_inst_terms_gen(Term* inst, uint16_t gen);
    bool emit_quant_inst(size_t qidx,
                         const std::unordered_map<TermVariable*, Term*>& subst,
                         uint16_t match_gen,
                         bool is_conflict,
                         const std::vector<CCTerm*>* rep_tuple = nullptr,
                         const std::vector<uint32_t>* matched_term_ids = nullptr);

    void extract_bound_constraints(QuantEntry& qe);
    void extract_quant_equalities(QuantEntry& qe);
    void index_trigger_watchers(size_t qidx, bool register_in_net = true);
    void mark_func_dirty(FunctionSymbol* fn);

    int eval_ground_status(Term* term, int depth = 0);
    void synthesize_patterns(QuantEntry& qe);
    bool match_pattern(Term* pat, CCTerm* ground,
                       const std::unordered_set<TermVariable*>& qvars,
                       std::unordered_map<TermVariable*, Term*>& subst);
    void match_multi_pattern(const QuantEntry& qe, size_t pat_idx,
                             const std::vector<Term*>& pats,
                             const std::unordered_set<TermVariable*>& qvars,
                             std::unordered_map<TermVariable*, Term*>& subst,
                             std::vector<std::unordered_map<TermVariable*, Term*>>& results,
                             size_t max_results);
    bool collect_and_emit_conflicts(size_t qidx,
                                    std::vector<PendingUnknownMatch>& out_unknowns,
                                    bool& out_had_satisfied,
                                    bool allow_lazy_emit);
    bool try_bound_and_eq_inst(size_t qidx, bool& out_had_satisfied);
    bool try_ground_fallback(bool triggerless_only);
    bool instantiate_entry(size_t qidx);
    bool try_enum_inst();
    bool try_mbqi(bool& out_added_inst);

    DPLLEngine& engine_;
    Theory& th_;
    CClosure& cc_;
    LinArSolve& linar_;
    Clausifier& clausifier_;

    std::vector<QuantEntry> quants_;
    std::vector<size_t> quant_marks_;
    std::vector<CCTrigger> triggers_;
    std::unordered_map<FunctionSymbol*, std::vector<size_t>> func_trigger_indices_;
    std::unordered_map<FunctionSymbol*, std::vector<size_t>> trigger_watchers_;
    std::unordered_set<size_t> compare_trigger_quants_;
    std::unordered_set<size_t> multi_pattern_quants_;
    std::unordered_set<uint64_t> dyn_rev_seen_;
    std::unordered_map<uint64_t, uint32_t> dyn_rev_counts_;
    std::unordered_set<size_t> dirty_quants_;
    size_t last_fc_trail_size_ = 0;
    size_t last_fc_atoms_size_ = 0;
    std::unordered_set<Term*, TermPtrHash, TermPtrEq> inst_seen_;
    Dawg<CCTerm*, uint8_t> dawg_;
    EMatchIndex ematch_index_;
    std::unordered_map<Term*, OrigPatternCache, TermPtrHash, TermPtrEq> orig_pattern_cache_;
    // Term generation tracking (scoped across push/pop)
    std::unordered_map<Term*, uint16_t, TermPtrHash, TermPtrEq> term_gen_;
    std::vector<std::pair<Term*, uint16_t>> term_gen_undo_;
    std::vector<size_t> term_gen_marks_;
    uint32_t rounds_ = 0;
    uint32_t conflict_rounds_ = 0;
    uint32_t max_rounds_ = 96;
    uint32_t max_inst_per_quant_ = 512;
    bool branch_flipped_ = false;
    bool unknown_term_dawgs_ = true;
    bool propagate_unknown_terms_ = false;
    bool propagate_unknown_aux_ = false;
    uint8_t inst_method_ = INST_EMATCHING_CONFLICT;
    bool hit_incomplete_ = false;
    void invalidate_mbqi() noexcept;
    bool mbqi_verified_ = false;
    size_t mbqi_verified_trail_ = 0;
    size_t mbqi_verified_atoms_ = 0;
    uint64_t mbqi_verified_epoch_ = UINT64_MAX;
    uint32_t mbqi_rounds_ = 0;
    uint32_t mbqi_cegar_total_ = 0;
    std::unordered_map<FunctionSymbol*, Term*> mbqi_fun_defaults_;
    bool rl_order_ = false;
    bool enum_inst_ = false;
    uint32_t enum_inst_rounds_ = 0;
    uint32_t enum_inst_limit_ = 8;
    UintLearner cnstr_learner_;
    UintLearner term_learner_{0x13579bdfu};
    int32_t last_decide_level_ = 0;
    std::unique_ptr<CegqiEngine> cegqi_;
    std::unique_ptr<SygusInstEngine> sygus_inst_;
    OnBindingCallback on_binding_cb_;
};

} // namespace helix

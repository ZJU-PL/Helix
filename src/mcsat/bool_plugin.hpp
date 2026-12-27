#pragma once

#include "mcsat/plugin.hpp"

#include <cstdint>
#include <deque>
#include <vector>

namespace helix::mcsat {

// Boolean SAT/CNF plugin with 2-watched-literal BCP, binary clause fast path,
// Tseitin conversion of Bool connectives, scoped learned lemmas, 1-literal
// repropagation across backjumps, and activity-based clause reduction.
class BoolPlugin final : public Plugin {
public:
    using BoolLit = uint32_t;
    using ClauseRef = uint32_t;
    static constexpr ClauseRef kNullClause = 0xFFFFFFFFu;

    static constexpr BoolLit mk_lit(VariableId v, bool neg) noexcept {
        return (static_cast<uint32_t>(v) << 1) | static_cast<uint32_t>(neg);
    }
    static constexpr VariableId lit_var(BoolLit l) noexcept {
        return static_cast<VariableId>(l >> 1);
    }
    static constexpr bool lit_is_neg(BoolLit l) noexcept { return (l & 1u) != 0; }
    static constexpr BoolLit lit_negate(BoolLit l) noexcept { return l ^ 1u; }

    const char* name() const noexcept override { return "bool"; }
    void construct(PluginContext* ctx) override;

    void new_term_notify(TermId pos_term, TrailToken& prop) override;
    void new_lemma_notify(const std::vector<TermId>& lemma, TrailToken& prop) override;
    void event_notify(PluginEvent ev) override;

    void propagate(TrailToken& prop) override;
    void decide(VariableId x, TrailToken& decide_token, bool must) override;
    void decide_assignment(VariableId x, const McsatValue& value, TrailToken& decide_token) override;

    void get_conflict(std::vector<TermId>& out_conflict) override;
    TermId explain_propagation(VariableId var, std::vector<TermId>& out_reasons) override;
    bool explain_evaluation(TermId t, const McsatValue& expected,
                            std::vector<VariableId>& out_vars) const override;

    void push() override;
    void pop() override;
    void on_user_pop(uint32_t new_base_level) override;
    void reduce_db() override;
    void gc_mark(GcInfo& gc) override;
    void gc_sweep(const GcInfo& gc) override;

    uint64_t num_propagations() const noexcept { return stat_propagations_; }
    uint64_t num_conflicts() const noexcept { return stat_conflicts_; }

private:
    struct Clause {
        std::vector<BoolLit> lits;
        bool is_lemma = false;
        bool deleted = false;
        uint32_t base_level = 0;
        float score = 0.0f;
        uint8_t used = 0;
    };

    struct Watcher {
        ClauseRef cref = kNullClause;
        BoolLit blocker = 0;
        bool is_binary = false;
    };

    struct ScopeEntry {
        uint32_t trail_i = 0;
        uint32_t propagated_size = 0;
    };

    bool lit_has_value(BoolLit l) const noexcept;
    bool lit_is_true(BoolLit l) const noexcept;
    bool lit_is_false(BoolLit l) const noexcept;
    uint32_t lit_level(BoolLit l) const noexcept;
    TermId lit_to_term(BoolLit l) const noexcept;
    BoolLit term_to_lit(TermId t);

    ClauseRef create_clause(std::vector<BoolLit> lits, bool is_lemma);
    void ensure_watches_for(VariableId v);
    void add_watch(BoolLit watch_lit, ClauseRef cref, bool is_binary, BoolLit blocker);
    void attach_clause(ClauseRef cref, TrailToken& prop);
    void add_new_clauses(TrailToken& prop);
    void repropagate_units(TrailToken& prop);
    void propagate_literal(BoolLit l, uint32_t level, TrailToken& prop, ClauseRef cref);
    void report_conflict(TrailToken& prop, ClauseRef cref);
    void convert_term_to_cnf(TermId pos_term);

    void bump_clause(Clause& c);
    void decay_clause_scores();
    void rescale_clause_scores();
    void scrub_deleted_watches();

    PluginContext* ctx_ = nullptr;

    std::vector<Clause> clauses_;
    std::vector<ClauseRef> clauses_to_add_;
    std::vector<ClauseRef> lemmas_;
    std::vector<ClauseRef> clauses_to_repropagate_;
    bool need_repropagate_ = false;

    std::deque<std::vector<Watcher>> watches_;  // indexed by BoolLit (pointer-stable on resize)
    std::vector<ClauseRef> reason_;             // indexed by VariableId
    std::vector<VariableId> propagated_;
    std::vector<uint8_t> cnf_converted_;        // indexed by term_index(pos_term)

    uint32_t trail_i_ = 0;
    ClauseRef conflict_clause_ = kNullClause;
    std::vector<ScopeEntry> scopes_;

    uint64_t conflicts_ = 0;
    uint64_t reduce_threshold_ = 300;
    bool reduce_requested_ = false;
    float clause_score_inc_ = 1.0f;
    static constexpr float kClauseScoreDecay = 0.999f;
    static constexpr float kClauseScoreLimit = 1e20f;
    static constexpr uint32_t kBoolVarBumpFactor = 20;

    uint64_t stat_propagations_ = 0;
    uint64_t stat_conflicts_ = 0;
};

} // namespace helix::mcsat

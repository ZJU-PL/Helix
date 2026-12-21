#pragma once

#include "dpll/dpll_engine.hpp"
#include "dpll/i_theory.hpp"
#include "theory/cclosure/cc_term.hpp"

#include <cstdint>
#include <functional>
#include <memory>
#include <unordered_map>
#include <unordered_set>
#include <vector>

namespace helix {

class ArrayTheory;
class CCTriggerNetwork;
class DataTypeTheory;
class LinArSolve;

// Proof-producing, undoable congruence closure solver (EUF).
// Also hosts sub-theory hooks for ArrayTheory, DataTypeTheory, and LinArSolve (Nelson-Oppen).
class CClosure : public ITheory {
public:
    using MergeCallback = std::function<void(CCTerm* old_rep, CCTerm* new_rep, Literal reason_lit)>;
    using AppCallback = std::function<void(CCAppTerm* app)>;

    void add_merge_listener(MergeCallback cb) { merge_listeners_.push_back(std::move(cb)); }
    void add_app_listener(AppCallback cb) { app_listeners_.push_back(std::move(cb)); }
    CCTriggerNetwork& trigger_network();
    const CCTriggerNetwork* trigger_network_if_any() const noexcept { return trigger_net_.get(); }

    explicit CClosure(DPLLEngine& engine);
    ~CClosure() override;

    void set_linar(LinArSolve* la) noexcept { linar_ = la; }
    LinArSolve* linar() const noexcept { return linar_; }
    void set_array_theory(ArrayTheory* arr) noexcept { array_th_ = arr; }
    void set_datatype_theory(DataTypeTheory* dt) noexcept { dt_th_ = dt; }
    DataTypeTheory* datatype_theory() const noexcept { return dt_th_; }

    // Term & equality construction
    CCTerm* get_cc_term(Term* t) const;
    CCTerm* create_base_term(Term* t);
    CCAppTerm* create_app_term(Term* t, FunctionSymbol* fn, std::vector<CCTerm*> args);
    CCEquality* create_equality(CCTerm* lhs, CCTerm* rhs, Term* smt_term = nullptr);
    CCEquality* find_equality(CCTerm* lhs, CCTerm* rhs) const;

    // Register true/false boolean constants in CC if needed
    CCTerm* true_cc() noexcept { return true_cc_; }
    CCTerm* false_cc() noexcept { return false_cc_; }

    void set_offset_equalities(bool enabled) noexcept { offset_equalities_ = enabled; }
    bool offset_equalities() const noexcept { return offset_equalities_; }
    // O(1) affine equality query via OffsettedCCTerm base representatives:
    // returns true if `a == b + out_diff` follows from CC + constant affine offsets.
    bool are_affine_equal(const CCTerm* a, const CCTerm* b, Rational& out_diff) const;

    // Core queries
    bool are_equal(CCTerm* a, CCTerm* b) const noexcept { return a->rep() == b->rep(); }
    bool are_disequal(CCTerm* a, CCTerm* b) const;
    Literal find_diseq_reason(CCTerm* a, CCTerm* b) const;
    bool explain_diseq(CCTerm* a, CCTerm* b, std::vector<Literal>& out_true_reasons);

    // Proof forest explanation: collects literals proving a == b
    // (negated literals are NOT returned; callers negate them to build conflict clause!)
    void explain_eq(CCTerm* a, CCTerm* b, std::vector<Literal>& out_true_reasons);
    Clause* make_conflict_from_eq(CCTerm* a, CCTerm* b, Literal diseq_lit,
                                  const IAnnotation* annot = nullptr);
    Clause* make_conflict_from_reasons(const std::vector<Literal>& true_reasons,
                                       const IAnnotation* annot = nullptr);

    // External merge API (used by LinArSolve, ArrayTheory, DataTypeTheory)
    Clause* merge_with_external_reason(CCTerm* a, CCTerm* b,
                                       const std::vector<Literal>& true_reasons,
                                       const IAnnotation* annot = nullptr);

    // Pending propagations / lemma queue
    void enqueue_propagation(Literal lit, std::vector<Literal> true_reasons,
                             const IAnnotation* annot = nullptr);
    void enqueue_theory_lemma(Clause* cls);
    Clause* drain_merges() { return merge_queue_.empty() ? nullptr : process_merge_queue(); }
    bool has_pending_work() const noexcept { return !merge_queue_.empty() || !prop_queue_.empty(); }
    // Undoable disequality entries
    struct DiseqEntry {
        CCTerm* a;
        CCTerm* b;
        Literal reason;
    };

    uint64_t merge_epoch() const noexcept { return merge_epoch_; }
    uint64_t array_merge_epoch() const noexcept { return array_merge_epoch_; }
    const std::vector<DiseqEntry>& diseq_stack() const noexcept { return diseq_stack_; }

    // ITheory interface
    Clause* start_check() override;
    void end_check() override;
    Clause* set_literal(Literal lit) override;
    void backtrack_literal(Literal lit) override;
    Clause* checkpoint() override;
    Clause* final_check() override;
    Literal get_propagated_literal() override;
    Clause* get_unit_clause(Literal lit) override;
    Literal get_suggestion() override;
    int check_completeness() override { return DPLLEngine::COMPLETE; }
    void increased_decide_level(int level) override;
    void decreased_decide_level(int level) override;
    void backtrack_start() override;
    Clause* backtrack_complete() override;
    void backtrack_all() override;
    void remove_atom(DPLLAtom* atom) override;
    void push() override;
    void pop() override;
    std::string name() const override { return "CClosure"; }

    // Accessors for model builder, arrays, datatypes, quantifiers, interpolation
    const std::vector<CCTerm*>& all_terms() const noexcept { return terms_; }
    const std::vector<CCEquality*>& all_equalities() const noexcept { return eq_atoms_; }
    const std::vector<CCTerm*>& representatives() const;
    DPLLEngine& engine() noexcept { return engine_; }
    Theory& smt_theory() noexcept { return engine_.smt_theory(); }

    // Distinct pair tracking (for (distinct ...) axioms)
    void add_diseq_constraint(CCTerm* a, CCTerm* b, Literal reason_lit);
    // Notify Nelson-Oppen shared numeric pair
    void add_shared_term(CCTerm* t);
    const std::vector<CCTerm*>& shared_terms() const noexcept { return shared_terms_; }

    // Track equality merges for external listeners (e.g., LinArSolve, ArrayTheory, DataTypeTheory)
    struct MergeEvent {
        CCTerm* lhs;
        CCTerm* rhs;
        CCTerm* old_rep;
        CCTerm* new_rep;
    };

private:
    struct UndoMerge {
        CCTerm* old_rep;
        CCTerm* new_rep;
        size_t old_new_members_size;
        size_t old_new_parents_size;
        bool old_new_has_array_idx;
        size_t trigger_undo_mark = 0;
        std::vector<std::pair<CCTerm*, CCProofEdge>> saved_proof_edges;
    };

    struct PendingMerge {
        CCTerm* a;
        CCTerm* b;
        Literal reason_lit;
        bool is_congruence;
        CCTerm* cong_a;
        CCTerm* cong_b;
        std::vector<Literal> ext_reasons;
    };

    struct SigKey {
        FunctionSymbol* func;
        std::vector<CCTerm*> arg_reps;
        bool operator==(const SigKey& o) const noexcept {
            return func == o.func && arg_reps == o.arg_reps;
        }
    };
    struct SigKeyHash {
        size_t operator()(const SigKey& k) const noexcept {
            size_t h = hash_utils::hash_string(k.func ? k.func->name() : std::string_view{});
            for (CCTerm* r : k.arg_reps) {
                h = h ^ (hash_utils::splitmix64(r ? r->id() : 0ULL) + 0x9e3779b97f4a7c15ULL + (h << 6) + (h >> 2));
            }
            return h;
        }
    };

    Clause* process_merge_queue();
    Clause* do_merge(const PendingMerge& pm);
    void re_root_proof_tree(CCTerm* node, std::vector<std::pair<CCTerm*, CCProofEdge>>& saved);
    void rebuild_signature_table();
    void check_equality_propagations(CCTerm* old_rep, CCTerm* new_rep);
    void check_diseq_conflict(CCTerm* old_rep, CCTerm* new_rep, Clause*& out_conflict);
    void collect_ext_reasons_recursive(CCTerm* a, CCTerm* b,
                                       std::vector<Literal>& out,
                                       std::unordered_set<uint64_t>& seen_edges,
                                       std::unordered_set<Literal, LiteralHash>& seen_lits);
    void deduplicate_lits(std::vector<Literal>& lits);

    DPLLEngine& engine_;
    LinArSolve* linar_ = nullptr;
    ArrayTheory* array_th_ = nullptr;
    DataTypeTheory* dt_th_ = nullptr;

    std::vector<std::unique_ptr<CCTerm>> owned_terms_;
    std::vector<std::unique_ptr<CCEquality>> owned_eqs_;
    std::vector<CCTerm*> terms_;
    std::vector<CCEquality*> eq_atoms_;
    std::unordered_map<Term*, CCTerm*, TermPtrHash, TermPtrEq> term_map_;
    std::unordered_map<uint64_t, CCEquality*> eq_map_;
    std::vector<CCTerm*> shared_terms_;

    CCTerm* true_cc_ = nullptr;
    CCTerm* false_cc_ = nullptr;

    // Active state (undone on backtrack_literal)
    std::vector<UndoMerge> merge_history_;
    std::vector<size_t> literal_merge_marks_; // per trail literal pushed to set_literal
    std::vector<DiseqEntry> diseq_stack_;
    std::vector<size_t> literal_diseq_marks_;
    std::vector<Literal> set_literals_;
    std::vector<PendingMerge> merge_queue_;

    void ensure_eq_watches();

    // Watchers for CCEquality propagation: rep_id -> list of CCEquality*
    std::unordered_map<uint32_t, std::vector<CCEquality*>> eq_watches_;
    bool eq_watches_dirty_ = false;
    uint64_t merge_epoch_ = 0;
    uint64_t array_merge_epoch_ = 0;
    uint64_t last_cp_epoch_ = UINT64_MAX;
    size_t last_cp_eq_atoms_ = 0;

    // Signature table (rebuilt cleanly or maintained incrementally on merge)
    std::unordered_map<SigKey, CCAppTerm*, SigKeyHash> sig_table_;
    bool sig_dirty_ = true;
    bool parents_dirty_ = true;

    // Pending theory propagations
    struct PendingProp {
        Literal lit;
        std::vector<Literal> reasons;
        const IAnnotation* annot;
    };
    std::vector<PendingProp> prop_queue_;
    size_t prop_head_ = 0;
    std::unordered_map<Literal, std::pair<std::vector<Literal>, const IAnnotation*>, LiteralHash> prop_reasons_;
    std::vector<Clause*> pending_lemmas_;

    // Push/pop marks
    std::vector<size_t> term_marks_;
    std::vector<size_t> eq_marks_;
    std::vector<size_t> shared_marks_;

    // Scratch
    uint32_t mark_ctr_ = 1;
    uint32_t merge_ctr_ = 1;
    mutable std::vector<CCTerm*> reps_cache_;
    bool in_backtrack_ = false;
    bool need_nelson_oppen_ = false;
    bool offset_equalities_ = true;
    Clause* pending_conflict_ = nullptr;
    std::vector<MergeCallback> merge_listeners_;
    std::vector<AppCallback> app_listeners_;
    std::unique_ptr<CCTriggerNetwork> trigger_net_;
};

} // namespace helix

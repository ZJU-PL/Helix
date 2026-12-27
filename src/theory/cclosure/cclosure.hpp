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
    bool supports_lazy_explanation() const noexcept override { return true; }
    bool is_lazy_propagation(Literal lit) const noexcept override {
        return last_prop_was_lazy_ && lit == last_prop_lit_;
    }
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

    // Distinct pair & first-class DistinctGroup tracking (for (distinct ...) axioms)
    void add_diseq_constraint(CCTerm* a, CCTerm* b, Literal reason_lit);
    Clause* add_distinct_group(std::vector<CCTerm*> members);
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
    // Zero-allocation flat open-addressing signature hash table keyed directly by CCAppTerm*.
    class FlatSigTable {
    public:
        CCAppTerm* insert_or_find(CCAppTerm* app, bool& out_inserted) {
            if (buckets_.empty() || (size_ + tombstones_ + 1) * 2 >= buckets_.size()) {
                size_t new_cap = buckets_.empty() ? 64u : buckets_.size();
                if (size_ * 4 >= new_cap) new_cap *= 2;
                rehash(new_cap);
            }
            const size_t mask = buckets_.size() - 1;
            size_t idx = static_cast<size_t>(app->sig_hash()) & mask;
            size_t first_tomb = SIZE_MAX;
            while (true) {
                CCAppTerm* cur = buckets_[idx];
                if (cur == nullptr) {
                    const size_t dst = (first_tomb != SIZE_MAX) ? first_tomb : idx;
                    if (first_tomb != SIZE_MAX) --tombstones_;
                    buckets_[dst] = app;
                    ++size_;
                    out_inserted = true;
                    return app;
                }
                if (cur == kTombstone) {
                    if (first_tomb == SIZE_MAX) first_tomb = idx;
                } else if (cur->same_signature(app)) {
                    out_inserted = false;
                    return cur;
                }
                idx = (idx + 1) & mask;
            }
        }

        bool erase_exact(CCAppTerm* app) noexcept {
            if (buckets_.empty()) return false;
            const size_t mask = buckets_.size() - 1;
            size_t idx = static_cast<size_t>(app->sig_hash()) & mask;
            while (true) {
                CCAppTerm* cur = buckets_[idx];
                if (cur == nullptr) return false;
                if (cur != kTombstone) {
                    if (cur == app) {
                        buckets_[idx] = kTombstone;
                        --size_;
                        ++tombstones_;
                        return true;
                    }
                    if (cur->same_signature(app)) return false;
                }
                idx = (idx + 1) & mask;
            }
        }

        void clear() noexcept {
            std::fill(buckets_.begin(), buckets_.end(), nullptr);
            size_ = 0;
            tombstones_ = 0;
        }

        size_t size() const noexcept { return size_; }

    private:
        static inline CCAppTerm* const kTombstone = reinterpret_cast<CCAppTerm*>(uintptr_t{1});

        void rehash(size_t new_cap) {
            std::vector<CCAppTerm*> nb(new_cap, nullptr);
            const size_t mask = new_cap - 1;
            for (CCAppTerm* cur : buckets_) {
                if (!cur || cur == kTombstone) continue;
                size_t idx = static_cast<size_t>(cur->sig_hash()) & mask;
                while (nb[idx] != nullptr) idx = (idx + 1) & mask;
                nb[idx] = cur;
            }
            buckets_.swap(nb);
            tombstones_ = 0;
        }

        std::vector<CCAppTerm*> buckets_;
        size_t size_ = 0;
        size_t tombstones_ = 0;
    };

    struct UndoMerge {
        CCTerm* old_rep;
        CCTerm* new_rep;
        size_t old_new_members_size;
        size_t old_new_parents_size;
        size_t old_new_eq_watches_size;
        size_t old_new_diseq_watches_size;
        size_t old_new_distinct_watches_size;
        size_t proof_undo_mark;
        size_t sig_undo_mark;
        size_t ext_arena_mark;
        size_t trigger_undo_mark;
        bool old_new_has_array_idx;
    };

    struct PendingMerge {
        CCTerm* a;
        CCTerm* b;
        Literal reason_lit;
        CCTerm* cong_a;
        CCTerm* cong_b;
        uint32_t ext_begin;
        uint32_t ext_len;
        bool is_congruence;
    };

    struct SigUndo {
        CCAppTerm* app;
        bool was_insert;
    };

    struct DiseqPushUndo {
        uint32_t rep_a_id;
        uint32_t rep_b_id;
    };

    struct DistinctGroup {
        std::vector<CCTerm*> members;
        uint32_t stack_level = 0;
    };

    struct DistinctWatch {
        uint32_t group_id;
        uint32_t member_idx;
    };

    Clause* process_merge_queue();
    Clause* do_merge(const PendingMerge& pm);
    void re_root_proof_tree(CCTerm* node);
    void rebuild_signature_table();
    void ensure_eq_watches();
    void ensure_term_watch_slots(uint32_t id);
    void push_diseq_entry(CCTerm* a, CCTerm* b, Literal reason_lit);
    uint32_t find_diseq_index(CCTerm* ra, CCTerm* rb) const noexcept;
    bool find_distinct_conflict(CCTerm* ra, CCTerm* rb, CCTerm*& out_a, CCTerm*& out_b) const;
    void check_equality_propagations(CCTerm* old_rep, CCTerm* new_rep,
                                     size_t old_new_eq_size,
                                     size_t old_new_diseq_size,
                                     size_t old_new_distinct_size);
    void check_neg_prop_for_diseq(uint32_t diseq_idx, CCTerm* ra, CCTerm* rb);
    void rebuild_diseq_and_distinct_watches();
    void enqueue_lazy_pos_prop(CCEquality* eq);
    void enqueue_lazy_neg_prop_diseq(CCEquality* eq, uint32_t diseq_idx, bool swapped);
    void enqueue_lazy_neg_prop_distinct(CCEquality* eq, CCTerm* da, CCTerm* db);
    void explain_eq_impl(CCTerm* a, CCTerm* b, std::vector<Literal>& out,
                         uint32_t edge_gen, uint32_t lit_gen,
                         std::unordered_set<Literal, LiteralHash>& fallback_lits);
    bool mark_lit_seen(Literal lit, uint32_t lit_gen,
                       std::unordered_set<Literal, LiteralHash>& fallback_lits);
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
    std::vector<std::pair<CCTerm*, CCProofEdge>> proof_undo_stack_;
    std::vector<Literal> ext_reasons_arena_;
    std::vector<Literal> pending_ext_arena_;
    std::vector<SigUndo> sig_undo_stack_;
    std::vector<size_t> literal_merge_marks_; // per trail literal pushed to set_literal
    std::vector<DiseqEntry> diseq_stack_;
    std::vector<DiseqPushUndo> diseq_push_undo_;
    std::vector<size_t> literal_diseq_marks_;
    std::vector<PendingMerge> merge_queue_;

    // Dense per-rep watch lists (indexed directly by rep->id())
    std::vector<std::vector<CCEquality*>> eq_watches_;
    std::vector<std::vector<uint32_t>> diseq_watches_;
    std::vector<DistinctGroup> distinct_groups_;
    std::vector<std::vector<DistinctWatch>> distinct_watches_;
    bool eq_watches_dirty_ = false;
    bool has_midsearch_apps_ = false;
    bool has_midsearch_eqs_ = false;
    uint64_t merge_epoch_ = 0;
    uint64_t array_merge_epoch_ = 0;
    uint64_t last_cp_epoch_ = UINT64_MAX;
    size_t last_cp_eq_atoms_ = 0;

    // Flat zero-alloc incremental signature table
    FlatSigTable sig_table_;
    bool sig_dirty_ = true;
    bool parents_dirty_ = false;

    // Pending theory propagations (native lazy CC props + external eager props)
    struct PendingProp {
        Literal lit;
        std::vector<Literal> reasons;
        const IAnnotation* annot = nullptr;
        uint32_t diseq_idx = UINT32_MAX;
        CCTerm* distinct_a = nullptr;
        CCTerm* distinct_b = nullptr;
        bool is_lazy = false;
        bool diseq_swapped = false;
    };
    std::vector<PendingProp> prop_queue_;
    size_t prop_head_ = 0;
    Literal last_prop_lit_;
    bool last_prop_was_lazy_ = false;
    std::unordered_map<Literal, std::pair<std::vector<Literal>, const IAnnotation*>, LiteralHash> prop_reasons_;
    std::vector<Clause*> pending_lemmas_;

    // Push/pop marks
    std::vector<size_t> term_marks_;
    std::vector<size_t> eq_marks_;
    std::vector<size_t> shared_marks_;
    std::vector<size_t> distinct_group_marks_;

    // Scratch & reusable generation-stamped deduplication buffers (zero per-call heap churn)
    uint32_t mark_ctr_ = 1;
    std::vector<uint32_t> edge_seen_gen_;
    uint32_t cur_edge_gen_ = 0;
    std::vector<uint32_t> lit_seen_gen_;
    uint32_t cur_lit_gen_ = 0;
    std::vector<std::pair<CCTerm*, CCTerm*>> explain_pair_buf_;
    std::vector<CCTerm*> reroot_path_buf_;
    std::vector<CCAppTerm*> affected_parents_buf_;
    std::vector<uint32_t> diseq_partner_gen_;
    std::vector<uint32_t> diseq_partner_idx_;
    uint32_t cur_diseq_partner_gen_ = 0;
    mutable std::vector<uint32_t> distinct_mark_gen_;
    mutable std::vector<CCTerm*> distinct_mark_member_;
    mutable uint32_t cur_distinct_gen_ = 0;
    mutable std::vector<CCTerm*> reps_cache_;
    bool need_nelson_oppen_ = false;
    bool offset_equalities_ = true;
    Clause* pending_conflict_ = nullptr;
    std::vector<MergeCallback> merge_listeners_;
    std::vector<AppCallback> app_listeners_;
    std::unique_ptr<CCTriggerNetwork> trigger_net_;
};

} // namespace helix

#pragma once

#include "theory/strings/string_state.hpp"

#include <unordered_map>
#include <vector>

namespace helix::strings {

// Core solver for string word equations, cycles, flat forms, normal forms,
// length-guided & Nielsen splitting, disequality splitting, str.to_code axioms,
// and normal-form length synchronization (cvc5 CAV'14 CoreSolver).
class CoreSolver {
public:
    explicit CoreSolver(StringState& state);

    // Push/pop scoping for persistent split counters.
    void push();
    void pop();
    void backtrack_all();

    // S-Cycle: detect concatenation dependency cycles & build topological EQC order + flat forms.
    Clause* check_cycles();

    // Single-level flat-form containment & forward/backward prefix/suffix unification.
    Clause* check_flat_forms();

    // Phase A of normal-form unification: compute NFs bottom-up, emit immediate conflicts
    // and unit propagations, and buffer split candidates (plus record hard/looping equations).
    Clause* check_normal_forms_eq_prop();

    // Phase B of normal-form unification: emit the highest-priority buffered split lemma.
    Clause* check_normal_forms_eq();

    // Ensure every active String disequality is satisfied by differing lengths or distinct NFs.
    Clause* check_normal_forms_deq();

    // Emit str.to_code range, constant evaluation, and length-1 injectivity axioms.
    Clause* check_codes();

    // Synchronize normal-form component length sums to LinArSolve.
    Clause* check_length_eqc();

    // Topological ordering of String EQCs computed by check_cycles() (leaves first).
    const std::vector<CCTerm*>& ordered_eqcs() const noexcept { return ordered_eqcs_; }

private:
    enum class SplitKind : uint8_t {
        CONST_PROP = 0,      // x = "c_1..c_p" ++ k (multi-char overlap/lower-bound jump, zero branching)
        VAR_PROP = 1,        // x = y ++ k          (single-branch when len(x) > len(y))
        LEN_SPLIT = 2,       // len(x) = len(y) \/ len(x) != len(y)
        EMP_SPLIT = 3,       // x = "" \/ x != ""
        CONST_SPLIT = 4,     // x = "c" ++ k        (single-char when x != "")
        VAR_SPLIT = 5,       // (x = y ++ k \/ y = x ++ k) /\ k != ""
    };

    struct SplitCandidate {
        SplitKind kind = SplitKind::VAR_SPLIT;
        uint32_t index = 0;
        uint32_t depth = 0;
        bool is_rev = false;
        std::vector<Literal> exp;
        Term* concl = nullptr;
        Term* skolem = nullptr;
        CCTerm* parent1 = nullptr;
        CCTerm* parent2 = nullptr;
        bool counts_as_split = true;
    };

    struct FlatForm {
        CCAppTerm* concat = nullptr;
        std::vector<CCTerm*> reps;      // non-empty child representatives
        std::vector<size_t> arg_indices;// original child index in concat
    };

    struct CycleEdge {
        CCAppTerm* concat = nullptr;
        size_t kept_arg = 0;
        CCTerm* parent_rep = nullptr;
        CCTerm* child_rep = nullptr;
    };

    // Cycle DFS helper: detects concat dependency cycles at back-edges & fills ordered_eqcs_.
    void dfs_cycles(CCTerm* rep,
                    std::vector<CCTerm*>& active_stack,
                    std::unordered_set<CCTerm*>& visited,
                    std::vector<CycleEdge>& edge_stack,
                    Clause*& out_conflict);

    Clause* check_flat_form_pair(CCTerm* rep, FlatForm& fa, FlatForm& fb, bool is_rev);

    Clause* normalize_eqc(CCTerm* rep);
    Clause* process_normal_forms_pair(NormalForm& nfi, NormalForm& nfj,
                                      size_t& index, bool is_rev, size_t rproc,
                                      std::vector<Literal>& matched_exp,
                                      const std::vector<Literal>& rev_matched_exp,
                                      bool& out_equal);

    Clause* process_deq(CCTerm* ra, CCTerm* rb, const std::vector<Literal>& len_eq_exp);
    bool process_simple_deq(std::vector<Term*>& nfi, std::vector<Term*>& nfj,
                            CCTerm* ra, CCTerm* rb, size_t& index, bool is_rev,
                            const std::vector<Literal>& len_eq_exp,
                            Clause*& out_conflict, bool& out_emitted);

    bool explain_nonempty(Term* t, std::vector<Literal>& out_exp) const;
    bool can_constant_contain_list(std::string_view const_utf8,
                                   const std::vector<Term*>& comps,
                                   std::vector<Literal>* out_exp = nullptr) const;
    uint32_t bump_eq_split_count(CCTerm* a, CCTerm* b);

    StringState& state_;

    // Per-final_check tables (rebuilt in check_cycles / check_normal_forms_eq_prop)
    std::vector<CCTerm*> ordered_eqcs_;
    std::unordered_map<CCTerm*, std::vector<FlatForm>> eqc_flat_forms_;
    std::vector<SplitCandidate> pending_splits_;

    // Persistent push/pop-scoped split counts per unordered pair of EQC/term IDs
    std::unordered_map<uint64_t, uint32_t> pair_split_counts_;
    std::vector<std::pair<uint64_t, uint32_t>> pair_split_undo_;
    std::vector<size_t> pair_split_marks_;
};

} // namespace helix::strings

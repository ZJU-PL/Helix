#pragma once

#include "dpll/dpll_engine.hpp"
#include "dpll/i_theory.hpp"
#include "logic/term.hpp"
#include "logic/theory.hpp"

#include <cstdint>
#include <deque>
#include <functional>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

namespace helix {
class CClosure;
class CCTerm;
class CCAppTerm;
class Clausifier;
} // namespace helix

namespace helix::specrels {

// Z3-compatible Special Relations Theory plugin for CDCL(T):
//   - (_ partial-order k)          : reflexive, transitive, antisymmetric
//   - (_ linear-order k)           : partial-order + total
//   - (_ piecewise-linear-order k) : disjoint union of linear orders
//   - (_ tree-order k)             : partial-order + linear predecessor chains (forests)
//   - (_ transitive-closure R)     : irreflexive (non-empty path) transitive closure R+
class SpecialRelationsTheory : public ITheory {
public:
    SpecialRelationsTheory(DPLLEngine& engine,
                           CClosure& cc,
                           Clausifier& clausifier);
    ~SpecialRelationsTheory() override = default;

    // Register a special-relation predicate atom `fn(arg0, arg1)` with its Boolean literal `lit`
    // (where `lit` positive means `fn(arg0, arg1) = true`) and its CC application term.
    void register_predicate(Literal lit, CCAppTerm* cc_app, ApplicationTerm* term);

    bool has_relations() const noexcept { return !relations_.empty(); }

    // ITheory interface
    Clause* start_check() override;
    void end_check() override {}
    Clause* set_literal(Literal lit) override;
    void backtrack_literal(Literal lit) override;
    Clause* checkpoint() override;
    Clause* final_check() override;
    Literal get_propagated_literal() override;
    Clause* get_unit_clause(Literal lit) override;
    Literal get_suggestion() override;
    int check_completeness() override;
    void backtrack_start() override;
    void backtrack_all() override;
    void push() override;
    void pop() override;
    std::string name() const override { return "SpecialRelations"; }

    // Model construction & evaluation (called by ModelBuilder after CC class values & UF tables are built).
    struct ModelFunEntry {
        std::vector<Term*> args;
        Term* ret = nullptr;
    };
    struct RelModelData {
        FunctionSymbol* decl = nullptr;
        Theory::SpecialRelationKind kind = Theory::SpecialRelationKind::None;
        FunctionSymbol* tc_base = nullptr;
        std::vector<Term*> values; // canonical concrete model values (deduped via vals_equal)
        // PO / TC: reachability adjacency sets (reach[i] contains j iff R(values[i], values[j]) holds)
        std::vector<std::vector<uint32_t>> reach;
        // LO / PLO: rank & component per value index
        std::vector<uint32_t> rank;
        std::vector<uint32_t> comp;
        // TO: Euler intervals [lo, hi] per value index
        std::vector<uint32_t> lo;
        std::vector<uint32_t> hi;
    };
    using ValueEqFn = std::function<bool(Term*, Term*)>;
    using BaseEvalFn = std::function<Term*(FunctionSymbol*, Term*, Term*)>;

    bool is_tc_base_relation(const FunctionSymbol* fn) const noexcept;

    void build_model(const std::unordered_map<CCTerm*, Term*>& class_vals,
                     const std::unordered_map<FunctionSymbol*, std::vector<ModelFunEntry>>& fun_tables,
                     const ValueEqFn& vals_equal);

    // Evaluate a special-relation application `fn(va, vb)` in the constructed model.
    Term* evaluate_model(FunctionSymbol* fn, Term* va, Term* vb,
                         const ValueEqFn& vals_equal,
                         const BaseEvalFn& eval_base) const;

    // Static evaluator shared with snapshot/translated API models (`model_ref`).
    static Term* evaluate_model_data(Theory& th,
                                     const std::unordered_map<FunctionSymbol*, RelModelData>& data,
                                     FunctionSymbol* fn, Term* va, Term* vb,
                                     const ValueEqFn& vals_equal,
                                     const BaseEvalFn& eval_base);

    std::vector<RelModelData> export_model_data() const;

private:
    struct AtomRec {
        FunctionSymbol* rel = nullptr;
        Theory::SpecialRelationKind kind = Theory::SpecialRelationKind::None;
        Literal pos_lit;
        CCTerm* arg0 = nullptr;
        CCTerm* arg1 = nullptr;
        Term* term0 = nullptr;
        Term* term1 = nullptr;
    };

    struct AssertedAtom {
        size_t atom_idx = 0;
        bool phase = true; // true => R(arg0, arg1), false => not R(arg0, arg1)
        Literal lit;       // trail literal (pos_lit if phase, pos_lit.negate() if !phase)
    };

    struct RelState {
        FunctionSymbol* decl = nullptr;
        Theory::SpecialRelationKind kind = Theory::SpecialRelationKind::None;
        FunctionSymbol* tc_base = nullptr;  // non-null for TransitiveClosure
        FunctionSymbol* next_fun = nullptr; // lazy specrel.next(S, S) -> S for TC unfolding
        std::vector<size_t> atom_indices;   // indices into atoms_ (scoped with push/pop)
    };

    struct PendingProp {
        Literal lit;
        std::vector<Literal> reasons; // true trail literals justifying `lit`
    };

    struct Forest {
        struct Choice {
            uint32_t v1 = 0;
            uint32_t v2 = 0;
            uint32_t w = 0;
        };
        std::vector<uint32_t> parent; // UINT32_MAX for roots
        std::vector<uint32_t> choice; // UINT32_MAX if parent is a direct graph predecessor
        std::vector<uint32_t> lo;
        std::vector<uint32_t> hi;
        std::vector<Choice> choices;

        bool is_ancestor(uint32_t c1, uint32_t c2) const noexcept {
            while (c2 != c1 && c2 != UINT32_MAX) {
                c2 = parent[c2];
            }
            return c2 == c1;
        }
    };

    // Per-relation check helpers (return non-null Clause* on conflict, or set out_progress=true
    // when an equality/axiom/suggestion was queued).
    Clause* check_po(RelState& rel, bool full, bool& out_progress);
    Clause* check_lo(RelState& rel, bool full, bool& out_progress);
    Clause* check_plo(RelState& rel, bool full, bool& out_progress);
    Clause* check_to(RelState& rel, bool full, bool& out_progress);
    Clause* check_tc(RelState& rel, bool full, bool& out_progress);

    // Helpers
    RelState& get_or_create_rel(FunctionSymbol* decl);
    FunctionSymbol* get_or_create_next_fun(RelState& rel);
    void collect_active_atoms(const RelState& rel,
                              std::vector<AssertedAtom>& out_pos,
                              std::vector<AssertedAtom>& out_neg) const;
    void explain_bridge(CCTerm* a, CCTerm* b, std::vector<Literal>& out_reasons);
    Clause* make_conflict_clause(const std::vector<Literal>& true_reasons);
    Clause* emit_antisym_equality(CCTerm* a, CCTerm* b,
                                  const std::vector<Literal>& true_reasons,
                                  bool& out_progress);
    Clause* emit_strict_disequality(CCTerm* a, CCTerm* b,
                                    const std::vector<Literal>& true_reasons,
                                    bool& out_progress);
    static bool is_interpreted_domain(const FunctionSymbol* rel) noexcept;
    void queue_propagation(Literal lit, std::vector<Literal> true_reasons);
    bool is_transitive_rel(FunctionSymbol* f) const noexcept;
    uint32_t next_chain_depth(Term* t, FunctionSymbol* next_fn, Term* dst) const noexcept;

    DPLLEngine& engine_;
    CClosure& cc_;
    Clausifier& clausifier_;
    Theory& th_;

    std::vector<AtomRec> atoms_;
    std::unordered_map<DPLLAtom*, std::vector<size_t>> dpll_atom_to_recs_;
    std::unordered_map<FunctionSymbol*, std::unique_ptr<RelState>> relations_;
    std::vector<FunctionSymbol*> relation_order_;

    // Deduplication caches for dynamically added TC / TO clauses (scoped with push/pop)
    std::unordered_set<std::string> emitted_tc_unfold_;
    std::vector<std::string> emitted_tc_unfold_order_;
    std::unordered_set<std::string> emitted_tc_incl_;
    std::vector<std::string> emitted_tc_incl_order_;
    std::unordered_set<std::string> emitted_to_choice_;
    std::vector<std::string> emitted_to_choice_order_;

    // Scope marks for push()/pop()
    struct ScopeMark {
        size_t atoms_mark = 0;
        size_t tc_unfold_mark = 0;
        size_t tc_incl_mark = 0;
        size_t to_choice_mark = 0;
    };
    std::vector<ScopeMark> scope_marks_;

    // Propagation & suggestion queues
    std::deque<PendingProp> prop_queue_;
    std::unordered_map<Literal, std::vector<Literal>, LiteralHash> prop_reasons_;
    Literal pending_suggestion_;
    bool dirty_ = false;
    bool hit_incomplete_ = false;
    uint64_t last_cc_epoch_ = UINT64_MAX;

    // Built model data (populated by build_model())
    std::unordered_map<FunctionSymbol*, RelModelData> model_data_;
};

} // namespace helix::specrels

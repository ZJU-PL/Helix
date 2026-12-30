#pragma once

#include "convert/smt_affine_term.hpp"
#include "dpll/dpll_engine.hpp"
#include "dpll/i_theory.hpp"
#include "theory/cclosure/cc_term.hpp"
#include "theory/linar/diophantine_systems.hpp"
#include "theory/linar/integrality_constraints.hpp"
#include "theory/linar/lin_var.hpp"
#include "theory/nl/nonlinear_solve.hpp"
#include "theory/linar/offset_equalities.hpp"

#include <algorithm>
#include <cstdint>
#include <memory>
#include <unordered_map>
#include <unordered_set>
#include <vector>

namespace helix {

class CClosure;
class BoundConstraint;
class LAEquality;

// Farkas proof annotation for linear arithmetic lemmas (used by proofs & LAInterpolator).
class LAAnnotation : public IAnnotation {
public:
    struct Entry {
        Literal lit;
        Rational coeff; // positive Farkas multiplier proving sum(coeff * lit) is false
    };

    explicit LAAnnotation(std::string_view rule = "LA") : rule_(rule) {}
    void add(Literal lit, Rational coeff) { entries_.push_back({lit, std::move(coeff)}); }
    const std::vector<Entry>& entries() const noexcept { return entries_; }
    const std::string& rule() const noexcept { return rule_; }
    bool is_la() const noexcept override { return true; }
    std::string to_string() const override { return rule_; }

private:
    std::string rule_;
    std::vector<Entry> entries_;
};

// A linear variable (either a base SMT term or a slack variable representing a linear combination).
struct LinVar {
    uint32_t id = 0;
    bool is_int = false;
    bool is_slack = false;
    bool is_basic = false;
    int32_t basic_row = -1; // index in rows_ if is_basic
    Term* term = nullptr;   // nullptr for unnamed slack
    std::vector<std::pair<uint32_t, Rational>> def; // for slack: var_id -> coeff

    // Current assignment in Simplex model (r + eps*delta)
    ExactInfinitesimalNumber value;

    // Active bounds
    InfinitesimalNumber lower = InfinitesimalNumber::negative_infinity();
    InfinitesimalNumber upper = InfinitesimalNumber::positive_infinity();
    Literal lower_reason;
    Literal upper_reason;
    bool lower_is_strict = false;
    bool upper_is_strict = false;

    // Bound atoms defined over this variable (sorted ascending by bound/value for propagation)
    std::vector<BoundConstraint*> bounds;
    std::vector<LAEquality*> equalities;
    bool lower_bounds_dirty = false; // true if a bound < lower was added while lower was finite
    bool upper_bounds_dirty = false; // true if a bound >= upper was added while upper was finite
    bool lower_eqs_dirty = false;    // true if an equality < lower was added while lower was finite
    bool upper_eqs_dirty = false;    // true if an equality > upper was added while upper was finite

    // Column occurrence set: (row_idx, pos_in_row) of basic rows containing this non-basic var
    struct ColEntry {
        uint32_t row_idx;
        uint32_t pos;
    };
    std::vector<ColEntry> col_rows;

    // Shared CC term if Nelson-Oppen shared
    CCTerm* cc_term = nullptr;
};

// Represents (var <= bound).
// For Real: positive lit => var <= bound; negative lit => var >= bound + eps (i.e. var > bound).
// For Int:  bound is integer; positive lit => var <= bound; negative lit => var >= bound + 1.
class BoundConstraint : public DPLLAtom {
public:
    BoundConstraint(LinVar* var, InfinitesimalNumber bound, uint32_t stack_level, Term* smt_term) noexcept
        : DPLLAtom(AtomKind::BoundConstraint, stack_level,
                   static_cast<int32_t>(var->id * 0x9e3779b1u ^ bound.real().hash_code())),
          var_(var), bound_(std::move(bound)), smt_term_(smt_term) {}

    LinVar* var() const noexcept { return var_; }
    const InfinitesimalNumber& bound() const noexcept { return bound_; }
    InfinitesimalNumber neg_lower_bound() const {
        if (var_->is_int) {
            return InfinitesimalNumber(bound_.real().add(Rational::one()), 0);
        }
        return InfinitesimalNumber(bound_.real(), bound_.eps() + 1);
    }
    Term* get_smt_formula(Theory&) override { return smt_term_; }
    Term* smt_term() const noexcept { return smt_term_; }
    std::string to_string() const override;

private:
    LinVar* var_;
    InfinitesimalNumber bound_;
    Term* smt_term_;
};

// Represents (var = value).
class LAEquality : public DPLLAtom {
public:
    LAEquality(LinVar* var, Rational value, uint32_t stack_level, Term* smt_term) noexcept
        : DPLLAtom(AtomKind::LAEquality, stack_level,
                   static_cast<int32_t>(var->id * 0x85ebca6bu ^ value.hash_code())),
          var_(var), value_(std::move(value)), smt_term_(smt_term) {}

    LinVar* var() const noexcept { return var_; }
    const Rational& value() const noexcept { return value_; }
    Term* get_smt_formula(Theory&) override { return smt_term_; }
    Term* smt_term() const noexcept { return smt_term_; }
    // Scale factor relating normalized SMT `(lhs - rhs)` (with `lhs->id() <= rhs->id()`)
    // to `(var - value)`: `norm_smt_diff = smt_scale * (var - value)`. Zero if unknown.
    void set_smt_scale(Rational s) noexcept { smt_scale_ = std::move(s); }
    const Rational& smt_scale() const noexcept { return smt_scale_; }
    std::string to_string() const override;

    // Companion bounds: var <= value, var >= value
    BoundConstraint* le_bound = nullptr;
    BoundConstraint* ge_bound = nullptr; // negated => var >= value (i.e. neg of var <= value - 1 or value - eps)
    CCEquality* cc_eq = nullptr;

private:
    LinVar* var_;
    Rational value_;
    Term* smt_term_;
    Rational smt_scale_ = Rational::zero();
};

// Full Dutertre-de Moura Simplex solver for QF_LIA / QF_LRA / QF_LIRA / IDL / RDL
// with exact infinitesimal numbers, Farkas conflict explanations, integer branch-and-bound
// + GCD checks, and Nelson-Oppen equality sharing with CClosure.
class LinArSolve : public ITheory {
public:
    explicit LinArSolve(DPLLEngine& engine, CClosure* cc = nullptr);
    ~LinArSolve() override;

    void set_cclosure(CClosure* cc) noexcept { cc_ = cc; }
    void set_diophantine_enabled(bool e) noexcept { diophantine_enabled_ = e; }
    void set_transitive_prop(bool e) noexcept { transitive_prop_ = e; }
    void set_record_farkas(bool enable) noexcept {
        record_farkas_ = enable;
        if (enable) {
            recent_farkas_.clear();
            recent_farkas_ptrs_.clear();
        }
    }
    const std::vector<std::unique_ptr<LAAnnotation>>& recent_farkas() const noexcept {
        return recent_farkas_;
    }
    const std::vector<const LAAnnotation*>& recent_farkas_ptrs() const noexcept {
        return recent_farkas_ptrs_;
    }
    SMTAffineTerm linvar_to_affine(const LinVar* v) const {
        SMTAffineTerm out;
        if (!v) return out;
        if (v->term) {
            out.add(Rational::one(), v->term);
            return out;
        }
        for (const auto& [vid, coeff] : v->def) {
            if (vid < vars_.size() && vars_[vid]->term) {
                out.add(coeff, vars_[vid]->term);
            }
        }
        return out;
    }

    // Build / retrieve variables and constraints from normalized SMTAffineTerm
    LinVar* get_or_create_base_var(Term* t);
    LinVar* get_or_create_affine_var(const SMTAffineTerm& aff, bool is_int, Rational& out_offset, Rational& out_scale);
    LinVar* find_existing_affine_var(const SMTAffineTerm& aff, Rational& out_offset, Rational& out_scale) const;
    BoundConstraint* create_bound(const SMTAffineTerm& lhs_minus_rhs, bool is_strict, bool is_int, Term* smt_term);
    Literal create_bound_lit(const SMTAffineTerm& lhs_minus_rhs, bool is_strict, bool is_int, Term* smt_term);
    LAEquality* create_equality(const SMTAffineTerm& lhs_minus_rhs, bool is_int, Term* smt_term);

    // Nonlinear arithmetic registration (Incremental Linearization)
    void register_nl_mul(Term* prod, const std::vector<Term*>& factors) { nl_.register_mul(prod, factors); }
    void register_nl_divmod(Term* a, Term* b, Term* div_t, Term* mod_t) { nl_.register_divmod(a, b, div_t, mod_t); }
    void register_nl_divide(Term* a, Term* b, Term* q_t) { nl_.register_divide(a, b, q_t); }
    bool nl_all_satisfied() const noexcept { return nl_.all_satisfied(); }
    bool nl_has_constraints() const noexcept { return nl_.has_constraints(); }
    void collect_nl_terms(std::unordered_set<Term*, TermPtrHash, TermPtrEq>& out) const { nl_.collect_nl_terms(out); }

    // Register shared numeric term between CClosure and LinArSolve
    void add_shared_term(CCTerm* cc_term, const SMTAffineTerm& aff);

    // Direct model lookup after SAT (returns exact finite Rational by picking safe small delta > 0)
    Rational get_model_value(Term* t);
    Rational get_var_value(LinVar* v);
    bool has_var(Term* t) const;
    bool has_pending_suggestion() const noexcept {
        return !suggested_lit_.is_null() || prop_head_ < prop_queue_.size();
    }
    bool has_non_integral_int_var();
    bool has_int_vars() const noexcept {
        for (const LinVar* v : vars_) {
            if (v->is_int) return true;
        }
        return false;
    }
    bool has_fractional_or_eps_int_var() const noexcept {
        for (const LinVar* v : vars_) {
            if (v->is_int && (!v->value.eps().is_zero() || !v->value.real().is_integral())) {
                return true;
            }
        }
        return false;
    }
    bool has_active_diseqs() const noexcept { return !active_diseqs_.empty(); }
    bool has_violated_active_diseq() const noexcept {
        for (Literal dlit : active_diseqs_) {
            const auto* eq = static_cast<const LAEquality*>(dlit.get_atom());
            const LinVar* v = eq->var();
            if (v->value.eps().is_zero() && v->value.real() == eq->value()) {
                return true;
            }
        }
        return false;
    }
    LinVar* find_base_var(Term* t) const {
        auto it = base_var_map_.find(t);
        return it == base_var_map_.end() ? nullptr : it->second;
    }
    struct OptResult {
        enum Status : uint8_t { UNBOUNDED = 0, OPTIMAL = 1, FAILED = 2 };
        Status status = FAILED;
        ExactInfinitesimalNumber value;
    };
    // Exact Phase II Simplex maximization of `obj_var` over the current feasible tableau.
    // Preserves all active bounds and tableau feasibility invariant (lower <= value <= upper).
    OptResult optimize_var_max(LinVar* obj_var);
    // Return pairs of shared numeric terms belonging to the same active CClosure equivalence
    // class so OMT can enforce Nelson-Oppen shared equalities before certifying rays/suprema.
    std::vector<std::pair<Term*, Term*>> active_shared_equalities() const;
    // Attempts to shift a single non-basic variable so that `target` takes exact value `desired_val`,
    // while strictly preserving all Simplex bounds, integrality, active disequalities, Nelson-Oppen
    // shared terms, and all variables in `protected_vars` (except `target` itself).
    bool try_patch_var_value(LinVar* target, const Rational& desired_val,
                             const std::unordered_set<uint32_t>& protected_vars);
    const std::vector<LinVar*>& vars() const noexcept { return vars_; }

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
    Literal select_polarity(Literal lit) override;
    int check_completeness() override {
        return (nl_.has_constraints() && !nl_.all_satisfied())
            ? DPLLEngine::INCOMPLETE_THEORY
            : DPLLEngine::COMPLETE;
    }
    void increased_decide_level(int level) override;
    void decreased_decide_level(int level) override;
    void backtrack_start() override;
    Clause* backtrack_complete() override;
    void backtrack_all() override;
    void remove_atom(DPLLAtom* atom) override;
    void push() override;
    void pop() override;
    std::string name() const override { return "LinArSolve"; }

    // Stats
    uint64_t num_pivots() const noexcept { return num_pivots_; }
    uint64_t num_cuts() const noexcept { return num_cuts_; }

private:
    struct TableauRow {
        uint32_t basic_var = 0;
        std::vector<uint32_t> idx;     // strictly sorted nonbasic var_ids
        std::vector<uint32_t> col_pos; // parallel index into vars_[idx[k]]->col_rows
        std::vector<Rational> coeff;   // parallel nonzero Rational coefficients

        size_t size() const noexcept { return idx.size(); }
        bool empty() const noexcept { return idx.empty(); }
        size_t find_pos(uint32_t vid) const noexcept {
            auto it = std::lower_bound(idx.begin(), idx.end(), vid);
            return (it != idx.end() && *it == vid)
                ? static_cast<size_t>(it - idx.begin()) : idx.size();
        }
        const Rational* find_ptr(uint32_t vid) const noexcept {
            size_t p = find_pos(vid);
            return p < idx.size() ? &coeff[p] : nullptr;
        }
    };

    struct BoundUndo {
        uint32_t var_id;
        bool is_lower;
        InfinitesimalNumber old_bound;
        Literal old_reason;
        bool old_strict;
        bool old_bounds_dirty;
        bool old_eqs_dirty;
    };

    struct LiteralMark {
        size_t bound_undo_pos;
        size_t offset_mark;
    };

    // Core Simplex operations
    LinVar* create_var_internal(bool is_int, bool is_slack, Term* term);
    LinVar* find_or_create_slack(const std::vector<std::pair<uint32_t, Rational>>& norm_def, bool is_int);
    Clause* assert_lower(LinVar* v, const InfinitesimalNumber& bound, Literal reason, bool strict);
    Clause* assert_upper(LinVar* v, const InfinitesimalNumber& bound, Literal reason, bool strict);
    void update_nonbasic_value(LinVar* v, const ExactInfinitesimalNumber& new_val);
    void pivot(uint32_t row_idx, uint32_t entering_var, size_t epos);
    Clause* try_soi_step(bool& out_pivoted);
    Clause* solve_simplex();
    Clause* make_row_conflict(const TableauRow& row, bool violated_lower);
    void propagate_bounds_for_var(LinVar* v, bool is_lower, const InfinitesimalNumber& old_bound);
    void propagate_row_bounds_for_var(LinVar* v);
    void compute_model_delta();
    uint32_t next_work_gen();
    uint32_t next_soi_gen();
    uint32_t next_lit_stamp();
    bool mark_seen_lit(Literal lit, uint32_t gen);

    // Integer & equality handling
    Clause* check_integer_gcd(LinVar* v);
    bool try_period_phase_tighten();
    Clause* check_diophantine_system();
    Clause* notify_offset_eq_tight(LinVar* v, const Rational& val, Literal reason);
    bool generate_hnf_cut();
    Clause* check_integer_feasibility();
    Clause* check_disequalities();
    void mutate_shared_collisions(const std::vector<size_t>& active);
    Clause* check_nelson_oppen();
    Clause* make_gomory_or_branch_cut(LinVar* basic_v, const TableauRow& row);

    // Helper: create a bound constraint directly on an existing LinVar
    BoundConstraint* get_or_create_var_bound(LinVar* v, const InfinitesimalNumber& b);
    LAEquality* get_or_create_var_eq(LinVar* v, const Rational& val);

    uint32_t add_col_entry(uint32_t var_id, uint32_t row_idx, uint32_t pos);
    void remove_col_entry(uint32_t var_id, uint32_t row_idx, uint32_t col_pos);
    void sync_row_oob(uint32_t row_idx);
    LAAnnotation* make_la_annot(std::string_view rule);
    LAAnnotation* make_conflict_la_annot(std::string_view rule);
    const TautologyAnnotation* taut_eq() const noexcept;
    const TautologyAnnotation* taut_em() const noexcept;
    const TautologyAnnotation* taut_share() const noexcept;

    DPLLEngine& engine_;
    CClosure* cc_ = nullptr;

    std::vector<std::unique_ptr<LinVar>> owned_vars_;
    std::vector<std::unique_ptr<BoundConstraint>> owned_bounds_;
    std::vector<std::unique_ptr<LAEquality>> owned_eqs_;
    std::vector<LinVar*> vars_;
    std::vector<BoundConstraint*> all_bounds_;
    std::vector<LAEquality*> all_eqs_;
    std::vector<TableauRow> rows_;

    struct BoundKey {
        uint32_t vid;
        InfinitesimalNumber b;
        bool operator==(const BoundKey& o) const noexcept {
            return vid == o.vid && b.eps() == o.b.eps() && b.real() == o.b.real();
        }
    };
    struct BoundKeyHash {
        size_t operator()(const BoundKey& k) const noexcept {
            uint64_t h = hash_utils::hash_jenkins(k.vid, static_cast<uint32_t>(k.b.eps() + 16));
            return hash_utils::hash_jenkins(static_cast<uint32_t>(h), k.b.real().hash_code());
        }
    };
    struct EqKey {
        uint32_t vid;
        Rational val;
        bool operator==(const EqKey& o) const noexcept {
            return vid == o.vid && val == o.val;
        }
    };
    struct EqKeyHash {
        size_t operator()(const EqKey& k) const noexcept {
            return hash_utils::hash_jenkins(k.vid, k.val.hash_code());
        }
    };
    struct SlackKey {
        std::vector<std::pair<uint32_t, Rational>> def;
        bool operator==(const SlackKey& o) const noexcept {
            return def == o.def;
        }
        bool operator==(const std::vector<std::pair<uint32_t, Rational>>& o) const noexcept {
            return def == o;
        }
    };
    struct SlackKeyHash {
        using is_transparent = void;
        size_t operator()(const std::vector<std::pair<uint32_t, Rational>>& def) const noexcept {
            uint32_t h = 0x811c9dc5u;
            for (const auto& [vid, coeff] : def) {
                h = hash_utils::hash_jenkins(h, vid);
                h = hash_utils::hash_jenkins(h, coeff.hash_code());
            }
            return h;
        }
        size_t operator()(const SlackKey& k) const noexcept {
            return (*this)(k.def);
        }
    };
    struct SlackKeyEq {
        using is_transparent = void;
        bool operator()(const SlackKey& a, const SlackKey& b) const noexcept { return a.def == b.def; }
        bool operator()(const SlackKey& a, const std::vector<std::pair<uint32_t, Rational>>& b) const noexcept { return a.def == b; }
        bool operator()(const std::vector<std::pair<uint32_t, Rational>>& a, const SlackKey& b) const noexcept { return a == b.def; }
    };

    std::unordered_map<Term*, LinVar*, TermPtrHash, TermPtrEq> base_var_map_;
    std::unordered_map<SlackKey, LinVar*, SlackKeyHash, SlackKeyEq> slack_map_;
    std::unordered_map<BoundKey, BoundConstraint*, BoundKeyHash> bound_map_;
    std::unordered_map<EqKey, LAEquality*, EqKeyHash> eq_map_;

    // Shared terms (cc_term, var, offset)
    struct SharedEntry {
        CCTerm* cc_term;
        LinVar* var;
        Rational offset;
        bool is_def_affine = false;
        mutable bool aff_ready = false;
        mutable SMTAffineTerm cached_aff;
    };
    std::vector<SharedEntry> shared_entries_;
    std::unordered_set<uint32_t> shared_cc_ids_;
    std::unordered_set<uint64_t> no_split_seen_;
    std::unordered_set<uint32_t> diseq_split_seen_;
    std::vector<Literal> active_diseqs_;
    std::vector<size_t> literal_diseq_marks_;

    // Undo trail
    std::vector<BoundUndo> bound_undo_;
    std::vector<LiteralMark> literal_marks_;

    // Pending propagations
    struct PendingProp {
        Literal lit;
        std::vector<Literal> reasons;
        const IAnnotation* annot;
    };
    std::vector<PendingProp> prop_queue_;
    size_t prop_head_ = 0;
    std::unordered_map<Literal, std::pair<std::vector<Literal>, const IAnnotation*>, LiteralHash> prop_reasons_;

    // Model extraction epsilon
    Rational model_delta_ = Rational::value_of(1, 1);
    bool model_delta_valid_ = false;
    bool simplex_dirty_ = false;
    Literal suggested_lit_;

    // Push/pop marks
    std::vector<size_t> var_marks_;
    std::vector<size_t> row_marks_;
    std::vector<size_t> bound_marks_;
    std::vector<size_t> eq_marks_;
    std::vector<size_t> shared_marks_;

    // Stats & Bland threshold
    uint64_t num_pivots_ = 0;
    uint64_t num_cuts_ = 0;

    // Reusable scratch buffers (avoid per-pivot / per-SOI / per-clause heap churn)
    mutable std::vector<std::pair<uint32_t, Rational>> aff_def_buf_;
    std::vector<uint32_t> pivot_idx_buf_;
    std::vector<uint32_t> pivot_colpos_buf_;
    std::vector<Rational> pivot_coeff_buf_;
    std::vector<LinVar::ColEntry> pivot_other_rows_;
    std::vector<std::pair<uint32_t, size_t>> no_by_rep_buf_;
    std::vector<std::pair<Rational, size_t>> no_by_val_buf_;
    std::vector<size_t> no_active_buf_;
    std::vector<uint8_t> no_shared_mult_buf_;
    std::vector<Rational> work_vals_;
    std::vector<uint32_t> work_gen_;
    std::vector<uint32_t> work_ids_;
    uint32_t work_cur_gen_ = 0;
    struct OobRow { uint32_t ridx; bool lower; };
    std::vector<OobRow> soi_oobs_;
    std::vector<Rational> soi_grad_vals_;
    std::vector<uint32_t> soi_grad_gen_;
    std::vector<uint32_t> soi_grad_ids_;
    uint32_t soi_cur_gen_ = 0;
    std::vector<int8_t> row_oob_dir_;
    std::vector<uint32_t> row_oob_pos_;
    std::vector<uint32_t> oob_rows_;
    std::vector<uint32_t> seen_lit_stamp_;
    uint32_t seen_lit_gen_ = 0;

    // Nonlinear arithmetic refinement solver (NIA / NRA)
    NonlinearSolve nl_;

    // Extended simplex solvers & propagation flags
    bool diophantine_enabled_ = true;
    bool transitive_prop_ = false;
    bool record_farkas_ = false;
    std::vector<std::unique_ptr<LAAnnotation>> recent_farkas_;
    std::vector<const LAAnnotation*> recent_farkas_ptrs_;
    OffsetEqualityTable offset_eq_;
    std::vector<Literal> offset_reason_lits_;
    std::vector<size_t> offset_reason_marks_;
    std::vector<size_t> offset_undo_marks_;
};

} // namespace helix

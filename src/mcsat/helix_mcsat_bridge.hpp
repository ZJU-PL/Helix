#pragma once

#include "logic/term.hpp"
#include "logic/theory.hpp"
#include "mcsat/mcsat_solver.hpp"
#include "model/model.hpp"
#include "util/logger.hpp"
#include "util/timeout.hpp"

#include <cstdint>
#include <memory>
#include <span>
#include <string>
#include <string_view>
#include <unordered_map>
#include <unordered_set>
#include <vector>

namespace helix::mcsat {

enum class BridgeResult : uint8_t {
    UNSAT = 0,
    UNKNOWN = 1,
    SAT = 2,
    UNSUPPORTED = 3,
};

// Recognizes a `(root-obj <poly-in-x> <1-based-index>)` real algebraic value term.
bool is_root_obj_term(const Term* t) noexcept;

// Parses a `(root-obj <poly-in-x> <1-based-index>)` term into an exact LibPoly McsatValue.
bool root_obj_to_mcsat_value(const Term* t, McsatValue& out);

// Converts an exact McsatValue (bool, rational, or algebraic) to a Helix Term of `sort`.
Term* mcsat_value_to_helix_term(Theory& th, const McsatValue& v, Sort* sort);

// Bridge between Helix's SMT-LIB 2.6 AST (Theory / Term*) and the independent McsatSolver.
//
// Supports:
//   - QF_NRA, QF_NIA, QF_NIRA (and pure QF Bool/Int/Real formulas under ALL or :mcsat=on)
//   - Full incremental push()/pop(), check_sat(), check_sat_assuming(), get_unsat_assumptions()
//   - All SMT-LIB Core/Ints/Reals/Reals_Ints operators:
//     not, and, or, xor, =>, =, distinct, ite, +, -, *, /, div, mod, abs,
//     to_real, to_int, is_int, <, <=, >, >=, divisible, let, define-fun, annotations
//   - Exact LibPoly algebraic-number model evaluation, assertion checking, and model formatting
class HelixMcsatBridge {
public:
    HelixMcsatBridge(Theory& th, LogProxy& logger, TerminationRequest* term_req = nullptr);
    ~HelixMcsatBridge() = default;

    HelixMcsatBridge(const HelixMcsatBridge&) = delete;
    HelixMcsatBridge& operator=(const HelixMcsatBridge&) = delete;

    // Checks whether `assertions` + `assumptions` under `th.logic()` can/should run on MCSAT.
    // `mode` is "auto", "on", or "off".
    static bool can_handle(const Theory& th,
                           std::span<Term* const> assertions,
                           std::span<Term* const> assumptions,
                           std::string_view mode);

    McsatOptions& options() noexcept { return solver_.options(); }
    const McsatOptions& options() const noexcept { return solver_.options(); }

    void push();
    void pop(uint32_t levels = 1);
    void pop_to(uint32_t target_level);
    void reset();

    BridgeResult solve(std::span<Term* const> assertions,
                       std::span<const size_t> assertion_marks,
                       std::span<Term* const> assumptions);

    const std::vector<Term*>& unsat_assumptions() const noexcept { return unsat_assumptions_; }

    // Exact model evaluation & verification after SAT.
    Term* evaluate(Term* t);
    bool check_assertions(std::span<Term* const> assertions, std::string& out_error);
    std::string format_model();
    std::vector<ModelBuilder::FuncInterpData> get_model_func_interps();
    std::vector<std::pair<Sort*, std::vector<Term*>>> get_model_sort_universes();
    std::vector<ModelBuilder::DivZeroEntry> get_model_div_zero_interps();

    const McsatSolver& solver() const noexcept { return solver_; }

private:
    struct PairRPolyKey {
        RationalPoly a;
        RationalPoly b;
        bool operator==(const PairRPolyKey& o) const noexcept { return a == o.a && b == o.b; }
    };
    struct PairRPolyKeyHash {
        size_t operator()(const PairRPolyKey& k) const noexcept {
            return k.a.hash() ^ (k.b.hash() * 0x9e3779b97f4a7c15ULL + 0x9e3779b9ULL);
        }
    };
    struct RPolyKeyHash {
        size_t operator()(const RationalPoly& k) const noexcept { return k.hash(); }
    };

    struct RDivEntry {
        RationalPoly a;
        RationalPoly b;
        TermId q_var = kNullTerm;
    };
    struct IDivEntry {
        RationalPoly a;
        RationalPoly b;
        TermId q_var = kNullTerm;
        TermId r_var = kNullTerm;
    };
    struct ConstModInfo {
        RationalPoly orig_a;
        BigInt modulus;
        TermId q_var = kNullTerm;
    };
    struct BridgeScope {
        size_t synced_assertions = 0;
        size_t rdiv_size = 0;
        size_t idiv_size = 0;
        size_t emitted_axioms_size = 0;
    };

    struct ConstDivCmpRewrite {
        Term* a_term = nullptr;
        BigInt modulus;
        std::vector<Term*> e_pos;
        std::vector<Term*> e_neg;
        // 0: E <= div, 1: E < div, 2: E >= div, 3: E > div, 4: E == div
        uint8_t cmp_kind = 0;
    };

    struct TranslateCache {
        std::unordered_map<Term*, TermId> bool_memo;
        std::unordered_map<Term*, RationalPoly> arith_memo;
        std::unordered_map<Term*, CanonicalPoly> ff_memo;
        std::unordered_map<Term*, TermId> term_memo; // UNINTERP and ARRAY sorts
        std::unordered_map<Term*, ConstDivCmpRewrite> div_rewrites;
    };
    struct PurifyArithKey {
        RationalPoly poly;
        bool is_int = false;
        bool operator==(const PurifyArithKey& o) const noexcept {
            return is_int == o.is_int && poly == o.poly;
        }
    };
    struct PurifyArithKeyHash {
        size_t operator()(const PurifyArithKey& k) const noexcept {
            return k.poly.hash() ^ (k.is_int ? 0x9e3779b97f4a7c15ULL : 0ULL);
        }
    };
    struct PurifyFfKey {
        McsatSortId sort_id = kNullSort;
        CanonicalPoly poly;
        bool operator==(const PurifyFfKey& o) const noexcept {
            return sort_id == o.sort_id && poly == o.poly;
        }
    };
    struct PurifyFfKeyHash {
        size_t operator()(const PurifyFfKey& k) const noexcept {
            return k.poly.hash() ^ (static_cast<size_t>(k.sort_id) * 0x9e3779b97f4a7c15ULL);
        }
    };
    struct ConcreteArray;
    struct ConcreteVal {
        bool is_array = false;
        McsatValue scalar;
        std::shared_ptr<ConcreteArray> arr;

        static ConcreteVal from_scalar(McsatValue v) {
            ConcreteVal c;
            c.is_array = false;
            c.scalar = std::move(v);
            return c;
        }
        static ConcreteVal from_array(std::shared_ptr<ConcreteArray> a) {
            ConcreteVal c;
            c.is_array = true;
            c.arr = std::move(a);
            return c;
        }
        bool operator==(const ConcreteVal& o) const noexcept;
        bool operator!=(const ConcreteVal& o) const noexcept { return !(*this == o); }
    };
    struct ConcreteArray {
        Sort* sort = nullptr;
        ConcreteVal default_val;
        std::vector<std::pair<ConcreteVal, ConcreteVal>> overrides;

        ConcreteVal read(const ConcreteVal& idx) const;
        void write(const ConcreteVal& idx, const ConcreteVal& val);
        bool equals_extensional(const ConcreteArray& o) const noexcept;
    };
    struct UfModelEntry {
        std::vector<ConcreteVal> args;
        ConcreteVal result;
    };
    struct PolyEvalState {
        lp_variable_db_t* vdb = nullptr;
        lp_variable_order_t* order = nullptr;
        lp_polynomial_context_t* ctx = nullptr;
        lp_assignment_t* assign = nullptr;
        std::unordered_map<Term*, uint32_t> term_to_leaf;
        std::vector<lp_variable_t> leaf_to_lp;
        std::unordered_map<Term*, RationalPoly> poly_memo;

        PolyEvalState() = default;
        ~PolyEvalState();
        PolyEvalState(const PolyEvalState&) = delete;
        PolyEvalState& operator=(const PolyEvalState&) = delete;

        void ensure_init();
        TermId get_or_add_leaf(Term* key, const McsatValue& val);
    };
    struct EvalCache {
        std::unordered_map<Term*, bool> bool_memo;
        std::unordered_map<Term*, McsatValue> arith_memo;
        std::unordered_map<Term*, ConcreteVal> term_memo; // UNINTERP and ARRAY sorts
        bool use_poly_cmp = false;
        PolyEvalState poly_eval;
    };

    Term* normalize_helix_term(Term* t);
    void translate_dag(Term* root, TranslateCache& cache, std::vector<TermId>& side_axioms);
    TermId translate_bool_root(Term* t, TranslateCache& cache, std::vector<TermId>& side_axioms);

    McsatSortId get_or_create_mcsat_sort(Sort* s);
    FuncSymId get_or_create_mcsat_func(FunctionSymbol* fn);
    TermId get_or_create_bool_var(Term* helix_const);
    TermId get_or_create_arith_var(Term* helix_const, bool is_int);
    TermId get_or_create_ff_var(Term* helix_const, Sort* sort);
    TermId get_or_create_uninterp_var(Term* helix_const, Sort* sort);
    TermId purify_arith_arg(const RationalPoly& rp, bool is_int_sort,
                            std::vector<TermId>& side_axioms);
    TermId purify_ff_arg(const CanonicalPoly& fp, Sort* ff_sort,
                         std::vector<TermId>& side_axioms);
    void track_array_term(TermId mt, Sort* arr_sort);
    RationalPoly translate_to_int(const RationalPoly& arg, std::vector<TermId>& side_axioms);
    RationalPoly translate_rdiv(const RationalPoly& a, const RationalPoly& b,
                                std::vector<TermId>& side_axioms);
    std::pair<RationalPoly, RationalPoly> translate_idivmod(const RationalPoly& a,
                                                            const RationalPoly& b,
                                                            std::vector<TermId>& side_axioms,
                                                            bool need_div = true,
                                                            bool need_mod = true);

    bool sync_assertions(std::span<Term* const> assertions,
                         std::span<const size_t> assertion_marks);

    // Concrete UF & extensional Array model construction
    void invalidate_model();
    void ensure_uf_array_model();
    bool get_mcsat_scalar_value(TermId tid, McsatValue& out) const;
    bool get_mcsat_concrete_value(TermId tid, Sort* sort, ConcreteVal& out) const;
    ConcreteVal default_concrete_val(Sort* sort) const;
    ConcreteVal pick_different_val(Sort* sort, const std::vector<ConcreteVal>& avoid) const;
    Term* concrete_val_to_helix_term(const ConcreteVal& v, Sort* sort);

    // Exact model evaluation in LibPoly / ConcreteVal values (iterative + memoized).
    bool model_has_algebraic() const;
    bool eval_poly_build(Term* root, EvalCache& cache, RationalPoly& out, bool& ok);
    bool eval_poly_cmp_sign(Term* lhs, Term* rhs, EvalCache& cache, int& out_sgn, bool& ok);
    McsatValue eval_rp_in_model(const RationalPoly& rp) const;
    void eval_dag_exact(Term* root, EvalCache& cache, bool& ok);
    bool eval_bool_root(Term* t, EvalCache& cache, bool& ok);
    McsatValue eval_arith_root(Term* t, EvalCache& cache, bool& ok);
    ConcreteVal eval_term_root(Term* t, EvalCache& cache, bool& ok);
    Term* mcsat_value_to_helix_term(const McsatValue& v, Sort* sort);
    Term* algebraic_to_helix_term(const lp_algebraic_number_t& a);

    Theory& th_;
    [[maybe_unused]] LogProxy& logger_;
    McsatSolver solver_;

    // Helix 0-arity constant -> MCSAT variable TermId
    std::unordered_map<Term*, TermId, TermPtrHash, TermPtrEq> helix_to_mcsat_var_;
    // Helix Sort* -> McsatSortId, FunctionSymbol* -> FuncSymId
    std::unordered_map<Sort*, McsatSortId> helix_sort_to_mcsat_;
    std::unordered_map<FunctionSymbol*, FuncSymId> helix_func_to_mcsat_;
    // Cached unlet + expand_definitions normalization per immutable Term*
    std::unordered_map<Term*, Term*> normalized_cache_;

    // Hash-consed auxiliary operators (persistent IDs in McsatTermTable; axioms scoped via emitted_axioms_)
    std::unordered_map<RationalPoly, TermId, RPolyKeyHash> to_int_vars_;
    std::unordered_map<PairRPolyKey, TermId, PairRPolyKeyHash> rdiv_vars_;
    std::unordered_map<PairRPolyKey, std::pair<TermId, TermId>, PairRPolyKeyHash> idiv_vars_;
    std::unordered_map<TermId, ConstModInfo> const_imod_info_;
    std::unordered_map<PurifyArithKey, TermId, PurifyArithKeyHash> purified_arith_vars_;
    std::unordered_map<PurifyFfKey, TermId, PurifyFfKeyHash> purified_ff_vars_;

    // Tracked UF & Array terms for exact model construction
    std::unordered_map<FunctionSymbol*, std::vector<TermId>> tracked_uf_apps_;
    std::unordered_set<TermId> tracked_uf_app_set_;
    std::unordered_map<Sort*, std::vector<TermId>> tracked_arrays_by_sort_;
    std::unordered_map<Sort*, std::vector<TermId>> tracked_stores_by_sort_;
    std::unordered_map<Sort*, std::vector<TermId>> tracked_selects_by_sort_;
    std::unordered_map<Sort*, std::vector<TermId>> tracked_consts_by_sort_;
    std::unordered_set<TermId> tracked_array_set_;
    std::unordered_set<TermId> tracked_select_set_;

    // Constructed concrete models (valid when model_built_ == true)
    bool model_built_ = false;
    std::unordered_map<Sort*, std::unordered_map<int64_t, std::shared_ptr<ConcreteArray>>> array_models_;
    std::unordered_map<FunctionSymbol*, std::vector<UfModelEntry>> uf_models_;

    // Scoped axiom emission tracking (undone on pop so reused aux terms re-emit their axioms!)
    std::vector<RDivEntry> rdiv_entries_;
    std::vector<IDivEntry> idiv_entries_;
    std::unordered_set<TermId> emitted_axioms_;
    std::vector<TermId> emitted_axioms_log_;

    // Incremental sync tracking with HelixSolver's assertion stack
    std::vector<BridgeScope> scopes_;
    uint32_t external_depth_ = 0;
    size_t synced_assertions_ = 0;
    uint32_t next_aux_id_ = 0;

    std::vector<Term*> unsat_assumptions_;
};

} // namespace helix::mcsat

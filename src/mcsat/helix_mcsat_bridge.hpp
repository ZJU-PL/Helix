#pragma once

#include "logic/term.hpp"
#include "logic/theory.hpp"
#include "mcsat/mcsat_solver.hpp"
#include "util/logger.hpp"
#include "util/timeout.hpp"

#include <cstdint>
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
        std::unordered_map<Term*, ConstDivCmpRewrite> div_rewrites;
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
        bool use_poly_cmp = false;
        PolyEvalState poly_eval;
    };

    Term* normalize_helix_term(Term* t);
    void translate_dag(Term* root, TranslateCache& cache, std::vector<TermId>& side_axioms);
    TermId translate_bool_root(Term* t, TranslateCache& cache, std::vector<TermId>& side_axioms);

    TermId get_or_create_bool_var(Term* helix_const);
    TermId get_or_create_arith_var(Term* helix_const, bool is_int);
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

    // Exact model evaluation in LibPoly values (iterative + memoized).
    bool model_has_algebraic() const;
    bool eval_poly_build(Term* root, EvalCache& cache, RationalPoly& out, bool& ok);
    bool eval_poly_cmp_sign(Term* lhs, Term* rhs, EvalCache& cache, int& out_sgn, bool& ok);
    void eval_dag_exact(Term* root, EvalCache& cache, bool& ok);
    bool eval_bool_root(Term* t, EvalCache& cache, bool& ok);
    McsatValue eval_arith_root(Term* t, EvalCache& cache, bool& ok);
    Term* mcsat_value_to_helix_term(const McsatValue& v, Sort* sort);
    Term* algebraic_to_helix_term(const lp_algebraic_number_t& a);

    Theory& th_;
    [[maybe_unused]] LogProxy& logger_;
    McsatSolver solver_;

    // Helix 0-arity constant -> MCSAT variable TermId
    std::unordered_map<Term*, TermId, TermPtrHash, TermPtrEq> helix_to_mcsat_var_;
    // Cached unlet + expand_definitions normalization per immutable Term*
    std::unordered_map<Term*, Term*> normalized_cache_;

    // Hash-consed auxiliary operators (persistent IDs in McsatTermTable; axioms scoped via emitted_axioms_)
    std::unordered_map<RationalPoly, TermId, RPolyKeyHash> to_int_vars_;
    std::unordered_map<PairRPolyKey, TermId, PairRPolyKeyHash> rdiv_vars_;
    std::unordered_map<PairRPolyKey, std::pair<TermId, TermId>, PairRPolyKeyHash> idiv_vars_;
    std::unordered_map<TermId, ConstModInfo> const_imod_info_;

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

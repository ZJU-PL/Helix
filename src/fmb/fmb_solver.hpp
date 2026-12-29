#pragma once

#include "fmb/fmb_types.hpp"
#include "logic/script.hpp"
#include "logic/term.hpp"
#include "logic/theory.hpp"
#include "model/model.hpp"
#include "util/timeout.hpp"

namespace helix { class CadicalSolver; }

#include <span>
#include <string>
#include <unordered_map>
#include <utility>
#include <vector>

namespace helix::fmb {

// Concrete finite model over original SMT-LIB sorts and uninterpreted symbols.
struct FmbModel {
    bool valid = false;
    // Per original non-Bool Sort*: finite universe of canonical model value Terms (`@fmb_Sort_0`, ...)
    std::unordered_map<const Sort*, std::vector<Term*>> universes;
    std::vector<std::pair<Sort*, std::vector<Term*>>> universe_order;

    struct FunTable {
        FunctionSymbol* sym = nullptr;
        std::vector<uint32_t> arg_sizes;
        std::vector<uint8_t> arg_is_bool;
        std::vector<uint32_t> values; // Flattened row-major index -> result domain element
        uint32_t default_val = 0;
    };
    struct PredTable {
        FunctionSymbol* sym = nullptr;
        std::vector<uint32_t> arg_sizes;
        std::vector<uint8_t> arg_is_bool;
        std::vector<uint8_t> values; // Flattened row-major index -> 0/1
        bool default_val = false;
    };

    std::unordered_map<const FunctionSymbol*, FunTable> fun_tables;
    std::unordered_map<const FunctionSymbol*, PredTable> pred_tables;
    std::vector<FunctionSymbol*> fun_order;
    std::vector<FunctionSymbol*> pred_order;

    void clear() {
        valid = false;
        universes.clear();
        universe_order.clear();
        fun_tables.clear();
        pred_tables.clear();
        fun_order.clear();
        pred_order.clear();
    }
};

// Standalone Finite Model Builder (SAT-only, inspired by Vampire FMB + Paradox):
//   - Clause flattening + DefinitionIntroduction -> SortInference -> Claessen Monotonicity
//   - Clique-first Paradox symmetry breaking + UNSAT-core guided multi-sorted domain search
//   - Exhaustively verifies the reconstructed model against ALL original assertions before returning SAT
//   - Exports complete SMT-LIB 2 models compatible with get-model, get-value, and --check-models.
class FmbSolver {
public:
    FmbSolver() = default;
    explicit FmbSolver(FmbConfig cfg) : cfg_(cfg) {}

    LBool solve(Theory& th, std::span<Term* const> assertions, TimeoutHandler* timeout);

    Term* evaluate(Theory& th, Term* term) const;
    bool check_assertions(Theory& th, std::span<Term* const> assertions, std::string& out_error) const;
    std::string format_model(Theory& th) const;

    std::vector<ModelBuilder::FuncInterpData> get_model_func_interps(Theory& th) const;
    std::vector<std::pair<Sort*, std::vector<Term*>>> get_model_sort_universes() const;

    void reset() {
        model_.clear();
        stats_ = FmbStats{};
    }

    const FmbStats& stats() const noexcept { return stats_; }
    FmbConfig& config() noexcept { return cfg_; }
    const FmbConfig& config() const noexcept { return cfg_; }

private:
    enum class TupleOutcome : uint8_t {
        SatVerified = 0,
        UnsatWithCore = 1,
        NoLargerModel = 2,
        AbortedOrCapped = 3,
    };

    TupleOutcome try_domain_tuple(Theory& th,
                                  const struct FmbProblem& prob,
                                  const FmbSignature& sig,
                                  const std::vector<uint32_t>& dim_lo,
                                  const std::vector<uint32_t>& dim_sizes,
                                  const std::vector<uint32_t>& sub_sizes,
                                  std::span<Term* const> orig_assertions,
                                  TimeoutHandler* timeout,
                                  std::vector<uint32_t>& out_alo_dims,
                                  std::vector<uint32_t>& out_inst_dims,
                                  bool use_inst_act = true,
                                  int64_t conflict_limit = 25000);

    bool extract_and_verify_model(Theory& th,
                                  const struct FmbProblem& prob,
                                  const FmbSignature& sig,
                                  const std::vector<uint32_t>& sub_sizes,
                                  const helix::CadicalSolver& sat,
                                  const std::vector<std::vector<int32_t>>& fun_vars,
                                  const std::vector<std::vector<int32_t>>& pred_vars,
                                  std::span<Term* const> orig_assertions,
                                  TimeoutHandler* timeout);

    bool eval_bool(Theory& th,
                   Term* t,
                   std::unordered_map<TermVariable*, uint32_t>& env_elem,
                   std::unordered_map<TermVariable*, bool>& env_bool,
                   uint64_t& budget,
                   bool& out_val,
                   TimeoutHandler* timeout = nullptr) const;

    bool eval_elem(Theory& th,
                   Term* t,
                   std::unordered_map<TermVariable*, uint32_t>& env_elem,
                   std::unordered_map<TermVariable*, bool>& env_bool,
                   uint64_t& budget,
                   uint32_t& out_elem,
                   TimeoutHandler* timeout = nullptr) const;

    FmbConfig cfg_;
    FmbStats stats_;
    FmbModel model_;
};

} // namespace helix::fmb

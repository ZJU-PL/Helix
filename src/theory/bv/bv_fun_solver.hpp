#pragma once

#include "logic/function_symbol.hpp"
#include "logic/term.hpp"
#include "theory/bv/bv_val_key.hpp"

#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

namespace helix::bv {

// Standalone UF congruence solver (modeled on Bitwuzla's src/solver/fun/fun_solver.{h,cpp}).
// Uses zero-string-allocation BvValKey argument tables and delegates deduplicated congruence
// lemmas directly to BvRefinementCtx.
class BvFunSolver {
public:
    using UfTable = std::vector<std::pair<std::vector<Term*>, Term*>>;

    void clear();
    void register_app(Term* t, FunctionSymbol* fn);
    const std::unordered_map<FunctionSymbol*, std::vector<Term*>>& uf_apps() const noexcept { return uf_apps_; }

    // Check all registered UF applications for congruence violations against current SAT assignment.
    void check(BvRefinementCtx& ctx);

    // Populate model UF tables from the final consistent SAT model.
    void build_model_tables(
        const std::function<Term*(Term*)>& eval_term,
        const std::function<Term*(Term*)>& eval_uf_result,
        std::unordered_map<FunctionSymbol*, UfTable>& out_tables) const;

private:
    std::unordered_map<FunctionSymbol*, std::vector<Term*>> uf_apps_;
    std::unordered_set<Term*, TermPtrHash, TermPtrEq> uf_seen_;
};

} // namespace helix::bv

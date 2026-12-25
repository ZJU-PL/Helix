#pragma once

#include "mcsat/mcsat_term_table.hpp"
#include "mcsat/mcsat_types.hpp"
#include "mcsat/variable_db.hpp"

#include <functional>
#include <span>
#include <unordered_map>
#include <unordered_set>
#include <vector>

namespace helix::mcsat {

// Scoped MCSAT preprocessor:
//   - Flattens top-level conjunctions
//   - Eliminates definitional linear/small-degree equalities `x = p` (respecting Int/Real sorts
//     and incremental VariableDB boundaries) and Boolean equivalences `b1 <=> b2`
//   - Reconstructs exact LibPoly/Bool model values for eliminated variables
class Preprocessor {
public:
    explicit Preprocessor(McsatTermTable& terms) : terms_(terms) {}

    // Applies current substitutions to a single formula (e.g., for assumptions or new assertions).
    TermId apply(TermId t) const;
    RationalPoly apply_rpoly(const RationalPoly& rp) const;

    // Preprocesses a batch of assertions at current scope: flattens conjunctions,
    // discovers new definitional substitutions for variables NOT yet in `var_db`,
    // and outputs the simplified assertions to assert into MCSAT.
    void preprocess_batch(std::span<const TermId> input,
                          const VariableDB& var_db,
                          std::vector<TermId>& output,
                          bool allow_arith_elim = true);

    bool is_eliminated(TermId pos_var) const noexcept {
        return arith_subst_.count(pos_var) > 0 || bool_subst_.count(pos_var) > 0;
    }

    // Collects defining equalities for any already-eliminated variables that appear inside
    // UF / Array / TERM_EQ / TERM_ITE subterms of `t` (for incremental batches / assumptions).
    void collect_referenced_elim_defs(TermId t, std::vector<TermId>& out_defs) const;

    // Reconstructs values of all eliminated variables in reverse elimination order.
    using GetValFn = std::function<bool(TermId pos_var, McsatValue& out)>;
    using SetValFn = std::function<void(TermId pos_var, const McsatValue& val)>;
    void reconstruct_model(const GetValFn& get_val, const SetValFn& set_val) const;

    void push();
    void pop();
    void clear();

private:
    struct ElimEntry {
        TermId var = kNullTerm;
        bool is_bool = false;
    };

    void flatten_and(TermId t, std::vector<TermId>& out) const;
    TermId apply_with_memo(TermId root, std::unordered_map<TermId, TermId>& memo) const;
    bool try_extract_substitution(TermId f, const VariableDB& var_db, uint32_t max_rhs_deg,
                                  const std::unordered_map<TermId, uint32_t>* var_occ = nullptr,
                                  const std::unordered_map<TermId, uint32_t>* var_max_deg = nullptr,
                                  const std::unordered_set<TermId>* locked_vars = nullptr);
    bool rpoly_mentions(const RationalPoly& rp, TermId pos_var) const;
    bool bool_mentions(TermId t, TermId pos_var) const;

    McsatTermTable& terms_;
    std::unordered_map<TermId, RationalPoly> arith_subst_;
    std::unordered_map<TermId, TermId> bool_subst_;
    std::vector<ElimEntry> elim_order_;
    std::vector<size_t> scopes_;
};

} // namespace helix::mcsat

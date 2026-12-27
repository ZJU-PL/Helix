#pragma once

#include "mcsat/mcsat_term_table.hpp"
#include "mcsat/mcsat_types.hpp"

#include <cstddef>
#include <span>
#include <unordered_set>
#include <vector>

namespace helix::mcsat {

// Scoped equality-sensitivity closure analysis over asserted obligations and active assumptions.
//
// A sort S is equality-sensitive if any asserted formula or active assumption can observe
// equality/disequality between two terms of sort S:
//   - Direct equality (`TERM_EQ`, `BOOL_EQ`, `POLY_EQ0`) on sort S
//   - Argument sort of any uninterpreted function application (`UF_APP`) via congruence
//   - Index sort of any array `SELECT` / `STORE` via read-over-write
//   - Transitive closure: if `Array(I, E)` is sensitive, both `I` and `E` are sensitive.
//
// Array sorts that are NOT equality-sensitive (e.g., pure select/store heap chains with no
// array-level equality/disequality or UF taking arrays) skip spurious extensionality splits
// (EXT / EXT_CONST / EXT_BOOL) in WeakEqGraph while preserving complete ROW1/ROW2 reasoning.
class EqualitySensitivity {
public:
    explicit EqualitySensitivity(const McsatTermTable& terms);

    void add_obligation(TermId f);
    void set_assumptions(std::span<const TermId> assumptions);
    void clear_assumptions();

    void push();
    void pop();
    void clear();

    bool is_type_sensitive(McsatSortId sort_id);
    size_t num_sensitive_types();

private:
    void ensure_computed();
    void mark_type_sensitive(McsatSortId sid);
    void close_type_worklist();
    void scan_term(TermId root);

    const McsatTermTable& terms_;

    std::vector<TermId> obligation_roots_;
    std::vector<size_t> obligation_scopes_;
    std::vector<TermId> assumption_roots_;

    bool dirty_ = true;
    std::unordered_set<McsatSortId> sensitive_types_;
    std::vector<McsatSortId> type_worklist_;
    std::vector<uint8_t> scanned_terms_;
};

} // namespace helix::mcsat

#pragma once

#include "chc/engines/ts_common/chc_linear_ts.hpp"

#include <functional>
#include <string_view>
#include <unordered_set>

namespace helix::chc::ts_detail {

Term* default_const_for_sort(Theory& th, Sort* s);
bool sort_supported_for_ts(Sort* s, bool allow_bv);
Term* normalize_arith_terms(Theory& th, Term* root, const TimeoutHandler* timeout = nullptr);

bool try_solve_atom_for_var(Theory& th,
                            Term* c,
                            const std::function<bool(TermVariable*)>& target_ok,
                            TermVariable*& out_var,
                            Term*& out_rhs,
                            size_t max_rhs_dag = 160);

Term* eq_elim_non_keep(Theory& th, Term* formula,
                       const std::unordered_set<TermVariable*>& keep,
                       bool& out_exact,
                       const TimeoutHandler* timeout = nullptr);

VirtualClause clone_virtual_fresh(Theory& th, const VirtualClause& vc, std::string_view pfx);

} // namespace helix::chc::ts_detail

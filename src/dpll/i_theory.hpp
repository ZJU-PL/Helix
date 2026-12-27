#pragma once

#include "dpll/dpll_atom.hpp"
#include "util/logger.hpp"

#include <string>
#include <vector>

namespace helix {

class ITheory {
public:
    virtual ~ITheory() = default;

    virtual Clause* start_check() { return nullptr; }
    virtual void end_check() {}
    virtual Clause* set_literal(Literal lit) = 0;
    virtual void backtrack_literal(Literal lit) = 0;
    virtual Clause* checkpoint() { return nullptr; }
    virtual Clause* final_check() { return nullptr; }
    virtual Literal get_propagated_literal() { return Literal(); }
    virtual Clause* get_unit_clause(Literal /*lit*/) { return nullptr; }
    // Optional lazy explanation support: when true and is_lazy_propagation(lit) returns true,
    // DPLLEngine defers calling get_unit_clause(lit) until conflict analysis needs the reason.
    virtual bool supports_lazy_explanation() const noexcept { return false; }
    virtual bool is_lazy_propagation(Literal /*lit*/) const noexcept { return false; }
    virtual Literal get_suggestion() { return Literal(); }
    // Optional theory-guided polarity choice for a VSIDS-selected branch literal.
    // Must return either `lit` or `lit.negate()`.
    virtual Literal select_polarity(Literal lit) { return lit; }
    // Optional theory decision interception (e.g. UserPropagator `decide_eh` / `next_split`).
    // If overridden and returns true, `in_out_lit` replaces the solver's chosen branch literal.
    virtual bool select_decision(Literal& /*in_out_lit*/) { return false; }
    virtual int check_completeness() { return 0; } // DPLLEngine::COMPLETE
    virtual void print_statistics(LogProxy&) {}
    virtual void dump_model(LogProxy&) {}
    virtual void increased_decide_level(int /*level*/) {}
    virtual void decreased_decide_level(int /*level*/) {}
    virtual void backtrack_start() {}
    virtual Clause* backtrack_complete() { return nullptr; }
    virtual void backtrack_all() {}
    virtual void restart(int /*iteration*/) {}
    virtual void remove_atom(DPLLAtom* /*atom*/) {}
    virtual void push() {}
    virtual void pop() {}
    virtual std::string name() const { return "theory"; }
};

} // namespace helix

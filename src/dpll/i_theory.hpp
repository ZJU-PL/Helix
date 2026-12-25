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
    virtual Literal get_suggestion() { return Literal(); }
    // Optional theory-guided polarity choice for a VSIDS-selected branch literal.
    // Must return either `lit` or `lit.negate()`.
    virtual Literal select_polarity(Literal lit) { return lit; }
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

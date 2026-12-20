#pragma once

#include "logic/term.hpp"
#include "logic/theory.hpp"

namespace smtinterpol {

// Replaces every occurrence of internal `@AUX*` function symbols with their
// stored definitions (modeled after SMTInterpol's AuxFunctionRemover.java).
class AuxFunctionRemover {
public:
    static Term* remove(Theory& th, Term* term);
};

} // namespace smtinterpol

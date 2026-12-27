#pragma once

#include "logic/function_symbol.hpp"
#include "logic/sort.hpp"
#include "logic/term.hpp"
#include "logic/theory.hpp"
#include "sygus/sygus_grammar.hpp"

#include <cstdint>
#include <span>
#include <vector>

namespace helix::sygus {

enum class GrammarConsMode : uint8_t {
    SIMPLE,
    ANY_CONST,
    ANY_TERM,
    ANY_TERM_CONCISE,
};

struct GrammarConsOptions {
    GrammarConsMode mode = GrammarConsMode::SIMPLE;
    std::vector<Term*> extra_terms;            // Conjecture constants and ground instantiation terms
    std::vector<FunctionSymbol*> extra_funs;   // Uninterpreted / helper functions to include
    bool use_disj = true;                      // If false, omits `or` and `ite` (e.g., for abduction)
    bool include_ite = true;                   // Effective ITE inclusion requires use_disj && include_ite
    bool add_bv_special_consts = false;        // Adds ~0, minSigned, maxSigned for BitVec sorts
    bool include_nonlinear = false;            // Forces `*` (and `/` for Real) even outside nonlinear logic
    bool include_div_mod = false;              // Includes integer `div`/`mod`/`abs` in SIMPLE/ANY_CONST
    bool include_declared_funs = false;        // Also pull user-declared UFs from Theory::declared_funs()
};

class SygusGrammarCons {
public:
    static SygusGrammar mk_default_grammar(Theory& th,
                                           Sort* range_sort,
                                           std::span<TermVariable* const> formal_params,
                                           const GrammarConsOptions& opts = {});
};

} // namespace helix::sygus

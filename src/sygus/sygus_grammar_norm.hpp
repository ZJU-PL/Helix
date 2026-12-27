#pragma once

#include "logic/theory.hpp"
#include "sygus/sygus_grammar.hpp"

#include <cstddef>

namespace helix::sygus {

struct GrammarNormStats {
    size_t rules_expanded = 0;
    size_t rules_removed_duplicate = 0;
    size_t rules_removed_redundant = 0;
    size_t nts_pruned = 0;
};

class SygusGrammarNorm {
public:
    // Normalizes a SyGuS grammar in place:
    //  1. Resolves unresolved OP_APP symbols and expands `define-fun` definitions inside rules.
    //  2. Prunes non-well-founded (unproductive) rules and unreachable nonterminals.
    //  3. Removes exact duplicate rules.
    //  4. When `minimize == true`, eliminates statically redundant rules via generic-argument
    //     substitution, argument-nonterminal-preserving permutations, and the `rewriter` callback,
    //     then prunes any newly unreachable nonterminals.
    static GrammarNormStats normalize(Theory& th,
                                      SygusGrammar& grammar,
                                      const RewriteFn& rewriter = {},
                                      bool minimize = true);
};

} // namespace helix::sygus

#pragma once

#include "theory/cclosure/cclosure.hpp"
#include "theory/quant/dawg.hpp"
#include "util/uint_learner.hpp"

#include <cstdint>
#include <functional>
#include <unordered_map>
#include <vector>

namespace helix {

// Register-based E-matching bytecode engine modeled on SMTInterpol's
// PatternCompiler.java + EMatching.java + ICode (FindCode, ReverseCode,
// GetArgCode, CompareCode, YieldCode).
struct EMInstr {
    enum class Op : uint8_t {
        FIND,        // iterate all CCAppTerm* with func == fn and num_args == arity -> reg[out_reg]
        REVERSE,     // iterate all parents of reg[src_reg]->rep() matching (fn, arg_pos) -> reg[out_reg]
        MATCH_CLASS, // iterate all CCAppTerm* in reg[src_reg]->rep()->members matching (fn, arity) -> reg[out_reg]
        GET_ARG,     // reg[out_reg] = reg[src_reg]->as_app()->arg(arg_pos)
        COMPARE,     // guard reg[src_reg]->rep() == reg[cmp_reg]->rep()
        YIELD        // emit substitution from var_regs (skipping tuples pruned by DAWG)
    };
    Op op = Op::YIELD;
    FunctionSymbol* fn = nullptr;
    uint32_t arity = 0;
    uint32_t arg_pos = 0;
    uint32_t src_reg = 0;
    uint32_t cmp_reg = 0;
    uint32_t out_reg = 0;
};

struct EMatchingProgram {
    bool valid = false;
    uint32_t num_regs = 0;
    std::vector<CCTerm*> init_regs;            // pre-populated ground CCTerm* registers
    std::vector<TermVariable*> vars;           // variable order matching var_regs
    std::vector<uint32_t> var_regs;            // register holding CCTerm* for vars[i]
    std::vector<EMInstr> code;                 // linear bytecode program
};

struct EMatchResult {
    std::vector<CCTerm*> rep_tuple;            // representative tuple corresponding to vars
    std::vector<uint32_t> matched_term_ids;    // ground CCAppTerm IDs matched (populated when term_learner != nullptr)
    std::unordered_map<TermVariable*, Term*> subst;
};

class EMatchingEngine {
public:
    // Compile a single pattern or multi-pattern tuple into register bytecode.
    // Returns program.valid == false if any pattern cannot be compiled (e.g. bare variable).
    static EMatchingProgram compile(CClosure& cc,
                                    const std::vector<TermVariable*>& vars,
                                    const std::vector<Term*>& patterns);

    // Execute a compiled bytecode program against current CClosure equivalence classes.
    // If `seen_dawg` and `seen_root` are non-null, tuples whose value in the DAWG equals
    // `skip_val` are pruned immediately before entering `out_results`.
    // If `term_learner` is non-null, candidate ground application terms in FIND/REVERSE/MATCH_CLASS
    // are prioritized using the learner's epsilon-greedy Q-value ordering.
    static void execute(CClosure& cc,
                        const EMatchingProgram& prog,
                        const Dawg<CCTerm*, uint8_t>* seen_dawg,
                        const Dawg<CCTerm*, uint8_t>::Node* seen_root,
                        uint8_t skip_val,
                        size_t max_results,
                        std::vector<EMatchResult>& out_results,
                        UintLearner* term_learner = nullptr,
                        const std::function<bool()>& should_stop = {});
};

} // namespace helix

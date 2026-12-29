#pragma once

#include "logic/rational.hpp"
#include "theory/cclosure/cclosure.hpp"
#include "theory/quant/dawg.hpp"
#include "util/uint_learner.hpp"

#include <cstdint>
#include <functional>
#include <unordered_map>
#include <vector>

namespace helix {

struct EMatchFuncKey {
    FunctionSymbol* fn = nullptr;
    uint32_t arity = 0;
    bool operator==(const EMatchFuncKey& o) const noexcept {
        return fn == o.fn && arity == o.arity;
    }
};

struct EMatchFuncKeyHash {
    size_t operator()(const EMatchFuncKey& k) const noexcept {
        size_t h = std::hash<FunctionSymbol*>{}(k.fn);
        return h ^ (static_cast<size_t>(k.arity) + 0x9e3779b97f4a7c15ULL + (h << 6) + (h >> 2));
    }
};

// Incremental per-(FunctionSymbol, arity) index over CClosure::all_terms().
// Safe across push/pop: clears automatically when CClosure shrinks or on explicit clear().
class EMatchIndex {
public:
    void clear() noexcept {
        by_func_.clear();
        indexed_size_ = 0;
    }

    void sync(const CClosure& cc) {
        const auto& all = cc.all_terms();
        if (all.size() < indexed_size_) {
            clear();
        }
        for (; indexed_size_ < all.size(); ++indexed_size_) {
            CCTerm* t = all[indexed_size_];
            if (!t || !t->is_app()) continue;
            CCAppTerm* app = t->as_app();
            by_func_[{app->func(), static_cast<uint32_t>(app->num_args())}].push_back(app);
        }
    }

    size_t count(FunctionSymbol* fn, uint32_t arity) const noexcept {
        auto it = by_func_.find({fn, arity});
        return it == by_func_.end() ? 0 : it->second.size();
    }

    const std::vector<CCAppTerm*>* apps(FunctionSymbol* fn, uint32_t arity) const noexcept {
        auto it = by_func_.find({fn, arity});
        return it == by_func_.end() ? nullptr : &it->second;
    }

private:
    std::unordered_map<EMatchFuncKey, std::vector<CCAppTerm*>, EMatchFuncKeyHash> by_func_;
    size_t indexed_size_ = 0;
};

// Register-based E-matching bytecode engine
// (FIND, REVERSE, MATCH_CLASS, GET_ARG, COMPARE, COMPARE_OFFSET, YIELD).
struct EMInstr {
    enum class Op : uint8_t {
        FIND,           // iterate all CCAppTerm* with func == fn and num_args == arity -> reg[out_reg]
        REVERSE,        // iterate all parents of reg[src_reg]->rep() matching (fn, arg_pos) -> reg[out_reg]
        MATCH_CLASS,    // iterate all CCAppTerm* in reg[src_reg]->rep()->members matching (fn, arity) -> reg[out_reg]
        GET_ARG,        // reg[out_reg] = reg[src_reg]->as_app()->arg(arg_pos)
        COMPARE,        // guard reg[src_reg]->rep() == reg[cmp_reg]->rep()
        COMPARE_OFFSET, // guard affine relation: reg[src_reg] == offset_sign * reg[cmp_reg] + offset
        YIELD           // emit substitution from var_regs (skipping tuples pruned by DAWG)
    };
    Op op = Op::YIELD;
    FunctionSymbol* fn = nullptr;
    uint32_t arity = 0;
    uint32_t arg_pos = 0;
    uint32_t src_reg = 0;
    uint32_t cmp_reg = 0;
    uint32_t out_reg = 0;
    int8_t offset_sign = 1;
    Rational offset = Rational::zero();
};

// Compiled E-matching bytecode program.
// Stores ONLY arena-owned Term* / FunctionSymbol* / TermVariable* (ZERO CCTerm* pointers!),
// so programs can be safely cached on QuantEntry across CClosure merges, backtracks, and push/pop.
struct EMatchingProgram {
    bool valid = false;
    bool has_offset_vars = false;
    uint32_t num_regs = 0;
    uint32_t num_branching_ops = 0;            // count of FIND/REVERSE/MATCH_CLASS ops
    FunctionSymbol* first_find_fn = nullptr;   // leading FIND symbol (if any) for adaptive re-ordering
    uint32_t first_find_arity = 0;
    size_t compiled_first_find_count = 0;
    std::vector<Term*> init_terms;             // ground Term* per register (resolved live in execute())
    std::vector<TermVariable*> vars;           // variable order matching var_regs
    std::vector<uint32_t> var_regs;            // register holding matched CCTerm* for vars[i]
    std::vector<int8_t> var_signs;             // +1: x = reg - offset; -1: x = offset - reg
    std::vector<Rational> var_offsets;         // constant offset c in matched linear pattern (sign * x + c)
    std::vector<EMInstr> code;                 // linear bytecode program
};

struct EMatchResult {
    std::vector<CCTerm*> rep_tuple;            // representative tuple corresponding to vars (nullptr if synthesized offset term not in CC)
    std::vector<Term*> source_terms;           // matched CC register flat terms (preserves term_gen across affine offset synthesis)
    std::vector<uint32_t> matched_term_ids;    // ground CCAppTerm IDs matched (populated when term_learner != nullptr)
    std::unordered_map<TermVariable*, Term*> subst;
};

class EMatchingEngine {
public:
    // Compile a single pattern or multi-pattern tuple into pop-safe register bytecode.
    // Supports constant-offset linear subpatterns like `f(x + c)` / `f(x - c)` / `f(c - x)`.
    // Returns program.valid == false if any pattern cannot be compiled (e.g. bare variable).
    static EMatchingProgram compile(CClosure& cc,
                                    const std::vector<TermVariable*>& vars,
                                    const std::vector<Term*>& patterns,
                                    const EMatchIndex* index = nullptr);

    // Execute a compiled bytecode program against current CClosure equivalence classes.
    // If `seen_dawg` and `seen_root` are non-null, tuples whose value in the DAWG equals
    // `skip_val` are pruned immediately before entering `out_results`.
    // If `term_learner` is non-null, candidate ground application terms in FIND/REVERSE/MATCH_CLASS
    // are prioritized using the learner's epsilon-greedy Q-value ordering.
    // If `index` is non-null, FIND instructions read from the shared O(1) index instead of scanning cc.all_terms().
    static void execute(CClosure& cc,
                        const EMatchingProgram& prog,
                        const Dawg<CCTerm*, uint8_t>* seen_dawg,
                        const Dawg<CCTerm*, uint8_t>::Node* seen_root,
                        uint8_t skip_val,
                        size_t max_results,
                        std::vector<EMatchResult>& out_results,
                        UintLearner* term_learner = nullptr,
                        const std::function<bool()>& should_stop = {},
                        const EMatchIndex* index = nullptr);
};

} // namespace helix

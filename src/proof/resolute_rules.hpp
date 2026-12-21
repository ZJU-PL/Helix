#pragma once

#include "dpll/dpll_atom.hpp"
#include "logic/term.hpp"
#include "logic/theory.hpp"

#include <cstdint>
#include <string>
#include <string_view>
#include <vector>

namespace helix {

class LinArSolve;

// Complete SMTInterpol Resolute proof rule language matching ProofRules.java.
enum class ResoluteRule : uint8_t {
    // Structural rules
    ASSUME,
    RES,
    AXIOM,
    ORACLE,

    // Core rules (CoreRules.java)
    FALSE_MINUS,
    TRUE_PLUS,
    NOT_PLUS,
    NOT_MINUS,
    OR_PLUS,
    OR_MINUS,
    AND_PLUS,
    AND_MINUS,
    IMP_PLUS,
    IMP_MINUS,
    IFF_PLUS1,
    IFF_PLUS2,
    IFF_MINUS1,
    IFF_MINUS2,
    XOR_PLUS,
    XOR_MINUS,
    FORALL_PLUS,
    FORALL_MINUS,
    EXISTS_PLUS,
    EXISTS_MINUS,
    EQ_PLUS,
    EQ_MINUS,
    DISTINCT_PLUS,
    DISTINCT_MINUS,
    ITE1,
    ITE2,
    REFL,
    SYMM,
    TRANS,
    CONG,
    EXPAND,
    DEL_ANNOT,

    // Arithmetic rules (ArithmeticRules.java)
    TRICHOTOMY,
    TOTAL,
    TOTAL_INT,
    FARKAS,
    MULPOS,
    TO_INT_HIGH,
    TO_INT_LOW,
    DIVIDE_DEF,
    POLY_PLUS,
    POLY_MUL,
    TO_REAL_DEF,
    DIV_LOW,
    DIV_HIGH,
    MOD_DEF,
    DIVISIBLE_LCM,

    // Array rules (ArrayRules.java + Hoenicke-Schindler weak-eq rules)
    SELECTSTORE1,
    SELECTSTORE2,
    EXTDIFF,
    CONST,
    CONST_WEAKEQ,
    READ_OVER_WEAKEQ,
    READ_CONST_WEAKEQ,
    WEAKEQ_EXT,

    // DataType rules (DataTypeRules.java)
    DT_PROJECT,
    DT_CONS,
    DT_TEST_PLUS,
    DT_TEST_MINUS,
    DT_EXHAUST,
    DT_ACYCLIC,
    DT_MATCH,

    // BitVector rules (BitvectorRules.java)
    BVCONST,
    BVLITERAL,
    INT2UBV2INT,
    INT2SBV2INT,
    UBV2INT2BV,
    POW2CONST,
    POW2ADD,
    LOG2LOW,
    LOG2HIGH,
    BWANDFLAT,
    BWANDSHIFT,
    BWANDSPLIT,
    BWANDBOUND,
    BWANDNONNEG,
};

std::string_view resolute_rule_name(ResoluteRule rule) noexcept;
bool parse_resolute_rule(std::string_view name, ResoluteRule& out_rule) noexcept;
bool is_known_resolute_rule(std::string_view name) noexcept;
const std::vector<std::string_view>& all_resolute_rule_names();

struct ResoluteStats {
    size_t total_nodes = 0;
    size_t assume_steps = 0;
    size_t res_steps = 0;
    size_t verified_axioms = 0;
    size_t oracle_steps = 0;
};

// Build a Resolute proof term from a DPLL leaf clause + metadata.
Term* build_resolute_leaf_term(Theory& th,
                               int leaf_kind,
                               const IAnnotation* annot,
                               const std::vector<Literal>& lits,
                               const std::vector<Literal>& orig_lits,
                               FunctionSymbol* assume_fn,
                               FunctionSymbol* axiom_fn,
                               FunctionSymbol* oracle_fn);

// Independent bottom-up DAG checker for SMTInterpol Resolute proof terms.
class ResoluteChecker {
public:
    static bool check(Theory& th,
                      Term* proof_term,
                      std::string& out_error,
                      ResoluteStats* out_stats = nullptr,
                      bool allow_oracle = true,
                      const std::vector<std::pair<Term*, Term*>>* aux_defs = nullptr,
                      const std::vector<Term*>* asserted_terms = nullptr);

    // Verify a Resolute proof DAG and return the derived conclusion clause literals.
    static bool check_conclusion(Theory& th,
                                 Term* proof_term,
                                 std::vector<Term*>& out_conclusion,
                                 std::string& out_error,
                                 ResoluteStats* out_stats = nullptr,
                                 bool allow_oracle = true,
                                 const std::vector<std::pair<Term*, Term*>>* aux_defs = nullptr,
                                 const std::vector<Term*>* asserted_terms = nullptr);
};

} // namespace helix

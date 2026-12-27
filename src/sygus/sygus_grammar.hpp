#pragma once

#include "logic/function_symbol.hpp"
#include "logic/sort.hpp"
#include "logic/term.hpp"
#include "logic/theory.hpp"

#include <cstdint>
#include <functional>
#include <limits>
#include <span>
#include <string>
#include <string_view>
#include <unordered_map>
#include <vector>

namespace helix::sygus {

using NtId = uint32_t;
inline constexpr NtId kInvalidNt = std::numeric_limits<NtId>::max();

using RewriteFn = std::function<Term*(Term*)>;

struct GrammarRule {
    enum class Kind : uint8_t {
        CONSTANT,
        VAR,
        ANY_CONSTANT,
        OP_APP,
        TEMPLATE_TERM,
    };

    Kind kind = Kind::CONSTANT;
    Term* payload = nullptr;                  // For CONSTANT, VAR, TEMPLATE_TERM
    FunctionSymbol* op_sym = nullptr;         // Optional resolved symbol for OP_APP
    std::string op_name;                      // Operator name for OP_APP
    std::vector<std::string> op_indices;      // Optional indexed-op parameters (e.g., extract, is)
    Sort* op_return_sort = nullptr;           // Optional qualified return sort (e.g., const array)
    std::vector<NtId> arg_nts;                // Child nonterminals (empty for leaves)
    std::vector<TermVariable*> template_slots;// Slot variables aligned with arg_nts for TEMPLATE_TERM
    uint32_t weight = 1;

    static GrammarRule make_constant(Term* c, uint32_t weight = 1);
    static GrammarRule make_var(Term* v, uint32_t weight = 1);
    static GrammarRule make_any_constant(uint32_t weight = 1);
    static GrammarRule make_op(FunctionSymbol* sym, std::vector<NtId> arg_nts, uint32_t weight = 1);
    static GrammarRule make_op(std::string op_name, std::vector<NtId> arg_nts,
                               std::vector<std::string> indices = {},
                               Sort* return_sort = nullptr, uint32_t weight = 1);
    static GrammarRule make_template(Term* payload, std::vector<TermVariable*> slots,
                                     std::vector<NtId> arg_nts, uint32_t weight = 1);
    static GrammarRule make_chain(Theory& th, Sort* sort, NtId target_nt, uint32_t weight = 1);

    std::string_view effective_op_name() const noexcept {
        if (op_sym) return op_sym->name();
        return op_name;
    }

    bool is_leaf() const noexcept { return arg_nts.empty(); }
};

struct Nonterminal {
    std::string name;
    Sort* sort = nullptr;
    std::vector<GrammarRule> rules;
};

struct SygusGrammar {
    std::vector<TermVariable*> formal_params;
    NtId start_nt = 0;
    std::vector<Nonterminal> nonterminals;

    NtId add_nonterminal(std::string name, Sort* sort);
    void add_rule(NtId nt, GrammarRule rule);

    size_t num_nonterminals() const noexcept { return nonterminals.size(); }
    bool empty() const noexcept { return nonterminals.empty(); }

    const Nonterminal& nt(NtId id) const { return nonterminals.at(id); }
    Nonterminal& nt(NtId id) { return nonterminals.at(id); }

    NtId find_nonterminal(std::string_view name) const noexcept;
    Sort* start_sort() const noexcept;

    // Productivity / well-foundedness checks.
    std::vector<bool> compute_productive_nts() const;
    std::vector<bool> compute_reachable_nts() const;
    bool is_nt_well_founded(NtId nt) const;
    bool is_well_founded() const;
    bool is_finite() const;

    // Removes unproductive rules and unreachable/unproductive nonterminals,
    // compacting NtIds and remapping start_nt and all rule.arg_nts.
    // Preserves start_nt as a single empty nonterminal if start_nt is unproductive.
    // Returns true if any rule or nonterminal was removed.
    bool prune_unproductive();

    // Instantiates a grammar rule given concrete child terms aligned with rule.arg_nts.
    static Term* instantiate_rule(Theory& th, const GrammarRule& rule,
                                  std::span<Term* const> children);

    // Converts free symbols (e.g., 0-ary declared SMT constants in abduction grammars)
    // into formal parameter TermVariables across all rules and appends them to formal_params.
    void generalize_from_symbols(Theory& th,
                                 const std::unordered_map<Term*, TermVariable*>& sym_to_param,
                                 std::span<TermVariable* const> ordered_new_params = {});
    std::vector<TermVariable*> generalize_from_symbols(Theory& th,
                                                       std::span<Term* const> symbols);
    std::vector<TermVariable*> generalize_from_symbols(Theory& th,
                                                       std::span<FunctionSymbol* const> nullary_funs);

    bool has_op(std::string_view op_name) const;
    bool nt_has_op(NtId nt, std::string_view op_name) const;
    bool has_ite() const;
    bool has_bool_connectives() const;

    std::string to_string() const;
};

} // namespace helix::sygus

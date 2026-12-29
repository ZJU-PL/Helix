#pragma once

#include "smtlib2/helix_solver.hpp"
#include "tptp/tptp_parser.hpp"

#include <cctype>
#include <cstdint>
#include <stdexcept>
#include <string>
#include <string_view>
#include <unordered_map>
#include <unordered_set>
#include <vector>

namespace helix::tptp::detail {

class TptpTranslationError : public std::runtime_error {
public:
    using std::runtime_error::runtime_error;
};

class TptpGaveUpError : public std::runtime_error {
public:
    using std::runtime_error::runtime_error;
};

struct ProblemProfile {
    bool has_conjecture = false;
    bool has_quant = false;
    bool has_int = false;
    bool has_real = false;
    bool has_nonlinear = false;
    bool has_tff = false;
    bool has_unmodeled_subrole = false;
    size_t num_formulas = 0;
    size_t num_type_decls = 0;
    std::vector<std::string> user_sorts;
    std::unordered_set<std::string> user_sort_set;
    std::vector<const TptpTypeDecl*> fun_type_decls;
    std::unordered_map<std::string, TptpTypeExpr> explicit_types;
};

// Reverse-mapping from Helix sorts/symbols back to original TPTP names for SZS FiniteModel output.
struct TptpSymbolRegistry {
    struct UserSymRecord {
        FunctionSymbol* fs = nullptr;
        std::string tptp_name;
        bool is_pred = false;
        uint32_t arity = 0;
    };

    bool is_typed_tff = false;
    bool used_i_sort = false;
    std::unordered_map<const Sort*, std::string> sort_to_tptp;
    std::vector<Sort*> sort_order;
    std::vector<UserSymRecord> user_syms;
    std::unordered_set<std::string> reserved_tptp_names;
};

inline std::string sanitize_ident(std::string_view raw) {
    std::string out;
    out.reserve(raw.size());
    for (unsigned char c : raw) {
        if (std::isalnum(c) || c == '_') {
            out.push_back(static_cast<char>(c));
        } else {
            out.push_back('_');
        }
    }
    if (out.empty()) out = "sym";
    return out;
}

ProblemProfile analyze_problem(const TptpProblem& problem);
std::string choose_logic_name(const ProblemProfile& prof);

} // namespace helix::tptp::detail

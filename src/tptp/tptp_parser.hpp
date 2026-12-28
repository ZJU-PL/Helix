#pragma once

#include <cstdint>
#include <istream>
#include <memory>
#include <stdexcept>
#include <string>
#include <string_view>
#include <vector>

namespace helix::tptp {

class TptpParseError : public std::runtime_error {
public:
    TptpParseError(const std::string& msg, std::string file = "", uint32_t line = 0, uint32_t col = 0);

    const std::string& file() const noexcept { return file_; }
    uint32_t line() const noexcept { return line_; }
    uint32_t col() const noexcept { return col_; }

private:
    std::string file_;
    uint32_t line_ = 0;
    uint32_t col_ = 0;
};

enum class TptpLang : uint8_t {
    CNF = 0,
    FOF = 1,
    TFF = 2,
};

enum class TptpRole : uint8_t {
    Axiom = 0,
    Hypothesis,
    Definition,
    Assumption,
    Lemma,
    Theorem,
    Corollary,
    Conjecture,
    NegatedConjecture,
    Plain,
    Type,
    FiDomain,
    FiFunctors,
    FiPredicates,
    Unknown,
};

struct TptpTypeExpr {
    bool is_tType = false;
    std::vector<std::string> arg_sorts;
    std::string ret_sort;
};

struct TptpFormula;

struct TptpTerm {
    enum class Kind : uint8_t {
        Var = 0,
        App,
        DistinctObj,
        IntLit,
        RatLit,
        RealLit,
        Ite,
    };

    Kind kind = Kind::Var;
    std::string name;
    bool is_defined = false;
    std::vector<std::unique_ptr<TptpTerm>> args;
    std::unique_ptr<TptpFormula> ite_cond;
    uint32_t line = 0;
};

struct TptpTypedVar {
    std::string name;
    std::string sort_name; // empty or "$i" means default $i
    uint32_t line = 0;
};

struct TptpFormula {
    enum class Kind : uint8_t {
        True = 0,
        False,
        Pred,
        Eq,
        Neq,
        Not,
        And,
        Or,
        Implies,
        ReverseImplies,
        Iff,
        Xor,
        Nand,
        Nor,
        Forall,
        Exists,
        Ite,
    };

    Kind kind = Kind::True;
    std::string pred_name;
    bool is_defined_pred = false;
    std::vector<std::unique_ptr<TptpTerm>> term_args;
    std::vector<std::unique_ptr<TptpFormula>> sub;
    std::vector<TptpTypedVar> bound_vars;
    uint32_t line = 0;
};

struct TptpTypeDecl {
    std::string formula_name;
    std::string symbol_name;
    TptpTypeExpr type;
    uint32_t line = 0;
};

struct TptpAnnotatedFormula {
    TptpLang lang = TptpLang::FOF;
    std::string name;
    TptpRole role = TptpRole::Axiom;
    std::unique_ptr<TptpFormula> formula;
    std::unique_ptr<TptpTypeDecl> type_decl;
    uint32_t line = 0;
};

struct TptpProblem {
    std::string source_name;
    std::vector<TptpAnnotatedFormula> items;

    bool has_conjecture() const noexcept {
        for (const auto& item : items) {
            if (item.role == TptpRole::Conjecture) return true;
        }
        return false;
    }
};

struct TptpParserOptions {
    std::vector<std::string> include_dirs;
    uint32_t max_include_depth = 64;
    uint32_t max_recursion_depth = 2048;
};

class TptpParser {
public:
    explicit TptpParser(TptpParserOptions opts = {});

    TptpProblem parse_file(const std::string& path);
    TptpProblem parse_string(std::string_view input,
                             const std::string& source_name = "<stdin>",
                             const std::string& base_dir = "");
    TptpProblem parse_stream(std::istream& in,
                             const std::string& source_name = "<stdin>",
                             const std::string& base_dir = "");

private:
    TptpParserOptions opts_;
};

} // namespace helix::tptp

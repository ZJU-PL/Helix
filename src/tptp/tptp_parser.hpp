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

struct TptpTypeNode {
    enum class Kind : uint8_t {
        Atomic = 0, // Built-in ($i, $o, $int, $real, $rat, $tType), 0-ary user sort, or ctor(args...)
        Var,        // UpperWord type variable (e.g., A, B)
        Arrow,      // Unsupported higher-order function type inside a type position: args[0..n-2] -> args[n-1]
    };

    Kind kind = Kind::Atomic;
    std::string name;
    std::vector<TptpTypeNode> args;
    uint32_t line = 0;

    bool is_tType() const noexcept {
        return kind == Kind::Atomic && name == "$tType" && args.empty();
    }
    bool is_simple_atomic() const noexcept {
        return kind == Kind::Atomic && args.empty();
    }
    bool contains_arrow() const noexcept {
        if (kind == Kind::Arrow) return true;
        for (const auto& a : args) {
            if (a.contains_arrow()) return true;
        }
        return false;
    }
    bool contains_var() const noexcept {
        if (kind == Kind::Var) return true;
        for (const auto& a : args) {
            if (a.contains_var()) return true;
        }
        return false;
    }
    bool operator==(const TptpTypeNode& o) const noexcept {
        return kind == o.kind && name == o.name && args == o.args;
    }
    bool operator!=(const TptpTypeNode& o) const noexcept { return !(*this == o); }
};

struct TptpTypeExpr {
    bool is_tType = false;
    uint32_t type_ctor_arity = 0;
    std::vector<std::string> type_params; // !>[A: $tType, B: $tType]: ...
    std::vector<TptpTypeNode> arg_types;
    TptpTypeNode ret_type;
    bool has_higher_order_type = false;

    // Convenience mirrors for monomorphic atomic sorts (TF0 compatibility)
    std::vector<std::string> arg_sorts;
    std::string ret_sort;
};

struct TptpFormula;
struct TptpTerm;

struct TptpLetBinding {
    std::string name;
    std::vector<std::string> params; // non-empty for parameterized local fun/pred defs
    TptpTypeExpr type;
    std::unique_ptr<TptpTerm> term_def;
    std::unique_ptr<TptpFormula> form_def;
    uint32_t line = 0;
};

struct TptpTerm {
    enum class Kind : uint8_t {
        Var = 0,
        App,
        DistinctObj,
        IntLit,
        RatLit,
        RealLit,
        Ite,
        Let,
    };

    Kind kind = Kind::Var;
    std::string name;
    bool is_defined = false;
    std::vector<std::unique_ptr<TptpTerm>> args;
    std::unique_ptr<TptpFormula> ite_cond;
    std::vector<TptpLetBinding> let_bindings;
    uint32_t line = 0;
};

struct TptpTypedVar {
    std::string name;
    std::string sort_name; // empty or "$i" means default $i; "$tType" for type variable
    TptpTypeNode type_node; // full TF1 type expression (empty name means default $i)
    bool is_type_var = false;
    uint32_t line = 0;
};

struct TptpFormula {
    enum class Kind : uint8_t {
        True = 0,
        False,
        Pred,
        BoolVar,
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
        Let,
    };

    Kind kind = Kind::True;
    std::string pred_name;
    bool is_defined_pred = false;
    std::vector<std::unique_ptr<TptpTerm>> term_args;
    std::vector<std::unique_ptr<TptpFormula>> sub;
    std::vector<TptpTypedVar> bound_vars;
    std::vector<TptpLetBinding> let_bindings;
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
    std::string subrole;
    std::unique_ptr<TptpFormula> formula;
    std::unique_ptr<TptpTypeDecl> type_decl;
    uint32_t line = 0;
};

struct TptpProblem {
    std::string source_name;
    std::vector<TptpAnnotatedFormula> items;
    bool has_unsupported_thf = false;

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

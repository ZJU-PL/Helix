#pragma once

#include <optional>
#include <string>
#include <string_view>
#include <unordered_map>
#include <vector>

namespace lattix::compiler {

// Returns true if `id` is a C++20 keyword, alternative operator token, or standard primitive type name.
[[nodiscard]] bool is_cpp_keyword_or_builtin(std::string_view id);

// Returns true if trimmed `expr` is the wildcard `_`.
[[nodiscard]] bool is_wildcard_expr(std::string_view expr);

// If trimmed `expr` is a single simple C++ identifier (not `_`, not a C++ keyword/bool literal),
// returns that identifier; otherwise std::nullopt.
[[nodiscard]] std::optional<std::string> expr_as_simple_ident(std::string_view expr);

// C++-aware lexical free-variable extractor.
// Properly ignores member accesses (a.b, a->b), qualified names (ns::id, ::id),
// string/raw-string/char/numeric literals, comments, C++ keywords, type casts
// (static_cast<T>, etc.), template argument lists (Foo<T>(...)), and lambda
// parameter/init-capture/local-binding scopes.
// Returns free variables in order of first appearance (deduplicated).
[[nodiscard]] std::vector<std::string> extract_free_vars(std::string_view expr);

// Renames free variables in a C++ expression according to `mapping`,
// respecting all C++ lexical/scoping rules above.
[[nodiscard]] std::string rename_free_vars_in_expr(
    std::string_view expr,
    const std::unordered_map<std::string, std::string>& mapping);

} // namespace lattix::compiler

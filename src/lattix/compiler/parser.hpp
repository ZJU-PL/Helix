#pragma once

#include "ast.hpp"
#include "lexer.hpp"

#include <string>
#include <string_view>
#include <vector>

namespace lattix::compiler {

// Parse a .lattix source string, resolve `include_source!` directives using
// relative paths + `include_dirs`, and expand all hygienic macros.
[[nodiscard]] ProgramAst parse_lattix_source(
    std::string_view source,
    const std::string& filename = "<input>",
    const std::vector<std::string>& include_dirs = {});

// Read a .lattix file from disk and parse + resolve includes + expand macros.
[[nodiscard]] ProgramAst parse_lattix_file(
    const std::string& filepath,
    const std::vector<std::string>& include_dirs = {});

// Parse a single pattern string (exposed for unit testing and internal utilities).
[[nodiscard]] Pattern parse_pattern_string(std::string_view text, const SourceSpan& span = {});

} // namespace lattix::compiler

#pragma once

#include "lattix/compiler/souffle_ast.hpp"

#include <string>
#include <utility>
#include <vector>

namespace lattix::compiler::souffle {

struct ParseOptions {
    std::vector<std::string> include_dirs;
    std::vector<std::pair<std::string, std::string>> defines;
    bool run_preprocessor = true;
};

// Full Souffle 2.5 frontend pipeline:
//   C preprocessor (when run_preprocessor == true) -> Lexer (with .include/.once) -> Parser -> SouffleProgram
// Throws lattix::compiler::CompileError with crisp file:line:col locations on syntax errors.
[[nodiscard]] SouffleProgram parse_souffle(
        const std::string& source,
        const std::string& filename = "<input>",
        const ParseOptions& opts = {});

[[nodiscard]] SouffleProgram parse_souffle_file(
        const std::string& filepath,
        const ParseOptions& opts = {});

} // namespace lattix::compiler::souffle

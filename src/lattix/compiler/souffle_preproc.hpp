#pragma once

#include "lattix/compiler/ast.hpp"

#include <string>
#include <utility>
#include <vector>

namespace lattix::compiler::souffle {

struct PreprocOptions {
    std::vector<std::string> include_dirs;
    std::vector<std::pair<std::string, std::string>> defines;
    bool emit_line_directives = true;
    int max_include_depth = 128;
};

// Full C-style preprocessor for Souffle `.dl` files.
// Supports #include, #define (object & function-like, #, ##, variadic ...),
// #undef, #ifdef/#ifndef/#if/#elif/#else/#endif, line continuations, comments,
// and exact source file/line tracking via `# <line> "<file>"` markers.
[[nodiscard]] std::string preprocess_souffle(
        const std::string& source,
        const std::string& filename = "<input>",
        const PreprocOptions& opts = {});

[[nodiscard]] std::string preprocess_souffle_file(
        const std::string& filepath,
        const PreprocOptions& opts = {});

} // namespace lattix::compiler::souffle

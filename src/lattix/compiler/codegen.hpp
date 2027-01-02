#pragma once

#include "mir.hpp"

#include <string>

namespace lattix::compiler {

// Emit a complete, standalone, warning-free (-Wall -Wextra) C++20 header for `mir`.
[[nodiscard]] std::string generate_cpp_header(const MirProgram& mir);

} // namespace lattix::compiler

#pragma once

#include "logic/term.hpp"
#include <ostream>
#include <string>
#include <string_view>

namespace smtinterpol::print_term {

bool is_simple_symbol(std::string_view name) noexcept;
std::string quote_identifier(std::string_view name);
std::string quote_string(std::string_view content);
void append(std::string& out, const Term* term);
void append_let(std::string& out, const Term* term);
void append(std::ostream& os, const Term* term);
std::string format_term(const Term* term, bool use_let = true);
std::string format_constant(const ConstantTerm* c);

} // namespace smtinterpol::print_term

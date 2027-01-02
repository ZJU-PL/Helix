#include "cpp_expr_scan.hpp"
#include "lexer.hpp"

#include <unordered_set>

namespace lattix::compiler {

namespace {

const std::unordered_set<std::string_view>& cpp_keywords_and_builtins() {
    static const std::unordered_set<std::string_view> kSet = {
        // C++20 keywords
        "alignas", "alignof", "and", "and_eq", "asm", "auto", "bitand", "bitor",
        "bool", "break", "case", "catch", "char", "char8_t", "char16_t", "char32_t",
        "class", "compl", "concept", "const", "consteval", "constexpr", "constinit",
        "const_cast", "continue", "co_await", "co_return", "co_yield", "decltype",
        "default", "delete", "do", "double", "dynamic_cast", "else", "enum", "explicit",
        "export", "extern", "false", "float", "for", "friend", "goto", "if", "inline",
        "int", "long", "mutable", "namespace", "new", "noexcept", "not", "not_eq",
        "nullptr", "operator", "or", "or_eq", "private", "protected", "public",
        "register", "reinterpret_cast", "requires", "return", "short", "signed",
        "sizeof", "static", "static_assert", "static_cast", "struct", "switch",
        "template", "this", "thread_local", "throw", "true", "try", "typedef",
        "typeid", "typename", "union", "unsigned", "using", "virtual", "void",
        "volatile", "wchar_t", "while", "xor", "xor_eq",
        // Common fixed-width and standard C++ builtin typedefs
        "size_t", "ssize_t", "ptrdiff_t", "intptr_t", "uintptr_t",
        "int8_t", "int16_t", "int32_t", "int64_t",
        "uint8_t", "uint16_t", "uint32_t", "uint64_t",
        // Common Rust-style shorthand aliases sometimes written in .lattix
        "i8", "i16", "i32", "i64", "u8", "u16", "u32", "u64", "usize", "isize", "f32", "f64",
        // Wildcard
        "_"
    };
    return kSet;
}

bool is_cast_keyword(std::string_view id) {
    return id == "static_cast" || id == "reinterpret_cast" ||
           id == "const_cast" || id == "dynamic_cast" || id == "bit_cast";
}

// Find index of matching closing delimiter for toks[open_idx] in [open_idx, end).
// Returns end if not found.
std::size_t find_matching_delim(
    const std::vector<Token>& toks,
    std::size_t open_idx,
    std::size_t end,
    TokenKind open_k,
    TokenKind close_k) {
    int depth = 0;
    for (std::size_t i = open_idx; i < end; ++i) {
        if (toks[i].kind == open_k) {
            ++depth;
        } else if (toks[i].kind == close_k) {
            --depth;
            if (depth == 0) {
                return i;
            }
        }
    }
    return end;
}

// Given toks[lt_idx].kind == LAngle, checks whether `<...>` is a balanced template
// argument list (either forced, e.g. after static_cast, or followed by `(`, `{`, or `::`).
// Returns the index of the closing `>` (or `>>`) token, or std::nullopt if not a template arg list.
std::optional<std::size_t> match_template_args(
    const std::vector<Token>& toks,
    std::size_t lt_idx,
    std::size_t end,
    bool force_template) {
    if (lt_idx >= end || toks[lt_idx].kind != TokenKind::LAngle) {
        return std::nullopt;
    }
    int angle_depth = 0;
    int paren_depth = 0;
    int brack_depth = 0;
    for (std::size_t i = lt_idx; i < end; ++i) {
        TokenKind k = toks[i].kind;
        if (k == TokenKind::LParen) {
            ++paren_depth;
        } else if (k == TokenKind::RParen) {
            if (paren_depth == 0) return std::nullopt;
            --paren_depth;
        } else if (k == TokenKind::LBracket) {
            ++brack_depth;
        } else if (k == TokenKind::RBracket) {
            if (brack_depth == 0) return std::nullopt;
            --brack_depth;
        } else if (paren_depth == 0 && brack_depth == 0) {
            if (k == TokenKind::LAngle) {
                ++angle_depth;
            } else if (k == TokenKind::RAngle) {
                --angle_depth;
                if (angle_depth == 0) {
                    if (force_template) return i;
                    if (i + 1 < end) {
                        TokenKind next_k = toks[i + 1].kind;
                        if (next_k == TokenKind::LParen ||
                            next_k == TokenKind::LBrace ||
                            next_k == TokenKind::ColonColon) {
                            return i;
                        }
                    }
                    return std::nullopt;
                }
            } else if (k == TokenKind::Shr) {
                angle_depth -= 2;
                if (angle_depth <= 0) {
                    if (force_template) return i;
                    if (angle_depth == 0 && i + 1 < end) {
                        TokenKind next_k = toks[i + 1].kind;
                        if (next_k == TokenKind::LParen ||
                            next_k == TokenKind::LBrace ||
                            next_k == TokenKind::ColonColon) {
                            return i;
                        }
                    }
                    return std::nullopt;
                }
            } else if (k == TokenKind::Semi || k == TokenKind::LBrace || k == TokenKind::RBrace ||
                       k == TokenKind::AndAnd || k == TokenKind::OrOr ||
                       k == TokenKind::EqEq || k == TokenKind::BangEq ||
                       k == TokenKind::Le || k == TokenKind::Ge ||
                       k == TokenKind::Question || k == TokenKind::Eq) {
                return std::nullopt;
            }
        }
    }
    return std::nullopt;
}

// Split [begin, end) by top-level commas (respecting (), [], {}, <>).
std::vector<std::pair<std::size_t, std::size_t>> split_top_level_commas(
    const std::vector<Token>& toks, std::size_t begin, std::size_t end) {
    std::vector<std::pair<std::size_t, std::size_t>> parts;
    std::size_t cur = begin;
    int paren = 0, brack = 0, brace = 0, angle = 0;
    for (std::size_t i = begin; i < end; ++i) {
        switch (toks[i].kind) {
            case TokenKind::LParen: ++paren; break;
            case TokenKind::RParen: if (paren > 0) --paren; break;
            case TokenKind::LBracket: ++brack; break;
            case TokenKind::RBracket: if (brack > 0) --brack; break;
            case TokenKind::LBrace: ++brace; break;
            case TokenKind::RBrace: if (brace > 0) --brace; break;
            case TokenKind::LAngle: if (paren == 0 && brack == 0 && brace == 0) ++angle; break;
            case TokenKind::RAngle: if (paren == 0 && brack == 0 && brace == 0 && angle > 0) --angle; break;
            case TokenKind::Shr: if (paren == 0 && brack == 0 && brace == 0 && angle > 0) angle = std::max(0, angle - 2); break;
            case TokenKind::Comma:
                if (paren == 0 && brack == 0 && brace == 0 && angle == 0) {
                    parts.emplace_back(cur, i);
                    cur = i + 1;
                }
                break;
            default:
                break;
        }
    }
    if (cur < end) {
        parts.emplace_back(cur, end);
    }
    return parts;
}

struct LambdaInfo {
    std::size_t capture_open = 0;
    std::size_t capture_close = 0;
    std::optional<std::pair<std::size_t, std::size_t>> params_range;
    std::size_t body_open = 0;
    std::size_t body_close = 0;
};

// Checks if toks[i] == '[' starts a C++ lambda expression in [i, end).
std::optional<LambdaInfo> try_match_lambda(
    const std::vector<Token>& toks, std::size_t i, std::size_t end) {
    if (i >= end || toks[i].kind != TokenKind::LBracket) {
        return std::nullopt;
    }
    // Array subscript `a[idx]` or `)[idx]` or `][idx]` cannot start a lambda!
    if (i > 0) {
        TokenKind prev = toks[i - 1].kind;
        if (prev == TokenKind::Ident || prev == TokenKind::RParen ||
            prev == TokenKind::RBracket || prev == TokenKind::RBrace) {
            // Note: `return [x](int y){...}` has prev == Ident ("return"), which CAN precede a lambda!
            if (prev != TokenKind::Ident ||
                (toks[i - 1].text != "return" && toks[i - 1].text != "co_return" &&
                 toks[i - 1].text != "co_yield" && toks[i - 1].text != "throw")) {
                return std::nullopt;
            }
        }
    }

    std::size_t close_brack = find_matching_delim(toks, i, end, TokenKind::LBracket, TokenKind::RBracket);
    if (close_brack >= end) {
        return std::nullopt;
    }

    std::size_t cur = close_brack + 1;
    // Optional C++20 lambda template parameter list: []<typename T>(...) { ... }
    if (cur < end && toks[cur].kind == TokenKind::LAngle) {
        auto close_ang = match_template_args(toks, cur, end, true);
        if (!close_ang) return std::nullopt;
        cur = *close_ang + 1;
    }

    std::optional<std::pair<std::size_t, std::size_t>> params_range;
    if (cur < end && toks[cur].kind == TokenKind::LParen) {
        std::size_t close_paren = find_matching_delim(toks, cur, end, TokenKind::LParen, TokenKind::RParen);
        if (close_paren >= end) return std::nullopt;
        params_range = {cur + 1, close_paren};
        cur = close_paren + 1;
    }

    // Optional specifiers: mutable, constexpr, consteval, noexcept(...), -> ReturnType
    while (cur < end && toks[cur].kind != TokenKind::LBrace) {
        if (toks[cur].is_kw("mutable") || toks[cur].is_kw("constexpr") ||
            toks[cur].is_kw("consteval") || toks[cur].is_kw("static")) {
            ++cur;
        } else if (toks[cur].is_kw("noexcept")) {
            ++cur;
            if (cur < end && toks[cur].kind == TokenKind::LParen) {
                std::size_t cp = find_matching_delim(toks, cur, end, TokenKind::LParen, TokenKind::RParen);
                if (cp >= end) return std::nullopt;
                cur = cp + 1;
            }
        } else if (toks[cur].kind == TokenKind::ArrowRight) {
            ++cur;
            // Skip return type tokens up to '{'
            int p = 0, b = 0, a = 0;
            while (cur < end) {
                if (p == 0 && b == 0 && a == 0 && toks[cur].kind == TokenKind::LBrace) break;
                if (toks[cur].kind == TokenKind::Semi || toks[cur].kind == TokenKind::Comma) return std::nullopt;
                if (toks[cur].kind == TokenKind::LParen) ++p;
                else if (toks[cur].kind == TokenKind::RParen && p > 0) --p;
                else if (toks[cur].kind == TokenKind::LBracket) ++b;
                else if (toks[cur].kind == TokenKind::RBracket && b > 0) --b;
                else if (toks[cur].kind == TokenKind::LAngle) ++a;
                else if (toks[cur].kind == TokenKind::RAngle && a > 0) --a;
                else if (toks[cur].kind == TokenKind::Shr && a > 0) a = std::max(0, a - 2);
                ++cur;
            }
        } else {
            return std::nullopt;
        }
    }

    if (cur >= end || toks[cur].kind != TokenKind::LBrace) {
        return std::nullopt;
    }
    std::size_t close_brace = find_matching_delim(toks, cur, end, TokenKind::LBrace, TokenKind::RBrace);
    if (close_brace >= end) {
        return std::nullopt;
    }
    return LambdaInfo{i, close_brack, params_range, cur, close_brace};
}

template <typename OnFreeVar>
void scan_range(
    const std::vector<Token>& toks,
    std::size_t begin,
    std::size_t end,
    const std::unordered_set<std::string>& shadowed,
    bool in_block_body,
    OnFreeVar&& on_free_var) {
    std::unordered_set<std::string> local_shadowed = shadowed;

    for (std::size_t i = begin; i < end; ++i) {
        // Inside a lambda block body, detect simple local declarations like:
        //   auto x = ...;
        //   const auto& x = ...;
        //   auto [a, b] = ...;
        if (in_block_body &&
            (toks[i].is_kw("auto") || toks[i].is_kw("const") || toks[i].is_kw("constexpr"))) {
            std::size_t j = i;
            while (j < end && (toks[j].is_kw("const") || toks[j].is_kw("constexpr") ||
                               toks[j].is_kw("volatile") || toks[j].is_kw("static") ||
                               toks[j].is_kw("auto") || toks[j].kind == TokenKind::Amp ||
                               toks[j].kind == TokenKind::AndAnd || toks[j].kind == TokenKind::Star)) {
                ++j;
            }
            // Structured binding: auto [a, b] = expr
            if (j < end && toks[j].kind == TokenKind::LBracket) {
                std::size_t cb = find_matching_delim(toks, j, end, TokenKind::LBracket, TokenKind::RBracket);
                if (cb < end && cb + 1 < end && toks[cb + 1].kind == TokenKind::Eq) {
                    for (std::size_t k = j + 1; k < cb; ++k) {
                        if (toks[k].kind == TokenKind::Ident && !is_cpp_keyword_or_builtin(toks[k].text)) {
                            local_shadowed.insert(toks[k].text);
                        }
                    }
                    i = cb + 1; // continue scanning after '='
                    continue;
                }
            }
            // Simple variable declaration: [const] auto [&] name = expr
            if (j < end && toks[j].kind == TokenKind::Ident &&
                !is_cpp_keyword_or_builtin(toks[j].text) &&
                j + 1 < end && (toks[j + 1].kind == TokenKind::Eq || toks[j + 1].kind == TokenKind::Semi ||
                                toks[j + 1].kind == TokenKind::LParen || toks[j + 1].kind == TokenKind::LBrace)) {
                // Only treat as declaration if `auto` was actually seen between i and j
                bool saw_auto = false;
                for (std::size_t k = i; k < j; ++k) {
                    if (toks[k].is_kw("auto")) saw_auto = true;
                }
                if (saw_auto) {
                    std::string decl_name = toks[j].text;
                    // Scan initializer in current scope BEFORE adding decl_name to local_shadowed
                    i = j; // skip decl_name itself
                    local_shadowed.insert(std::move(decl_name));
                    continue;
                }
            }
        }

        // Check for C++ lambda
        if (toks[i].kind == TokenKind::LBracket) {
            if (auto lam = try_match_lambda(toks, i, end)) {
                std::unordered_set<std::string> lam_shadowed = local_shadowed;

                // 1. Capture list: [a, &b, c = expr, &d = expr]
                auto captures = split_top_level_commas(toks, lam->capture_open + 1, lam->capture_close);
                for (auto [cb, ce] : captures) {
                    if (cb >= ce) continue;
                    // Find top-level '=' for init-capture
                    std::size_t eq_pos = ce;
                    for (std::size_t k = cb; k < ce; ++k) {
                        if (toks[k].kind == TokenKind::Eq) {
                            eq_pos = k;
                            break;
                        }
                    }
                    if (eq_pos < ce) {
                        // Init-capture: [&] name = init_expr
                        for (std::size_t k = cb; k < eq_pos; ++k) {
                            if (toks[k].kind == TokenKind::Ident && !is_cpp_keyword_or_builtin(toks[k].text)) {
                                lam_shadowed.insert(toks[k].text);
                            }
                        }
                        scan_range(toks, eq_pos + 1, ce, local_shadowed, false, on_free_var);
                    } else {
                        // Simple capture: &, =, this, *this, x, &x
                        for (std::size_t k = cb; k < ce; ++k) {
                            if (toks[k].kind == TokenKind::Ident && !is_cpp_keyword_or_builtin(toks[k].text)) {
                                if (!local_shadowed.contains(toks[k].text)) {
                                    on_free_var(k);
                                }
                            }
                        }
                    }
                }

                // 2. Parameter list: (const T& x, int y = default_expr)
                if (lam->params_range) {
                    auto [pb, pe] = *lam->params_range;
                    auto params = split_top_level_commas(toks, pb, pe);
                    for (auto [ab, ae] : params) {
                        if (ab >= ae) continue;
                        std::size_t eq_pos = ae;
                        int p = 0, b = 0, br = 0;
                        for (std::size_t k = ab; k < ae; ++k) {
                            if (toks[k].kind == TokenKind::LParen) ++p;
                            else if (toks[k].kind == TokenKind::RParen && p > 0) --p;
                            else if (toks[k].kind == TokenKind::LBracket) ++b;
                            else if (toks[k].kind == TokenKind::RBracket && b > 0) --b;
                            else if (toks[k].kind == TokenKind::LBrace) ++br;
                            else if (toks[k].kind == TokenKind::RBrace && br > 0) --br;
                            else if (toks[k].kind == TokenKind::Eq && p == 0 && b == 0 && br == 0) {
                                eq_pos = k;
                                break;
                            }
                        }
                        // Default argument expression is evaluated in outer scope
                        if (eq_pos < ae) {
                            scan_range(toks, eq_pos + 1, ae, local_shadowed, false, on_free_var);
                        }
                        // Parameter name is the last Ident before eq_pos (not followed by :: or <)
                        if (eq_pos > ab) {
                            // Need at least 2 tokens (type + name) so unnamed `int` isn't treated as name
                            if (eq_pos - ab >= 2) {
                                for (std::size_t k = eq_pos; k > ab; --k) {
                                    std::size_t idx = k - 1;
                                    if (toks[idx].kind == TokenKind::Ident &&
                                        !is_cpp_keyword_or_builtin(toks[idx].text)) {
                                        lam_shadowed.insert(toks[idx].text);
                                        break;
                                    }
                                }
                            }
                        }
                    }
                }

                // 3. Lambda body
                scan_range(toks, lam->body_open + 1, lam->body_close, lam_shadowed, true, on_free_var);
                i = lam->body_close;
                continue;
            }
        }

        if (toks[i].kind != TokenKind::Ident) {
            continue;
        }

        // Cast expressions: static_cast<T>(expr), etc.
        if (is_cast_keyword(toks[i].text)) {
            if (i + 1 < end && toks[i + 1].kind == TokenKind::LAngle) {
                if (auto close_ang = match_template_args(toks, i + 1, end, true)) {
                    i = *close_ang;
                }
            }
            continue;
        }

        // Member access: a.b, a->b, a.*b, a->*b
        bool preceded_by_member = false;
        if (i > begin) {
            TokenKind prev = toks[i - 1].kind;
            if (prev == TokenKind::Dot || prev == TokenKind::ArrowRight) {
                preceded_by_member = true;
            } else if (prev == TokenKind::Star && i >= begin + 2 &&
                       (toks[i - 2].kind == TokenKind::Dot || toks[i - 2].kind == TokenKind::ArrowRight)) {
                preceded_by_member = true;
            }
        }

        // Qualified name: ns::id or ::id or id::member
        bool preceded_by_coloncolon = (i > begin && toks[i - 1].kind == TokenKind::ColonColon);
        bool followed_by_coloncolon = (i + 1 < end && toks[i + 1].kind == TokenKind::ColonColon);

        // Template instantiation: Foo<T>(...) / ns::Foo<T>{...} / Foo<T>::bar
        if (i + 1 < end && toks[i + 1].kind == TokenKind::LAngle) {
            if (auto close_ang = match_template_args(toks, i + 1, end, false)) {
                i = *close_ang;
                continue;
            }
        }

        if (preceded_by_member || preceded_by_coloncolon || followed_by_coloncolon) {
            continue;
        }

        if (is_cpp_keyword_or_builtin(toks[i].text)) {
            continue;
        }

        if (local_shadowed.contains(toks[i].text)) {
            continue;
        }

        on_free_var(i);
    }
}

} // namespace

bool is_cpp_keyword_or_builtin(std::string_view id) {
    return cpp_keywords_and_builtins().contains(id);
}

bool is_wildcard_expr(std::string_view expr) {
    return trim_ws(expr) == "_";
}

std::optional<std::string> expr_as_simple_ident(std::string_view expr) {
    std::string trimmed = trim_ws(expr);
    if (trimmed.empty() || trimmed == "_") {
        return std::nullopt;
    }
    auto toks = lex_lattix(trimmed, "<expr>");
    // Expect exactly [Ident, Eof]
    if (toks.size() == 2 && toks[0].kind == TokenKind::Ident && toks[1].kind == TokenKind::Eof) {
        if (is_cpp_keyword_or_builtin(toks[0].text)) {
            return std::nullopt;
        }
        return toks[0].text;
    }
    return std::nullopt;
}

std::vector<std::string> extract_free_vars(std::string_view expr) {
    std::vector<std::string> result;
    std::unordered_set<std::string> seen;
    auto toks = lex_lattix(expr, "<expr>");
    std::size_t end = toks.empty() ? 0 : toks.size() - 1; // exclude Eof
    std::unordered_set<std::string> empty_shadowed;
    scan_range(toks, 0, end, empty_shadowed, false, [&](std::size_t idx) {
        const std::string& name = toks[idx].text;
        if (seen.insert(name).second) {
            result.push_back(name);
        }
    });
    return result;
}

std::string rename_free_vars_in_expr(
    std::string_view expr,
    const std::unordered_map<std::string, std::string>& mapping) {
    if (mapping.empty()) {
        return std::string(expr);
    }
    auto toks = lex_lattix(expr, "<expr>");
    std::size_t end = toks.empty() ? 0 : toks.size() - 1;
    std::unordered_set<std::string> empty_shadowed;
    bool changed = false;
    scan_range(toks, 0, end, empty_shadowed, false, [&](std::size_t idx) {
        auto it = mapping.find(toks[idx].text);
        if (it != mapping.end()) {
            toks[idx].text = it->second;
            changed = true;
        }
    });
    if (!changed) {
        return std::string(expr);
    }
    return reconstruct_tokens(toks, 0, end);
}

} // namespace lattix::compiler

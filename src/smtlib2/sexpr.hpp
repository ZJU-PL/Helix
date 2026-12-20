#pragma once

#include <string>
#include <vector>

namespace smtinterpol {

// Lightweight S-expression tree for parsing SMT-LIB attributes, info, and proofs.
struct SExpr {
    enum class Kind : uint8_t { Atom, String, Keyword, List };
    Kind kind = Kind::Atom;
    std::string text;
    std::vector<SExpr> children;

    std::string to_string() const {
        if (kind == Kind::List) {
            std::string s = "(";
            for (size_t i = 0; i < children.size(); ++i) {
                if (i > 0) s.push_back(' ');
                s.append(children[i].to_string());
            }
            s.push_back(')');
            return s;
        }
        if (kind == Kind::String) {
            std::string s = "\"";
            for (char c : text) {
                if (c == '"') s.push_back('"');
                s.push_back(c);
            }
            s.push_back('"');
            return s;
        }
        return text;
    }
};

} // namespace smtinterpol

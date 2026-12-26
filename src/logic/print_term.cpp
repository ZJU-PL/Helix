#include "logic/print_term.hpp"
#include "logic/formula_let.hpp"
#include "logic/smtlib_constants.hpp"
#include "theory/strings/unicode_string.hpp"

#include <cctype>
#include <vector>

namespace helix::print_term {

namespace {

bool is_symbol_char(char c) noexcept {
    if (std::isalnum(static_cast<unsigned char>(c))) return true;
    switch (c) {
        case '~': case '!': case '@': case '$': case '%': case '^': case '&':
        case '*': case '_': case '-': case '+': case '=': case '<': case '>':
        case '.': case '?': case '/':
            return true;
        default:
            return false;
    }
}

bool is_reserved_word(std::string_view s) noexcept {
    return s == "let" || s == "forall" || s == "exists" || s == "match" ||
           s == "lambda" || s == "par" || s == "NUMERAL" || s == "DECIMAL" ||
           s == "STRING" || s == "_" || s == "!" || s == "as" ||
           s == "BINARY" || s == "HEXADECIMAL";
}

} // namespace

bool is_simple_symbol(std::string_view name) noexcept {
    if (name.empty()) return false;
    if (std::isdigit(static_cast<unsigned char>(name[0]))) return false;
    if (is_reserved_word(name)) return false;
    for (char c : name) {
        if (!is_symbol_char(c)) return false;
    }
    return true;
}

std::string quote_identifier(std::string_view name) {
    if (is_simple_symbol(name)) return std::string(name);
    std::string res;
    res.reserve(name.size() + 2);
    res.push_back('|');
    res.append(name);
    res.push_back('|');
    return res;
}

std::string quote_string(std::string_view content) {
    std::string res;
    res.reserve(content.size() + 2);
    res.push_back('"');
    for (char c : content) {
        if (c == '"') res.push_back('"');
        res.push_back(c);
    }
    res.push_back('"');
    return res;
}

std::string format_constant(const ConstantTerm* c) {
    switch (c->const_kind()) {
        case ConstantKind::Numeral: {
            const Rational& r = c->rational();
            if (r.is_negative()) {
                return "(- " + r.abs().to_string() + ")";
            }
            return r.to_string();
        }
        case ConstantKind::Decimal: {
            if (!c->raw_string().empty()) {
                std::string s(c->raw_string());
                if (s.find('.') == std::string::npos) s += ".0";
                return s;
            }
            return c->rational().to_string();
        }
        case ConstantKind::RationalVal: {
            const Rational& r = c->rational();
            bool is_real = c->sort()->is_real_sort();
            std::string num_str = r.numerator().abs().to_string();
            if (is_real) num_str += ".0";
            if (r.is_negative()) num_str = "(- " + num_str + ")";
            if (!r.is_integral()) {
                return "(/ " + num_str + " " + r.denominator().to_string() + ".0)";
            }
            return num_str;
        }
        case ConstantKind::BitVec: {
            uint32_t w = c->sort()->bitvec_width();
            return "(_ bv" + c->rational().numerator().to_string() + " " + std::to_string(w) + ")";
        }
        case ConstantKind::FloatingPoint: {
            const Sort* rs = c->sort()->real_sort();
            uint32_t eb = rs->fp_exp_width();
            uint32_t sb = rs->fp_sig_width();
            const BigInt& bv = c->rational().numerator();
            uint32_t total = eb + sb;
            std::string s;
            s.reserve(10 + total);
            s += "(fp #b";
            s.push_back(bv.test_bit(total - 1) ? '1' : '0');
            s += " #b";
            for (uint32_t i = eb; i > 0; --i) {
                s.push_back(bv.test_bit(sb - 1 + i - 1) ? '1' : '0');
            }
            s += " #b";
            for (uint32_t i = sb - 1; i > 0; --i) {
                s.push_back(bv.test_bit(i - 1) ? '1' : '0');
            }
            s.push_back(')');
            return s;
        }
        case ConstantKind::FiniteField: {
            return "(_ ff" + c->rational().numerator().to_string() + " " +
                   std::string(c->sort()->real_sort()->indices()[0]) + ")";
        }
        case ConstantKind::String: {
            return strings::encode_smtlib_string(strings::from_utf8(c->raw_string()));
        }
    }
    return "";
}

void append(std::string& out, const Term* root) {
    struct Frame {
        const Term* term;
        const char* literal;
    };
    std::vector<Frame> stack;
    stack.push_back({root, nullptr});

    while (!stack.empty()) {
        Frame f = stack.back();
        stack.pop_back();
        if (f.literal != nullptr) {
            out.append(f.literal);
            continue;
        }
        const Term* t = f.term;
        switch (t->kind()) {
            case TermKind::Constant:
                out.append(format_constant(t->as_const()));
                break;
            case TermKind::Variable:
                out.append(quote_identifier(t->as_var()->name()));
                break;
            case TermKind::Application: {
                const auto* app = t->as_app();
                FunctionSymbol* fn = app->function();
                std::string fname = fn->indexed_name();
                if (fn->is_return_overload()) {
                    fname = "(as " + fname + " " + fn->return_sort()->to_string() + ")";
                }
                if (app->num_params() == 0) {
                    out.append(fname);
                } else {
                    out.push_back('(');
                    out.append(fname);
                    stack.push_back({nullptr, ")"});
                    for (size_t i = app->num_params(); i > 0; --i) {
                        stack.push_back({app->param(i - 1), nullptr});
                        stack.push_back({nullptr, " "});
                    }
                }
                break;
            }
            case TermKind::Let: {
                const auto* lt = t->as_let();
                out.append("(let (");
                auto vars = lt->variables();
                auto vals = lt->values();
                for (size_t i = 0; i < vars.size(); ++i) {
                    if (i > 0) out.push_back(' ');
                    out.push_back('(');
                    out.append(quote_identifier(vars[i]->name()));
                    out.push_back(' ');
                    append(out, vals[i]);
                    out.push_back(')');
                }
                out.append(") ");
                stack.push_back({nullptr, ")"});
                stack.push_back({lt->subterm(), nullptr});
                break;
            }
            case TermKind::Quantified: {
                const auto* q = t->as_quant();
                out.append(q->is_forall() ? "(forall (" : "(exists (");
                auto vars = q->variables();
                for (size_t i = 0; i < vars.size(); ++i) {
                    if (i > 0) out.push_back(' ');
                    out.push_back('(');
                    out.append(quote_identifier(vars[i]->name()));
                    out.push_back(' ');
                    out.append(vars[i]->sort()->to_string());
                    out.push_back(')');
                }
                out.append(") ");
                stack.push_back({nullptr, ")"});
                stack.push_back({q->subformula(), nullptr});
                break;
            }
            case TermKind::Annotated: {
                const auto* at = t->as_annot();
                out.append("(! ");
                append(out, at->subterm());
                for (const auto& a : at->annotations()) {
                    out.push_back(' ');
                    out.append(a.key);
                    if (std::holds_alternative<std::string_view>(a.value)) {
                        out.push_back(' ');
                        out.append(quote_identifier(std::get<std::string_view>(a.value)));
                    } else if (std::holds_alternative<Term*>(a.value)) {
                        out.push_back(' ');
                        append(out, std::get<Term*>(a.value));
                    } else if (std::holds_alternative<std::vector<Term*>>(a.value)) {
                        out.append(" (");
                        const auto& tv = std::get<std::vector<Term*>>(a.value);
                        for (size_t i = 0; i < tv.size(); ++i) {
                            if (i > 0) out.push_back(' ');
                            append(out, tv[i]);
                        }
                        out.push_back(')');
                    } else if (std::holds_alternative<std::vector<std::string_view>>(a.value)) {
                        out.append(" (");
                        const auto& sv = std::get<std::vector<std::string_view>>(a.value);
                        for (size_t i = 0; i < sv.size(); ++i) {
                            if (i > 0) out.push_back(' ');
                            out.append(sv[i]);
                        }
                        out.push_back(')');
                    }
                }
                out.push_back(')');
                break;
            }
            case TermKind::Lambda: {
                const auto* lm = t->as_lambda();
                out.append("(lambda (");
                auto vars = lm->variables();
                for (size_t i = 0; i < vars.size(); ++i) {
                    if (i > 0) out.push_back(' ');
                    out.push_back('(');
                    out.append(quote_identifier(vars[i]->name()));
                    out.push_back(' ');
                    out.append(vars[i]->sort()->to_string());
                    out.push_back(')');
                }
                out.append(") ");
                stack.push_back({nullptr, ")"});
                stack.push_back({lm->subterm(), nullptr});
                break;
            }
            case TermKind::Match: {
                const auto* mt = t->as_match();
                out.append("(match ");
                append(out, mt->data_term());
                out.append(" (");
                auto cases = mt->cases();
                for (size_t i = 0; i < cases.size(); ++i) {
                    if (i > 0) out.push_back(' ');
                    out.push_back('(');
                    if (cases[i].constructor) {
                        if (cases[i].vars.empty()) {
                            out.append(quote_identifier(cases[i].constructor->name()));
                        } else {
                            out.push_back('(');
                            out.append(quote_identifier(cases[i].constructor->name()));
                            for (TermVariable* v : cases[i].vars) {
                                out.push_back(' ');
                                out.append(quote_identifier(v->name()));
                            }
                            out.push_back(')');
                        }
                    } else if (!cases[i].vars.empty()) {
                        out.append(quote_identifier(cases[i].vars[0]->name()));
                    }
                    out.push_back(' ');
                    append(out, cases[i].body);
                    out.push_back(')');
                }
                out.append("))");
                break;
            }
        }
    }
}

void append_let(std::string& out, const Term* term) {
    Term* letted = formula_let(const_cast<Term*>(term));
    append(out, letted);
}

void append(std::ostream& os, const Term* term) {
    std::string s;
    append(s, term);
    os << s;
}

std::string format_term(const Term* term, bool use_let) {
    std::string s;
    if (use_let) append_let(s, term);
    else append(s, term);
    return s;
}

} // namespace helix::print_term

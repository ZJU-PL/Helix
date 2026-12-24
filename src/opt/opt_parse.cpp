#include "opt/opt_parse.hpp"
#include "logic/bigint.hpp"
#include "logic/rational.hpp"
#include "logic/smtlib_constants.hpp"
#include "logic/theory.hpp"
#include "opt/opt_context.hpp"

#include <cctype>
#include <cstdint>
#include <fstream>
#include <sstream>
#include <unordered_map>
#include <vector>

namespace helix::opt {

namespace {

std::string trim_sv(std::string_view s) {
    size_t b = 0;
    while (b < s.size() && std::isspace(static_cast<unsigned char>(s[b]))) ++b;
    size_t e = s.size();
    while (e > b && std::isspace(static_cast<unsigned char>(s[e - 1]))) --e;
    return std::string(s.substr(b, e - b));
}

Rational parse_positive_weight(std::string_view tok) {
    if (tok.find('.') != std::string_view::npos) {
        return Rational::from_decimal_string(tok);
    }
    return Rational::from_string(tok);
}

std::string format_opt_int_or_rat(const OptValue& v) {
    if (v.is_pos_inf()) return "oo";
    if (v.is_neg_inf()) return "-oo";
    if (v.finite.is_integral()) return v.finite.numerator().to_string();
    return v.finite.to_string();
}

Term* mk_bool_clause(Theory& th, const std::vector<Term*>& lits) {
    if (lits.empty()) return th.false_term();
    if (lits.size() == 1) return lits[0];
    return th.mk_or(lits);
}

Term* mk_arith_bin(Theory& th, std::string_view op, Term* a, Term* b) {
    Sort* s2[2] = {a->sort(), b->sort()};
    return th.term(th.get_function(op, s2), a, b);
}

void apply_common_options(OptContext& opt, const OptionMap& options) {
    auto& p = opt.params();
    p.timeout_ms = options.timeout_ms();
    p.rlimit = options.resource_limit();
    p.random_seed = options.random_seed();
}

} // namespace

WCNFParser::WCNFParser(OptionMap& options, std::ostream& out)
    : options_(options), out_(out) {}

int WCNFParser::parse_file(const std::string& filename) {
    std::ifstream ifs(filename);
    if (!ifs.is_open()) {
        std::cerr << "Cannot open WCNF file: " << filename << "\n";
        return 1;
    }
    return parse_stream(ifs);
}

int WCNFParser::parse_stream(std::istream& in) {
    Theory th;
    th.set_logic(Logics::all_logic());
    OptContext opt(th);
    apply_common_options(opt, options_);

    constexpr int64_t kMaxWcnfVar = 10000000;
    std::vector<Term*> vars;
    auto ensure_var = [&](int64_t lit) -> Term* {
        int64_t idx = lit < 0 ? -lit : lit;
        while (static_cast<int64_t>(vars.size()) <= idx) {
            size_t n = vars.size();
            if (n == 0) {
                vars.push_back(nullptr);
            } else {
                vars.push_back(th.term(th.declare_fun("x" + std::to_string(n), {}, th.bool_sort())));
            }
        }
        return lit < 0 ? th.mk_not(vars[static_cast<size_t>(idx)]) : vars[static_cast<size_t>(idx)];
    };

    bool has_top = false;
    Rational top = Rational::zero();
    bool unweighted_cnf = false;
    bool has_soft = false;
    unsigned soft_obj = 0;

    std::string line;
    while (std::getline(in, line)) {
        size_t pos = 0;
        while (pos < line.size() && std::isspace(static_cast<unsigned char>(line[pos]))) ++pos;
        if (pos >= line.size() || line[pos] == 'c' || line[pos] == '%') continue;

        if (line[pos] == 'p') {
            std::istringstream iss(line.substr(pos));
            std::string p, fmt;
            int64_t nvars = 0, nclauses = 0;
            std::string top_tok;
            iss >> p >> fmt >> nvars >> nclauses;
            if (nvars < 0 || nvars > kMaxWcnfVar) {
                std::cerr << "Invalid WCNF variable count: " << nvars << "\n";
                return 1;
            }
            if (fmt == "cnf") {
                unweighted_cnf = true;
            } else if (fmt == "wcnf") {
                if (iss >> top_tok) {
                    try {
                        top = parse_positive_weight(top_tok);
                    } catch (const std::exception& ex) {
                        std::cerr << "Invalid WCNF top weight '" << top_tok << "': " << ex.what() << "\n";
                        return 1;
                    }
                    if (top.signum() < 0) {
                        std::cerr << "Invalid WCNF top weight '" << top_tok << "': must be non-negative\n";
                        return 1;
                    }
                    has_top = true;
                }
            } else {
                std::cerr << "Unsupported WCNF header format: " << fmt << "\n";
                return 1;
            }
            for (int64_t i = 1; i <= nvars; ++i) ensure_var(i);
            continue;
        }

        std::istringstream iss(line.substr(pos));
        bool is_hard = false;
        Rational w = Rational::one();
        if (!unweighted_cnf) {
            std::string wtok;
            if (!(iss >> wtok)) continue;
            if (wtok == "h" || wtok == "H") {
                is_hard = true;
            } else {
                try {
                    w = parse_positive_weight(wtok);
                } catch (const std::exception& ex) {
                    std::cerr << "Invalid WCNF weight '" << wtok << "': " << ex.what() << "\n";
                    return 1;
                }
                if (w.signum() < 0) {
                    std::cerr << "Invalid WCNF weight '" << wtok << "': must be non-negative\n";
                    return 1;
                }
                if (has_top && w >= top) {
                    is_hard = true;
                }
            }
        }

        std::vector<Term*> lits;
        int64_t lit = 0;
        while (iss >> lit) {
            if (lit == 0) break;
            if (lit == INT64_MIN || lit > kMaxWcnfVar || lit < -kMaxWcnfVar) {
                std::cerr << "Invalid WCNF literal: " << lit << "\n";
                return 1;
            }
            lits.push_back(ensure_var(lit));
        }
        Term* cl = mk_bool_clause(th, lits);
        if (is_hard) {
            opt.add_hard(cl);
        } else {
            soft_obj = opt.add_soft(cl, w);
            has_soft = true;
        }
    }

    LBool res = opt.optimize();
    if (res == LBool::UNSAT) {
        out_ << "s UNSATISFIABLE\n";
    } else if (res == LBool::UNKNOWN) {
        out_ << "s UNKNOWN\n";
    } else {
        OptValue cost = has_soft ? opt.get_upper_value(soft_obj) : OptValue::zero();
        out_ << "o " << format_opt_int_or_rat(cost) << "\n";
        out_ << "s OPTIMUM FOUND\n";
        if (options_.produce_models()) {
            out_ << "v";
            for (size_t i = 1; i < vars.size(); ++i) {
                Term* v = opt.evaluate_in_model(vars[i]);
                out_ << " " << (v == th.true_term() ? "" : "-") << i;
            }
            out_ << " 0\n";
        }
    }
    out_.flush();
    return 0;
}

OPBParser::OPBParser(OptionMap& options, std::ostream& out)
    : options_(options), out_(out) {}

int OPBParser::parse_file(const std::string& filename) {
    std::ifstream ifs(filename);
    if (!ifs.is_open()) {
        std::cerr << "Cannot open OPB file: " << filename << "\n";
        return 1;
    }
    return parse_stream(ifs);
}

int OPBParser::parse_stream(std::istream& in) {
    Theory th;
    th.set_logic(Logics::all_logic());
    OptContext opt(th);
    apply_common_options(opt, options_);

    Sort* I = th.int_sort();
    Term* zero = th.numeral(BigInt(0), I);

    std::vector<std::string> var_order;
    std::unordered_map<std::string, Term*> var_map;
    auto ensure_var = [&](const std::string& name) -> Term* {
        auto it = var_map.find(name);
        if (it != var_map.end()) return it->second;
        Term* t = th.term(th.declare_fun(name, {}, th.bool_sort()));
        var_map.emplace(name, t);
        var_order.push_back(name);
        return t;
    };

    auto parse_lin_expr = [&](const std::vector<std::string>& toks, size_t start, size_t end) -> Term* {
        std::vector<Term*> parts;
        BigInt pending_sign(1);
        size_t i = start;
        while (i < end) {
            const std::string& tok = toks[i];
            if (tok == "+") {
                pending_sign = BigInt(1);
                ++i;
                continue;
            }
            if (tok == "-") {
                pending_sign = BigInt(-1);
                ++i;
                continue;
            }
            // Coefficient token (optional leading +/-).
            bool is_num = (!tok.empty() && (std::isdigit(static_cast<unsigned char>(tok[0])) ||
                           ((tok[0] == '+' || tok[0] == '-') && tok.size() > 1 &&
                            std::isdigit(static_cast<unsigned char>(tok[1])))));
            if (!is_num) {
                throw SMTLIBException("Expected integer coefficient in OPB expression, got '" + tok + "'");
            }
            std::string coeff_tok = (tok[0] == '+') ? tok.substr(1) : tok;
            BigInt coeff(coeff_tok);
            coeff *= pending_sign;
            pending_sign = BigInt(1);
            ++i;
            if (i >= end) {
                throw SMTLIBException("Missing literal after coefficient in OPB expression");
            }
            std::string lit_tok = toks[i++];
            bool neg = false;
            if (!lit_tok.empty() && lit_tok[0] == '~') {
                neg = true;
                lit_tok = lit_tok.substr(1);
            }
            if (lit_tok.empty()) {
                throw SMTLIBException("Empty literal name in OPB expression");
            }
            Term* v = ensure_var(lit_tok);
            if (!coeff.is_zero()) {
                Term* ct = th.numeral(coeff, I);
                parts.push_back(neg ? th.mk_ite(v, zero, ct) : th.mk_ite(v, ct, zero));
            }
        }
        if (parts.empty()) return zero;
        if (parts.size() == 1) return parts[0];
        Sort* i2[2] = {I, I};
        return th.term(th.get_function(smtlib::PLUS, i2), parts);
    };

    bool has_obj = false;
    bool obj_is_max = false;
    unsigned obj_idx = 0;

    std::string raw_line;
    std::string accum;
    while (std::getline(in, raw_line)) {
        size_t pos = 0;
        while (pos < raw_line.size() && std::isspace(static_cast<unsigned char>(raw_line[pos]))) ++pos;
        if (pos >= raw_line.size() || raw_line[pos] == '*') continue;
        accum.append(raw_line.substr(pos));
        accum.push_back(' ');

        size_t semi;
        while ((semi = accum.find(';')) != std::string::npos) {
            std::string stmt = trim_sv(std::string_view(accum).substr(0, semi));
            accum.erase(0, semi + 1);
            if (stmt.empty()) continue;

            // Tokenize keeping standalone relational operators separated if glued.
            std::vector<std::string> toks;
            for (size_t k = 0; k < stmt.size();) {
                while (k < stmt.size() && std::isspace(static_cast<unsigned char>(stmt[k]))) ++k;
                if (k >= stmt.size()) break;
                if ((stmt[k] == '>' || stmt[k] == '<') && k + 1 < stmt.size() && stmt[k + 1] == '=') {
                    toks.push_back(stmt.substr(k, 2));
                    k += 2;
                } else if (stmt[k] == '=' || stmt[k] == '>' || stmt[k] == '<') {
                    toks.push_back(stmt.substr(k, 1));
                    ++k;
                } else {
                    size_t start = k;
                    while (k < stmt.size() && !std::isspace(static_cast<unsigned char>(stmt[k])) &&
                           stmt[k] != '=' && stmt[k] != '>' && stmt[k] != '<') {
                        ++k;
                    }
                    toks.push_back(stmt.substr(start, k - start));
                }
            }
            if (toks.empty()) continue;

            try {
                if (toks[0] == "min:" || toks[0] == "max:") {
                    obj_is_max = (toks[0] == "max:");
                    Term* expr = parse_lin_expr(toks, 1, toks.size());
                    obj_idx = opt.add_objective(expr, obj_is_max);
                    has_obj = true;
                } else {
                    size_t rel_pos = toks.size();
                    for (size_t k = 0; k < toks.size(); ++k) {
                        if (toks[k] == ">=" || toks[k] == "<=" || toks[k] == "=" ||
                            toks[k] == ">" || toks[k] == "<") {
                            rel_pos = k;
                            break;
                        }
                    }
                    if (rel_pos == toks.size() || rel_pos + 1 >= toks.size()) {
                        std::cerr << "Invalid OPB constraint: " << stmt << "\n";
                        return 1;
                    }
                    Term* lhs = parse_lin_expr(toks, 0, rel_pos);
                    std::string rhs_s;
                    for (size_t k = rel_pos + 1; k < toks.size(); ++k) rhs_s += toks[k];
                    if (!rhs_s.empty() && rhs_s[0] == '+') rhs_s.erase(0, 1);
                    BigInt rhs_val(rhs_s);
                    Term* rhs = th.numeral(rhs_val, I);
                    const std::string& op = toks[rel_pos];
                    Term* c = (op == "=") ? th.mk_eq(lhs, rhs)
                            : (op == ">=" ? mk_arith_bin(th, smtlib::GEQ, lhs, rhs)
                            : (op == "<=" ? mk_arith_bin(th, smtlib::LEQ, lhs, rhs)
                            : (op == ">"  ? mk_arith_bin(th, smtlib::GT, lhs, rhs)
                                          : mk_arith_bin(th, smtlib::LT, lhs, rhs))));
                    opt.add_hard(c);
                }
            } catch (const std::exception& ex) {
                std::cerr << "OPB parse error: " << ex.what() << "\n";
                return 1;
            }
        }
    }

    LBool res = opt.optimize();
    if (res == LBool::UNSAT) {
        out_ << "s UNSATISFIABLE\n";
    } else if (res == LBool::UNKNOWN) {
        out_ << "s UNKNOWN\n";
    } else {
        if (has_obj) {
            OptValue ov = obj_is_max ? opt.get_upper_value(obj_idx) : opt.get_lower_value(obj_idx);
            out_ << "o " << format_opt_int_or_rat(ov) << "\n";
            out_ << "s OPTIMUM FOUND\n";
        } else {
            out_ << "s SATISFIABLE\n";
        }
        if (options_.produce_models()) {
            out_ << "v";
            for (const auto& name : var_order) {
                Term* v = opt.evaluate_in_model(var_map[name]);
                out_ << " " << (v == th.true_term() ? "" : "-") << name;
            }
            out_ << "\n";
        }
    }
    out_.flush();
    return 0;
}

} // namespace helix::opt

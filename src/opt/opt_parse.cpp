#include "opt/opt_parse.hpp"
#include "logic/bigint.hpp"
#include "logic/exceptions.hpp"
#include "logic/print_term.hpp"
#include "logic/rational.hpp"
#include "logic/smtlib_constants.hpp"
#include "logic/theory.hpp"
#include "opt/opt_context.hpp"

#include <algorithm>
#include <cctype>
#include <cstdint>
#include <fstream>
#include <optional>
#include <sstream>
#include <unordered_map>
#include <unordered_set>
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

std::string to_lower_str(std::string_view s) {
    std::string r;
    r.reserve(s.size());
    for (char c : s) r.push_back(static_cast<char>(std::tolower(static_cast<unsigned char>(c))));
    return r;
}

Rational parse_positive_weight(std::string_view tok) {
    Rational r = (tok.find('.') != std::string_view::npos)
                     ? Rational::from_decimal_string(tok)
                     : Rational::from_string(tok);
    if (!r.is_rational() || r.is_negative()) {
        throw SMTLIBException("Weight must be finite and non-negative");
    }
    return r;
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

Term* ensure_nullary_const(Theory& th, const std::string& name, Sort* sort) {
    if (FunctionSymbol* existing = th.lookup_declared_fun(name)) {
        if (existing->num_params() == 0 && existing->return_sort()->real_sort()->equals_sort(sort->real_sort())) {
            return th.term(existing);
        }
        throw SMTLIBException("Symbol '" + name + "' already declared with incompatible signature");
    }
    return th.term(th.declare_fun(name, {}, sort));
}

Term* mk_pb_constraint(Theory& th,
                       std::string_view pb_op,
                       const BigInt& rhs,
                       const std::vector<std::pair<BigInt, Term*>>& terms) {
    // Normalize negative coefficients: (-c) * lit == c * (1 - !lit) = c - c * !lit,
    // so adding +c to both sides yields +c * !lit and shifts rhs by +c.
    // All resulting PB indices are guaranteed non-negative valid SMT-LIB2 numerals.
    BigInt norm_rhs = rhs;
    BigInt sum_w = BigInt::zero();
    std::vector<std::pair<BigInt, Term*>> norm_terms;
    norm_terms.reserve(terms.size());
    for (const auto& [coeff, lit] : terms) {
        if (coeff.is_zero()) continue;
        if (coeff.is_negative()) {
            BigInt pos = -coeff;
            norm_rhs += pos;
            sum_w += pos;
            norm_terms.emplace_back(std::move(pos), th.mk_not(lit));
        } else {
            sum_w += coeff;
            norm_terms.emplace_back(coeff, lit);
        }
    }
    if (pb_op == smtlib::PBLE) {
        if (norm_rhs.is_negative()) return th.false_term();
        if (sum_w <= norm_rhs) return th.true_term();
    } else if (pb_op == smtlib::PBGE) {
        if (norm_rhs <= BigInt::zero()) return th.true_term();
        if (sum_w < norm_rhs) return th.false_term();
    } else { // pbeq
        if (norm_rhs.is_negative() || sum_w < norm_rhs) return th.false_term();
        if (norm_terms.empty()) return norm_rhs.is_zero() ? th.true_term() : th.false_term();
    }
    if (norm_terms.empty()) {
        if (pb_op == smtlib::PBLE) return BigInt::zero() <= norm_rhs ? th.true_term() : th.false_term();
        if (pb_op == smtlib::PBGE) return BigInt::zero() >= norm_rhs ? th.true_term() : th.false_term();
        return norm_rhs.is_zero() ? th.true_term() : th.false_term();
    }
    std::vector<std::string> idx_storage;
    idx_storage.reserve(1 + norm_terms.size());
    idx_storage.push_back(norm_rhs.to_string());
    std::vector<Term*> args;
    args.reserve(norm_terms.size());
    for (const auto& [coeff, lit] : norm_terms) {
        idx_storage.push_back(coeff.to_string());
        args.push_back(lit);
    }
    std::vector<std::string_view> idx_views;
    idx_views.reserve(idx_storage.size());
    for (const auto& s : idx_storage) idx_views.push_back(s);
    std::vector<Sort*> sorts(args.size(), th.bool_sort());
    FunctionSymbol* fn = th.get_function_with_result(pb_op, idx_views, th.bool_sort(), sorts);
    return th.term(fn, args);
}

BigInt pow10_bigint(uint64_t exp) {
    BigInt res = BigInt::one();
    BigInt base(10);
    while (exp > 0) {
        if (exp & 1) res *= base;
        exp >>= 1;
        if (exp > 0) base *= base;
    }
    return res;
}

bool parse_lp_unsigned_number(std::string_view s, Rational& out) {
    if (s.empty()) return false;
    size_t i = 0;
    std::string digits;
    bool seen_digit = false;
    while (i < s.size() && std::isdigit(static_cast<unsigned char>(s[i]))) {
        digits.push_back(s[i++]);
        seen_digit = true;
    }
    int64_t frac_digits = 0;
    if (i < s.size() && s[i] == '.') {
        ++i;
        while (i < s.size() && std::isdigit(static_cast<unsigned char>(s[i]))) {
            digits.push_back(s[i++]);
            ++frac_digits;
            seen_digit = true;
        }
    }
    if (!seen_digit) return false;
    int64_t exp10 = 0;
    if (i < s.size() && (s[i] == 'e' || s[i] == 'E')) {
        ++i;
        bool neg_exp = false;
        if (i < s.size() && (s[i] == '+' || s[i] == '-')) {
            neg_exp = (s[i] == '-');
            ++i;
        }
        if (i >= s.size() || !std::isdigit(static_cast<unsigned char>(s[i]))) return false;
        while (i < s.size() && std::isdigit(static_cast<unsigned char>(s[i]))) {
            if (exp10 < 100000) exp10 = exp10 * 10 + (s[i] - '0');
            ++i;
        }
        if (neg_exp) exp10 = -exp10;
    }
    if (i != s.size()) return false;
    // Strip leading zeros.
    size_t nz = 0;
    while (nz + 1 < digits.size() && digits[nz] == '0') ++nz;
    BigInt mantissa(digits.substr(nz));
    int64_t shift = exp10 - frac_digits;
    if (shift >= 0) {
        if (shift > 10000) return false;
        out = Rational::value_of(mantissa * pow10_bigint(static_cast<uint64_t>(shift)));
    } else {
        uint64_t denom_exp = static_cast<uint64_t>(-shift);
        if (denom_exp > 10000) return false;
        out = Rational::value_of(mantissa, pow10_bigint(denom_exp));
    }
    return true;
}

} // namespace

void apply_option_map_to_opt(OptContext& opt, const OptionMap& options) {
    auto& p = opt.params();
    if (p.priority != options.opt_priority()) {
        p.priority = options.opt_priority();
        opt.clear_iterators();
    }
    p.maxsat_engine = options.opt_maxsat_engine();
    p.optsmt_engine = options.opt_optsmt_engine();
    p.bisect_rounds = static_cast<uint32_t>(options.opt_bisect_rounds());
    p.bv_box_engine = options.opt_bv_box_engine();
    p.bv_box_threads = static_cast<uint32_t>(options.opt_bv_box_threads());
    p.bv_box_chunk_bits = static_cast<uint32_t>(options.opt_bv_box_chunk_bits());
    p.elim_quantifiers = options.opt_elim_quantifiers();
    p.maxlex_enable = options.opt_maxlex_enable();
    p.enable_core_rotate = options.opt_enable_core_rotate();
    p.maxres_lp_relaxation = options.opt_maxres_lp_relaxation();
    p.lp_relaxation_rlimit = options.opt_maxres_lp_relaxation_rlimit();
    p.elim_01 = options.opt_elim_01();
    p.pareto_cone_step = options.opt_pareto_cone_step();
    p.enable_sat = options.opt_enable_sat();
    p.enable_lns = options.opt_enable_lns();
    p.lns_conflicts = options.opt_lns_conflicts();
    p.enable_sls = options.opt_enable_sls();
    p.lex_after_unbounded = options.opt_lex_after_unbounded();
    p.dump_models = options.opt_dump_models();
    p.dump_benchmarks = options.opt_dump_benchmarks();
    p.solution_prefix = options.opt_solution_prefix();
    p.incremental = options.opt_incremental();
    p.validate = options.opt_validate();
    p.timeout_ms = options.timeout_ms();
    p.rlimit = options.resource_limit();
    p.random_seed = options.random_seed();
    p.sat_solver = options.sat_solver();
    p.sat_profile = options.sat_profile();
    p.mcsat_mode = options.mcsat_mode();
    p.mcsat_na_mgcd = options.mcsat_na_mgcd();
    p.mcsat_na_nlsat = options.mcsat_na_nlsat();
    p.mcsat_na_bound = options.mcsat_na_bound();
    p.mcsat_na_bound_min = options.mcsat_na_bound_min();
    p.mcsat_na_bound_max = options.mcsat_na_bound_max();
    p.mcsat_l2o = options.mcsat_l2o();
    p.mcsat_partial_restart = options.mcsat_partial_restart();
    p.core_minimize = options.core_minimize();
}

OptInputFormat detect_opt_format(std::string_view content, std::string_view filename) {
    if (!filename.empty()) {
        auto dot = filename.rfind('.');
        if (dot != std::string_view::npos) {
            std::string ext = to_lower_str(filename.substr(dot));
            if (ext == ".wcnf" || ext == ".cnf") return OptInputFormat::WCNF;
            if (ext == ".opb") return OptInputFormat::OPB;
            if (ext == ".lp") return OptInputFormat::LP;
            if (ext == ".smt2") return OptInputFormat::SMT2;
        }
    }

    // Check first non-whitespace character quickly for SMT-LIB2.
    size_t p0 = 0;
    while (p0 < content.size() && std::isspace(static_cast<unsigned char>(content[p0]))) ++p0;
    if (p0 >= content.size()) return OptInputFormat::SMT2;
    if (content[p0] == '(' || content[p0] == ';') return OptInputFormat::SMT2;

    // Scan lines to distinguish WCNF / OPB / LP / SMT2.
    std::istringstream iss{std::string(content)};
    std::string line;
    bool saw_star_comment = false;
    bool saw_backslash_comment = false;
    bool saw_c_comment = false;
    while (std::getline(iss, line)) {
        std::string tr = trim_sv(line);
        if (tr.empty()) continue;
        if (tr[0] == '(' || tr[0] == ';') return OptInputFormat::SMT2;
        if (tr[0] == '*') { saw_star_comment = true; continue; }
        if (tr[0] == '\\') { saw_backslash_comment = true; continue; }
        if ((tr[0] == 'c' || tr[0] == '%') && (tr.size() == 1 || std::isspace(static_cast<unsigned char>(tr[1])))) {
            saw_c_comment = true;
            continue;
        }

        std::string low = to_lower_str(tr);
        if (low.rfind("p wcnf", 0) == 0 || low.rfind("p cnf", 0) == 0) {
            return OptInputFormat::WCNF;
        }
        if (low.rfind("min:", 0) == 0 || low.rfind("max:", 0) == 0) {
            if (content.find(';') != std::string_view::npos) {
                return OptInputFormat::OPB;
            }
            return OptInputFormat::LP;
        }
        // Extract first word (stripping optional trailing ':' for LP section headers like "Minimize:").
        size_t wend = 0;
        while (wend < low.size() && !std::isspace(static_cast<unsigned char>(low[wend]))) ++wend;
        std::string first_word = low.substr(0, wend);
        if (!first_word.empty() && first_word.back() == ':') first_word.pop_back();
        if (first_word == "minimize" || first_word == "maximize" ||
            first_word == "min" || first_word == "max") {
            return OptInputFormat::LP;
        }
        if (tr.find(';') != std::string::npos &&
            (tr.find(">=") != std::string::npos || tr.find("<=") != std::string::npos ||
             tr.find('=') != std::string::npos || saw_star_comment)) {
            return OptInputFormat::OPB;
        }
        // Headerless WCNF: starts with 'h'/'H' or positive weight, ends with '0', all tokens numeric.
        if (first_word == "h" || std::isdigit(static_cast<unsigned char>(first_word[0]))) {
            std::istringstream lss(tr);
            std::string tok;
            std::vector<std::string> toks;
            while (lss >> tok) toks.push_back(tok);
            if (toks.size() >= 2 && toks.back() == "0") {
                bool all_wcnf = true;
                for (size_t k = 1; k < toks.size(); ++k) {
                    const auto& t = toks[k];
                    size_t j = (!t.empty() && t[0] == '-') ? 1 : 0;
                    if (j >= t.size()) { all_wcnf = false; break; }
                    for (; j < t.size(); ++j) {
                        if (!std::isdigit(static_cast<unsigned char>(t[j]))) { all_wcnf = false; break; }
                    }
                    if (!all_wcnf) break;
                }
                if (all_wcnf) return OptInputFormat::WCNF;
            }
        }
        if (saw_backslash_comment) return OptInputFormat::LP;
        if (saw_star_comment) return OptInputFormat::OPB;
        if (saw_c_comment) return OptInputFormat::WCNF;
        break;
    }
    return OptInputFormat::SMT2;
}

bool parse_wcnf_into(OptContext& opt,
                     std::istream& in,
                     std::string* err,
                     std::vector<Term*>* out_vars,
                     unsigned* out_soft_idx,
                     bool* out_has_soft) {
    Theory& th = opt.theory();
    constexpr int64_t kMaxWcnfVar = 10000000;
    std::vector<Term*> vars;
    auto ensure_var = [&](int64_t lit) -> Term* {
        int64_t idx = lit < 0 ? -lit : lit;
        while (static_cast<int64_t>(vars.size()) <= idx) {
            size_t n = vars.size();
            if (n == 0) {
                vars.push_back(nullptr);
            } else {
                vars.push_back(ensure_nullary_const(th, "x" + std::to_string(n), th.bool_sort()));
            }
        }
        return lit < 0 ? th.mk_not(vars[static_cast<size_t>(idx)]) : vars[static_cast<size_t>(idx)];
    };

    bool has_top = false;
    Rational top = Rational::zero();
    bool unweighted_cnf = false;
    bool has_soft = false;
    unsigned soft_obj = 0;

    auto fail = [&](const std::string& msg) {
        if (err) *err = msg;
        return false;
    };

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
                return fail("Invalid WCNF variable count: " + std::to_string(nvars));
            }
            if (fmt == "cnf") {
                unweighted_cnf = true;
            } else if (fmt == "wcnf") {
                if (iss >> top_tok) {
                    try {
                        top = parse_positive_weight(top_tok);
                    } catch (const std::exception& ex) {
                        return fail("Invalid WCNF top weight '" + top_tok + "': " + ex.what());
                    }
                    if (top.signum() < 0) {
                        return fail("Invalid WCNF top weight '" + top_tok + "': must be non-negative");
                    }
                    has_top = true;
                }
            } else {
                return fail("Unsupported WCNF header format: " + fmt);
            }
            try {
                for (int64_t i = 1; i <= nvars; ++i) ensure_var(i);
            } catch (const std::exception& ex) {
                return fail(ex.what());
            }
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
                    return fail("Invalid WCNF weight '" + wtok + "': " + ex.what());
                }
                if (w.signum() < 0) {
                    return fail("Invalid WCNF weight '" + wtok + "': must be non-negative");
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
                return fail("Invalid WCNF literal: " + std::to_string(lit));
            }
            try {
                lits.push_back(ensure_var(lit));
            } catch (const std::exception& ex) {
                return fail(ex.what());
            }
        }
        Term* cl = mk_bool_clause(th, lits);
        if (is_hard) {
            opt.add_hard(cl);
        } else {
            soft_obj = opt.add_soft(cl, w);
            has_soft = true;
        }
    }

    if (out_vars) *out_vars = std::move(vars);
    if (out_soft_idx) *out_soft_idx = soft_obj;
    if (out_has_soft) *out_has_soft = has_soft;
    return true;
}

bool parse_opb_into(OptContext& opt,
                    std::istream& in,
                    std::string* err,
                    std::vector<std::string>* out_var_order,
                    std::unordered_map<std::string, Term*>* out_var_map,
                    unsigned* out_obj_idx,
                    bool* out_has_obj,
                    bool* out_is_max) {
    Theory& th = opt.theory();
    Sort* I = th.int_sort();
    Term* zero = th.numeral(BigInt(0), I);

    std::vector<std::string> var_order;
    std::unordered_map<std::string, Term*> var_map;
    auto ensure_var = [&](const std::string& name) -> Term* {
        auto it = var_map.find(name);
        if (it != var_map.end()) return it->second;
        Term* t = ensure_nullary_const(th, name, th.bool_sort());
        var_map.emplace(name, t);
        var_order.push_back(name);
        return t;
    };

    auto is_coeff_tok = [](const std::string& tok) -> bool {
        if (tok.empty()) return false;
        if (std::isdigit(static_cast<unsigned char>(tok[0]))) return true;
        if ((tok[0] == '+' || tok[0] == '-') && tok.size() > 1 &&
            std::isdigit(static_cast<unsigned char>(tok[1]))) return true;
        return false;
    };

    // Parses linear or nonlinear OPB expression into `(coeff, bool_term)` pairs.
    // Supports product terms `<coeff> l1 l2 ... lk` (conjunction of literals).
    auto parse_pb_terms = [&](const std::vector<std::string>& toks,
                              size_t start,
                              size_t end) -> std::vector<std::pair<BigInt, Term*>> {
        std::vector<std::pair<BigInt, Term*>> res;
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
            if (!is_coeff_tok(tok)) {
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

            // Collect one or more literals in this term (supports nonlinear OPB products:
            // e.g. `3 x1 ~x2 x3`).
            std::vector<Term*> prod_lits;
            std::unordered_map<Term*, bool> prod_seen;
            bool prod_unsat = false;
            while (i < end && toks[i] != "+" && toks[i] != "-" && !is_coeff_tok(toks[i])) {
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
                auto pit = prod_seen.find(v);
                if (pit != prod_seen.end()) {
                    if (pit->second != neg) prod_unsat = true;
                } else {
                    prod_seen.emplace(v, neg);
                    prod_lits.push_back(neg ? th.mk_not(v) : v);
                }
            }
            if (prod_lits.empty()) {
                throw SMTLIBException("Missing literal after coefficient in OPB expression");
            }
            if (!coeff.is_zero() && !prod_unsat) {
                Term* lit = (prod_lits.size() == 1) ? prod_lits[0] : th.mk_and(prod_lits);
                res.emplace_back(std::move(coeff), lit);
            }
        }
        return res;
    };

    bool has_obj = false;
    bool obj_is_max = false;
    unsigned obj_idx = 0;

    auto fail = [&](const std::string& msg) {
        if (err) *err = msg;
        return false;
    };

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
                        if (stmt[k] == ':') {
                            ++k;
                            break;
                        }
                        ++k;
                    }
                    toks.push_back(stmt.substr(start, k - start));
                }
            }
            if (toks.empty()) continue;

            try {
                std::string head_low = to_lower_str(toks[0]);
                if (head_low == "min:" || head_low == "max:") {
                    obj_is_max = (head_low == "max:");
                    auto terms = parse_pb_terms(toks, 1, toks.size());
                    // Emit 0-1 Int pb_sum objective; OptContext automatically converts it
                    // to native MaxSAT on the external SAT backend while preserving exact
                    // original objective values (including negative weights & offsets).
                    std::vector<Term*> parts;
                    parts.reserve(terms.size());
                    for (const auto& [coeff, lit] : terms) {
                        parts.push_back(th.mk_ite(lit, th.numeral(coeff, I), zero));
                    }
                    Term* expr = zero;
                    if (parts.size() == 1) expr = parts[0];
                    else if (parts.size() > 1) {
                        Sort* i2[2] = {I, I};
                        expr = th.term(th.get_function(smtlib::PLUS, i2), parts);
                    }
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
                        return fail("Invalid OPB constraint: " + stmt);
                    }
                    auto terms = parse_pb_terms(toks, 0, rel_pos);
                    std::string rhs_s;
                    for (size_t k = rel_pos + 1; k < toks.size(); ++k) rhs_s += toks[k];
                    if (!rhs_s.empty() && rhs_s[0] == '+') rhs_s.erase(0, 1);
                    BigInt rhs_val(rhs_s);
                    const std::string& op = toks[rel_pos];
                    // Emit native PB constraints (pble/pbge/pbeq) so pure OPB instances
                    // solve natively on Helix's external SAT backend instead of Int ite sums!
                    Term* c = nullptr;
                    if (op == "<=") {
                        c = mk_pb_constraint(th, smtlib::PBLE, rhs_val, terms);
                    } else if (op == ">=") {
                        c = mk_pb_constraint(th, smtlib::PBGE, rhs_val, terms);
                    } else if (op == "=") {
                        c = mk_pb_constraint(th, smtlib::PBEQ, rhs_val, terms);
                    } else if (op == "<") {
                        c = mk_pb_constraint(th, smtlib::PBLE, rhs_val - BigInt::one(), terms);
                    } else { // ">"
                        c = mk_pb_constraint(th, smtlib::PBGE, rhs_val + BigInt::one(), terms);
                    }
                    opt.add_hard(c);
                }
            } catch (const std::exception& ex) {
                return fail(std::string("OPB parse error: ") + ex.what());
            }
        }
    }

    if (out_var_order) *out_var_order = std::move(var_order);
    if (out_var_map) *out_var_map = std::move(var_map);
    if (out_obj_idx) *out_obj_idx = obj_idx;
    if (out_has_obj) *out_has_obj = has_obj;
    if (out_is_max) *out_is_max = obj_is_max;
    return true;
}

bool parse_lp_into(OptContext& opt,
                   std::istream& in,
                   std::string* err,
                   std::vector<std::string>* out_var_order,
                   std::unordered_map<std::string, Term*>* out_var_map,
                   unsigned* out_obj_idx,
                   bool* out_has_obj,
                   bool* out_is_max) {
    struct Tok {
        std::string text;
        std::string low;
        Rational num = Rational::zero();
        bool is_num = false;
        size_t line = 1;
    };

    auto fail = [&](const std::string& msg) {
        if (err) *err = msg;
        return false;
    };

    // Tokenize CPLEX LP stream.
    std::vector<Tok> toks;
    std::string line_buf;
    size_t line_no = 0;
    while (std::getline(in, line_buf)) {
        ++line_no;
        size_t i = 0;
        const size_t n = line_buf.size();
        while (i < n) {
            while (i < n && std::isspace(static_cast<unsigned char>(line_buf[i]))) ++i;
            if (i >= n || line_buf[i] == '\\') break;

            char c = line_buf[i];
            // Two-char operators: <=, =<, >=, =>, ->
            if (i + 1 < n) {
                char c2 = line_buf[i + 1];
                if ((c == '<' && c2 == '=') || (c == '=' && c2 == '<') ||
                    (c == '>' && c2 == '=') || (c == '=' && c2 == '>') ||
                    (c == '-' && c2 == '>')) {
                    std::string s = line_buf.substr(i, 2);
                    toks.push_back({s, s, Rational::zero(), false, line_no});
                    i += 2;
                    continue;
                }
            }
            // Single-char operators: +, -, :, =, <, >
            if (c == '+' || c == '-' || c == ':' || c == '=' || c == '<' || c == '>') {
                std::string s(1, c);
                toks.push_back({s, s, Rational::zero(), false, line_no});
                ++i;
                continue;
            }
            // Unsigned number (digit or '.' followed by digit), including scientific notation.
            if (std::isdigit(static_cast<unsigned char>(c)) ||
                (c == '.' && i + 1 < n && std::isdigit(static_cast<unsigned char>(line_buf[i + 1])))) {
                size_t start = i;
                while (i < n && std::isdigit(static_cast<unsigned char>(line_buf[i]))) ++i;
                if (i < n && line_buf[i] == '.') {
                    ++i;
                    while (i < n && std::isdigit(static_cast<unsigned char>(line_buf[i]))) ++i;
                }
                if (i < n && (line_buf[i] == 'e' || line_buf[i] == 'E')) {
                    size_t save = i;
                    ++i;
                    if (i < n && (line_buf[i] == '+' || line_buf[i] == '-')) ++i;
                    if (i < n && std::isdigit(static_cast<unsigned char>(line_buf[i]))) {
                        while (i < n && std::isdigit(static_cast<unsigned char>(line_buf[i]))) ++i;
                    } else {
                        i = save;
                    }
                }
                std::string ns = line_buf.substr(start, i - start);
                Rational rv;
                if (!parse_lp_unsigned_number(ns, rv)) {
                    return fail("LP line " + std::to_string(line_no) + ": invalid number '" + ns + "'");
                }
                toks.push_back({ns, to_lower_str(ns), std::move(rv), true, line_no});
                continue;
            }
            // Identifier / keyword.
            size_t start = i;
            while (i < n && !std::isspace(static_cast<unsigned char>(line_buf[i])) &&
                   line_buf[i] != '\\' && line_buf[i] != '+' && line_buf[i] != '-' &&
                   line_buf[i] != ':' && line_buf[i] != '=' && line_buf[i] != '<' &&
                   line_buf[i] != '>') {
                ++i;
            }
            std::string id = line_buf.substr(start, i - start);
            toks.push_back({id, to_lower_str(id), Rational::zero(), false, line_no});
        }
    }

    size_t pos = 0;
    auto eof = [&](size_t off = 0) { return pos + off >= toks.size(); };
    auto peek_low = [&](size_t off = 0) -> const std::string& {
        static const std::string kEmpty;
        return (pos + off < toks.size()) ? toks[pos + off].low : kEmpty;
    };
    auto peek_raw = [&](size_t off = 0) -> const std::string& {
        static const std::string kEmpty;
        return (pos + off < toks.size()) ? toks[pos + off].text : kEmpty;
    };
    auto cur_line = [&]() -> size_t {
        return (pos < toks.size()) ? toks[pos].line : (toks.empty() ? 1 : toks.back().line);
    };

    auto is_rel_tok = [](const std::string& s) {
        return s == "<=" || s == "=<" || s == ">=" || s == "=>" || s == "=" || s == "<" || s == ">";
    };
    auto is_le_tok = [](const std::string& s) { return s == "<=" || s == "=<"; };
    auto is_ge_tok = [](const std::string& s) { return s == ">=" || s == "=>"; };
    auto is_subject_to_at = [&](size_t off = 0) {
        const std::string& w = peek_low(off);
        if (w == "st" || w == "s.t." || w == "st:" || w == "s.t.:") return true;
        if (w == "subject" && peek_low(off + 1) == "to") return true;
        if (w == "such" && peek_low(off + 1) == "that") return true;
        return false;
    };
    auto is_bounds_at = [&](size_t off = 0) {
        const std::string& w = peek_low(off);
        return w == "bounds" || w == "bound";
    };
    auto is_general_at = [&](size_t off = 0) {
        const std::string& w = peek_low(off);
        return w == "general" || w == "generals" || w == "gen";
    };
    auto is_binary_at = [&](size_t off = 0) {
        const std::string& w = peek_low(off);
        return w == "binary" || w == "binaries" || w == "bin";
    };
    auto is_end_at = [&](size_t off = 0) {
        return eof(off) || peek_low(off) == "end";
    };
    auto is_section_at = [&](size_t off = 0) {
        return is_subject_to_at(off) || is_bounds_at(off) ||
               is_general_at(off) || is_binary_at(off) || is_end_at(off);
    };

    auto try_parse_signed_num = [&](size_t p, Rational& out, size_t& next_p) -> bool {
        if (p >= toks.size()) return false;
        int sign = 1;
        size_t q = p;
        while (q < toks.size() && (toks[q].low == "+" || toks[q].low == "-")) {
            if (toks[q].low == "-") sign = -sign;
            ++q;
        }
        if (q < toks.size() && toks[q].is_num) {
            out = (sign < 0) ? toks[q].num.negate() : toks[q].num;
            next_p = q + 1;
            return true;
        }
        return false;
    };

    auto try_parse_inf = [&](size_t p, int& out_sign, size_t& next_p) -> bool {
        if (p >= toks.size()) return false;
        int sign = 1;
        size_t q = p;
        if (toks[q].low == "+" || toks[q].low == "-") {
            sign = (toks[q].low == "-") ? -1 : 1;
            ++q;
        }
        if (q < toks.size() && (toks[q].low == "inf" || toks[q].low == "infinity")) {
            out_sign = sign;
            next_p = q + 1;
            return true;
        }
        return false;
    };

    struct LinExpr {
        std::vector<std::pair<Rational, std::string>> terms;
        Rational const_term = Rational::zero();
    };
    struct LPConstraint {
        std::string ind_var;
        Rational ind_val = Rational::zero();
        bool has_ind = false;
        LinExpr expr;
        std::string rel;
        Rational rhs = Rational::zero();
    };
    struct VarInfo {
        std::optional<Rational> lo;
        std::optional<Rational> hi;
        bool explicit_unbounded_lo = false;
        bool is_int = false;
        bool is_binary = false;
    };

    std::vector<std::string> var_order;
    std::unordered_map<std::string, VarInfo> var_info;
    auto register_var = [&](const std::string& name) -> VarInfo& {
        auto it = var_info.find(name);
        if (it == var_info.end()) {
            var_order.push_back(name);
            it = var_info.emplace(name, VarInfo{}).first;
        }
        return it->second;
    };

    auto is_var_tok = [&](size_t p) -> bool {
        if (p >= toks.size()) return false;
        if (toks[p].is_num) return false;
        const std::string& lw = toks[p].low;
        if (lw == "+" || lw == "-" || lw == ":" || lw == "->" || is_rel_tok(lw)) return false;
        return !is_section_at(p - pos);
    };

    auto parse_lin_expr = [&](LinExpr& out) -> bool {
        out.terms.clear();
        out.const_term = Rational::zero();
        if (eof() || is_rel_tok(peek_low()) || is_section_at()) return true;

        auto parse_one_term = [&](int sign) -> bool {
            if (eof()) return fail("LP line " + std::to_string(cur_line()) + ": unexpected end of expression");
            if (toks[pos].is_num) {
                Rational coeff = (sign < 0) ? toks[pos].num.negate() : toks[pos].num;
                ++pos;
                if (is_var_tok(pos)) {
                    std::string vname = toks[pos++].text;
                    register_var(vname);
                    out.terms.emplace_back(std::move(coeff), std::move(vname));
                } else {
                    out.const_term = out.const_term.add(coeff);
                }
                return true;
            }
            if (is_var_tok(pos)) {
                std::string vname = toks[pos++].text;
                register_var(vname);
                Rational coeff = (sign < 0) ? Rational::mone() : Rational::one();
                out.terms.emplace_back(std::move(coeff), std::move(vname));
                return true;
            }
            return fail("LP line " + std::to_string(cur_line()) + ": expected term, got '" + peek_raw() + "'");
        };

        int first_sign = 1;
        while (!eof() && (peek_low() == "+" || peek_low() == "-")) {
            if (peek_low() == "-") first_sign = -first_sign;
            ++pos;
        }
        if (!parse_one_term(first_sign)) return false;

        while (!eof() && (peek_low() == "+" || peek_low() == "-")) {
            int sgn = 1;
            while (!eof() && (peek_low() == "+" || peek_low() == "-")) {
                if (peek_low() == "-") sgn = -sgn;
                ++pos;
            }
            if (!parse_one_term(sgn)) return false;
        }
        return true;
    };

    // 1. Parse objective section: Minimize / Maximize.
    bool has_obj = false;
    bool obj_is_max = false;
    LinExpr obj_expr;
    if (!eof()) {
        const std::string& kw = peek_low();
        if (kw == "minimize" || kw == "min") {
            has_obj = true;
            obj_is_max = false;
            ++pos;
        } else if (kw == "maximize" || kw == "max") {
            has_obj = true;
            obj_is_max = true;
            ++pos;
        } else {
            return fail("LP line " + std::to_string(cur_line()) + ": expected Minimize or Maximize, got '" + peek_raw() + "'");
        }
        if (!eof() && peek_low() == ":") {
            ++pos; // optional colon directly after Minimize/Maximize
        }
        if (!eof(1) && peek_low(1) == ":") {
            pos += 2; // optional objective name
        }
        if (!parse_lin_expr(obj_expr)) return false;
    }

    // 2. Parse optional Subject To section and constraints.
    std::vector<LPConstraint> constraints;
    if (is_subject_to_at()) {
        const std::string& w = peek_low();
        if (w == "subject" || w == "such") pos += 2;
        else ++pos;
        if (!eof() && peek_low() == ":") ++pos;

        while (!is_section_at()) {
            LPConstraint c;
            if (!eof(1) && peek_low(1) == ":") {
                pos += 2; // optional constraint label
            }
            // Optional indicator constraint: `b = 0 ->` or `b = 1 ->`.
            if (!eof(3) && peek_low(1) == "=") {
                Rational ind_v;
                size_t after_num = 0;
                if (try_parse_signed_num(pos + 2, ind_v, after_num) &&
                    after_num < toks.size() && toks[after_num].low == "->") {
                    c.has_ind = true;
                    c.ind_var = peek_raw();
                    c.ind_val = ind_v;
                    register_var(c.ind_var);
                    pos = after_num + 1;
                }
            }
            if (!parse_lin_expr(c.expr)) return false;
            if (eof() || !is_rel_tok(peek_low())) {
                return fail("LP line " + std::to_string(cur_line()) + ": expected relation in constraint, got '" + peek_raw() + "'");
            }
            std::string rel = peek_low();
            if (rel == "=<") rel = "<=";
            else if (rel == "=>") rel = ">=";
            c.rel = std::move(rel);
            ++pos;
            size_t next_p = 0;
            if (!try_parse_signed_num(pos, c.rhs, next_p)) {
                return fail("LP line " + std::to_string(cur_line()) + ": expected numeric RHS in constraint, got '" + peek_raw() + "'");
            }
            pos = next_p;
            constraints.push_back(std::move(c));
        }
    }

    auto tighten_lo = [](VarInfo& vi, const Rational& v) {
        if (!vi.lo.has_value() || v > *vi.lo) vi.lo = v;
        vi.explicit_unbounded_lo = false;
    };
    auto tighten_hi = [](VarInfo& vi, const Rational& v) {
        if (!vi.hi.has_value() || v < *vi.hi) vi.hi = v;
    };

    // 3. Parse Bounds / General / Binary sections in any order until End or EOF.
    while (!is_end_at()) {
        if (is_bounds_at()) {
            ++pos;
            if (!eof() && peek_low() == ":") ++pos;
            while (!is_section_at()) {
                // Case A: `x free`
                if (!eof(1) && !toks[pos].is_num && peek_low(1) == "free") {
                    auto& vi = register_var(peek_raw());
                    if (!vi.lo.has_value()) vi.explicit_unbounded_lo = true;
                    pos += 2;
                    continue;
                }
                // Case B: `<lo_or_-inf> <= x [<= <hi_or_+inf>]`
                Rational lo_v;
                int inf_sgn = 0;
                size_t next_p = 0;
                bool lhs_is_num = try_parse_signed_num(pos, lo_v, next_p);
                bool lhs_is_inf = !lhs_is_num && try_parse_inf(pos, inf_sgn, next_p);
                if ((lhs_is_num || lhs_is_inf) && next_p + 1 < toks.size() &&
                    is_le_tok(toks[next_p].low)) {
                    std::string vname = toks[next_p + 1].text;
                    auto& vi = register_var(vname);
                    if (lhs_is_num) {
                        tighten_lo(vi, lo_v);
                    } else if (inf_sgn < 0) {
                        if (!vi.lo.has_value()) vi.explicit_unbounded_lo = true;
                    }
                    pos = next_p + 2;
                    // Optional upper bound `<= hi` or `<= +inf`.
                    if (!eof() && is_le_tok(peek_low())) {
                        ++pos;
                        Rational hi_v;
                        int hi_inf = 0;
                        size_t np2 = 0;
                        if (try_parse_signed_num(pos, hi_v, np2)) {
                            tighten_hi(vi, hi_v);
                            pos = np2;
                        } else if (try_parse_inf(pos, hi_inf, np2)) {
                            pos = np2;
                        } else {
                            return fail("LP line " + std::to_string(cur_line()) + ": expected upper bound after '<='");
                        }
                    }
                    continue;
                }
                // Case C: `x <= hi`, `x >= lo`, `x = val`
                if (!eof(2) && !toks[pos].is_num) {
                    std::string vname = peek_raw();
                    std::string rel = peek_low(1);
                    if (is_le_tok(rel) || is_ge_tok(rel) || rel == "=") {
                        auto& vi = register_var(vname);
                        pos += 2;
                        Rational bv;
                        int binf = 0;
                        size_t np2 = 0;
                        if (try_parse_signed_num(pos, bv, np2)) {
                            if (is_le_tok(rel)) {
                                tighten_hi(vi, bv);
                            } else if (is_ge_tok(rel)) {
                                tighten_lo(vi, bv);
                            } else {
                                tighten_lo(vi, bv);
                                tighten_hi(vi, bv);
                            }
                            pos = np2;
                            continue;
                        }
                        if (try_parse_inf(pos, binf, np2)) {
                            if (is_ge_tok(rel) && binf < 0) {
                                if (!vi.lo.has_value()) vi.explicit_unbounded_lo = true;
                            }
                            pos = np2;
                            continue;
                        }
                    }
                }
                return fail("LP line " + std::to_string(cur_line()) + ": invalid bound starting at '" + peek_raw() + "'");
            }
        } else if (is_general_at()) {
            ++pos;
            if (!eof() && peek_low() == ":") ++pos;
            while (!is_section_at()) {
                auto& vi = register_var(peek_raw());
                vi.is_int = true;
                ++pos;
            }
        } else if (is_binary_at()) {
            ++pos;
            if (!eof() && peek_low() == ":") ++pos;
            while (!is_section_at()) {
                auto& vi = register_var(peek_raw());
                vi.is_int = true;
                vi.is_binary = true;
                tighten_lo(vi, Rational::zero());
                tighten_hi(vi, Rational::one());
                ++pos;
            }
        } else {
            return fail("LP line " + std::to_string(cur_line()) + ": unexpected token '" + peek_raw() + "'");
        }
    }

    // 4. Construct Helix terms & populate OptContext.
    Theory& th = opt.theory();
    Sort* I = th.int_sort();
    Sort* R = th.real_sort();
    std::unordered_map<std::string, Term*> var_terms;
    try {
        for (const auto& name : var_order) {
            const auto& vi = var_info[name];
            Sort* s = vi.is_int ? I : R;
            var_terms[name] = ensure_nullary_const(th, name, s);
        }

        auto as_real = [&](Term* t) -> Term* {
            if (t->sort()->real_sort()->is_real_sort()) return t;
            Sort* s1[1] = {I};
            return th.term(th.get_function(smtlib::TO_REAL, s1), t);
        };

        auto expr_is_pure_int = [&](const LinExpr& e, const Rational* extra = nullptr) -> bool {
            if (!e.const_term.is_integral()) return false;
            if (extra && !extra->is_integral()) return false;
            for (const auto& [c, vn] : e.terms) {
                if (!c.is_integral() || !var_info[vn].is_int) return false;
            }
            return true;
        };

        auto build_expr = [&](const LinExpr& e, bool use_int) -> Term* {
            Sort* s = use_int ? I : R;
            std::vector<Term*> parts;
            parts.reserve(e.terms.size() + 1);
            for (const auto& [c, vn] : e.terms) {
                if (c.is_zero()) continue;
                Term* vt = var_terms[vn];
                if (!use_int) vt = as_real(vt);
                if (c.is_one()) {
                    parts.push_back(vt);
                } else {
                    parts.push_back(mk_arith_bin(th, smtlib::MUL, th.constant(c, s), vt));
                }
            }
            if (!e.const_term.is_zero()) {
                parts.push_back(th.constant(e.const_term, s));
            }
            if (parts.empty()) return th.constant(Rational::zero(), s);
            if (parts.size() == 1) return parts[0];
            Sort* s2[2] = {s, s};
            return th.term(th.get_function(smtlib::PLUS, s2), parts);
        };

        // Add variable bounds (default lower bound 0 for non-free LP variables).
        for (const auto& name : var_order) {
            const auto& vi = var_info[name];
            Term* vt = var_terms[name];
            std::optional<Rational> lo = vi.lo;
            if (!lo.has_value() && !vi.explicit_unbounded_lo) {
                lo = Rational::zero();
            }
            if (lo.has_value()) {
                bool use_int = vi.is_int && lo->is_integral();
                Term* lhs = use_int ? vt : as_real(vt);
                Term* rhs = th.constant(*lo, use_int ? I : R);
                opt.add_hard(mk_arith_bin(th, smtlib::GEQ, lhs, rhs));
            }
            if (vi.hi.has_value()) {
                bool use_int = vi.is_int && vi.hi->is_integral();
                Term* lhs = use_int ? vt : as_real(vt);
                Term* rhs = th.constant(*vi.hi, use_int ? I : R);
                opt.add_hard(mk_arith_bin(th, smtlib::LEQ, lhs, rhs));
            }
        }

        // Add constraints (including indicator constraints).
        for (const auto& c : constraints) {
            bool use_int = expr_is_pure_int(c.expr, &c.rhs);
            Term* lhs = build_expr(c.expr, use_int);
            Term* rhs = th.constant(c.rhs, use_int ? I : R);
            Term* fml = nullptr;
            if (c.rel == "<=") fml = mk_arith_bin(th, smtlib::LEQ, lhs, rhs);
            else if (c.rel == ">=") fml = mk_arith_bin(th, smtlib::GEQ, lhs, rhs);
            else if (c.rel == "<") fml = mk_arith_bin(th, smtlib::LT, lhs, rhs);
            else if (c.rel == ">") fml = mk_arith_bin(th, smtlib::GT, lhs, rhs);
            else fml = th.mk_eq(lhs, rhs);

            if (c.has_ind) {
                bool ind_int = var_info[c.ind_var].is_int && c.ind_val.is_integral();
                Term* iv = ind_int ? var_terms[c.ind_var] : as_real(var_terms[c.ind_var]);
                Term* ir = th.constant(c.ind_val, ind_int ? I : R);
                fml = th.mk_implies(th.mk_eq(iv, ir), fml);
            }
            opt.add_hard(fml);
        }

        unsigned obj_idx = 0;
        if (has_obj) {
            bool use_int = expr_is_pure_int(obj_expr);
            Term* oterm = build_expr(obj_expr, use_int);
            obj_idx = opt.add_objective(oterm, obj_is_max);
        }

        if (out_var_order) *out_var_order = std::move(var_order);
        if (out_var_map) *out_var_map = std::move(var_terms);
        if (out_obj_idx) *out_obj_idx = obj_idx;
        if (out_has_obj) *out_has_obj = has_obj;
        if (out_is_max) *out_is_max = obj_is_max;
    } catch (const std::exception& ex) {
        return fail(std::string("LP build error: ") + ex.what());
    }
    return true;
}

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
    apply_option_map_to_opt(opt, options_);

    std::vector<Term*> vars;
    unsigned soft_obj = 0;
    bool has_soft = false;
    std::string err;
    if (!parse_wcnf_into(opt, in, &err, &vars, &soft_obj, &has_soft)) {
        std::cerr << err << "\n";
        return 1;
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
    apply_option_map_to_opt(opt, options_);

    std::vector<std::string> var_order;
    std::unordered_map<std::string, Term*> var_map;
    unsigned obj_idx = 0;
    bool has_obj = false;
    bool obj_is_max = false;
    std::string err;
    if (!parse_opb_into(opt, in, &err, &var_order, &var_map, &obj_idx, &has_obj, &obj_is_max)) {
        std::cerr << err << "\n";
        return 1;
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

LPParser::LPParser(OptionMap& options, std::ostream& out)
    : options_(options), out_(out) {}

int LPParser::parse_file(const std::string& filename) {
    std::ifstream ifs(filename);
    if (!ifs.is_open()) {
        std::cerr << "Cannot open LP file: " << filename << "\n";
        return 1;
    }
    return parse_stream(ifs);
}

int LPParser::parse_stream(std::istream& in) {
    Theory th;
    th.set_logic(Logics::all_logic());
    OptContext opt(th);
    apply_option_map_to_opt(opt, options_);

    std::vector<std::string> var_order;
    std::unordered_map<std::string, Term*> var_map;
    unsigned obj_idx = 0;
    bool has_obj = false;
    bool obj_is_max = false;
    std::string err;
    if (!parse_lp_into(opt, in, &err, &var_order, &var_map, &obj_idx, &has_obj, &obj_is_max)) {
        std::cerr << err << "\n";
        return 1;
    }

    LBool res = opt.optimize();
    if (res == LBool::UNSAT) {
        out_ << "unsat\n";
    } else if (res == LBool::UNKNOWN) {
        out_ << "unknown\n";
    } else {
        out_ << "sat\n";
        if (has_obj) {
            OptValue ov = obj_is_max ? opt.get_upper_value(obj_idx) : opt.get_lower_value(obj_idx);
            out_ << "(objective " << ov.format_smt2() << ")\n";
        }
        if (options_.produce_models()) {
            out_ << "(\n";
            for (const auto& name : var_order) {
                Term* v = opt.evaluate_in_model(var_map[name]);
                out_ << "  (" << name << " " << print_term::format_term(v, false) << ")\n";
            }
            out_ << ")\n";
        }
    }
    out_.flush();
    return 0;
}

} // namespace helix::opt

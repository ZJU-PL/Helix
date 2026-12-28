#include "tptp/tptp_driver.hpp"

#include "logic/bigint.hpp"
#include "logic/smtlib_constants.hpp"

#include <algorithm>
#include <array>
#include <cctype>
#include <chrono>
#include <iostream>
#include <sstream>
#include <stdexcept>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

namespace helix::tptp {

const char* szs_status_to_string(SzsStatus status) noexcept {
    switch (status) {
        case SzsStatus::Theorem:            return "Theorem";
        case SzsStatus::CounterSatisfiable: return "CounterSatisfiable";
        case SzsStatus::Unsatisfiable:      return "Unsatisfiable";
        case SzsStatus::Satisfiable:        return "Satisfiable";
        case SzsStatus::GaveUp:             return "GaveUp";
        case SzsStatus::Error:              return "Error";
    }
    return "GaveUp";
}

SzsStatus lbool_to_szs(LBool res, bool has_conjecture) noexcept {
    switch (res) {
        case LBool::UNSAT:
            return has_conjecture ? SzsStatus::Theorem : SzsStatus::Unsatisfiable;
        case LBool::SAT:
            return has_conjecture ? SzsStatus::CounterSatisfiable : SzsStatus::Satisfiable;
        case LBool::UNKNOWN:
            return SzsStatus::GaveUp;
    }
    return SzsStatus::GaveUp;
}

namespace {

class TptpTranslationError : public std::runtime_error {
public:
    using std::runtime_error::runtime_error;
};

struct ProblemProfile {
    bool has_conjecture = false;
    bool has_quant = false;
    bool has_int = false;
    bool has_real = false;
    bool has_nonlinear = false;
    size_t num_formulas = 0;
    size_t num_type_decls = 0;
    std::vector<std::string> user_sorts;
    std::unordered_set<std::string> user_sort_set;
    std::vector<const TptpTypeDecl*> fun_type_decls;
    std::unordered_map<std::string, TptpTypeExpr> explicit_types;
};

bool is_numeric_literal_ast(const TptpTerm& t) noexcept {
    if (t.kind == TptpTerm::Kind::IntLit ||
        t.kind == TptpTerm::Kind::RatLit ||
        t.kind == TptpTerm::Kind::RealLit) {
        return true;
    }
    if (t.kind == TptpTerm::Kind::App && t.is_defined && t.name == "$uminus" && t.args.size() == 1) {
        return is_numeric_literal_ast(*t.args[0]);
    }
    return false;
}

void note_sort_name(std::string_view s, ProblemProfile& prof) {
    if (s == "$int") prof.has_int = true;
    else if (s == "$real" || s == "$rat") prof.has_real = true;
}

void scan_formula_profile(const TptpFormula& f, TptpLang lang, ProblemProfile& prof);

void scan_term_profile(const TptpTerm& t, TptpLang lang, ProblemProfile& prof) {
    switch (t.kind) {
        case TptpTerm::Kind::Var:
            if (lang == TptpLang::CNF) prof.has_quant = true;
            return;
        case TptpTerm::Kind::DistinctObj:
            return;
        case TptpTerm::Kind::IntLit:
            if (lang == TptpLang::TFF) prof.has_int = true;
            return;
        case TptpTerm::Kind::RatLit:
        case TptpTerm::Kind::RealLit:
            if (lang == TptpLang::TFF) prof.has_real = true;
            return;
        case TptpTerm::Kind::Ite:
            if (t.ite_cond) scan_formula_profile(*t.ite_cond, lang, prof);
            for (const auto& a : t.args) scan_term_profile(*a, lang, prof);
            return;
        case TptpTerm::Kind::App:
            if (t.is_defined) {
                if (t.name == "$quotient_e" || t.name == "$remainder_e" ||
                    t.name == "$quotient_f" || t.name == "$remainder_f" ||
                    t.name == "$quotient_t" || t.name == "$remainder_t") {
                    prof.has_int = true;
                    if (t.args.size() != 2 || !is_numeric_literal_ast(*t.args[1])) {
                        prof.has_nonlinear = true;
                    }
                    // Floor/truncated quotients multiply quotient by divisor, which is nonlinear if divisor is non-const.
                } else if (t.name == "$quotient") {
                    prof.has_real = true;
                    if (t.args.size() != 2 || !is_numeric_literal_ast(*t.args[1])) {
                        prof.has_nonlinear = true;
                    }
                } else if (t.name == "$product") {
                    if (t.args.size() == 2 &&
                        !is_numeric_literal_ast(*t.args[0]) &&
                        !is_numeric_literal_ast(*t.args[1])) {
                        prof.has_nonlinear = true;
                    }
                } else if (t.name == "$to_int" || t.name == "$to_real" || t.name == "$to_rat" ||
                           t.name == "$floor" || t.name == "$ceiling" ||
                           t.name == "$truncate" || t.name == "$round") {
                    prof.has_int = true;
                    prof.has_real = true;
                }
            }
            for (const auto& a : t.args) scan_term_profile(*a, lang, prof);
            return;
    }
}

void scan_formula_profile(const TptpFormula& f, TptpLang lang, ProblemProfile& prof) {
    switch (f.kind) {
        case TptpFormula::Kind::True:
        case TptpFormula::Kind::False:
            return;
        case TptpFormula::Kind::Pred:
            if (f.is_defined_pred) {
                if (f.pred_name == "$is_int" || f.pred_name == "$is_rat") {
                    prof.has_int = true;
                    prof.has_real = true;
                }
            }
            for (const auto& a : f.term_args) scan_term_profile(*a, lang, prof);
            return;
        case TptpFormula::Kind::Eq:
        case TptpFormula::Kind::Neq:
            for (const auto& a : f.term_args) scan_term_profile(*a, lang, prof);
            return;
        case TptpFormula::Kind::Forall:
        case TptpFormula::Kind::Exists:
            prof.has_quant = true;
            for (const auto& bv : f.bound_vars) {
                note_sort_name(bv.sort_name, prof);
            }
            for (const auto& s : f.sub) scan_formula_profile(*s, lang, prof);
            return;
        case TptpFormula::Kind::Not:
        case TptpFormula::Kind::And:
        case TptpFormula::Kind::Or:
        case TptpFormula::Kind::Implies:
        case TptpFormula::Kind::ReverseImplies:
        case TptpFormula::Kind::Iff:
        case TptpFormula::Kind::Xor:
        case TptpFormula::Kind::Nand:
        case TptpFormula::Kind::Nor:
        case TptpFormula::Kind::Ite:
            for (const auto& s : f.sub) scan_formula_profile(*s, lang, prof);
            return;
    }
}

ProblemProfile analyze_problem(const TptpProblem& problem) {
    ProblemProfile prof;
    for (const auto& item : problem.items) {
        if (item.role == TptpRole::Type) {
            ++prof.num_type_decls;
            if (!item.type_decl) continue;
            const auto& td = *item.type_decl;
            if (td.type.is_tType) {
                if (td.symbol_name == "$i" || td.symbol_name == "$o" ||
                    td.symbol_name == "$int" || td.symbol_name == "$real" ||
                    td.symbol_name == "$rat" || td.symbol_name == "$tType") {
                    throw TptpTranslationError("Cannot redeclare built-in sort '" + td.symbol_name + "'");
                }
                if (prof.user_sort_set.insert(td.symbol_name).second) {
                    prof.user_sorts.push_back(td.symbol_name);
                }
            } else {
                auto it = prof.explicit_types.find(td.symbol_name);
                if (it != prof.explicit_types.end()) {
                    if (it->second.arg_sorts != td.type.arg_sorts ||
                        it->second.ret_sort != td.type.ret_sort) {
                        throw TptpTranslationError("Conflicting type declarations for symbol '" +
                                                   td.symbol_name + "'");
                    }
                } else {
                    prof.explicit_types.emplace(td.symbol_name, td.type);
                    prof.fun_type_decls.push_back(&td);
                }
                for (const auto& s : td.type.arg_sorts) note_sort_name(s, prof);
                note_sort_name(td.type.ret_sort, prof);
            }
        } else {
            ++prof.num_formulas;
            if (item.role == TptpRole::Conjecture) {
                prof.has_conjecture = true;
            }
            if (item.formula) {
                scan_formula_profile(*item.formula, item.lang, prof);
            }
        }
    }
    return prof;
}

std::string choose_logic_name(const ProblemProfile& prof) {
    const std::string pfx = prof.has_quant ? "" : "QF_";
    if (!prof.has_int && !prof.has_real) {
        return pfx + "UF";
    }
    if (prof.has_int && !prof.has_real) {
        return pfx + (prof.has_nonlinear ? "UFNIA" : "UFLIA");
    }
    if (!prof.has_int && prof.has_real) {
        return pfx + (prof.has_nonlinear ? "UFNRA" : "UFLRA");
    }
    return pfx + (prof.has_nonlinear ? "UFNIRA" : "UFLIRA");
}

std::string sanitize_ident(std::string_view raw) {
    std::string out;
    out.reserve(raw.size());
    for (unsigned char c : raw) {
        if (std::isalnum(c) || c == '_') {
            out.push_back(static_cast<char>(c));
        } else {
            out.push_back('_');
        }
    }
    if (out.empty()) out = "sym";
    return out;
}

void collect_cnf_free_vars(const TptpFormula& f,
                           std::vector<std::string>& out_order,
                           std::unordered_set<std::string>& seen);

void collect_cnf_term_vars(const TptpTerm& t,
                           std::vector<std::string>& out_order,
                           std::unordered_set<std::string>& seen) {
    if (t.kind == TptpTerm::Kind::Var) {
        if (seen.insert(t.name).second) out_order.push_back(t.name);
        return;
    }
    if (t.kind == TptpTerm::Kind::Ite && t.ite_cond) {
        collect_cnf_free_vars(*t.ite_cond, out_order, seen);
    }
    for (const auto& a : t.args) {
        collect_cnf_term_vars(*a, out_order, seen);
    }
}

void collect_cnf_free_vars(const TptpFormula& f,
                           std::vector<std::string>& out_order,
                           std::unordered_set<std::string>& seen) {
    for (const auto& a : f.term_args) {
        collect_cnf_term_vars(*a, out_order, seen);
    }
    for (const auto& s : f.sub) {
        collect_cnf_free_vars(*s, out_order, seen);
    }
}

BigInt pow10_bigint(uint32_t exp) {
    BigInt res(1);
    BigInt base(10);
    while (exp > 0) {
        if (exp & 1u) res = res * base;
        exp >>= 1u;
        if (exp > 0) base = base * base;
    }
    return res;
}

struct ImplicitSymKey {
    std::string name;
    uint32_t arity = 0;
    bool is_pred = false;

    bool operator==(const ImplicitSymKey& o) const noexcept {
        return arity == o.arity && is_pred == o.is_pred && name == o.name;
    }
};

struct ImplicitSymKeyHash {
    size_t operator()(const ImplicitSymKey& k) const noexcept {
        size_t h = std::hash<std::string>{}(k.name);
        h ^= (static_cast<size_t>(k.arity) + 0x9e3779b9u + (h << 6) + (h >> 2));
        h ^= (static_cast<size_t>(k.is_pred) + 0x9e3779b9u + (h << 6) + (h >> 2));
        return h;
    }
};

class TptpTranslator {
public:
    TptpTranslator(HelixSolver& solver, const ProblemProfile& prof)
        : solver_(solver), th_(solver.theory()), prof_(prof) {}

    void translate_and_assert(const TptpProblem& problem) {
        solver_.set_logic(choose_logic_name(prof_));

        // Always declare TPTP_i for $i.
        solver_.declare_sort("TPTP_i", 0);
        i_sort_ = th_.get_sort("TPTP_i");
        used_sort_names_.insert("TPTP_i");

        sort_map_["$i"] = i_sort_;
        sort_map_["$o"] = th_.bool_sort();
        if (th_.int_sort()) sort_map_["$int"] = th_.int_sort();
        if (th_.real_sort()) {
            sort_map_["$real"] = th_.real_sort();
            sort_map_["$rat"] = th_.real_sort();
        }

        for (const std::string& us : prof_.user_sorts) {
            std::string hname = make_unique_sort_name(us);
            solver_.declare_sort(hname, 0);
            sort_map_[us] = th_.get_sort(hname);
        }

        for (const TptpTypeDecl* td : prof_.fun_type_decls) {
            std::vector<Sort*> ps;
            ps.reserve(td->type.arg_sorts.size());
            for (const std::string& s : td->type.arg_sorts) {
                ps.push_back(resolve_sort(s, td->line));
            }
            Sort* ret = resolve_sort(td->type.ret_sort, td->line);
            std::string hname = make_unique_fun_name("tptp_t_", td->symbol_name);
            solver_.declare_fun(hname, ps, ret);
            FunctionSymbol* fs = th_.lookup_declared_fun(hname);
            explicit_funs_[td->symbol_name] = fs;
        }

        std::vector<Term*> premises;
        std::vector<Term*> conjectures;
        premises.reserve(prof_.num_formulas);

        for (const auto& item : problem.items) {
            if (item.role == TptpRole::Type || !item.formula) continue;
            cur_formula_name_ = item.name;

            std::unordered_map<std::string, TermVariable*> env;
            Term* translated = nullptr;

            if (item.lang == TptpLang::CNF) {
                std::vector<std::string> free_vars;
                std::unordered_set<std::string> seen;
                collect_cnf_free_vars(*item.formula, free_vars, seen);
                std::vector<TermVariable*> bound_tvs;
                bound_tvs.reserve(free_vars.size());
                for (const std::string& vn : free_vars) {
                    TermVariable* tv = th_.create_fresh_term_variable(vn, i_sort_);
                    env[vn] = tv;
                    bound_tvs.push_back(tv);
                }
                Term* body = translate_formula(*item.formula, env, item.lang);
                translated = bound_tvs.empty() ? body : th_.forall(bound_tvs, body);
            } else {
                translated = translate_formula(*item.formula, env, item.lang);
            }

            if (item.role == TptpRole::Conjecture) {
                conjectures.push_back(translated);
            } else {
                premises.push_back(translated);
            }
        }

        // Assert distinctness of TPTP distinct objects ("a", "b", ...)
        if (distinct_obj_terms_.size() >= 2) {
            solver_.assert_term(th_.mk_distinct(distinct_obj_terms_));
        }
        // Assert distinctness of distinct numeric constants in untyped FOF/CNF
        if (fof_num_terms_.size() >= 2) {
            solver_.assert_term(th_.mk_distinct(fof_num_terms_));
        }

        for (Term* p : premises) {
            solver_.assert_term(p);
        }
        if (!conjectures.empty()) {
            Term* conj = (conjectures.size() == 1) ? conjectures[0] : th_.mk_and(conjectures);
            solver_.assert_term(th_.mk_not(conj));
        }
    }

private:
    std::string make_unique_sort_name(std::string_view raw) {
        std::string base = "tptp_s_" + sanitize_ident(raw);
        std::string cand = base;
        uint32_t idx = 0;
        while (!used_sort_names_.insert(cand).second) {
            cand = base + "_" + std::to_string(++idx);
        }
        return cand;
    }

    std::string make_unique_fun_name(const char* prefix, std::string_view raw) {
        std::string base = std::string(prefix) + sanitize_ident(raw);
        std::string cand = base;
        uint32_t idx = 0;
        while (!used_fun_names_.insert(cand).second) {
            cand = base + "_" + std::to_string(++idx);
        }
        return cand;
    }

    Sort* resolve_sort(const std::string& name, uint32_t line) const {
        if (name.empty()) return i_sort_;
        auto it = sort_map_.find(name);
        if (it == sort_map_.end() || !it->second) {
            throw TptpTranslationError("Undeclared sort '" + name + "' at line " + std::to_string(line));
        }
        return it->second;
    }

    FunctionSymbol* get_or_declare_symbol(const std::string& name,
                                          uint32_t arity,
                                          bool is_pred,
                                          uint32_t line) {
        if (auto it = explicit_funs_.find(name); it != explicit_funs_.end()) {
            FunctionSymbol* fs = it->second;
            if (fs->num_params() != arity) {
                throw TptpTranslationError("Arity mismatch for symbol '" + name + "' at line " +
                                           std::to_string(line) + ": declared " +
                                           std::to_string(fs->num_params()) + ", used with " +
                                           std::to_string(arity));
            }
            if (is_pred && !fs->return_sort()->is_bool_sort()) {
                throw TptpTranslationError("Non-boolean symbol '" + name +
                                           "' used in predicate position at line " + std::to_string(line));
            }
            return fs;
        }

        ImplicitSymKey key{name, arity, is_pred};
        if (auto it = implicit_funs_.find(key); it != implicit_funs_.end()) {
            return it->second;
        }

        std::vector<Sort*> ps(arity, i_sort_);
        Sort* ret = is_pred ? th_.bool_sort() : i_sort_;
        std::string pfx = (is_pred ? "tptp_p" : "tptp_f") + std::to_string(arity) + "_";
        std::string hname = make_unique_fun_name(pfx.c_str(), name);
        solver_.declare_fun(hname, ps, ret);
        FunctionSymbol* fs = th_.lookup_declared_fun(hname);
        implicit_funs_.emplace(std::move(key), fs);
        return fs;
    }

    Term* get_distinct_obj_term(const std::string& text) {
        if (auto it = distinct_obj_map_.find(text); it != distinct_obj_map_.end()) {
            return it->second;
        }
        std::string hname = make_unique_fun_name("tptp_do_", text);
        solver_.declare_fun(hname, {}, i_sort_);
        Term* t = th_.term(th_.lookup_declared_fun(hname));
        distinct_obj_map_[text] = t;
        distinct_obj_terms_.push_back(t);
        return t;
    }

    Term* get_fof_num_term(const std::string& text) {
        if (auto it = fof_num_map_.find(text); it != fof_num_map_.end()) {
            return it->second;
        }
        std::string hname = make_unique_fun_name("tptp_num_", text);
        solver_.declare_fun(hname, {}, i_sort_);
        Term* t = th_.term(th_.lookup_declared_fun(hname));
        fof_num_map_[text] = t;
        fof_num_terms_.push_back(t);
        return t;
    }

    Term* make_int_literal(std::string_view raw) {
        bool neg = false;
        if (!raw.empty() && (raw[0] == '+' || raw[0] == '-')) {
            neg = (raw[0] == '-');
            raw.remove_prefix(1);
        }
        BigInt mag(raw);
        Term* pos = th_.numeral(mag, th_.int_sort());
        if (neg && !mag.is_zero()) {
            Term* arg[1] = {pos};
            return th_.term(smtlib::MINUS, arg);
        }
        return pos;
    }

    Term* make_rat_literal(std::string_view raw, uint32_t line) {
        bool neg = false;
        if (!raw.empty() && (raw[0] == '+' || raw[0] == '-')) {
            neg = (raw[0] == '-');
            raw.remove_prefix(1);
        }
        size_t slash = raw.find('/');
        if (slash == std::string_view::npos) {
            throw TptpTranslationError("Malformed rational literal '" + std::string(raw) +
                                       "' at line " + std::to_string(line));
        }
        BigInt num(raw.substr(0, slash));
        BigInt den(raw.substr(slash + 1));
        if (den.is_zero()) {
            throw TptpTranslationError("Zero denominator in rational literal at line " + std::to_string(line));
        }
        Term* t_num = th_.numeral(num, th_.real_sort());
        Term* q = (den == BigInt(1))
                      ? t_num
                      : th_.term(smtlib::DIVIDE, std::array<Term*, 2>{t_num, th_.numeral(den, th_.real_sort())});
        if (neg && !num.is_zero()) {
            Term* arg[1] = {q};
            return th_.term(smtlib::MINUS, arg);
        }
        return q;
    }

    Term* make_real_literal(std::string_view raw, uint32_t line) {
        bool neg = false;
        if (!raw.empty() && (raw[0] == '+' || raw[0] == '-')) {
            neg = (raw[0] == '-');
            raw.remove_prefix(1);
        }
        size_t exp_pos = raw.find_first_of("eE");
        if (exp_pos == std::string_view::npos) {
            Term* pos = th_.decimal(raw);
            if (neg) {
                Term* arg[1] = {pos};
                return th_.term(smtlib::MINUS, arg);
            }
            return pos;
        }

        // Convert mantissa * 10^exp into an exact Real rational term.
        std::string_view mant = raw.substr(0, exp_pos);
        std::string_view exp_sv = raw.substr(exp_pos + 1);
        int64_t exp_val = 0;
        try {
            exp_val = std::stoll(std::string(exp_sv));
        } catch (...) {
            throw TptpTranslationError("Exponent out of range in real literal at line " + std::to_string(line));
        }
        if (exp_val > 10000 || exp_val < -10000) {
            throw TptpTranslationError("Exponent too large in real literal at line " + std::to_string(line));
        }

        std::string digits;
        int64_t frac_digits = 0;
        bool seen_dot = false;
        for (char c : mant) {
            if (c == '.') {
                seen_dot = true;
            } else {
                digits.push_back(c);
                if (seen_dot) ++frac_digits;
            }
        }
        BigInt num(digits.empty() ? "0" : digits);
        BigInt den(1);
        int64_t total_exp = exp_val - frac_digits;
        if (total_exp > 0) {
            num = num * pow10_bigint(static_cast<uint32_t>(total_exp));
        } else if (total_exp < 0) {
            den = pow10_bigint(static_cast<uint32_t>(-total_exp));
        }
        Term* t_num = th_.numeral(num, th_.real_sort());
        Term* val = (den == BigInt(1))
                        ? t_num
                        : th_.term(smtlib::DIVIDE, std::array<Term*, 2>{t_num, th_.numeral(den, th_.real_sort())});
        if (neg && !num.is_zero()) {
            Term* arg[1] = {val};
            return th_.term(smtlib::MINUS, arg);
        }
        return val;
    }

    Term* check_same_numeric_sort(Term* a, Term* b, std::string_view op, uint32_t line) {
        Sort* sa = a->sort()->real_sort();
        Sort* sb = b->sort()->real_sort();
        if (!sa->is_numeric_sort() || !sa->equals_sort(sb)) {
            throw TptpTranslationError("Sort mismatch in '" + std::string(op) + "' at line " +
                                       std::to_string(line) + ": got " + sa->to_string() +
                                       " and " + sb->to_string());
        }
        return a;
    }

    Term* mk_int_quotient_f(Term* x, Term* y) {
        Term* qe = th_.term(smtlib::DIV, std::array<Term*, 2>{x, y});
        Term* re = th_.term(smtlib::MOD, std::array<Term*, 2>{x, y});
        Term* zero = th_.numeral(0, th_.int_sort());
        Term* one = th_.numeral(1, th_.int_sort());
        Term* y_pos = th_.term(smtlib::GT, std::array<Term*, 2>{y, zero});
        Term* r_zero = th_.mk_eq(re, zero);
        Term* qe_minus_1 = th_.term(smtlib::MINUS, std::array<Term*, 2>{qe, one});
        return th_.mk_ite(th_.mk_or(y_pos, r_zero), qe, qe_minus_1);
    }

    Term* mk_int_quotient_t(Term* x, Term* y) {
        Term* qe = th_.term(smtlib::DIV, std::array<Term*, 2>{x, y});
        Term* re = th_.term(smtlib::MOD, std::array<Term*, 2>{x, y});
        Term* zero = th_.numeral(0, th_.int_sort());
        Term* one = th_.numeral(1, th_.int_sort());
        Term* x_nonneg = th_.term(smtlib::GEQ, std::array<Term*, 2>{x, zero});
        Term* r_zero = th_.mk_eq(re, zero);
        Term* y_pos = th_.term(smtlib::GT, std::array<Term*, 2>{y, zero});
        Term* qe_plus_1 = th_.term(smtlib::PLUS, std::array<Term*, 2>{qe, one});
        Term* qe_minus_1 = th_.term(smtlib::MINUS, std::array<Term*, 2>{qe, one});
        return th_.mk_ite(th_.mk_or(x_nonneg, r_zero), qe, th_.mk_ite(y_pos, qe_plus_1, qe_minus_1));
    }

    Term* mk_real_floor(Term* x) {
        return th_.term(smtlib::TO_REAL, std::array<Term*, 1>{
            th_.term(smtlib::TO_INT, std::array<Term*, 1>{x})});
    }

    Term* mk_real_ceiling(Term* x) {
        Term* neg_x = th_.term(smtlib::MINUS, std::array<Term*, 1>{x});
        return th_.term(smtlib::MINUS, std::array<Term*, 1>{mk_real_floor(neg_x)});
    }

    Term* mk_real_truncate(Term* x) {
        Term* zero = th_.numeral(0, th_.real_sort());
        return th_.mk_ite(th_.term(smtlib::GEQ, std::array<Term*, 2>{x, zero}),
                          mk_real_floor(x), mk_real_ceiling(x));
    }

    Term* mk_real_quotient_e(Term* x, Term* y) {
        Term* q = th_.term(smtlib::DIVIDE, std::array<Term*, 2>{x, y});
        Term* zero = th_.numeral(0, th_.real_sort());
        return th_.mk_ite(th_.term(smtlib::GT, std::array<Term*, 2>{y, zero}),
                          mk_real_floor(q), mk_real_ceiling(q));
    }

    Term* mk_real_quotient_f(Term* x, Term* y) {
        return mk_real_floor(th_.term(smtlib::DIVIDE, std::array<Term*, 2>{x, y}));
    }

    Term* mk_real_quotient_t(Term* x, Term* y) {
        return mk_real_truncate(th_.term(smtlib::DIVIDE, std::array<Term*, 2>{x, y}));
    }

    Term* mk_real_round(Term* x) {
        Term* n = th_.term(smtlib::TO_INT, std::array<Term*, 1>{x});
        Term* f = th_.term(smtlib::TO_REAL, std::array<Term*, 1>{n});
        Term* frac = th_.term(smtlib::MINUS, std::array<Term*, 2>{x, f});
        Term* half = th_.term(smtlib::DIVIDE, std::array<Term*, 2>{
            th_.numeral(1, th_.real_sort()), th_.numeral(2, th_.real_sort())});
        Term* f_plus_1 = th_.term(smtlib::PLUS, std::array<Term*, 2>{f, th_.numeral(1, th_.real_sort())});
        Term* is_even = th_.mk_eq(
            th_.term(smtlib::MOD, std::array<Term*, 2>{n, th_.numeral(2, th_.int_sort())}),
            th_.numeral(0, th_.int_sort()));
        return th_.mk_ite(
            th_.term(smtlib::LT, std::array<Term*, 2>{frac, half}),
            f,
            th_.mk_ite(th_.term(smtlib::GT, std::array<Term*, 2>{frac, half}),
                       f_plus_1,
                       th_.mk_ite(is_even, f, f_plus_1)));
    }

    Term* translate_defined_term(const TptpTerm& t,
                                 std::unordered_map<std::string, TermVariable*>& env,
                                 TptpLang lang) {
        const std::string& nm = t.name;
        if (nm == "$true" && t.args.empty()) return th_.true_term();
        if (nm == "$false" && t.args.empty()) return th_.false_term();

        std::vector<Term*> args;
        args.reserve(t.args.size());
        for (const auto& a : t.args) args.push_back(translate_term(*a, env, lang));

        if (nm == "$uminus") {
            if (args.size() != 1 || !args[0]->sort()->real_sort()->is_numeric_sort()) {
                throw TptpTranslationError("Invalid arguments to '$uminus' at line " + std::to_string(t.line));
            }
            return th_.term(smtlib::MINUS, args);
        }
        if (nm == "$sum" || nm == "$difference" || nm == "$product") {
            if (args.size() != 2) {
                throw TptpTranslationError("Expected 2 arguments to '" + nm + "' at line " + std::to_string(t.line));
            }
            check_same_numeric_sort(args[0], args[1], nm, t.line);
            const char* smt_op = (nm == "$sum") ? smtlib::PLUS
                               : (nm == "$difference") ? smtlib::MINUS
                                                       : smtlib::MUL;
            return th_.term(smt_op, args);
        }
        if (nm == "$quotient") {
            if (args.size() != 2 || !args[0]->sort()->real_sort()->is_real_sort() ||
                !args[1]->sort()->real_sort()->is_real_sort()) {
                throw TptpTranslationError("'$quotient' expects 2 Real/Rat arguments at line " +
                                           std::to_string(t.line));
            }
            return th_.term(smtlib::DIVIDE, args);
        }
        if (nm == "$quotient_e" || nm == "$remainder_e" ||
            nm == "$quotient_f" || nm == "$remainder_f" ||
            nm == "$quotient_t" || nm == "$remainder_t") {
            if (args.size() != 2) {
                throw TptpTranslationError("Expected 2 arguments to '" + nm + "' at line " + std::to_string(t.line));
            }
            check_same_numeric_sort(args[0], args[1], nm, t.line);
            if (args[0]->sort()->real_sort()->is_int_sort()) {
                if (nm == "$quotient_e") return th_.term(smtlib::DIV, args);
                if (nm == "$remainder_e") return th_.term(smtlib::MOD, args);
                if (nm == "$quotient_f") return mk_int_quotient_f(args[0], args[1]);
                if (nm == "$remainder_f") {
                    Term* qf = mk_int_quotient_f(args[0], args[1]);
                    return th_.term(smtlib::MINUS, std::array<Term*, 2>{
                        args[0], th_.term(smtlib::MUL, std::array<Term*, 2>{args[1], qf})});
                }
                if (nm == "$quotient_t") return mk_int_quotient_t(args[0], args[1]);
                // $remainder_t
                Term* qt = mk_int_quotient_t(args[0], args[1]);
                return th_.term(smtlib::MINUS, std::array<Term*, 2>{
                    args[0], th_.term(smtlib::MUL, std::array<Term*, 2>{args[1], qt})});
            }
            // Real / Rat versions per TPTP TFA specification.
            if (nm == "$quotient_e") return mk_real_quotient_e(args[0], args[1]);
            if (nm == "$remainder_e") {
                Term* qe = mk_real_quotient_e(args[0], args[1]);
                return th_.term(smtlib::MINUS, std::array<Term*, 2>{
                    args[0], th_.term(smtlib::MUL, std::array<Term*, 2>{args[1], qe})});
            }
            if (nm == "$quotient_f") return mk_real_quotient_f(args[0], args[1]);
            if (nm == "$remainder_f") {
                Term* qf = mk_real_quotient_f(args[0], args[1]);
                return th_.term(smtlib::MINUS, std::array<Term*, 2>{
                    args[0], th_.term(smtlib::MUL, std::array<Term*, 2>{args[1], qf})});
            }
            if (nm == "$quotient_t") return mk_real_quotient_t(args[0], args[1]);
            Term* qt = mk_real_quotient_t(args[0], args[1]);
            return th_.term(smtlib::MINUS, std::array<Term*, 2>{
                args[0], th_.term(smtlib::MUL, std::array<Term*, 2>{args[1], qt})});
        }
        if (nm == "$to_int") {
            if (args.size() != 1 || !args[0]->sort()->real_sort()->is_numeric_sort()) {
                throw TptpTranslationError("'$to_int' expects 1 numeric argument at line " + std::to_string(t.line));
            }
            if (args[0]->sort()->real_sort()->is_int_sort()) return args[0];
            return th_.term(smtlib::TO_INT, args);
        }
        if (nm == "$to_real" || nm == "$to_rat") {
            if (args.size() != 1 || !args[0]->sort()->real_sort()->is_numeric_sort()) {
                throw TptpTranslationError("'" + nm + "' expects 1 numeric argument at line " + std::to_string(t.line));
            }
            if (args[0]->sort()->real_sort()->is_real_sort()) return args[0];
            return th_.term(smtlib::TO_REAL, args);
        }
        if (nm == "$floor" || nm == "$ceiling" || nm == "$truncate" || nm == "$round") {
            if (args.size() != 1 || !args[0]->sort()->real_sort()->is_numeric_sort()) {
                throw TptpTranslationError("'" + nm + "' expects 1 numeric argument at line " + std::to_string(t.line));
            }
            if (args[0]->sort()->real_sort()->is_int_sort()) return args[0];
            if (nm == "$floor") return mk_real_floor(args[0]);
            if (nm == "$ceiling") return mk_real_ceiling(args[0]);
            if (nm == "$truncate") return mk_real_truncate(args[0]);
            return mk_real_round(args[0]);
        }
        throw TptpTranslationError("Unsupported TPTP defined term '" + nm + "' at line " + std::to_string(t.line));
    }

    Term* translate_term(const TptpTerm& t,
                         std::unordered_map<std::string, TermVariable*>& env,
                         TptpLang lang) {
        switch (t.kind) {
            case TptpTerm::Kind::Var: {
                auto it = env.find(t.name);
                if (it == env.end()) {
                    throw TptpTranslationError("Unbound variable '" + t.name + "' in formula '" +
                                               cur_formula_name_ + "' at line " + std::to_string(t.line));
                }
                return it->second;
            }
            case TptpTerm::Kind::DistinctObj:
                return get_distinct_obj_term(t.name);
            case TptpTerm::Kind::IntLit:
                if (lang != TptpLang::TFF) return get_fof_num_term(t.name);
                return make_int_literal(t.name);
            case TptpTerm::Kind::RatLit:
                if (lang != TptpLang::TFF) return get_fof_num_term(t.name);
                return make_rat_literal(t.name, t.line);
            case TptpTerm::Kind::RealLit:
                if (lang != TptpLang::TFF) return get_fof_num_term(t.name);
                return make_real_literal(t.name, t.line);
            case TptpTerm::Kind::Ite: {
                Term* cond = translate_formula(*t.ite_cond, env, lang);
                Term* t_br = translate_term(*t.args[0], env, lang);
                Term* e_br = translate_term(*t.args[1], env, lang);
                if (!t_br->sort()->real_sort()->equals_sort(e_br->sort()->real_sort())) {
                    throw TptpTranslationError("Sort mismatch in $ite branches at line " +
                                               std::to_string(t.line) + ": " +
                                               t_br->sort()->to_string() + " vs " +
                                               e_br->sort()->to_string());
                }
                return th_.mk_ite(cond, t_br, e_br);
            }
            case TptpTerm::Kind::App: {
                if (t.is_defined) {
                    return translate_defined_term(t, env, lang);
                }
                FunctionSymbol* fs = get_or_declare_symbol(
                    t.name, static_cast<uint32_t>(t.args.size()), /*is_pred=*/false, t.line);
                std::vector<Term*> args;
                args.reserve(t.args.size());
                for (size_t i = 0; i < t.args.size(); ++i) {
                    Term* arg = translate_term(*t.args[i], env, lang);
                    if (!arg->sort()->real_sort()->equals_sort(fs->param_sorts()[i]->real_sort())) {
                        throw TptpTranslationError("Argument " + std::to_string(i + 1) +
                                                   " sort mismatch in call to '" + t.name + "' at line " +
                                                   std::to_string(t.line) + ": expected " +
                                                   fs->param_sorts()[i]->to_string() + ", got " +
                                                   arg->sort()->to_string());
                    }
                    args.push_back(arg);
                }
                return th_.term(fs, args);
            }
        }
        throw TptpTranslationError("Internal error: unknown TptpTerm kind");
    }

    Term* translate_defined_pred(const TptpFormula& f,
                                 std::unordered_map<std::string, TermVariable*>& env,
                                 TptpLang lang) {
        const std::string& nm = f.pred_name;
        std::vector<Term*> args;
        args.reserve(f.term_args.size());
        for (const auto& a : f.term_args) args.push_back(translate_term(*a, env, lang));

        if (nm == "$less" || nm == "$lesseq" || nm == "$greater" || nm == "$greatereq") {
            if (args.size() != 2) {
                throw TptpTranslationError("Expected 2 arguments to '" + nm + "' at line " + std::to_string(f.line));
            }
            check_same_numeric_sort(args[0], args[1], nm, f.line);
            const char* smt_op = (nm == "$less") ? smtlib::LT
                               : (nm == "$lesseq") ? smtlib::LEQ
                               : (nm == "$greater") ? smtlib::GT
                                                    : smtlib::GEQ;
            return th_.term(smt_op, args);
        }
        if (nm == "$distinct") {
            if (args.size() < 2) return th_.true_term();
            Sort* s0 = args[0]->sort()->real_sort();
            for (size_t i = 1; i < args.size(); ++i) {
                if (!args[i]->sort()->real_sort()->equals_sort(s0)) {
                    throw TptpTranslationError("Sort mismatch in '$distinct' at line " + std::to_string(f.line));
                }
            }
            return th_.mk_distinct(args);
        }
        if (nm == "$is_int") {
            if (args.size() != 1 || !args[0]->sort()->real_sort()->is_numeric_sort()) {
                throw TptpTranslationError("'$is_int' expects 1 numeric argument at line " + std::to_string(f.line));
            }
            if (args[0]->sort()->real_sort()->is_int_sort()) return th_.true_term();
            return th_.term(smtlib::IS_INT, args);
        }
        if (nm == "$is_rat") {
            if (args.size() != 1 || !args[0]->sort()->real_sort()->is_numeric_sort()) {
                throw TptpTranslationError("'$is_rat' expects 1 numeric argument at line " + std::to_string(f.line));
            }
            if (args[0]->sort()->real_sort()->is_int_sort()) return th_.true_term();
            throw TptpTranslationError("'$is_rat' on non-integer real sort is not supported at line " +
                                       std::to_string(f.line));
        }
        throw TptpTranslationError("Unsupported TPTP defined predicate '" + nm + "' at line " +
                                   std::to_string(f.line));
    }

    Term* translate_formula(const TptpFormula& f,
                            std::unordered_map<std::string, TermVariable*>& env,
                            TptpLang lang) {
        switch (f.kind) {
            case TptpFormula::Kind::True:
                return th_.true_term();
            case TptpFormula::Kind::False:
                return th_.false_term();
            case TptpFormula::Kind::Pred: {
                if (f.is_defined_pred) {
                    return translate_defined_pred(f, env, lang);
                }
                FunctionSymbol* fs = get_or_declare_symbol(
                    f.pred_name, static_cast<uint32_t>(f.term_args.size()), /*is_pred=*/true, f.line);
                std::vector<Term*> args;
                args.reserve(f.term_args.size());
                for (size_t i = 0; i < f.term_args.size(); ++i) {
                    Term* arg = translate_term(*f.term_args[i], env, lang);
                    if (!arg->sort()->real_sort()->equals_sort(fs->param_sorts()[i]->real_sort())) {
                        throw TptpTranslationError("Argument " + std::to_string(i + 1) +
                                                   " sort mismatch in predicate '" + f.pred_name + "' at line " +
                                                   std::to_string(f.line) + ": expected " +
                                                   fs->param_sorts()[i]->to_string() + ", got " +
                                                   arg->sort()->to_string());
                    }
                    args.push_back(arg);
                }
                return th_.term(fs, args);
            }
            case TptpFormula::Kind::Eq:
            case TptpFormula::Kind::Neq: {
                Term* lhs = translate_term(*f.term_args[0], env, lang);
                Term* rhs = translate_term(*f.term_args[1], env, lang);
                if (!lhs->sort()->real_sort()->equals_sort(rhs->sort()->real_sort())) {
                    throw TptpTranslationError("Sort mismatch in equality at line " +
                                               std::to_string(f.line) + ": " +
                                               lhs->sort()->to_string() + " vs " +
                                               rhs->sort()->to_string());
                }
                Term* eq = th_.mk_eq(lhs, rhs);
                return (f.kind == TptpFormula::Kind::Eq) ? eq : th_.mk_not(eq);
            }
            case TptpFormula::Kind::Not:
                return th_.mk_not(translate_formula(*f.sub[0], env, lang));
            case TptpFormula::Kind::And: {
                std::vector<Term*> args;
                args.reserve(f.sub.size());
                for (const auto& s : f.sub) args.push_back(translate_formula(*s, env, lang));
                return th_.mk_and(args);
            }
            case TptpFormula::Kind::Or: {
                std::vector<Term*> args;
                args.reserve(f.sub.size());
                for (const auto& s : f.sub) args.push_back(translate_formula(*s, env, lang));
                return th_.mk_or(args);
            }
            case TptpFormula::Kind::Implies: {
                Term* a = translate_formula(*f.sub[0], env, lang);
                Term* b = translate_formula(*f.sub[1], env, lang);
                return th_.mk_implies(a, b);
            }
            case TptpFormula::Kind::ReverseImplies: {
                // `A <= B` means `B => A`.
                Term* a = translate_formula(*f.sub[0], env, lang);
                Term* b = translate_formula(*f.sub[1], env, lang);
                return th_.mk_implies(b, a);
            }
            case TptpFormula::Kind::Iff: {
                Term* a = translate_formula(*f.sub[0], env, lang);
                Term* b = translate_formula(*f.sub[1], env, lang);
                return th_.mk_eq(a, b);
            }
            case TptpFormula::Kind::Xor: {
                Term* a = translate_formula(*f.sub[0], env, lang);
                Term* b = translate_formula(*f.sub[1], env, lang);
                return th_.mk_xor(a, b);
            }
            case TptpFormula::Kind::Nand: {
                Term* a = translate_formula(*f.sub[0], env, lang);
                Term* b = translate_formula(*f.sub[1], env, lang);
                return th_.mk_not(th_.mk_and(a, b));
            }
            case TptpFormula::Kind::Nor: {
                Term* a = translate_formula(*f.sub[0], env, lang);
                Term* b = translate_formula(*f.sub[1], env, lang);
                return th_.mk_not(th_.mk_or(a, b));
            }
            case TptpFormula::Kind::Ite: {
                Term* c = translate_formula(*f.sub[0], env, lang);
                Term* t = translate_formula(*f.sub[1], env, lang);
                Term* e = translate_formula(*f.sub[2], env, lang);
                return th_.mk_ite(c, t, e);
            }
            case TptpFormula::Kind::Forall:
            case TptpFormula::Kind::Exists: {
                struct SavedVar {
                    std::string name;
                    bool had_prev = false;
                    TermVariable* prev = nullptr;
                };
                std::vector<SavedVar> saved;
                saved.reserve(f.bound_vars.size());
                // Deduplicate same-name variables in a single binder list (later occurrence shadows earlier).
                std::unordered_map<std::string, TermVariable*> local_last;
                std::vector<std::string> order;
                order.reserve(f.bound_vars.size());
                for (const auto& bv : f.bound_vars) {
                    Sort* s = resolve_sort(bv.sort_name, bv.line);
                    TermVariable* tv = th_.create_fresh_term_variable(bv.name, s);
                    auto it = env.find(bv.name);
                    if (it != env.end()) {
                        saved.push_back({bv.name, true, it->second});
                        it->second = tv;
                    } else {
                        saved.push_back({bv.name, false, nullptr});
                        env.emplace(bv.name, tv);
                    }
                    if (local_last.find(bv.name) == local_last.end()) {
                        order.push_back(bv.name);
                    }
                    local_last[bv.name] = tv;
                }

                std::vector<TermVariable*> bound_tvs;
                bound_tvs.reserve(order.size());
                for (const auto& nm : order) bound_tvs.push_back(local_last[nm]);

                Term* body = translate_formula(*f.sub[0], env, lang);

                // Restore shadowed bindings in reverse order.
                for (auto it = saved.rbegin(); it != saved.rend(); ++it) {
                    if (it->had_prev) env[it->name] = it->prev;
                    else env.erase(it->name);
                }

                return (f.kind == TptpFormula::Kind::Forall)
                           ? th_.forall(bound_tvs, body)
                           : th_.exists(bound_tvs, body);
            }
        }
        throw TptpTranslationError("Internal error: unknown TptpFormula kind");
    }

    HelixSolver& solver_;
    Theory& th_;
    const ProblemProfile& prof_;
    Sort* i_sort_ = nullptr;
    std::string cur_formula_name_;
    std::unordered_map<std::string, Sort*> sort_map_;
    std::unordered_map<std::string, FunctionSymbol*> explicit_funs_;
    std::unordered_map<ImplicitSymKey, FunctionSymbol*, ImplicitSymKeyHash> implicit_funs_;
    std::unordered_map<std::string, Term*> distinct_obj_map_;
    std::vector<Term*> distinct_obj_terms_;
    std::unordered_map<std::string, Term*> fof_num_map_;
    std::vector<Term*> fof_num_terms_;
    std::unordered_set<std::string> used_sort_names_;
    std::unordered_set<std::string> used_fun_names_;
};

std::string side_mode_to_string(SideEngineMode m) {
    switch (m) {
        case SideEngineMode::OFF:  return "off";
        case SideEngineMode::TRY:  return "try";
        case SideEngineMode::ONLY: return "only";
    }
    return "off";
}

} // namespace

TptpDriver::TptpDriver(HelixSolver& solver,
                       OptionMap& options,
                       std::ostream& out,
                       TptpDriverConfig cfg)
    : solver_(solver), options_(options), out_(out), cfg_(std::move(cfg)) {}

LBool TptpDriver::run_pure_fo_strategy(size_t num_formulas) {
    const int64_t orig_timeout_ms = options_.timeout_ms();
    const SideEngineMode orig_fo = options_.fo_sup_mode();
    const SideEngineMode orig_fmb = options_.fmb_mode();
    const bool orig_sine = options_.fo_sine();

    struct OptionRestoreGuard {
        HelixSolver& solver;
        int64_t timeout_ms;
        SideEngineMode fo_mode;
        SideEngineMode fmb_mode;
        bool fo_sine;
        ~OptionRestoreGuard() {
            solver.set_option(smtlib::TIMEOUT, timeout_ms);
            solver.set_option(smtlib::FO_SUP_MODE, side_mode_to_string(fo_mode));
            solver.set_option(smtlib::FMB_MODE, side_mode_to_string(fmb_mode));
            solver.set_option(smtlib::FO_SINE, fo_sine);
        }
    } restore_guard{solver_, orig_timeout_ms, orig_fo, orig_fmb, orig_sine};

    const auto start = std::chrono::steady_clock::now();
    const auto deadline = start + std::chrono::milliseconds(orig_timeout_ms);

    auto remaining_ms = [&]() -> int64_t {
        if (orig_timeout_ms <= 0) return -1;
        auto now = std::chrono::steady_clock::now();
        if (now >= deadline) return 0;
        return std::chrono::duration_cast<std::chrono::milliseconds>(deadline - now).count();
    };

    auto run_slice = [&](const char* fo_str, const char* fmb_str, bool sine, int64_t slice_ms) -> LBool {
        if (solver_.is_cancelled()) return LBool::UNKNOWN;
        int64_t eff_ms = slice_ms;
        if (orig_timeout_ms > 0) {
            int64_t rem = remaining_ms();
            if (rem <= 0) return LBool::UNKNOWN;
            eff_ms = (slice_ms <= 0) ? rem : std::min(slice_ms, rem);
            if (eff_ms <= 0) eff_ms = 1;
        }
        solver_.set_option(smtlib::FO_SUP_MODE, std::string(fo_str));
        solver_.set_option(smtlib::FMB_MODE, std::string(fmb_str));
        solver_.set_option(smtlib::FO_SINE, sine);
        solver_.set_option(smtlib::TIMEOUT, eff_ms);
        return solver_.check_sat();
    };

    const bool prefer_sine = (num_formulas >= 80);

    // Stage 1: Quick Superposition + AVATAR sprint (solves most Theorems/CNF refutations in <50ms).
    const int64_t quick_fo_ms = (orig_timeout_ms > 0)
                                    ? std::min<int64_t>(300, std::max<int64_t>(50, orig_timeout_ms / 4))
                                    : 300;
    LBool res = run_slice("only", "off", prefer_sine, quick_fo_ms);
    if (res != LBool::UNKNOWN || solver_.is_cancelled()) return res;

    // Stage 2: Quick Finite Model Builder sprint (solves most CounterSatisfiable/Satisfiable in <50ms).
    const int64_t quick_fmb_ms = (orig_timeout_ms > 0)
                                     ? std::min<int64_t>(300, std::max<int64_t>(50, orig_timeout_ms / 4))
                                     : 300;
    res = run_slice("off", "only", false, quick_fmb_ms);
    if (res != LBool::UNKNOWN || solver_.is_cancelled()) return res;

    // Stage 3: Deeper Superposition (and complementary SInE setting on medium/large axiom sets).
    if (orig_timeout_ms <= 0 || remaining_ms() > 50) {
        const int64_t deep_fo_ms = (orig_timeout_ms > 0)
                                       ? std::max<int64_t>(100, remaining_ms() / 2)
                                       : 3500;
        res = run_slice("only", "off", false, deep_fo_ms);
        if (res != LBool::UNKNOWN || solver_.is_cancelled()) return res;
    }
    if (!prefer_sine && num_formulas >= 25 && (orig_timeout_ms <= 0 || remaining_ms() > 100)) {
        const int64_t sine_fo_ms = (orig_timeout_ms > 0)
                                       ? std::min<int64_t>(1000, remaining_ms() / 3)
                                       : 1000;
        res = run_slice("only", "off", true, sine_fo_ms);
        if (res != LBool::UNKNOWN || solver_.is_cancelled()) return res;
    }

    // Stage 4: Deeper Finite Model Builder (larger finite models).
    if (orig_timeout_ms <= 0 || remaining_ms() > 50) {
        const int64_t deep_fmb_ms = (orig_timeout_ms > 0)
                                        ? std::max<int64_t>(100, remaining_ms() / 2)
                                        : 2500;
        res = run_slice("off", "only", false, deep_fmb_ms);
        if (res != LBool::UNKNOWN || solver_.is_cancelled()) return res;
    }

    // Stage 5: Core HelixSolver CDCL(T) + E-matching / enumerative instantiation fallback.
    if (orig_timeout_ms <= 0 || remaining_ms() > 10) {
        res = run_slice("off", "off", false, orig_timeout_ms > 0 ? remaining_ms() : 0);
        if (res != LBool::UNKNOWN) return res;
    }

    return LBool::UNKNOWN;
}

TptpSolveResult TptpDriver::solve_problem(const TptpProblem& problem) {
    TptpSolveResult result;
    try {
        ProblemProfile prof = analyze_problem(problem);
        result.has_conjecture = prof.has_conjecture;
        result.num_formulas = prof.num_formulas;
        result.num_type_decls = prof.num_type_decls;

        TptpTranslator translator(solver_, prof);
        translator.translate_and_assert(problem);

        const bool is_pure_fo = !prof.has_int && !prof.has_real;
        const bool user_override =
            cfg_.respect_user_side_engines ||
            options_.fo_sup_mode() != SideEngineMode::OFF ||
            options_.fmb_mode() != SideEngineMode::OFF ||
            options_.induct_mode() != SideEngineMode::OFF ||
            options_.produce_proofs() ||
            options_.produce_unsat_cores();

        LBool res = LBool::UNKNOWN;
        if (is_pure_fo && prof.has_quant && !user_override) {
            res = run_pure_fo_strategy(prof.num_formulas);
        } else {
            res = solver_.check_sat();
        }

        result.solver_result = res;
        result.szs = lbool_to_szs(res, prof.has_conjecture);
        result.ok = true;
        if (cfg_.print_szs) {
            out_ << "% SZS status " << szs_status_to_string(result.szs) << "\n";
            out_.flush();
        }
    } catch (const std::exception& ex) {
        result.ok = false;
        result.szs = SzsStatus::Error;
        result.error = ex.what();
    }
    return result;
}

TptpSolveResult TptpDriver::solve_file(const std::string& filename) {
    TptpSolveResult result;
    try {
        TptpParser parser(cfg_.parser_opts);
        TptpProblem problem = parser.parse_file(filename);
        return solve_problem(problem);
    } catch (const std::exception& ex) {
        result.ok = false;
        result.szs = SzsStatus::Error;
        result.error = ex.what();
        return result;
    }
}

TptpSolveResult TptpDriver::solve_stream(std::istream& in,
                                         const std::string& source_name,
                                         const std::string& base_dir) {
    TptpSolveResult result;
    try {
        TptpParser parser(cfg_.parser_opts);
        TptpProblem problem = parser.parse_stream(in, source_name, base_dir);
        return solve_problem(problem);
    } catch (const std::exception& ex) {
        result.ok = false;
        result.szs = SzsStatus::Error;
        result.error = ex.what();
        return result;
    }
}

TptpSolveResult TptpDriver::solve_string(std::string_view input,
                                         const std::string& source_name,
                                         const std::string& base_dir) {
    TptpSolveResult result;
    try {
        TptpParser parser(cfg_.parser_opts);
        TptpProblem problem = parser.parse_string(input, source_name, base_dir);
        return solve_problem(problem);
    } catch (const std::exception& ex) {
        result.ok = false;
        result.szs = SzsStatus::Error;
        result.error = ex.what();
        return result;
    }
}

int TptpDriver::run_file(const std::string& filename) {
    TptpSolveResult res = solve_file(filename);
    if (!res.ok) {
        std::cerr << res.error << "\n";
        return 1;
    }
    return 0;
}

int TptpDriver::run_stream(std::istream& in, const std::string& source_name) {
    TptpSolveResult res = solve_stream(in, source_name, "");
    if (!res.ok) {
        std::cerr << res.error << "\n";
        return 1;
    }
    return 0;
}

} // namespace helix::tptp

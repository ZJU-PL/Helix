#include "tptp/tptp_driver.hpp"

#include "fmb/fmb_solver.hpp"
#include "logic/bigint.hpp"
#include "logic/smtlib_constants.hpp"

#include <algorithm>
#include <array>
#include <cctype>
#include <chrono>
#include <iostream>
#include <limits>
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

class TptpGaveUpError : public std::runtime_error {
public:
    using std::runtime_error::runtime_error;
};

enum class TptpSortKind : uint8_t {
    Other = 0, // $i, $o, or user uninterpreted sort
    Int,       // $int
    Rat,       // $rat
    Real,      // $real
};

TptpSortKind sort_kind_from_name(std::string_view name) noexcept {
    if (name == "$int") return TptpSortKind::Int;
    if (name == "$rat") return TptpSortKind::Rat;
    if (name == "$real") return TptpSortKind::Real;
    return TptpSortKind::Other;
}

const char* sort_kind_tag(TptpSortKind k) noexcept {
    switch (k) {
        case TptpSortKind::Int:   return "int";
        case TptpSortKind::Rat:   return "rat";
        case TptpSortKind::Real:  return "real";
        case TptpSortKind::Other: return "other";
    }
    return "other";
}

std::string format_tptp_sort(const Sort* s, TptpSortKind k) {
    if (k == TptpSortKind::Int) return "$int";
    if (k == TptpSortKind::Rat) return "$rat";
    if (k == TptpSortKind::Real) return "$real";
    return s ? s->to_string() : "<null>";
}

struct TypedTerm {
    Term* term = nullptr;
    Sort* sort = nullptr;
    TptpSortKind kind = TptpSortKind::Other;
};

bool is_numeric_kind(TptpSortKind k) noexcept {
    return k == TptpSortKind::Int || k == TptpSortKind::Rat || k == TptpSortKind::Real;
}

bool same_tptp_sort(const TypedTerm& a, const TypedTerm& b) noexcept {
    return a.kind == b.kind && a.sort && b.sort &&
           a.sort->real_sort()->equals_sort(b.sort->real_sort());
}

bool eval_const_rational(const Term* t, Rational& out) {
    if (!t) return false;
    if (t->is_constant()) {
        const auto* c = t->as_const();
        if (c->sort()->real_sort()->is_numeric_sort() && c->rational().is_rational()) {
            out = c->rational();
            return true;
        }
        return false;
    }
    if (t->is_application()) {
        const auto* app = t->as_app();
        const FunctionSymbol* fn = app->function();
        if (!fn->is_intern()) return false;
        if (fn->name() == smtlib::MINUS && app->num_params() == 1) {
            Rational inner;
            if (eval_const_rational(app->param(0), inner)) {
                out = -inner;
                return true;
            }
        } else if (fn->name() == smtlib::MINUS && app->num_params() >= 2) {
            Rational acc;
            if (!eval_const_rational(app->param(0), acc)) return false;
            for (uint32_t i = 1; i < app->num_params(); ++i) {
                Rational v;
                if (!eval_const_rational(app->param(i), v)) return false;
                acc = acc - v;
            }
            out = acc;
            return true;
        } else if (fn->name() == smtlib::PLUS && app->num_params() >= 1) {
            Rational acc = Rational::zero();
            for (uint32_t i = 0; i < app->num_params(); ++i) {
                Rational v;
                if (!eval_const_rational(app->param(i), v)) return false;
                acc = acc + v;
            }
            out = acc;
            return true;
        } else if (fn->name() == smtlib::MUL && app->num_params() >= 1) {
            Rational acc = Rational::one();
            for (uint32_t i = 0; i < app->num_params(); ++i) {
                Rational v;
                if (!eval_const_rational(app->param(i), v)) return false;
                acc = acc * v;
            }
            out = acc;
            return true;
        } else if (fn->name() == smtlib::DIVIDE && app->num_params() == 2) {
            Rational a, b;
            if (eval_const_rational(app->param(0), a) &&
                eval_const_rational(app->param(1), b) && !b.is_zero()) {
                out = a / b;
                return true;
            }
        } else if (fn->name() == smtlib::TO_REAL && app->num_params() == 1) {
            return eval_const_rational(app->param(0), out);
        } else if (fn->name() == smtlib::TO_INT && app->num_params() == 1) {
            Rational inner;
            if (eval_const_rational(app->param(0), inner)) {
                out = inner.floor();
                return true;
            }
        }
    }
    return false;
}

bool is_const_numeric_term(const Term* t) {
    Rational r;
    return eval_const_rational(t, r);
}

bool is_zero_const_term(const Term* t) {
    Rational r;
    return eval_const_rational(t, r) && r.is_zero();
}

bool is_nonzero_const_term(const Term* t) {
    Rational r;
    return eval_const_rational(t, r) && !r.is_zero();
}

struct ProblemProfile {
    bool has_conjecture = false;
    bool has_quant = false;
    bool has_int = false;
    bool has_real = false;
    bool has_nonlinear = false;
    bool has_tff = false;
    bool has_unmodeled_subrole = false;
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
        case TptpTerm::Kind::Let:
            for (const auto& b : t.let_bindings) {
                for (const auto& s : b.type.arg_sorts) note_sort_name(s, prof);
                note_sort_name(b.type.ret_sort, prof);
                if (b.term_def) scan_term_profile(*b.term_def, lang, prof);
                if (b.form_def) scan_formula_profile(*b.form_def, lang, prof);
            }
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
        case TptpFormula::Kind::BoolVar:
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
        case TptpFormula::Kind::Let:
            for (const auto& b : f.let_bindings) {
                for (const auto& s : b.type.arg_sorts) note_sort_name(s, prof);
                note_sort_name(b.type.ret_sort, prof);
                if (b.term_def) scan_term_profile(*b.term_def, lang, prof);
                if (b.form_def) scan_formula_profile(*b.form_def, lang, prof);
            }
            for (const auto& s : f.sub) scan_formula_profile(*s, lang, prof);
            return;
    }
}

ProblemProfile analyze_problem(const TptpProblem& problem) {
    ProblemProfile prof;
    for (const auto& item : problem.items) {
        if (item.lang == TptpLang::TFF) {
            prof.has_tff = true;
        }
        if (!item.subrole.empty()) {
            prof.has_unmodeled_subrole = true;
        }
        if (item.role == TptpRole::Type) {
            ++prof.num_type_decls;
            if (!item.type_decl) continue;
            const auto& td = *item.type_decl;
            if (td.type.has_higher_order_type) {
                throw TptpGaveUpError("Higher-order / higher-rank TFF types are not supported");
            }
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
    for (const auto& b : t.let_bindings) {
        if (b.term_def) collect_cnf_term_vars(*b.term_def, out_order, seen);
        if (b.form_def) collect_cnf_free_vars(*b.form_def, out_order, seen);
    }
    for (const auto& a : t.args) {
        collect_cnf_term_vars(*a, out_order, seen);
    }
}

void collect_cnf_free_vars(const TptpFormula& f,
                           std::vector<std::string>& out_order,
                           std::unordered_set<std::string>& seen) {
    if (f.kind == TptpFormula::Kind::BoolVar) {
        if (seen.insert(f.pred_name).second) out_order.push_back(f.pred_name);
        return;
    }
    for (const auto& b : f.let_bindings) {
        if (b.term_def) collect_cnf_term_vars(*b.term_def, out_order, seen);
        if (b.form_def) collect_cnf_free_vars(*b.form_def, out_order, seen);
    }
    for (const auto& a : f.term_args) {
        collect_cnf_term_vars(*a, out_order, seen);
    }
    for (const auto& s : f.sub) {
        collect_cnf_free_vars(*s, out_order, seen);
    }
}

// ---- TPTP Formatting Helpers ----

bool is_tptp_lower_word(std::string_view s) noexcept {
    if (s.empty()) return false;
    if (s[0] < 'a' || s[0] > 'z') return false;
    for (unsigned char c : s) {
        if (!std::isalnum(c) && c != '_') return false;
    }
    return true;
}

bool is_tptp_unsigned_int(std::string_view s) noexcept {
    if (s.empty()) return false;
    for (unsigned char c : s) {
        if (c < '0' || c > '9') return false;
    }
    return true;
}

std::string format_tptp_atom(std::string_view raw) {
    if (is_tptp_lower_word(raw)) {
        return std::string(raw);
    }
    std::string out;
    out.reserve(raw.size() + 2);
    out.push_back('\'');
    for (char c : raw) {
        if (c == '\'' || c == '\\') out.push_back('\\');
        out.push_back(c);
    }
    out.push_back('\'');
    return out;
}

std::string format_tptp_sort_name(std::string_view raw) {
    if (!raw.empty() && raw[0] == '$') {
        return std::string(raw);
    }
    return format_tptp_atom(raw);
}

std::string format_tptp_formula_name(std::string_view raw) {
    if (is_tptp_lower_word(raw) || is_tptp_unsigned_int(raw)) {
        return std::string(raw);
    }
    return format_tptp_atom(raw);
}

std::string format_szs_source_name(std::string_view raw) {
    if (raw.empty()) return "unknown";
    std::string out;
    out.reserve(raw.size());
    for (char c : raw) {
        if (c == '\n' || c == '\r') out.push_back(' ');
        else out.push_back(c);
    }
    return out;
}

// ---- TF1 Polymorphism Monomorphization ----

bool is_builtin_tptp_sort(std::string_view s) noexcept {
    return s == "$i" || s == "$o" || s == "$int" || s == "$real" || s == "$rat";
}

uint32_t type_node_depth(const TptpTypeNode& n) noexcept {
    if (n.args.empty()) return 0;
    uint32_t best = 0;
    for (const auto& a : n.args) {
        best = std::max(best, type_node_depth(a));
    }
    return best + 1;
}

std::string canonical_type_key(const TptpTypeNode& n) {
    if (n.kind == TptpTypeNode::Kind::Var) {
        return "?" + n.name;
    }
    if (n.args.empty()) {
        return n.name;
    }
    std::string out = n.name;
    out.push_back('(');
    for (size_t i = 0; i < n.args.size(); ++i) {
        if (i > 0) out.push_back(',');
        out += canonical_type_key(n.args[i]);
    }
    out.push_back(')');
    return out;
}

std::string mangle_type_for_ident(const TptpTypeNode& n) {
    std::string base = sanitize_ident(n.name);
    if (!base.empty() && base[0] == '_' && !n.name.empty() && n.name[0] == '$') {
        base.erase(0, 1);
    }
    if (n.args.empty()) return base;
    std::string out = base;
    for (const auto& a : n.args) {
        out += "__";
        out += mangle_type_for_ident(a);
    }
    return out;
}

using TypeSubst = std::unordered_map<std::string, TptpTypeNode>;

TptpTypeNode subst_type_node(const TptpTypeNode& n, const TypeSubst& sub) {
    if (n.kind == TptpTypeNode::Kind::Var) {
        if (auto it = sub.find(n.name); it != sub.end()) {
            return it->second;
        }
        return n;
    }
    TptpTypeNode out;
    out.kind = n.kind;
    out.name = n.name;
    out.line = n.line;
    out.args.reserve(n.args.size());
    for (const auto& a : n.args) {
        out.args.push_back(subst_type_node(a, sub));
    }
    return out;
}

bool match_type_node(const TptpTypeNode& pat,
                     const TptpTypeNode& ground,
                     TypeSubst& bind) {
    if (pat.kind == TptpTypeNode::Kind::Var) {
        auto it = bind.find(pat.name);
        if (it != bind.end()) {
            return it->second == ground;
        }
        bind.emplace(pat.name, ground);
        return true;
    }
    if (pat.kind != TptpTypeNode::Kind::Atomic || ground.kind != TptpTypeNode::Kind::Atomic) {
        return false;
    }
    if (pat.name != ground.name || pat.args.size() != ground.args.size()) {
        return false;
    }
    for (size_t i = 0; i < pat.args.size(); ++i) {
        if (!match_type_node(pat.args[i], ground.args[i], bind)) return false;
    }
    return true;
}

void collect_type_vars_in_node(const TptpTypeNode& n, std::unordered_set<std::string>& out) {
    if (n.kind == TptpTypeNode::Kind::Var) {
        out.insert(n.name);
        return;
    }
    for (const auto& a : n.args) collect_type_vars_in_node(a, out);
}

bool formula_has_tf1_syntax(const TptpFormula& f, bool& out_has_arrow);

bool term_has_tf1_syntax(const TptpTerm& t, bool& out_has_arrow) {
    bool found = false;
    if (t.kind == TptpTerm::Kind::Ite && t.ite_cond) {
        if (formula_has_tf1_syntax(*t.ite_cond, out_has_arrow)) found = true;
        if (out_has_arrow) return true;
    }
    for (const auto& b : t.let_bindings) {
        if (b.type.has_higher_order_type || b.type.ret_type.contains_arrow()) {
            out_has_arrow = true;
            return true;
        }
        if (!b.type.ret_type.name.empty() && !b.type.ret_type.is_simple_atomic()) found = true;
        if (b.term_def && term_has_tf1_syntax(*b.term_def, out_has_arrow)) found = true;
        if (out_has_arrow) return true;
        if (b.form_def && formula_has_tf1_syntax(*b.form_def, out_has_arrow)) found = true;
        if (out_has_arrow) return true;
    }
    for (const auto& a : t.args) {
        if (term_has_tf1_syntax(*a, out_has_arrow)) found = true;
        if (out_has_arrow) return true;
    }
    return found;
}

bool formula_has_tf1_syntax(const TptpFormula& f, bool& out_has_arrow) {
    bool found = false;
    for (const auto& bv : f.bound_vars) {
        if (bv.type_node.contains_arrow()) {
            out_has_arrow = true;
            return true;
        }
        if (bv.is_type_var ||
            (!bv.type_node.name.empty() && !bv.type_node.is_simple_atomic())) {
            found = true;
        }
    }
    for (const auto& b : f.let_bindings) {
        if (b.type.has_higher_order_type || b.type.ret_type.contains_arrow()) {
            out_has_arrow = true;
            return true;
        }
        if (!b.type.ret_type.name.empty() && !b.type.ret_type.is_simple_atomic()) found = true;
        if (b.term_def && term_has_tf1_syntax(*b.term_def, out_has_arrow)) found = true;
        if (out_has_arrow) return true;
        if (b.form_def && formula_has_tf1_syntax(*b.form_def, out_has_arrow)) found = true;
        if (out_has_arrow) return true;
    }
    for (const auto& a : f.term_args) {
        if (term_has_tf1_syntax(*a, out_has_arrow)) found = true;
        if (out_has_arrow) return true;
    }
    for (const auto& s : f.sub) {
        if (formula_has_tf1_syntax(*s, out_has_arrow)) found = true;
        if (out_has_arrow) return true;
    }
    return found;
}

bool problem_uses_tf1(const TptpProblem& problem) {
    bool uses = false;
    bool has_arrow = false;
    for (const auto& item : problem.items) {
        if (item.role == TptpRole::Type && item.type_decl) {
            const auto& ty = item.type_decl->type;
            if (ty.has_higher_order_type) {
                throw TptpGaveUpError("Higher-order / higher-rank TFF types are not supported");
            }
            if (ty.is_tType && ty.type_ctor_arity > 0) uses = true;
            if (!ty.type_params.empty()) uses = true;
            for (const auto& a : ty.arg_types) {
                if (a.contains_arrow()) {
                    throw TptpGaveUpError("Higher-order argument type is not supported");
                }
                if (!a.is_simple_atomic()) uses = true;
            }
            if (ty.ret_type.contains_arrow()) {
                throw TptpGaveUpError("Higher-order return type is not supported");
            }
            if (!ty.is_tType && !ty.ret_type.name.empty() && !ty.ret_type.is_simple_atomic()) {
                uses = true;
            }
        } else if (item.formula) {
            if (formula_has_tf1_syntax(*item.formula, has_arrow)) uses = true;
            if (has_arrow) {
                throw TptpGaveUpError("Higher-order type annotation in quantifier is not supported");
            }
        }
    }
    return uses;
}

bool formula_contains_type_quant(const TptpFormula& f);

bool term_contains_type_quant(const TptpTerm& t) {
    if (t.kind == TptpTerm::Kind::Ite && t.ite_cond && formula_contains_type_quant(*t.ite_cond)) {
        return true;
    }
    for (const auto& b : t.let_bindings) {
        if (b.term_def && term_contains_type_quant(*b.term_def)) return true;
        if (b.form_def && formula_contains_type_quant(*b.form_def)) return true;
    }
    for (const auto& a : t.args) {
        if (term_contains_type_quant(*a)) return true;
    }
    return false;
}

bool formula_contains_type_quant(const TptpFormula& f) {
    for (const auto& bv : f.bound_vars) {
        if (bv.is_type_var) return true;
    }
    for (const auto& b : f.let_bindings) {
        if (b.term_def && term_contains_type_quant(*b.term_def)) return true;
        if (b.form_def && formula_contains_type_quant(*b.form_def)) return true;
    }
    for (const auto& a : f.term_args) {
        if (term_contains_type_quant(*a)) return true;
    }
    for (const auto& s : f.sub) {
        if (formula_contains_type_quant(*s)) return true;
    }
    return false;
}

enum class Polarity : uint8_t { Pos = 0, Neg, Bipolar };

Polarity flip_polarity(Polarity p) noexcept {
    if (p == Polarity::Pos) return Polarity::Neg;
    if (p == Polarity::Neg) return Polarity::Pos;
    return Polarity::Bipolar;
}

struct PolyCallTemplate {
    std::string sym;
    std::vector<TptpTypeNode> type_args;
    std::unordered_set<std::string> vars;
};

struct MonoSymInstKey {
    std::string sym;
    std::vector<std::string> arg_keys;

    bool operator==(const MonoSymInstKey& o) const noexcept {
        return sym == o.sym && arg_keys == o.arg_keys;
    }
};

struct MonoSymInstKeyHash {
    size_t operator()(const MonoSymInstKey& k) const noexcept {
        size_t h = std::hash<std::string>{}(k.sym);
        for (const auto& a : k.arg_keys) {
            h ^= std::hash<std::string>{}(a) + 0x9e3779b9u + (h << 6) + (h >> 2);
        }
        return h;
    }
};

struct Tf1MonoResult {
    TptpProblem mono_problem;
    bool poly_approximated = false;
};

class Tf1Monomorphizer {
public:
    static constexpr uint32_t kDefaultMaxDepth = 4;
    static constexpr uint32_t kHardMaxDepth = 6;
    static constexpr size_t kMaxGroundSorts = 64;
    static constexpr size_t kMaxMonoSyms = 256;
    static constexpr size_t kMaxInstFormulas = 512;
    static constexpr size_t kMaxInstPerFormula = 48;
    static constexpr uint32_t kMaxRounds = 4;

    Tf1MonoResult run(const TptpProblem& problem) {
        // Pass 1: collect type constructors & symbol declarations.
        for (const auto& item : problem.items) {
            if (item.role != TptpRole::Type || !item.type_decl) continue;
            const auto& td = *item.type_decl;
            if (td.type.has_higher_order_type) {
                throw TptpGaveUpError("Higher-order / higher-rank TFF types are not supported");
            }
            if (td.type.is_tType) {
                if (is_builtin_tptp_sort(td.symbol_name) || td.symbol_name == "$tType") {
                    throw TptpTranslationError("Cannot redeclare built-in sort '" + td.symbol_name + "'");
                }
                auto it = type_ctors_.find(td.symbol_name);
                if (it != type_ctors_.end()) {
                    if (it->second != td.type.type_ctor_arity) {
                        throw TptpTranslationError("Conflicting type constructor arity for '" +
                                                   td.symbol_name + "'");
                    }
                } else {
                    type_ctors_.emplace(td.symbol_name, td.type.type_ctor_arity);
                    type_ctor_order_.push_back(td.symbol_name);
                    if (!item.subrole.empty()) {
                        type_ctor_subroles_[td.symbol_name] = item.subrole;
                    }
                    used_mono_sort_names_.insert(td.symbol_name);
                }
            }
        }

        for (const auto& item : problem.items) {
            if (item.role != TptpRole::Type || !item.type_decl) continue;
            const auto& td = *item.type_decl;
            if (td.type.is_tType) continue;

            std::unordered_set<std::string> tparam_set;
            for (const auto& tp : td.type.type_params) {
                if (!tparam_set.insert(tp).second) {
                    throw TptpTranslationError("Duplicate type parameter '" + tp + "' in declaration of '" +
                                               td.symbol_name + "'");
                }
            }
            for (const auto& a : td.type.arg_types) {
                validate_type_node(a, tparam_set, td.line);
            }
            validate_type_node(td.type.ret_type, tparam_set, td.line);

            auto it = sym_decls_.find(td.symbol_name);
            if (it != sym_decls_.end()) {
                if (it->second.type_params != td.type.type_params ||
                    it->second.arg_types != td.type.arg_types ||
                    it->second.ret_type != td.type.ret_type) {
                    throw TptpTranslationError("Conflicting type declarations for symbol '" +
                                               td.symbol_name + "'");
                }
            } else {
                sym_decls_.emplace(td.symbol_name, td.type);
                sym_decl_order_.push_back(td.symbol_name);
                if (!item.subrole.empty()) {
                    sym_decl_subroles_[td.symbol_name] = item.subrole;
                }
                used_mono_sym_names_.insert(td.symbol_name);
            }
        }

        // Pass 2: clone, validate, and pre-Skolemize existential $tType quantifiers
        // (including universal $tType conjectures, which are existential after negation).
        struct PreItem {
            TptpLang lang = TptpLang::TFF;
            std::string name;
            TptpRole role = TptpRole::Axiom;
            std::string subrole;
            uint32_t line = 0;
            std::unique_ptr<TptpFormula> formula;
        };

        std::vector<PreItem> pre_items;
        pre_items.reserve(problem.items.size());
        for (const auto& item : problem.items) {
            if (item.role == TptpRole::Type || !item.formula) continue;
            PreItem pi;
            pi.lang = item.lang;
            pi.name = item.name;
            pi.role = item.role;
            pi.subrole = item.subrole;
            pi.line = item.line;
            Polarity root_pol = (item.role == TptpRole::Conjecture) ? Polarity::Neg : Polarity::Pos;
            std::unordered_set<std::string> empty_tv;
            TypeSubst empty_sub;
            pi.formula = preprocess_and_skolemize(*item.formula, root_pol, 0, empty_tv, empty_sub);
            pre_items.push_back(std::move(pi));
        }

        // Pass 3: seed concrete ground types & demanded polymorphic symbol calls
        // from monomorphic declarations and monomorphic formulas (including Skolemized conjectures).
        for (const auto& ctor_name : type_ctor_order_) {
            if (type_ctors_[ctor_name] == 0) {
                TptpTypeNode n;
                n.kind = TptpTypeNode::Kind::Atomic;
                n.name = ctor_name;
                register_seed_ground_type(n);
            }
        }
        for (const auto& sk : skolem_sorts_) {
            TptpTypeNode n;
            n.kind = TptpTypeNode::Kind::Atomic;
            n.name = sk;
            register_seed_ground_type(n);
        }
        for (const auto& sname : sym_decl_order_) {
            const auto& decl = sym_decls_[sname];
            if (!decl.type_params.empty()) continue;
            for (const auto& a : decl.arg_types) register_seed_ground_type(a);
            register_seed_ground_type(decl.ret_type);
        }

        struct PolyFormulaEntry {
            size_t item_idx = 0;
            bool is_conjecture = false;
            std::vector<std::string> outer_tparams;
            const TptpFormula* body = nullptr; // pointer inside pre_items[item_idx].formula
            std::vector<TptpTypedVar> remaining_outer_val_vars;
            TptpFormula::Kind outer_quant_kind = TptpFormula::Kind::Forall;
            std::vector<PolyCallTemplate> full_templates;
            std::vector<PolyCallTemplate> partial_templates;
            std::unordered_set<std::string> inst_keys;
            std::vector<TypeSubst> accepted_insts;
        };

        std::vector<size_t> mono_item_indices;
        std::vector<PolyFormulaEntry> poly_entries;

        for (size_t idx = 0; idx < pre_items.size(); ++idx) {
            const PreItem& pi = pre_items[idx];
            if (!formula_contains_type_quant(*pi.formula)) {
                mono_item_indices.push_back(idx);
                TypeSubst empty_sub;
                scan_ground_formula(*pi.formula, empty_sub, /*is_seed=*/true, /*out_frontier=*/&frontier_syms_);
                continue;
            }

            poly_approximated_ = true;
            PolyFormulaEntry entry;
            entry.item_idx = idx;
            entry.is_conjecture = (pi.role == TptpRole::Conjecture);
            entry.outer_quant_kind = entry.is_conjecture ? TptpFormula::Kind::Exists
                                                         : TptpFormula::Kind::Forall;

            // Peel leading universal $tType quantifiers (or existential for Conjecture).
            const TptpFormula* cur = pi.formula.get();
            while (cur && cur->kind == entry.outer_quant_kind) {
                bool has_tv = false;
                for (const auto& bv : cur->bound_vars) {
                    if (bv.is_type_var) {
                        has_tv = true;
                        break;
                    }
                }
                if (!has_tv) break;
                bool has_val = false;
                for (const auto& bv : cur->bound_vars) {
                    if (bv.is_type_var) {
                        if (std::find(entry.outer_tparams.begin(), entry.outer_tparams.end(), bv.name) ==
                            entry.outer_tparams.end()) {
                            entry.outer_tparams.push_back(bv.name);
                        }
                    } else {
                        has_val = true;
                        entry.remaining_outer_val_vars.push_back(bv);
                    }
                }
                cur = cur->sub[0].get();
                if (has_val) break; // Stop peeling once value vars are bound.
            }
            entry.body = cur;

            if (entry.outer_tparams.empty()) {
                // Only nested $tType quantifiers inside the formula; lower directly during Pass 5.
                mono_item_indices.push_back(idx);
                // Still collect any ground types/symbols outside the nested quantifier.
                TypeSubst empty_sub;
                scan_ground_formula(*pi.formula, empty_sub, /*is_seed=*/true, &frontier_syms_);
                continue;
            }

            std::unordered_set<std::string> tp_set(entry.outer_tparams.begin(), entry.outer_tparams.end());
            std::vector<PolyCallTemplate> all_tmpls;
            collect_poly_templates(*entry.body, tp_set, all_tmpls);
            // Deduplicate templates by canonical key.
            std::unordered_set<std::string> seen_tmpl;
            for (auto& tmpl : all_tmpls) {
                std::string tk = tmpl.sym;
                for (const auto& ta : tmpl.type_args) {
                    tk.push_back('|');
                    tk += canonical_type_key(ta);
                }
                if (!seen_tmpl.insert(tk).second) continue;
                if (tmpl.vars.size() == entry.outer_tparams.size()) {
                    entry.full_templates.push_back(std::move(tmpl));
                } else if (!tmpl.vars.empty()) {
                    entry.partial_templates.push_back(std::move(tmpl));
                }
            }
            poly_entries.push_back(std::move(entry));
        }

        // Always have at least one witness ground type ($i) if no concrete types appeared.
        if (ground_types_.empty()) {
            TptpTypeNode i_node;
            i_node.kind = TptpTypeNode::Kind::Atomic;
            i_node.name = "$i";
            register_seed_ground_type(i_node);
        }

        max_allowed_depth_ = std::clamp(std::max(kDefaultMaxDepth, max_seed_depth_),
                                        kDefaultMaxDepth, kHardMaxDepth);

        auto try_accept_inst = [&](PolyFormulaEntry& entry,
                                   const TypeSubst& sub,
                                   std::vector<MonoSymInstKey>& out_next_frontier) -> bool {
            if (total_inst_formulas_ >= kMaxInstFormulas ||
                entry.accepted_insts.size() >= kMaxInstPerFormula) {
                caps_hit_ = true;
                return false;
            }
            std::string ikey;
            for (const auto& tp : entry.outer_tparams) {
                auto it = sub.find(tp);
                if (it == sub.end()) return false;
                if (type_node_depth(it->second) > max_allowed_depth_) {
                    caps_hit_ = true;
                    return false;
                }
                ikey += canonical_type_key(it->second);
                ikey.push_back(';');
            }
            if (!entry.inst_keys.insert(ikey).second) {
                return false;
            }

            // Check that instantiating this formula won't create overly deep types or exceed caps.
            uint32_t max_d = 0;
            if (!check_inst_depths(*entry.body, sub, max_d) || max_d > max_allowed_depth_) {
                for (const auto& bv : entry.remaining_outer_val_vars) {
                    if (!bv.type_node.name.empty()) {
                        TptpTypeNode st = subst_type_node(bv.type_node, sub);
                        max_d = std::max(max_d, type_node_depth(st));
                    }
                }
                if (max_d > max_allowed_depth_) {
                    caps_hit_ = true;
                    return false;
                }
            }
            for (const auto& bv : entry.remaining_outer_val_vars) {
                if (!bv.type_node.name.empty()) {
                    TptpTypeNode st = subst_type_node(bv.type_node, sub);
                    if (type_node_depth(st) > max_allowed_depth_) {
                        caps_hit_ = true;
                        return false;
                    }
                }
            }

            // Record newly produced ground types & demanded symbol calls.
            for (const auto& bv : entry.remaining_outer_val_vars) {
                if (!bv.type_node.name.empty()) {
                    TptpTypeNode st = subst_type_node(bv.type_node, sub);
                    if (!register_ground_type(st)) {
                        caps_hit_ = true;
                        return false;
                    }
                }
            }
            if (!scan_ground_formula(*entry.body, sub, /*is_seed=*/false, &out_next_frontier)) {
                caps_hit_ = true;
                return false;
            }

            entry.accepted_insts.push_back(sub);
            ++total_inst_formulas_;
            return true;
        };

        auto run_demand_waves = [&](uint32_t max_rounds) {
            for (uint32_t round = 0; round < max_rounds && !frontier_syms_.empty(); ++round) {
                // Index frontier by symbol name for fast matching.
                std::unordered_map<std::string, std::vector<const std::vector<TptpTypeNode>*>> by_sym;
                for (const auto& key : frontier_syms_) {
                    auto it = mono_sym_nodes_.find(key);
                    if (it != mono_sym_nodes_.end()) {
                        by_sym[key.sym].push_back(&it->second);
                    }
                }

                std::vector<MonoSymInstKey> next_frontier;
                for (auto& entry : poly_entries) {
                    if (entry.accepted_insts.size() >= kMaxInstPerFormula ||
                        total_inst_formulas_ >= kMaxInstFormulas) {
                        continue;
                    }

                    // 1. Exact full-template matching.
                    for (const auto& tmpl : entry.full_templates) {
                        auto sit = by_sym.find(tmpl.sym);
                        if (sit == by_sym.end()) continue;
                        for (const auto* gargs : sit->second) {
                            if (gargs->size() != tmpl.type_args.size()) continue;
                            TypeSubst bind;
                            bool ok = true;
                            for (size_t i = 0; i < tmpl.type_args.size(); ++i) {
                                if (!match_type_node(tmpl.type_args[i], (*gargs)[i], bind)) {
                                    ok = false;
                                    break;
                                }
                            }
                            if (ok) {
                                try_accept_inst(entry, bind, next_frontier);
                            }
                        }
                    }

                    // 2. Partial-template matching when an axiom has no full triggers
                    // (e.g., 2 type vars appearing in separate polymorphic calls).
                    if (entry.full_templates.empty() && !entry.partial_templates.empty() &&
                        entry.outer_tparams.size() <= 3) {
                        std::vector<TypeSubst> partials;
                        partials.reserve(24);
                        for (const auto& tmpl : entry.partial_templates) {
                            auto sit = by_sym.find(tmpl.sym);
                            if (sit == by_sym.end()) continue;
                            for (const auto* gargs : sit->second) {
                                if (gargs->size() != tmpl.type_args.size()) continue;
                                TypeSubst bind;
                                bool ok = true;
                                for (size_t i = 0; i < tmpl.type_args.size(); ++i) {
                                    if (!match_type_node(tmpl.type_args[i], (*gargs)[i], bind)) {
                                        ok = false;
                                        break;
                                    }
                                }
                                if (ok && partials.size() < 24) {
                                    partials.push_back(std::move(bind));
                                }
                            }
                        }
                        // Combine compatible pairs of partials, or fill remaining 1 var from base types.
                        for (size_t i = 0; i < partials.size(); ++i) {
                            if (partials[i].size() == entry.outer_tparams.size()) {
                                try_accept_inst(entry, partials[i], next_frontier);
                                continue;
                            }
                            bool combined_any = false;
                            for (size_t j = i + 1; j < partials.size(); ++j) {
                                TypeSubst merged = partials[i];
                                bool compat = true;
                                for (const auto& [k, v] : partials[j]) {
                                    auto mit = merged.find(k);
                                    if (mit != merged.end() && mit->second != v) {
                                        compat = false;
                                        break;
                                    }
                                    merged[k] = v;
                                }
                                if (compat && merged.size() == entry.outer_tparams.size()) {
                                    combined_any = true;
                                    try_accept_inst(entry, merged, next_frontier);
                                }
                            }
                            if (!combined_any &&
                                partials[i].size() + 1 == entry.outer_tparams.size()) {
                                std::string missing;
                                for (const auto& tp : entry.outer_tparams) {
                                    if (partials[i].find(tp) == partials[i].end()) {
                                        missing = tp;
                                        break;
                                    }
                                }
                                size_t filled = 0;
                                for (const auto& gt : ground_types_) {
                                    if (type_node_depth(gt) > 1) continue;
                                    TypeSubst comp = partials[i];
                                    comp[missing] = gt;
                                    try_accept_inst(entry, comp, next_frontier);
                                    if (++filled >= 8) break;
                                }
                            }
                        }
                    }
                }
                frontier_syms_ = std::move(next_frontier);
            }
        };

        // Pass 4A: demand-driven BFS fixpoint.
        run_demand_waves(kMaxRounds);

        // Pass 4B: coverage for untriggered polymorphic axioms (e.g., pure equality axioms
        // `![A: $tType, X: A, Y: A]: X = Y` or axioms whose symbols had no monomorphic seed).
        std::vector<TptpTypeNode> base_types;
        for (const auto& gt : ground_types_) {
            if (type_node_depth(gt) <= 1) base_types.push_back(gt);
        }
        if (base_types.empty() && !ground_types_.empty()) {
            base_types.push_back(ground_types_[0]);
        }

        std::vector<MonoSymInstKey> phase3_frontier;
        for (auto& entry : poly_entries) {
            if (!entry.accepted_insts.empty()) continue;
            const size_t m = entry.outer_tparams.size();
            if (m == 0 || m > 3) continue;
            const size_t per_ax_limit = (m == 1) ? 16 : (m == 2 ? 16 : 8);
            std::vector<size_t> idx_tuple(m, 0);
            const size_t n_base = std::min<size_t>(base_types.size(), m == 1 ? 16 : (m == 2 ? 4 : 2));
            if (n_base == 0) continue;
            size_t generated = 0;
            while (generated < per_ax_limit) {
                TypeSubst sub;
                for (size_t k = 0; k < m; ++k) {
                    sub[entry.outer_tparams[k]] = base_types[idx_tuple[k]];
                }
                try_accept_inst(entry, sub, phase3_frontier);
                ++generated;
                size_t pos = m;
                bool done = true;
                while (pos > 0) {
                    --pos;
                    if (++idx_tuple[pos] < n_base) {
                        done = false;
                        break;
                    }
                    idx_tuple[pos] = 0;
                }
                if (done) break;
            }
        }
        if (!phase3_frontier.empty()) {
            frontier_syms_ = std::move(phase3_frontier);
            run_demand_waves(2);
        }

        // Pass 5: emit strictly monomorphic TF0 TptpProblem.
        Tf1MonoResult res;
        res.mono_problem.source_name = problem.source_name;
        res.poly_approximated = poly_approximated_ || caps_hit_;

        // First collect all lowered formula items so any lazily-referenced ground sorts/symbols
        // are registered before we prepend all type declarations.
        std::vector<TptpAnnotatedFormula> lowered_formulas;
        lowered_formulas.reserve(mono_item_indices.size() + total_inst_formulas_);

        // 5A. Lower monomorphic (and nested-only) formula items.
        for (size_t idx : mono_item_indices) {
            const PreItem& pi = pre_items[idx];
            Polarity root_pol = (pi.role == TptpRole::Conjecture) ? Polarity::Neg : Polarity::Pos;
            TypeSubst empty_sub;
            TptpAnnotatedFormula item;
            item.lang = pi.lang;
            item.name = pi.name;
            item.role = pi.role;
            item.subrole = pi.subrole;
            item.line = pi.line;
            item.formula = lower_formula(*pi.formula, empty_sub, root_pol);
            lowered_formulas.push_back(std::move(item));
        }

        // 5B. Lower instantiated polymorphic formulas.
        uint64_t inst_uid = 0;
        for (const auto& entry : poly_entries) {
            const PreItem& pi = pre_items[entry.item_idx];
            if (entry.accepted_insts.empty()) continue;

            auto build_inst_formula = [&](const TypeSubst& sub, Polarity pol) -> std::unique_ptr<TptpFormula> {
                auto inner = lower_formula(*entry.body, sub, pol);
                if (entry.remaining_outer_val_vars.empty()) {
                    return inner;
                }
                auto q = std::make_unique<TptpFormula>();
                q->kind = entry.outer_quant_kind;
                q->line = pi.line;
                q->bound_vars.reserve(entry.remaining_outer_val_vars.size());
                for (const auto& bv : entry.remaining_outer_val_vars) {
                    TptpTypedVar lbv;
                    lbv.name = bv.name;
                    lbv.line = bv.line;
                    if (bv.type_node.name.empty()) {
                        lbv.sort_name = "$i";
                    } else {
                        TptpTypeNode gt = subst_type_node(bv.type_node, sub);
                        lbv.sort_name = ensure_mono_sort_name(gt);
                    }
                    q->bound_vars.push_back(std::move(lbv));
                }
                q->sub.push_back(std::move(inner));
                return q;
            };

            if (entry.is_conjecture) {
                // Neg polarity Exists $tType: combine instances with OR (single conjecture)
                // so ~(inst_1 | ... | inst_k) = ~inst_1 & ... & ~inst_k!
                std::unique_ptr<TptpFormula> combined;
                if (entry.accepted_insts.size() == 1) {
                    combined = build_inst_formula(entry.accepted_insts[0], Polarity::Neg);
                } else {
                    combined = std::make_unique<TptpFormula>();
                    combined->kind = TptpFormula::Kind::Or;
                    combined->line = pi.line;
                    combined->sub.reserve(entry.accepted_insts.size());
                    for (const auto& sub : entry.accepted_insts) {
                        combined->sub.push_back(build_inst_formula(sub, Polarity::Neg));
                    }
                }
                TptpAnnotatedFormula item;
                item.lang = pi.lang;
                item.name = pi.name;
                item.role = TptpRole::Conjecture;
                item.subrole = pi.subrole;
                item.line = pi.line;
                item.formula = std::move(combined);
                lowered_formulas.push_back(std::move(item));
            } else {
                for (const auto& sub : entry.accepted_insts) {
                    TptpAnnotatedFormula item;
                    item.lang = pi.lang;
                    item.name = pi.name + "_m" + std::to_string(inst_uid++);
                    item.role = pi.role;
                    item.subrole = pi.subrole;
                    item.line = pi.line;
                    item.formula = build_inst_formula(sub, Polarity::Pos);
                    lowered_formulas.push_back(std::move(item));
                }
            }
        }

        // Also register all monomorphic symbol declarations from the input problem.
        for (const auto& sname : sym_decl_order_) {
            const auto& decl = sym_decls_[sname];
            if (!decl.type_params.empty()) continue;
            for (const auto& a : decl.arg_types) (void)ensure_mono_sort_name(a);
            (void)ensure_mono_sort_name(decl.ret_type);
        }

        // Prepend all monomorphic sort declarations.
        uint64_t decl_uid = 0;
        auto add_sort_decl = [&](const std::string& sname, const std::string& subrole) {
            TptpAnnotatedFormula item;
            item.lang = TptpLang::TFF;
            item.name = "tptp_msort_" + std::to_string(decl_uid++);
            item.role = TptpRole::Type;
            item.subrole = subrole;
            auto td = std::make_unique<TptpTypeDecl>();
            td->formula_name = item.name;
            td->symbol_name = sname;
            td->type.is_tType = true;
            td->type.ret_sort = "$tType";
            item.type_decl = std::move(td);
            res.mono_problem.items.push_back(std::move(item));
        };

        for (const auto& cname : type_ctor_order_) {
            if (type_ctors_[cname] == 0) {
                std::string sr = type_ctor_subroles_.count(cname) ? type_ctor_subroles_[cname] : "";
                add_sort_decl(cname, sr);
            }
        }
        for (const auto& sk : skolem_sorts_) {
            add_sort_decl(sk, "");
        }
        for (const auto& ms : emitted_compound_sorts_) {
            add_sort_decl(ms, "");
        }

        // Prepend monomorphic symbol declarations.
        auto add_fun_decl = [&](const std::string& sname,
                                const std::vector<std::string>& args,
                                const std::string& ret,
                                const std::string& subrole) {
            TptpAnnotatedFormula item;
            item.lang = TptpLang::TFF;
            item.name = "tptp_msym_" + std::to_string(decl_uid++);
            item.role = TptpRole::Type;
            item.subrole = subrole;
            auto td = std::make_unique<TptpTypeDecl>();
            td->formula_name = item.name;
            td->symbol_name = sname;
            td->type.is_tType = false;
            td->type.arg_sorts = args;
            td->type.ret_sort = ret;
            item.type_decl = std::move(td);
            res.mono_problem.items.push_back(std::move(item));
        };

        for (const auto& sname : sym_decl_order_) {
            const auto& decl = sym_decls_[sname];
            if (!decl.type_params.empty()) continue;
            std::vector<std::string> margs;
            margs.reserve(decl.arg_types.size());
            for (const auto& a : decl.arg_types) margs.push_back(ensure_mono_sort_name(a));
            std::string mret = ensure_mono_sort_name(decl.ret_type);
            std::string sr = sym_decl_subroles_.count(sname) ? sym_decl_subroles_[sname] : "";
            add_fun_decl(sname, margs, mret, sr);
        }
        for (const auto& ms_decl : emitted_mono_sym_decls_) {
            add_fun_decl(ms_decl.mono_name, ms_decl.arg_sorts, ms_decl.ret_sort, "");
        }

        // Append all lowered formulas.
        for (auto& lf : lowered_formulas) {
            res.mono_problem.items.push_back(std::move(lf));
        }

        res.poly_approximated = poly_approximated_ || caps_hit_;
        return res;
    }

private:
    struct EmittedMonoSym {
        std::string mono_name;
        std::vector<std::string> arg_sorts;
        std::string ret_sort;
    };

    void validate_type_node(const TptpTypeNode& n,
                            const std::unordered_set<std::string>& allowed_tvars,
                            uint32_t line) const {
        if (n.kind == TptpTypeNode::Kind::Arrow) {
            throw TptpGaveUpError("Higher-order arrow type is not supported");
        }
        if (n.kind == TptpTypeNode::Kind::Var) {
            if (allowed_tvars.find(n.name) == allowed_tvars.end()) {
                throw TptpTranslationError("Unbound type variable '" + n.name + "' at line " +
                                           std::to_string(line));
            }
            return;
        }
        if (n.name == "$tType") {
            throw TptpTranslationError("Unexpected '$tType' in sort position at line " +
                                       std::to_string(line));
        }
        if (is_builtin_tptp_sort(n.name)) {
            if (!n.args.empty()) {
                throw TptpTranslationError("Built-in sort '" + n.name + "' takes 0 type arguments at line " +
                                           std::to_string(line));
            }
            return;
        }
        auto it = type_ctors_.find(n.name);
        if (it == type_ctors_.end()) {
            throw TptpTranslationError("Undeclared sort/type constructor '" + n.name + "' at line " +
                                       std::to_string(line));
        }
        if (n.args.size() != it->second) {
            throw TptpTranslationError("Type constructor '" + n.name + "' expects " +
                                       std::to_string(it->second) + " type argument(s), got " +
                                       std::to_string(n.args.size()) + " at line " + std::to_string(line));
        }
        for (const auto& a : n.args) {
            validate_type_node(a, allowed_tvars, line);
        }
    }

    TptpTypeNode term_to_type_node(const TptpTerm& t,
                                   const std::unordered_set<std::string>& allowed_tvars) const {
        if (t.kind == TptpTerm::Kind::Var) {
            if (allowed_tvars.find(t.name) == allowed_tvars.end()) {
                throw TptpTranslationError("Unbound type variable '" + t.name + "' at line " +
                                           std::to_string(t.line));
            }
            TptpTypeNode n;
            n.kind = TptpTypeNode::Kind::Var;
            n.name = t.name;
            n.line = t.line;
            return n;
        }
        if (t.kind == TptpTerm::Kind::App) {
            TptpTypeNode n;
            n.kind = TptpTypeNode::Kind::Atomic;
            n.name = t.name;
            n.line = t.line;
            n.args.reserve(t.args.size());
            for (const auto& a : t.args) {
                n.args.push_back(term_to_type_node(*a, allowed_tvars));
            }
            validate_type_node(n, allowed_tvars, t.line);
            return n;
        }
        throw TptpTranslationError("Invalid type argument at line " + std::to_string(t.line));
    }

    std::string create_skolem_sort() {
        std::string cand;
        do {
            cand = "tptp_sk_t_" + std::to_string(skolem_counter_++);
        } while (!used_mono_sort_names_.insert(cand).second);
        type_ctors_[cand] = 0;
        skolem_sorts_.push_back(cand);
        return cand;
    }

    std::unique_ptr<TptpTerm> type_node_to_term(const TptpTypeNode& n) const {
        if (n.kind == TptpTypeNode::Kind::Var) {
            auto t = std::make_unique<TptpTerm>();
            t->kind = TptpTerm::Kind::Var;
            t->name = n.name;
            t->line = n.line;
            return t;
        }
        auto t = std::make_unique<TptpTerm>();
        t->kind = TptpTerm::Kind::App;
        t->name = n.name;
        t->is_defined = (!n.name.empty() && n.name[0] == '$');
        t->line = n.line;
        t->args.reserve(n.args.size());
        for (const auto& a : n.args) t->args.push_back(type_node_to_term(a));
        return t;
    }

    std::unique_ptr<TptpTerm> preprocess_term(const TptpTerm& t,
                                              uint32_t outer_val_univ,
                                              const std::unordered_set<std::string>& bound_tvars,
                                              const TypeSubst& sk_sub) {
        auto out = std::make_unique<TptpTerm>();
        out->kind = t.kind;
        out->name = t.name;
        out->is_defined = t.is_defined;
        out->line = t.line;

        if (t.kind == TptpTerm::Kind::Ite) {
            if (t.ite_cond) {
                out->ite_cond = preprocess_and_skolemize(
                    *t.ite_cond, Polarity::Bipolar, outer_val_univ, bound_tvars, sk_sub);
            }
            for (const auto& a : t.args) {
                out->args.push_back(preprocess_term(*a, outer_val_univ, bound_tvars, sk_sub));
            }
            return out;
        }

        if (t.kind == TptpTerm::Kind::Let) {
            out->let_bindings.reserve(t.let_bindings.size());
            for (const auto& b : t.let_bindings) {
                TptpLetBinding nb;
                nb.name = b.name;
                nb.params = b.params;
                nb.type = b.type;
                nb.line = b.line;
                if (!nb.type.ret_type.name.empty()) {
                    validate_type_node(nb.type.ret_type, bound_tvars, nb.line);
                    nb.type.ret_type = subst_type_node(nb.type.ret_type, sk_sub);
                }
                if (b.term_def) {
                    nb.term_def = preprocess_term(*b.term_def, outer_val_univ, bound_tvars, sk_sub);
                }
                if (b.form_def) {
                    nb.form_def = preprocess_and_skolemize(
                        *b.form_def, Polarity::Bipolar, outer_val_univ, bound_tvars, sk_sub);
                }
                out->let_bindings.push_back(std::move(nb));
            }
            for (const auto& a : t.args) {
                out->args.push_back(preprocess_term(*a, outer_val_univ, bound_tvars, sk_sub));
            }
            return out;
        }

        if (t.kind == TptpTerm::Kind::App && !t.is_defined) {
            auto it = sym_decls_.find(t.name);
            if (it != sym_decls_.end() && !it->second.type_params.empty()) {
                const size_t n_tp = it->second.type_params.size();
                const size_t n_val = it->second.arg_types.size();
                if (t.args.size() != n_tp + n_val) {
                    throw TptpTranslationError("Arity mismatch for polymorphic symbol '" + t.name +
                                               "' at line " + std::to_string(t.line) + ": expected " +
                                               std::to_string(n_tp) + " type arg(s) + " +
                                               std::to_string(n_val) + " value arg(s), got " +
                                               std::to_string(t.args.size()));
                }
                out->args.reserve(t.args.size());
                for (size_t i = 0; i < n_tp; ++i) {
                    TptpTypeNode tn = term_to_type_node(*t.args[i], bound_tvars);
                    tn = subst_type_node(tn, sk_sub);
                    out->args.push_back(type_node_to_term(tn));
                }
                for (size_t i = n_tp; i < t.args.size(); ++i) {
                    out->args.push_back(preprocess_term(*t.args[i], outer_val_univ, bound_tvars, sk_sub));
                }
                return out;
            }
        }

        out->args.reserve(t.args.size());
        for (const auto& a : t.args) {
            out->args.push_back(preprocess_term(*a, outer_val_univ, bound_tvars, sk_sub));
        }
        return out;
    }

    std::unique_ptr<TptpFormula> preprocess_and_skolemize(
        const TptpFormula& f,
        Polarity pol,
        uint32_t outer_val_univ,
        const std::unordered_set<std::string>& bound_tvars,
        const TypeSubst& sk_sub) {
        auto out = std::make_unique<TptpFormula>();
        out->kind = f.kind;
        out->pred_name = f.pred_name;
        out->is_defined_pred = f.is_defined_pred;
        out->line = f.line;

        switch (f.kind) {
            case TptpFormula::Kind::True:
            case TptpFormula::Kind::False:
            case TptpFormula::Kind::BoolVar:
                return out;
            case TptpFormula::Kind::Pred: {
                if (!f.is_defined_pred) {
                    auto it = sym_decls_.find(f.pred_name);
                    if (it != sym_decls_.end() && !it->second.type_params.empty()) {
                        const size_t n_tp = it->second.type_params.size();
                        const size_t n_val = it->second.arg_types.size();
                        if (f.term_args.size() != n_tp + n_val) {
                            throw TptpTranslationError("Arity mismatch for polymorphic predicate '" +
                                                       f.pred_name + "' at line " + std::to_string(f.line));
                        }
                        if (!it->second.ret_type.is_simple_atomic() || it->second.ret_type.name != "$o") {
                            throw TptpTranslationError("Non-boolean symbol '" + f.pred_name +
                                                       "' used in predicate position at line " +
                                                       std::to_string(f.line));
                        }
                        out->term_args.reserve(f.term_args.size());
                        for (size_t i = 0; i < n_tp; ++i) {
                            TptpTypeNode tn = term_to_type_node(*f.term_args[i], bound_tvars);
                            tn = subst_type_node(tn, sk_sub);
                            out->term_args.push_back(type_node_to_term(tn));
                        }
                        for (size_t i = n_tp; i < f.term_args.size(); ++i) {
                            out->term_args.push_back(
                                preprocess_term(*f.term_args[i], outer_val_univ, bound_tvars, sk_sub));
                        }
                        return out;
                    }
                }
                for (const auto& a : f.term_args) {
                    out->term_args.push_back(preprocess_term(*a, outer_val_univ, bound_tvars, sk_sub));
                }
                return out;
            }
            case TptpFormula::Kind::Eq:
            case TptpFormula::Kind::Neq:
                for (const auto& a : f.term_args) {
                    out->term_args.push_back(preprocess_term(*a, outer_val_univ, bound_tvars, sk_sub));
                }
                return out;
            case TptpFormula::Kind::Not:
                out->sub.push_back(
                    preprocess_and_skolemize(*f.sub[0], flip_polarity(pol), outer_val_univ, bound_tvars, sk_sub));
                return out;
            case TptpFormula::Kind::And:
            case TptpFormula::Kind::Or:
                for (const auto& s : f.sub) {
                    out->sub.push_back(
                        preprocess_and_skolemize(*s, pol, outer_val_univ, bound_tvars, sk_sub));
                }
                return out;
            case TptpFormula::Kind::Implies:
                out->sub.push_back(
                    preprocess_and_skolemize(*f.sub[0], flip_polarity(pol), outer_val_univ, bound_tvars, sk_sub));
                out->sub.push_back(
                    preprocess_and_skolemize(*f.sub[1], pol, outer_val_univ, bound_tvars, sk_sub));
                return out;
            case TptpFormula::Kind::ReverseImplies:
                out->sub.push_back(
                    preprocess_and_skolemize(*f.sub[0], pol, outer_val_univ, bound_tvars, sk_sub));
                out->sub.push_back(
                    preprocess_and_skolemize(*f.sub[1], flip_polarity(pol), outer_val_univ, bound_tvars, sk_sub));
                return out;
            case TptpFormula::Kind::Nand:
            case TptpFormula::Kind::Nor:
                out->sub.push_back(
                    preprocess_and_skolemize(*f.sub[0], flip_polarity(pol), outer_val_univ, bound_tvars, sk_sub));
                out->sub.push_back(
                    preprocess_and_skolemize(*f.sub[1], flip_polarity(pol), outer_val_univ, bound_tvars, sk_sub));
                return out;
            case TptpFormula::Kind::Iff:
            case TptpFormula::Kind::Xor:
                out->sub.push_back(
                    preprocess_and_skolemize(*f.sub[0], Polarity::Bipolar, outer_val_univ, bound_tvars, sk_sub));
                out->sub.push_back(
                    preprocess_and_skolemize(*f.sub[1], Polarity::Bipolar, outer_val_univ, bound_tvars, sk_sub));
                return out;
            case TptpFormula::Kind::Ite:
                out->sub.push_back(
                    preprocess_and_skolemize(*f.sub[0], Polarity::Bipolar, outer_val_univ, bound_tvars, sk_sub));
                out->sub.push_back(
                    preprocess_and_skolemize(*f.sub[1], pol, outer_val_univ, bound_tvars, sk_sub));
                out->sub.push_back(
                    preprocess_and_skolemize(*f.sub[2], pol, outer_val_univ, bound_tvars, sk_sub));
                return out;
            case TptpFormula::Kind::Let:
                out->let_bindings.reserve(f.let_bindings.size());
                for (const auto& b : f.let_bindings) {
                    TptpLetBinding nb;
                    nb.name = b.name;
                    nb.params = b.params;
                    nb.type = b.type;
                    nb.line = b.line;
                    if (!nb.type.ret_type.name.empty()) {
                        validate_type_node(nb.type.ret_type, bound_tvars, nb.line);
                        nb.type.ret_type = subst_type_node(nb.type.ret_type, sk_sub);
                    }
                    if (b.term_def) {
                        nb.term_def = preprocess_term(*b.term_def, outer_val_univ, bound_tvars, sk_sub);
                    }
                    if (b.form_def) {
                        nb.form_def = preprocess_and_skolemize(
                            *b.form_def, Polarity::Bipolar, outer_val_univ, bound_tvars, sk_sub);
                    }
                    out->let_bindings.push_back(std::move(nb));
                }
                for (const auto& s : f.sub) {
                    out->sub.push_back(
                        preprocess_and_skolemize(*s, pol, outer_val_univ, bound_tvars, sk_sub));
                }
                return out;
            case TptpFormula::Kind::Forall:
            case TptpFormula::Kind::Exists: {
                bool has_tv = false;
                for (const auto& bv : f.bound_vars) {
                    if (bv.is_type_var) {
                        has_tv = true;
                        break;
                    }
                }

                const bool is_univ_pol =
                    (pol == Polarity::Pos && f.kind == TptpFormula::Kind::Forall) ||
                    (pol == Polarity::Neg && f.kind == TptpFormula::Kind::Exists);
                const bool is_exist_pol =
                    (pol == Polarity::Pos && f.kind == TptpFormula::Kind::Exists) ||
                    (pol == Polarity::Neg && f.kind == TptpFormula::Kind::Forall);

                if (has_tv && pol == Polarity::Bipolar) {
                    throw TptpGaveUpError("Polymorphic $tType quantifier in bipolar context is not supported");
                }
                if (has_tv && is_exist_pol && outer_val_univ > 0) {
                    throw TptpGaveUpError("Existential $tType quantifier under universal quantifier is not supported");
                }

                auto next_bound = bound_tvars;
                TypeSubst next_sk = sk_sub;
                std::vector<TptpTypedVar> kept_vars;
                kept_vars.reserve(f.bound_vars.size());

                for (const auto& bv : f.bound_vars) {
                    if (bv.is_type_var) {
                        poly_approximated_ = true;
                        if (is_exist_pol) {
                            // Sound Skolemization to a fresh ground witness sort.
                            std::string sk_name = create_skolem_sort();
                            TptpTypeNode sk_node;
                            sk_node.kind = TptpTypeNode::Kind::Atomic;
                            sk_node.name = sk_name;
                            sk_node.line = bv.line;
                            next_sk[bv.name] = std::move(sk_node);
                            next_bound.insert(bv.name);
                        } else {
                            // Universal $tType binder: keep for monomorphization.
                            next_sk.erase(bv.name);
                            next_bound.insert(bv.name);
                            kept_vars.push_back(bv);
                        }
                    } else {
                        TptpTypedVar nbv = bv;
                        if (!nbv.type_node.name.empty()) {
                            validate_type_node(nbv.type_node, next_bound, nbv.line);
                            nbv.type_node = subst_type_node(nbv.type_node, next_sk);
                            if (nbv.type_node.is_simple_atomic()) {
                                nbv.sort_name = nbv.type_node.name;
                            } else {
                                nbv.sort_name.clear();
                            }
                        }
                        kept_vars.push_back(std::move(nbv));
                    }
                }

                // Track ANY enclosing universal quantifier (value OR $tType) so inner
                // existential $tType is never unsoundly 0-ary Skolemized across universal $tType.
                const uint32_t next_univ = outer_val_univ + (is_univ_pol ? 1u : 0u);
                auto body = preprocess_and_skolemize(*f.sub[0], pol, next_univ, next_bound, next_sk);
                if (kept_vars.empty()) {
                    return body;
                }
                out->bound_vars = std::move(kept_vars);
                out->sub.push_back(std::move(body));
                return out;
            }
        }
        return out;
    }

    bool register_ground_type_impl(const TptpTypeNode& n, bool is_seed) {
        if (n.contains_var() || n.kind != TptpTypeNode::Kind::Atomic) return true;
        if (n.name == "$o" || n.name == "$tType") return true;
        if (is_seed) {
            max_seed_depth_ = std::max(max_seed_depth_, type_node_depth(n));
        }
        for (const auto& a : n.args) {
            if (!register_ground_type_impl(a, is_seed)) return false;
        }
        std::string key = canonical_type_key(n);
        if (ground_type_set_.count(key)) return true;
        if (!is_seed && ground_types_.size() >= kMaxGroundSorts) {
            caps_hit_ = true;
            return false;
        }
        ground_type_set_.insert(std::move(key));
        ground_types_.push_back(n);
        return true;
    }

    void register_seed_ground_type(const TptpTypeNode& n) {
        (void)register_ground_type_impl(n, /*is_seed=*/true);
    }

    bool register_ground_type(const TptpTypeNode& n) {
        return register_ground_type_impl(n, /*is_seed=*/false);
    }

    bool register_demanded_sym(const std::string& sym,
                               const std::vector<TptpTypeNode>& gargs,
                               bool is_seed,
                               std::vector<MonoSymInstKey>* out_frontier) {
        MonoSymInstKey key;
        key.sym = sym;
        key.arg_keys.reserve(gargs.size());
        for (const auto& g : gargs) {
            if (g.contains_var()) return true;
            if (!register_ground_type_impl(g, is_seed)) return false;
            key.arg_keys.push_back(canonical_type_key(g));
        }
        if (mono_sym_nodes_.count(key)) return true;
        if (!is_seed && mono_sym_nodes_.size() >= kMaxMonoSyms) {
            caps_hit_ = true;
            return false;
        }
        // Also register ground parameter/return types of this monomorphized symbol.
        if (auto dit = sym_decls_.find(sym); dit != sym_decls_.end()) {
            const auto& decl = dit->second;
            TypeSubst ssub;
            for (size_t i = 0; i < decl.type_params.size() && i < gargs.size(); ++i) {
                ssub[decl.type_params[i]] = gargs[i];
            }
            for (const auto& a : decl.arg_types) {
                TptpTypeNode sa = subst_type_node(a, ssub);
                if (!register_ground_type_impl(sa, is_seed)) return false;
            }
            TptpTypeNode sr = subst_type_node(decl.ret_type, ssub);
            if (!register_ground_type_impl(sr, is_seed)) return false;
        }
        mono_sym_nodes_.emplace(key, gargs);
        if (out_frontier) out_frontier->push_back(std::move(key));
        return true;
    }

    TptpTypeNode term_to_type_node_unchecked(const TptpTerm& t) const {
        TptpTypeNode n;
        n.line = t.line;
        if (t.kind == TptpTerm::Kind::Var) {
            n.kind = TptpTypeNode::Kind::Var;
            n.name = t.name;
            return n;
        }
        n.kind = TptpTypeNode::Kind::Atomic;
        n.name = t.name;
        n.args.reserve(t.args.size());
        for (const auto& a : t.args) n.args.push_back(term_to_type_node_unchecked(*a));
        return n;
    }

    void collect_poly_templates_term(const TptpTerm& t,
                                     const std::unordered_set<std::string>& outer_tparams,
                                     std::vector<PolyCallTemplate>& out) const {
        if (t.kind == TptpTerm::Kind::Ite && t.ite_cond) {
            collect_poly_templates(*t.ite_cond, outer_tparams, out);
        }
        for (const auto& b : t.let_bindings) {
            if (b.term_def) collect_poly_templates_term(*b.term_def, outer_tparams, out);
            if (b.form_def) collect_poly_templates(*b.form_def, outer_tparams, out);
        }
        size_t val_start = 0;
        if (t.kind == TptpTerm::Kind::App && !t.is_defined) {
            auto it = sym_decls_.find(t.name);
            if (it != sym_decls_.end() && !it->second.type_params.empty()) {
                const size_t n_tp = it->second.type_params.size();
                val_start = n_tp;
                PolyCallTemplate tmpl;
                tmpl.sym = t.name;
                bool only_outer = true;
                for (size_t i = 0; i < n_tp && i < t.args.size(); ++i) {
                    TptpTypeNode tn = term_to_type_node_unchecked(*t.args[i]);
                    std::unordered_set<std::string> vs;
                    collect_type_vars_in_node(tn, vs);
                    for (const auto& v : vs) {
                        if (!outer_tparams.count(v)) only_outer = false;
                        else tmpl.vars.insert(v);
                    }
                    tmpl.type_args.push_back(std::move(tn));
                }
                if (only_outer && !tmpl.vars.empty()) {
                    out.push_back(std::move(tmpl));
                }
            }
        }
        for (size_t i = val_start; i < t.args.size(); ++i) {
            collect_poly_templates_term(*t.args[i], outer_tparams, out);
        }
    }

    void collect_poly_templates(const TptpFormula& f,
                                const std::unordered_set<std::string>& outer_tparams,
                                std::vector<PolyCallTemplate>& out) const {
        if (f.kind == TptpFormula::Kind::Pred && !f.is_defined_pred) {
            auto it = sym_decls_.find(f.pred_name);
            if (it != sym_decls_.end() && !it->second.type_params.empty()) {
                const size_t n_tp = it->second.type_params.size();
                PolyCallTemplate tmpl;
                tmpl.sym = f.pred_name;
                bool only_outer = true;
                for (size_t i = 0; i < n_tp && i < f.term_args.size(); ++i) {
                    TptpTypeNode tn = term_to_type_node_unchecked(*f.term_args[i]);
                    std::unordered_set<std::string> vs;
                    collect_type_vars_in_node(tn, vs);
                    for (const auto& v : vs) {
                        if (!outer_tparams.count(v)) only_outer = false;
                        else tmpl.vars.insert(v);
                    }
                    tmpl.type_args.push_back(std::move(tn));
                }
                if (only_outer && !tmpl.vars.empty()) {
                    out.push_back(std::move(tmpl));
                }
                for (size_t i = n_tp; i < f.term_args.size(); ++i) {
                    collect_poly_templates_term(*f.term_args[i], outer_tparams, out);
                }
                return;
            }
        }
        for (const auto& b : f.let_bindings) {
            if (b.term_def) collect_poly_templates_term(*b.term_def, outer_tparams, out);
            if (b.form_def) collect_poly_templates(*b.form_def, outer_tparams, out);
        }
        for (const auto& a : f.term_args) {
            collect_poly_templates_term(*a, outer_tparams, out);
        }
        // Respect shadowing of nested $tType binders.
        if (f.kind == TptpFormula::Kind::Forall || f.kind == TptpFormula::Kind::Exists) {
            bool shadows = false;
            for (const auto& bv : f.bound_vars) {
                if (bv.is_type_var && outer_tparams.count(bv.name)) {
                    shadows = true;
                    break;
                }
            }
            if (shadows) {
                auto inner = outer_tparams;
                for (const auto& bv : f.bound_vars) {
                    if (bv.is_type_var) inner.erase(bv.name);
                }
                for (const auto& s : f.sub) collect_poly_templates(*s, inner, out);
                return;
            }
        }
        for (const auto& s : f.sub) {
            collect_poly_templates(*s, outer_tparams, out);
        }
    }

    bool check_inst_depths_term(const TptpTerm& t, const TypeSubst& sub, uint32_t& max_d) const {
        if (t.kind == TptpTerm::Kind::Ite && t.ite_cond) {
            if (!check_inst_depths(*t.ite_cond, sub, max_d)) return false;
        }
        for (const auto& b : t.let_bindings) {
            if (!b.type.ret_type.name.empty()) {
                TptpTypeNode tn = subst_type_node(b.type.ret_type, sub);
                max_d = std::max(max_d, type_node_depth(tn));
                if (max_d > max_allowed_depth_) return false;
            }
            if (b.term_def && !check_inst_depths_term(*b.term_def, sub, max_d)) return false;
            if (b.form_def && !check_inst_depths(*b.form_def, sub, max_d)) return false;
        }
        size_t val_start = 0;
        if (t.kind == TptpTerm::Kind::App && !t.is_defined) {
            auto it = sym_decls_.find(t.name);
            if (it != sym_decls_.end() && !it->second.type_params.empty()) {
                const size_t n_tp = it->second.type_params.size();
                val_start = n_tp;
                for (size_t i = 0; i < n_tp && i < t.args.size(); ++i) {
                    TptpTypeNode tn = subst_type_node(term_to_type_node_unchecked(*t.args[i]), sub);
                    max_d = std::max(max_d, type_node_depth(tn));
                    if (max_d > max_allowed_depth_) return false;
                }
            }
        }
        for (size_t i = val_start; i < t.args.size(); ++i) {
            if (!check_inst_depths_term(*t.args[i], sub, max_d)) return false;
        }
        return true;
    }

    bool check_inst_depths(const TptpFormula& f, const TypeSubst& sub, uint32_t& max_d) const {
        for (const auto& bv : f.bound_vars) {
            if (!bv.is_type_var && !bv.type_node.name.empty()) {
                TptpTypeNode tn = subst_type_node(bv.type_node, sub);
                max_d = std::max(max_d, type_node_depth(tn));
                if (max_d > max_allowed_depth_) return false;
            }
        }
        for (const auto& b : f.let_bindings) {
            if (!b.type.ret_type.name.empty()) {
                TptpTypeNode tn = subst_type_node(b.type.ret_type, sub);
                max_d = std::max(max_d, type_node_depth(tn));
                if (max_d > max_allowed_depth_) return false;
            }
            if (b.term_def && !check_inst_depths_term(*b.term_def, sub, max_d)) return false;
            if (b.form_def && !check_inst_depths(*b.form_def, sub, max_d)) return false;
        }
        size_t val_start = 0;
        if (f.kind == TptpFormula::Kind::Pred && !f.is_defined_pred) {
            auto it = sym_decls_.find(f.pred_name);
            if (it != sym_decls_.end() && !it->second.type_params.empty()) {
                const size_t n_tp = it->second.type_params.size();
                val_start = n_tp;
                for (size_t i = 0; i < n_tp && i < f.term_args.size(); ++i) {
                    TptpTypeNode tn = subst_type_node(term_to_type_node_unchecked(*f.term_args[i]), sub);
                    max_d = std::max(max_d, type_node_depth(tn));
                    if (max_d > max_allowed_depth_) return false;
                }
            }
        }
        for (size_t i = val_start; i < f.term_args.size(); ++i) {
            if (!check_inst_depths_term(*f.term_args[i], sub, max_d)) return false;
        }
        for (const auto& s : f.sub) {
            if (!check_inst_depths(*s, sub, max_d)) return false;
        }
        return true;
    }

    bool scan_ground_term(const TptpTerm& t,
                          const TypeSubst& sub,
                          bool is_seed,
                          std::vector<MonoSymInstKey>* out_frontier) {
        if (t.kind == TptpTerm::Kind::Ite && t.ite_cond) {
            if (!scan_ground_formula(*t.ite_cond, sub, is_seed, out_frontier)) return false;
        }
        for (const auto& b : t.let_bindings) {
            if (!b.type.ret_type.name.empty()) {
                TptpTypeNode tn = subst_type_node(b.type.ret_type, sub);
                if (!tn.contains_var() && !register_ground_type_impl(tn, is_seed)) return false;
            }
            if (b.term_def && !scan_ground_term(*b.term_def, sub, is_seed, out_frontier)) return false;
            if (b.form_def && !scan_ground_formula(*b.form_def, sub, is_seed, out_frontier)) return false;
        }
        size_t val_start = 0;
        if (t.kind == TptpTerm::Kind::App && !t.is_defined) {
            auto it = sym_decls_.find(t.name);
            if (it != sym_decls_.end() && !it->second.type_params.empty()) {
                const size_t n_tp = it->second.type_params.size();
                val_start = n_tp;
                std::vector<TptpTypeNode> gargs;
                gargs.reserve(n_tp);
                bool all_ground = true;
                for (size_t i = 0; i < n_tp && i < t.args.size(); ++i) {
                    TptpTypeNode tn = subst_type_node(term_to_type_node_unchecked(*t.args[i]), sub);
                    if (tn.contains_var()) all_ground = false;
                    gargs.push_back(std::move(tn));
                }
                if (all_ground) {
                    if (!register_demanded_sym(t.name, gargs, is_seed, out_frontier)) return false;
                }
            }
        }
        for (size_t i = val_start; i < t.args.size(); ++i) {
            if (!scan_ground_term(*t.args[i], sub, is_seed, out_frontier)) return false;
        }
        return true;
    }

    bool scan_ground_formula(const TptpFormula& f,
                             const TypeSubst& sub,
                             bool is_seed,
                             std::vector<MonoSymInstKey>* out_frontier) {
        if (f.kind == TptpFormula::Kind::Forall || f.kind == TptpFormula::Kind::Exists) {
            TypeSubst inner_sub = sub;
            for (const auto& bv : f.bound_vars) {
                if (bv.is_type_var) {
                    inner_sub.erase(bv.name);
                } else if (!bv.type_node.name.empty()) {
                    TptpTypeNode tn = subst_type_node(bv.type_node, inner_sub);
                    if (!tn.contains_var() && !register_ground_type_impl(tn, is_seed)) return false;
                }
            }
            for (const auto& s : f.sub) {
                if (!scan_ground_formula(*s, inner_sub, is_seed, out_frontier)) return false;
            }
            return true;
        }
        for (const auto& b : f.let_bindings) {
            if (!b.type.ret_type.name.empty()) {
                TptpTypeNode tn = subst_type_node(b.type.ret_type, sub);
                if (!tn.contains_var() && !register_ground_type_impl(tn, is_seed)) return false;
            }
            if (b.term_def && !scan_ground_term(*b.term_def, sub, is_seed, out_frontier)) return false;
            if (b.form_def && !scan_ground_formula(*b.form_def, sub, is_seed, out_frontier)) return false;
        }
        size_t val_start = 0;
        if (f.kind == TptpFormula::Kind::Pred && !f.is_defined_pred) {
            auto it = sym_decls_.find(f.pred_name);
            if (it != sym_decls_.end() && !it->second.type_params.empty()) {
                const size_t n_tp = it->second.type_params.size();
                val_start = n_tp;
                std::vector<TptpTypeNode> gargs;
                gargs.reserve(n_tp);
                bool all_ground = true;
                for (size_t i = 0; i < n_tp && i < f.term_args.size(); ++i) {
                    TptpTypeNode tn = subst_type_node(term_to_type_node_unchecked(*f.term_args[i]), sub);
                    if (tn.contains_var()) all_ground = false;
                    gargs.push_back(std::move(tn));
                }
                if (all_ground) {
                    if (!register_demanded_sym(f.pred_name, gargs, is_seed, out_frontier)) return false;
                }
            }
        }
        for (size_t i = val_start; i < f.term_args.size(); ++i) {
            if (!scan_ground_term(*f.term_args[i], sub, is_seed, out_frontier)) return false;
        }
        for (const auto& s : f.sub) {
            if (!scan_ground_formula(*s, sub, is_seed, out_frontier)) return false;
        }
        return true;
    }

    std::string ensure_mono_sort_name(const TptpTypeNode& n) {
        if (n.args.empty()) {
            return n.name.empty() ? std::string("$i") : n.name;
        }
        std::string key = canonical_type_key(n);
        if (auto it = compound_sort_names_.find(key); it != compound_sort_names_.end()) {
            return it->second;
        }
        std::string base = "tptp_poly_" + mangle_type_for_ident(n);
        std::string cand = base;
        uint32_t idx = 0;
        while (!used_mono_sort_names_.insert(cand).second) {
            cand = base + "_" + std::to_string(++idx);
        }
        compound_sort_names_.emplace(std::move(key), cand);
        emitted_compound_sorts_.push_back(cand);
        return cand;
    }

    std::string ensure_mono_sym_name(const std::string& sym,
                                     const std::vector<TptpTypeNode>& gargs) {
        MonoSymInstKey key;
        key.sym = sym;
        key.arg_keys.reserve(gargs.size());
        for (const auto& g : gargs) key.arg_keys.push_back(canonical_type_key(g));
        if (auto it = mono_sym_names_.find(key); it != mono_sym_names_.end()) {
            return it->second;
        }
        std::string base = "tptp_poly_" + sanitize_ident(sym);
        for (const auto& g : gargs) {
            base += "__";
            base += mangle_type_for_ident(g);
        }
        std::string cand = base;
        uint32_t idx = 0;
        while (!used_mono_sym_names_.insert(cand).second) {
            cand = base + "_" + std::to_string(++idx);
        }
        mono_sym_names_.emplace(std::move(key), cand);

        const auto& decl = sym_decls_.at(sym);
        TypeSubst ssub;
        for (size_t i = 0; i < decl.type_params.size(); ++i) {
            ssub[decl.type_params[i]] = gargs[i];
        }
        EmittedMonoSym em;
        em.mono_name = cand;
        em.arg_sorts.reserve(decl.arg_types.size());
        for (const auto& a : decl.arg_types) {
            em.arg_sorts.push_back(ensure_mono_sort_name(subst_type_node(a, ssub)));
        }
        em.ret_sort = ensure_mono_sort_name(subst_type_node(decl.ret_type, ssub));
        emitted_mono_sym_decls_.push_back(std::move(em));
        return cand;
    }

    std::unique_ptr<TptpTerm> lower_term(const TptpTerm& t, const TypeSubst& sub) {
        auto out = std::make_unique<TptpTerm>();
        out->kind = t.kind;
        out->name = t.name;
        out->is_defined = t.is_defined;
        out->line = t.line;

        if (t.kind == TptpTerm::Kind::Ite) {
            if (t.ite_cond) out->ite_cond = lower_formula(*t.ite_cond, sub, Polarity::Bipolar);
            for (const auto& a : t.args) out->args.push_back(lower_term(*a, sub));
            return out;
        }
        if (t.kind == TptpTerm::Kind::Let) {
            out->let_bindings.reserve(t.let_bindings.size());
            for (const auto& b : t.let_bindings) {
                TptpLetBinding nb;
                nb.name = b.name;
                nb.params = b.params;
                nb.type = b.type;
                nb.line = b.line;
                if (!b.type.ret_type.name.empty()) {
                    nb.type.ret_sort = ensure_mono_sort_name(subst_type_node(b.type.ret_type, sub));
                } else {
                    nb.type.ret_sort = b.type.ret_sort;
                }
                if (b.term_def) nb.term_def = lower_term(*b.term_def, sub);
                if (b.form_def) nb.form_def = lower_formula(*b.form_def, sub, Polarity::Bipolar);
                out->let_bindings.push_back(std::move(nb));
            }
            for (const auto& a : t.args) out->args.push_back(lower_term(*a, sub));
            return out;
        }
        if (t.kind == TptpTerm::Kind::App && !t.is_defined) {
            auto it = sym_decls_.find(t.name);
            if (it != sym_decls_.end() && !it->second.type_params.empty()) {
                const size_t n_tp = it->second.type_params.size();
                std::vector<TptpTypeNode> gargs;
                gargs.reserve(n_tp);
                for (size_t i = 0; i < n_tp; ++i) {
                    gargs.push_back(subst_type_node(term_to_type_node_unchecked(*t.args[i]), sub));
                }
                out->name = ensure_mono_sym_name(t.name, gargs);
                out->args.reserve(t.args.size() - n_tp);
                for (size_t i = n_tp; i < t.args.size(); ++i) {
                    out->args.push_back(lower_term(*t.args[i], sub));
                }
                return out;
            }
        }
        out->args.reserve(t.args.size());
        for (const auto& a : t.args) out->args.push_back(lower_term(*a, sub));
        return out;
    }

    std::unique_ptr<TptpFormula> lower_formula(const TptpFormula& f,
                                               const TypeSubst& sub,
                                               Polarity pol) {
        auto out = std::make_unique<TptpFormula>();
        out->kind = f.kind;
        out->pred_name = f.pred_name;
        out->is_defined_pred = f.is_defined_pred;
        out->line = f.line;

        switch (f.kind) {
            case TptpFormula::Kind::True:
            case TptpFormula::Kind::False:
            case TptpFormula::Kind::BoolVar:
                return out;
            case TptpFormula::Kind::Pred: {
                if (!f.is_defined_pred) {
                    auto it = sym_decls_.find(f.pred_name);
                    if (it != sym_decls_.end() && !it->second.type_params.empty()) {
                        const size_t n_tp = it->second.type_params.size();
                        std::vector<TptpTypeNode> gargs;
                        gargs.reserve(n_tp);
                        for (size_t i = 0; i < n_tp; ++i) {
                            gargs.push_back(
                                subst_type_node(term_to_type_node_unchecked(*f.term_args[i]), sub));
                        }
                        out->pred_name = ensure_mono_sym_name(f.pred_name, gargs);
                        out->term_args.reserve(f.term_args.size() - n_tp);
                        for (size_t i = n_tp; i < f.term_args.size(); ++i) {
                            out->term_args.push_back(lower_term(*f.term_args[i], sub));
                        }
                        return out;
                    }
                }
                for (const auto& a : f.term_args) out->term_args.push_back(lower_term(*a, sub));
                return out;
            }
            case TptpFormula::Kind::Eq:
            case TptpFormula::Kind::Neq:
                for (const auto& a : f.term_args) out->term_args.push_back(lower_term(*a, sub));
                return out;
            case TptpFormula::Kind::Not:
                out->sub.push_back(lower_formula(*f.sub[0], sub, flip_polarity(pol)));
                return out;
            case TptpFormula::Kind::And:
            case TptpFormula::Kind::Or:
                for (const auto& s : f.sub) out->sub.push_back(lower_formula(*s, sub, pol));
                return out;
            case TptpFormula::Kind::Implies:
                out->sub.push_back(lower_formula(*f.sub[0], sub, flip_polarity(pol)));
                out->sub.push_back(lower_formula(*f.sub[1], sub, pol));
                return out;
            case TptpFormula::Kind::ReverseImplies:
                out->sub.push_back(lower_formula(*f.sub[0], sub, pol));
                out->sub.push_back(lower_formula(*f.sub[1], sub, flip_polarity(pol)));
                return out;
            case TptpFormula::Kind::Nand:
            case TptpFormula::Kind::Nor:
                out->sub.push_back(lower_formula(*f.sub[0], sub, flip_polarity(pol)));
                out->sub.push_back(lower_formula(*f.sub[1], sub, flip_polarity(pol)));
                return out;
            case TptpFormula::Kind::Iff:
            case TptpFormula::Kind::Xor:
                out->sub.push_back(lower_formula(*f.sub[0], sub, Polarity::Bipolar));
                out->sub.push_back(lower_formula(*f.sub[1], sub, Polarity::Bipolar));
                return out;
            case TptpFormula::Kind::Ite:
                out->sub.push_back(lower_formula(*f.sub[0], sub, Polarity::Bipolar));
                out->sub.push_back(lower_formula(*f.sub[1], sub, pol));
                out->sub.push_back(lower_formula(*f.sub[2], sub, pol));
                return out;
            case TptpFormula::Kind::Let:
                out->let_bindings.reserve(f.let_bindings.size());
                for (const auto& b : f.let_bindings) {
                    TptpLetBinding nb;
                    nb.name = b.name;
                    nb.params = b.params;
                    nb.type = b.type;
                    nb.line = b.line;
                    if (!b.type.ret_type.name.empty()) {
                        nb.type.ret_sort = ensure_mono_sort_name(subst_type_node(b.type.ret_type, sub));
                    } else {
                        nb.type.ret_sort = b.type.ret_sort;
                    }
                    if (b.term_def) nb.term_def = lower_term(*b.term_def, sub);
                    if (b.form_def) nb.form_def = lower_formula(*b.form_def, sub, Polarity::Bipolar);
                    out->let_bindings.push_back(std::move(nb));
                }
                for (const auto& s : f.sub) out->sub.push_back(lower_formula(*s, sub, pol));
                return out;
            case TptpFormula::Kind::Forall:
            case TptpFormula::Kind::Exists: {
                std::vector<std::string> nested_tvs;
                std::vector<TptpTypedVar> val_vars;
                for (const auto& bv : f.bound_vars) {
                    if (bv.is_type_var) nested_tvs.push_back(bv.name);
                    else val_vars.push_back(bv);
                }
                if (nested_tvs.empty()) {
                    out->bound_vars.reserve(val_vars.size());
                    for (const auto& bv : val_vars) {
                        TptpTypedVar lbv;
                        lbv.name = bv.name;
                        lbv.line = bv.line;
                        if (bv.type_node.name.empty()) {
                            lbv.sort_name = "$i";
                        } else {
                            lbv.sort_name = ensure_mono_sort_name(subst_type_node(bv.type_node, sub));
                        }
                        out->bound_vars.push_back(std::move(lbv));
                    }
                    out->sub.push_back(lower_formula(*f.sub[0], sub, pol));
                    return out;
                }

                // Nested universal $tType quantifier (Pos Forall or Neg Exists).
                const bool combine_and = (pol == Polarity::Pos);
                const size_t m = nested_tvs.size();
                if (m > 3) {
                    throw TptpGaveUpError("Deep nested polymorphic type quantifier exceeds bound");
                }
                std::vector<TptpTypeNode> cands;
                for (const auto& gt : ground_types_) {
                    if (type_node_depth(gt) <= 1) cands.push_back(gt);
                    if (cands.size() >= (m == 1 ? 8u : 3u)) break;
                }
                if (cands.empty()) {
                    TptpTypeNode i_node;
                    i_node.kind = TptpTypeNode::Kind::Atomic;
                    i_node.name = "$i";
                    cands.push_back(std::move(i_node));
                }

                std::vector<std::unique_ptr<TptpFormula>> parts;
                std::vector<size_t> tup(m, 0);
                while (parts.size() < 16) {
                    TypeSubst inner = sub;
                    for (size_t k = 0; k < m; ++k) inner[nested_tvs[k]] = cands[tup[k]];
                    auto sub_f = lower_formula(*f.sub[0], inner, pol);
                    if (!val_vars.empty()) {
                        auto q = std::make_unique<TptpFormula>();
                        q->kind = f.kind;
                        q->line = f.line;
                        for (const auto& bv : val_vars) {
                            TptpTypedVar lbv;
                            lbv.name = bv.name;
                            lbv.line = bv.line;
                            lbv.sort_name = bv.type_node.name.empty()
                                                ? std::string("$i")
                                                : ensure_mono_sort_name(subst_type_node(bv.type_node, inner));
                            q->bound_vars.push_back(std::move(lbv));
                        }
                        q->sub.push_back(std::move(sub_f));
                        parts.push_back(std::move(q));
                    } else {
                        parts.push_back(std::move(sub_f));
                    }
                    size_t pos = m;
                    bool done = true;
                    while (pos > 0) {
                        --pos;
                        if (++tup[pos] < cands.size()) {
                            done = false;
                            break;
                        }
                        tup[pos] = 0;
                    }
                    if (done) break;
                }
                if (parts.size() == 1) return std::move(parts[0]);
                auto comb = std::make_unique<TptpFormula>();
                comb->kind = combine_and ? TptpFormula::Kind::And : TptpFormula::Kind::Or;
                comb->line = f.line;
                comb->sub = std::move(parts);
                return comb;
            }
        }
        return out;
    }

    std::unordered_map<std::string, uint32_t> type_ctors_;
    std::vector<std::string> type_ctor_order_;
    std::unordered_map<std::string, std::string> type_ctor_subroles_;
    std::unordered_map<std::string, TptpTypeExpr> sym_decls_;
    std::vector<std::string> sym_decl_order_;
    std::unordered_map<std::string, std::string> sym_decl_subroles_;
    std::vector<std::string> skolem_sorts_;
    uint64_t skolem_counter_ = 0;

    std::vector<TptpTypeNode> ground_types_;
    std::unordered_set<std::string> ground_type_set_;
    uint32_t max_seed_depth_ = 0;
    uint32_t max_allowed_depth_ = kDefaultMaxDepth;

    std::unordered_map<MonoSymInstKey, std::vector<TptpTypeNode>, MonoSymInstKeyHash> mono_sym_nodes_;
    std::vector<MonoSymInstKey> frontier_syms_;

    std::unordered_set<std::string> used_mono_sort_names_;
    std::unordered_set<std::string> used_mono_sym_names_;
    std::unordered_map<std::string, std::string> compound_sort_names_;
    std::vector<std::string> emitted_compound_sorts_;
    std::unordered_map<MonoSymInstKey, std::string, MonoSymInstKeyHash> mono_sym_names_;
    std::vector<EmittedMonoSym> emitted_mono_sym_decls_;

    size_t total_inst_formulas_ = 0;
    bool poly_approximated_ = false;
    bool caps_hit_ = false;
};

// Reverse-mapping from Helix sorts/symbols back to original TPTP names for SZS FiniteModel output.
struct TptpSymbolRegistry {
    struct UserSymRecord {
        FunctionSymbol* fs = nullptr;
        std::string tptp_name;
        bool is_pred = false;
        uint32_t arity = 0;
    };

    bool is_typed_tff = false;
    bool used_i_sort = false;
    std::unordered_map<const Sort*, std::string> sort_to_tptp;
    std::vector<Sort*> sort_order;
    std::vector<UserSymRecord> user_syms;
    std::unordered_set<std::string> reserved_tptp_names;
};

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

    const TptpSymbolRegistry& registry() const noexcept { return reg_; }
    bool has_unmodeled_approx() const noexcept { return has_unmodeled_approx_; }

    void translate_and_assert(const TptpProblem& problem) {
        solver_.set_logic(choose_logic_name(prof_));
        reg_.is_typed_tff = prof_.has_tff;
        reg_.used_i_sort = !prof_.has_tff;

        // Always declare TPTP_i for $i.
        solver_.declare_sort("TPTP_i", 0);
        i_sort_ = th_.get_sort("TPTP_i");
        used_sort_names_.insert("TPTP_i");

        sort_map_["$i"] = i_sort_;
        reg_.sort_to_tptp[i_sort_->real_sort()] = "$i";
        reg_.sort_order.push_back(i_sort_->real_sort());
        sort_map_["$o"] = th_.bool_sort();
        if (th_.int_sort()) sort_map_["$int"] = th_.int_sort();
        if (th_.real_sort()) {
            sort_map_["$real"] = th_.real_sort();
            sort_map_["$rat"] = th_.real_sort();
        }

        for (const std::string& us : prof_.user_sorts) {
            std::string hname = make_unique_sort_name(us);
            solver_.declare_sort(hname, 0);
            Sort* hs = th_.get_sort(hname);
            sort_map_[us] = hs;
            reg_.sort_to_tptp[hs->real_sort()] = us;
            reg_.sort_order.push_back(hs->real_sort());
            reg_.reserved_tptp_names.insert(us);
        }

        for (const TptpTypeDecl* td : prof_.fun_type_decls) {
            std::vector<Sort*> ps;
            std::vector<TptpSortKind> pk;
            ps.reserve(td->type.arg_sorts.size());
            pk.reserve(td->type.arg_sorts.size());
            for (const std::string& s : td->type.arg_sorts) {
                Sort* ss = resolve_sort(s, td->line);
                if (ss->real_sort()->equals_sort(i_sort_->real_sort())) reg_.used_i_sort = true;
                ps.push_back(ss);
                pk.push_back(sort_kind_from_name(s));
            }
            Sort* ret = resolve_sort(td->type.ret_sort, td->line);
            if (ret->real_sort()->equals_sort(i_sort_->real_sort())) reg_.used_i_sort = true;
            TptpSortKind ret_kind = sort_kind_from_name(td->type.ret_sort);
            std::string hname = (td->symbol_name.rfind("tptp_poly_", 0) == 0)
                                    ? make_unique_fun_name("", td->symbol_name)
                                    : make_unique_fun_name("tptp_t_", td->symbol_name);
            solver_.declare_fun(hname, ps, ret);
            FunctionSymbol* fs = th_.lookup_declared_fun(hname);
            explicit_funs_.emplace(td->symbol_name, ExplicitFunInfo{fs, std::move(pk), ret_kind});
            reg_.user_syms.push_back(TptpSymbolRegistry::UserSymRecord{
                fs, td->symbol_name, ret->real_sort()->is_bool_sort(),
                static_cast<uint32_t>(ps.size())});
            reg_.reserved_tptp_names.insert(td->symbol_name);
        }

        std::vector<Term*> premises;
        std::vector<Term*> conjectures;
        premises.reserve(prof_.num_formulas);

        for (const auto& item : problem.items) {
            if (item.role == TptpRole::Type || !item.formula) continue;
            cur_formula_name_ = item.name;

            VarEnv env;
            Term* translated = nullptr;

            if (item.lang == TptpLang::CNF) {
                std::vector<std::string> free_vars;
                std::unordered_set<std::string> seen;
                collect_cnf_free_vars(*item.formula, free_vars, seen);
                std::vector<TermVariable*> bound_tvs;
                bound_tvs.reserve(free_vars.size());
                for (const std::string& vn : free_vars) {
                    TermVariable* tv = th_.create_fresh_term_variable(vn, i_sort_);
                    env[vn] = BoundVarInfo{tv, TptpSortKind::Other};
                    bound_tvs.push_back(tv);
                }
                Term* body = translate_formula(*item.formula, env, item.lang);
                translated = bound_tvs.empty() ? body : th_.forall(bound_tvs, body);
                if (item.role == TptpRole::Conjecture) {
                    conjectures.push_back(th_.mk_not(translated));
                } else {
                    premises.push_back(translated);
                }
            } else if (item.role == TptpRole::Conjecture) {
                // Negate conjectures in size-preserving linear NNF (`~(?X: A & B)` => `!X: ~A | ~B`)
                // so downstream quantifier DER / E-matching sees top-level equality guards directly.
                conjectures.push_back(translate_formula(*item.formula, env, item.lang, /*negated=*/true));
            } else {
                premises.push_back(translate_formula(*item.formula, env, item.lang));
            }
        }

        // Assert distinctness of TPTP distinct objects ("a", "b", ...)
        if (distinct_obj_terms_.size() >= 2) {
            solver_.assert_term(th_.mk_distinct(distinct_obj_terms_));
        }
        // Assert distinctness of canonical numeric constants per numeric kind in untyped FOF/CNF
        if (fof_int_terms_.size() >= 2) {
            solver_.assert_term(th_.mk_distinct(fof_int_terms_));
        }
        if (fof_rat_terms_.size() >= 2) {
            solver_.assert_term(th_.mk_distinct(fof_rat_terms_));
        }
        if (fof_real_terms_.size() >= 2) {
            solver_.assert_term(th_.mk_distinct(fof_real_terms_));
        }

        for (Term* p : premises) {
            solver_.assert_term(p);
        }
        if (!conjectures.empty()) {
            // `conjectures` already holds each negated conjecture `~C_i`;
            // `~(C_1 & ... & C_k)` is equivalent to `~C_1 | ... | ~C_k`.
            Term* neg_conj = (conjectures.size() == 1) ? conjectures[0] : th_.mk_or(conjectures);
            solver_.assert_term(neg_conj);
        }
    }

private:
    std::string make_unique_sort_name(std::string_view raw) {
        std::string base = (raw.rfind("tptp_poly_", 0) == 0)
                               ? sanitize_ident(raw)
                               : ("tptp_s_" + sanitize_ident(raw));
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

    struct ExplicitFunInfo {
        FunctionSymbol* fs = nullptr;
        std::vector<TptpSortKind> param_kinds;
        TptpSortKind ret_kind = TptpSortKind::Other;
    };

    struct BoundVarInfo {
        TermVariable* tv = nullptr;
        TptpSortKind kind = TptpSortKind::Other;
    };

    using VarEnv = std::unordered_map<std::string, BoundVarInfo>;

    std::pair<FunctionSymbol*, const ExplicitFunInfo*> get_or_declare_symbol(
        const std::string& name,
        uint32_t arity,
        bool is_pred,
        uint32_t line) {
        if (auto it = explicit_funs_.find(name); it != explicit_funs_.end()) {
            const ExplicitFunInfo& info = it->second;
            FunctionSymbol* fs = info.fs;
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
            return {fs, &info};
        }

        ImplicitSymKey key{name, arity, is_pred};
        if (auto it = implicit_funs_.find(key); it != implicit_funs_.end()) {
            return {it->second, nullptr};
        }

        std::vector<Sort*> ps(arity, i_sort_);
        Sort* ret = is_pred ? th_.bool_sort() : i_sort_;
        std::string pfx = (is_pred ? "tptp_p" : "tptp_f") + std::to_string(arity) + "_";
        std::string hname = make_unique_fun_name(pfx.c_str(), name);
        solver_.declare_fun(hname, ps, ret);
        FunctionSymbol* fs = th_.lookup_declared_fun(hname);
        implicit_funs_.emplace(std::move(key), fs);
        if (arity > 0 || !is_pred) reg_.used_i_sort = true;
        reg_.user_syms.push_back(TptpSymbolRegistry::UserSymRecord{fs, name, is_pred, arity});
        reg_.reserved_tptp_names.insert(name);
        return {fs, nullptr};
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

    Rational parse_real_to_rational(std::string_view raw, uint32_t line) const {
        bool neg = false;
        if (!raw.empty() && (raw[0] == '+' || raw[0] == '-')) {
            neg = (raw[0] == '-');
            raw.remove_prefix(1);
        }
        size_t exp_pos = raw.find_first_of("eE");
        std::string_view mant = (exp_pos == std::string_view::npos) ? raw : raw.substr(0, exp_pos);
        int64_t exp_val = 0;
        if (exp_pos != std::string_view::npos) {
            std::string_view exp_sv = raw.substr(exp_pos + 1);
            try {
                exp_val = std::stoll(std::string(exp_sv));
            } catch (...) {
                throw TptpTranslationError("Exponent out of range in real literal at line " + std::to_string(line));
            }
            if (exp_val > 10000 || exp_val < -10000) {
                throw TptpTranslationError("Exponent too large in real literal at line " + std::to_string(line));
            }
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
        if (neg && !num.is_zero()) num = -num;
        return Rational::value_of(num, den);
    }

    Rational parse_rat_to_rational(std::string_view raw, uint32_t line) const {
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
        if (neg && !num.is_zero()) num = -num;
        return Rational::value_of(num, den);
    }

    Term* get_fof_num_term(TptpTerm::Kind kind, std::string_view raw, uint32_t line) {
        std::string canonical;
        std::unordered_map<std::string, Term*>* map_ptr = nullptr;
        std::vector<Term*>* vec_ptr = nullptr;
        const char* pfx = "tptp_num_";

        if (kind == TptpTerm::Kind::IntLit) {
            std::string_view sv = raw;
            bool neg = false;
            if (!sv.empty() && (sv[0] == '+' || sv[0] == '-')) {
                neg = (sv[0] == '-');
                sv.remove_prefix(1);
            }
            BigInt val(sv);
            if (neg && !val.is_zero()) val = -val;
            canonical = val.to_string();
            map_ptr = &fof_int_map_;
            vec_ptr = &fof_int_terms_;
            pfx = "tptp_int_";
        } else if (kind == TptpTerm::Kind::RatLit) {
            Rational r = parse_rat_to_rational(raw, line);
            canonical = r.to_string();
            map_ptr = &fof_rat_map_;
            vec_ptr = &fof_rat_terms_;
            pfx = "tptp_rat_";
        } else {
            Rational r = parse_real_to_rational(raw, line);
            canonical = r.to_string();
            map_ptr = &fof_real_map_;
            vec_ptr = &fof_real_terms_;
            pfx = "tptp_real_";
        }

        if (auto it = map_ptr->find(canonical); it != map_ptr->end()) {
            return it->second;
        }
        std::string hname = make_unique_fun_name(pfx, canonical);
        solver_.declare_fun(hname, {}, i_sort_);
        Term* t = th_.term(th_.lookup_declared_fun(hname));
        (*map_ptr)[canonical] = t;
        vec_ptr->push_back(t);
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

    Term* int_rational_to_term(const Rational& r) {
        BigInt n = r.numerator();
        bool neg = n.is_negative();
        if (neg) n = -n;
        Term* pos = th_.numeral(n, th_.int_sort());
        if (neg && !n.is_zero()) {
            Term* arg[1] = {pos};
            return th_.term(smtlib::MINUS, arg);
        }
        return pos;
    }

    static Rational eval_round_half_to_even(const Rational& r) {
        Rational f = r.floor();
        Rational frac = r - f;
        Rational half = Rational::value_of(1, 2);
        if (frac < half) return f;
        if (frac > half) return f + Rational::one();
        // Exact tie: round to even integer.
        return (f / Rational::two()).is_integral() ? f : (f + Rational::one());
    }

    Term* rational_to_real_term(const Rational& r) {
        BigInt num = r.numerator();
        BigInt den = r.denominator();
        bool neg = num.is_negative();
        if (neg) num = -num;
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

    Term* make_rat_literal(std::string_view raw, uint32_t line) {
        return rational_to_real_term(parse_rat_to_rational(raw, line));
    }

    Term* make_real_literal(std::string_view raw, uint32_t line) {
        return rational_to_real_term(parse_real_to_rational(raw, line));
    }

    void check_same_numeric_sort(const TypedTerm& a, const TypedTerm& b, std::string_view op, uint32_t line) {
        if (!is_numeric_kind(a.kind) || !same_tptp_sort(a, b)) {
            throw TptpTranslationError("Sort mismatch in '" + std::string(op) + "' at line " +
                                       std::to_string(line) + ": got " + format_tptp_sort(a.sort, a.kind) +
                                       " and " + format_tptp_sort(b.sort, b.kind));
        }
    }

    FunctionSymbol* get_div0_uf(std::string_view op, TptpSortKind sk, Sort* sort) {
        std::string key = std::string(op) + "#" + sort_kind_tag(sk);
        if (auto it = div0_funs_.find(key); it != div0_funs_.end()) {
            return it->second;
        }
        std::string hname = make_unique_fun_name("tptp_div0_", key);
        Sort* ps[1] = {sort};
        solver_.declare_fun(hname, ps, sort);
        FunctionSymbol* fs = th_.lookup_declared_fun(hname);
        div0_funs_[std::move(key)] = fs;
        return fs;
    }

    template <typename Fn>
    Term* guard_div_by_zero(std::string_view op,
                            TptpSortKind sk,
                            Sort* sort,
                            Term* x,
                            Term* y,
                            Fn&& build_nonzero) {
        if (is_zero_const_term(y)) {
            return th_.term(get_div0_uf(op, sk, sort), x);
        }
        if (is_nonzero_const_term(y)) {
            return build_nonzero();
        }
        Term* zero = th_.numeral(0, sort);
        return th_.mk_ite(th_.mk_eq(y, zero),
                          th_.term(get_div0_uf(op, sk, sort), x),
                          build_nonzero());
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

    TypedTerm translate_defined_term(const TptpTerm& t,
                                     VarEnv& env,
                                     TptpLang lang) {
        const std::string& nm = t.name;
        if (nm == "$true" && t.args.empty()) return {th_.true_term(), th_.bool_sort(), TptpSortKind::Other};
        if (nm == "$false" && t.args.empty()) return {th_.false_term(), th_.bool_sort(), TptpSortKind::Other};

        std::vector<TypedTerm> targs;
        targs.reserve(t.args.size());
        for (const auto& a : t.args) targs.push_back(translate_term(*a, env, lang));

        if (nm == "$uminus") {
            if (targs.size() != 1 || !is_numeric_kind(targs[0].kind)) {
                throw TptpTranslationError("Invalid arguments to '$uminus' at line " + std::to_string(t.line));
            }
            Term* res = th_.term(smtlib::MINUS, std::array<Term*, 1>{targs[0].term});
            return {res, targs[0].sort, targs[0].kind};
        }
        if (nm == "$sum" || nm == "$difference" || nm == "$product") {
            if (targs.size() != 2) {
                throw TptpTranslationError("Expected 2 arguments to '" + nm + "' at line " + std::to_string(t.line));
            }
            check_same_numeric_sort(targs[0], targs[1], nm, t.line);
            if (nm == "$product" && targs[0].kind == TptpSortKind::Rat &&
                !is_const_numeric_term(targs[0].term) && !is_const_numeric_term(targs[1].term)) {
                throw TptpGaveUpError("Nonlinear $rat multiplication is not supported over SMT-LIB Real");
            }
            const char* smt_op = (nm == "$sum") ? smtlib::PLUS
                               : (nm == "$difference") ? smtlib::MINUS
                                                       : smtlib::MUL;
            Term* res = th_.term(smt_op, std::array<Term*, 2>{targs[0].term, targs[1].term});
            return {res, targs[0].sort, targs[0].kind};
        }
        if (nm == "$quotient") {
            if (targs.size() != 2 ||
                (targs[0].kind != TptpSortKind::Rat && targs[0].kind != TptpSortKind::Real) ||
                !same_tptp_sort(targs[0], targs[1])) {
                throw TptpTranslationError("'$quotient' expects 2 matching $rat or $real arguments at line " +
                                           std::to_string(t.line));
            }
            if (targs[0].kind == TptpSortKind::Rat && !is_const_numeric_term(targs[1].term)) {
                throw TptpGaveUpError("Nonlinear $rat division is not supported over SMT-LIB Real");
            }
            Term* res = guard_div_by_zero(
                "quotient", targs[0].kind, targs[0].sort, targs[0].term, targs[1].term,
                [&]() { return th_.term(smtlib::DIVIDE, std::array<Term*, 2>{targs[0].term, targs[1].term}); });
            return {res, targs[0].sort, targs[0].kind};
        }
        if (nm == "$quotient_e" || nm == "$remainder_e" ||
            nm == "$quotient_f" || nm == "$remainder_f" ||
            nm == "$quotient_t" || nm == "$remainder_t") {
            if (targs.size() != 2) {
                throw TptpTranslationError("Expected 2 arguments to '" + nm + "' at line " + std::to_string(t.line));
            }
            check_same_numeric_sort(targs[0], targs[1], nm, t.line);
            const TptpSortKind sk = targs[0].kind;
            Sort* s = targs[0].sort;
            Term* x = targs[0].term;
            Term* y = targs[1].term;
            if (sk == TptpSortKind::Rat && !is_const_numeric_term(y)) {
                throw TptpGaveUpError("Nonlinear $rat division is not supported over SMT-LIB Real");
            }
            // Exact constant folding for non-zero constant divisor (div-by-0 ALWAYS stays
            // uninterpreted via guard_div_by_zero -> get_div0_uf).
            Rational rx, ry;
            if (eval_const_rational(x, rx) && eval_const_rational(y, ry) && !ry.is_zero()) {
                Rational q = rx / ry;
                Rational q_int;
                if (nm == "$quotient_e" || nm == "$remainder_e") {
                    q_int = (ry.signum() > 0) ? q.floor() : q.ceil();
                } else if (nm == "$quotient_f" || nm == "$remainder_f") {
                    q_int = q.floor();
                } else {
                    q_int = q.is_negative() ? q.ceil() : q.floor();
                }
                const bool is_rem = (nm[1] == 'r');
                Rational ans = is_rem ? (rx - ry * q_int) : q_int;
                Term* folded = (sk == TptpSortKind::Int) ? int_rational_to_term(ans)
                                                         : rational_to_real_term(ans);
                return {folded, s, sk};
            }
            std::string_view op_tag = std::string_view(nm).substr(1); // strip leading '$'
            Term* res = nullptr;
            if (sk == TptpSortKind::Int) {
                res = guard_div_by_zero(op_tag, sk, s, x, y, [&]() -> Term* {
                    if (nm == "$quotient_e") return th_.term(smtlib::DIV, std::array<Term*, 2>{x, y});
                    if (nm == "$remainder_e") return th_.term(smtlib::MOD, std::array<Term*, 2>{x, y});
                    if (nm == "$quotient_f") return mk_int_quotient_f(x, y);
                    if (nm == "$remainder_f") {
                        Term* qf = mk_int_quotient_f(x, y);
                        return th_.term(smtlib::MINUS, std::array<Term*, 2>{
                            x, th_.term(smtlib::MUL, std::array<Term*, 2>{y, qf})});
                    }
                    if (nm == "$quotient_t") return mk_int_quotient_t(x, y);
                    Term* qt = mk_int_quotient_t(x, y);
                    return th_.term(smtlib::MINUS, std::array<Term*, 2>{
                        x, th_.term(smtlib::MUL, std::array<Term*, 2>{y, qt})});
                });
            } else {
                res = guard_div_by_zero(op_tag, sk, s, x, y, [&]() -> Term* {
                    if (nm == "$quotient_e") return mk_real_quotient_e(x, y);
                    if (nm == "$remainder_e") {
                        Term* qe = mk_real_quotient_e(x, y);
                        return th_.term(smtlib::MINUS, std::array<Term*, 2>{
                            x, th_.term(smtlib::MUL, std::array<Term*, 2>{y, qe})});
                    }
                    if (nm == "$quotient_f") return mk_real_quotient_f(x, y);
                    if (nm == "$remainder_f") {
                        Term* qf = mk_real_quotient_f(x, y);
                        return th_.term(smtlib::MINUS, std::array<Term*, 2>{
                            x, th_.term(smtlib::MUL, std::array<Term*, 2>{y, qf})});
                    }
                    if (nm == "$quotient_t") return mk_real_quotient_t(x, y);
                    Term* qt = mk_real_quotient_t(x, y);
                    return th_.term(smtlib::MINUS, std::array<Term*, 2>{
                        x, th_.term(smtlib::MUL, std::array<Term*, 2>{y, qt})});
                });
            }
            return {res, s, sk};
        }
        if (nm == "$to_int") {
            if (targs.size() != 1 || !is_numeric_kind(targs[0].kind)) {
                throw TptpTranslationError("'$to_int' expects 1 numeric argument at line " + std::to_string(t.line));
            }
            if (targs[0].kind == TptpSortKind::Int) return targs[0];
            Rational rv;
            if (eval_const_rational(targs[0].term, rv)) {
                return {int_rational_to_term(rv.floor()), th_.int_sort(), TptpSortKind::Int};
            }
            Term* res = th_.term(smtlib::TO_INT, std::array<Term*, 1>{targs[0].term});
            return {res, th_.int_sort(), TptpSortKind::Int};
        }
        if (nm == "$to_real") {
            if (targs.size() != 1 || !is_numeric_kind(targs[0].kind)) {
                throw TptpTranslationError("'$to_real' expects 1 numeric argument at line " + std::to_string(t.line));
            }
            if (targs[0].kind == TptpSortKind::Real) return targs[0];
            if (targs[0].kind == TptpSortKind::Rat) {
                return {targs[0].term, th_.real_sort(), TptpSortKind::Real};
            }
            Term* res = th_.term(smtlib::TO_REAL, std::array<Term*, 1>{targs[0].term});
            return {res, th_.real_sort(), TptpSortKind::Real};
        }
        if (nm == "$to_rat") {
            if (targs.size() != 1 || !is_numeric_kind(targs[0].kind)) {
                throw TptpTranslationError("'$to_rat' expects 1 numeric argument at line " + std::to_string(t.line));
            }
            if (targs[0].kind == TptpSortKind::Rat) return targs[0];
            if (targs[0].kind == TptpSortKind::Int) {
                Term* res = th_.term(smtlib::TO_REAL, std::array<Term*, 1>{targs[0].term});
                return {res, th_.real_sort(), TptpSortKind::Rat};
            }
            // $real -> $rat is only exact for provably rational literals over SMT-LIB Real.
            if (is_const_numeric_term(targs[0].term)) {
                return {targs[0].term, th_.real_sort(), TptpSortKind::Rat};
            }
            throw TptpGaveUpError("'$to_rat' on non-constant $real is not supported over SMT-LIB Real");
        }
        if (nm == "$floor" || nm == "$ceiling" || nm == "$truncate" || nm == "$round") {
            if (targs.size() != 1 || !is_numeric_kind(targs[0].kind)) {
                throw TptpTranslationError("'" + nm + "' expects 1 numeric argument at line " + std::to_string(t.line));
            }
            if (targs[0].kind == TptpSortKind::Int) return targs[0];
            Rational rv;
            if (eval_const_rational(targs[0].term, rv)) {
                Rational ans;
                if (nm == "$floor") ans = rv.floor();
                else if (nm == "$ceiling") ans = rv.ceil();
                else if (nm == "$truncate") ans = rv.is_negative() ? rv.ceil() : rv.floor();
                else ans = eval_round_half_to_even(rv);
                return {rational_to_real_term(ans), targs[0].sort, targs[0].kind};
            }
            Term* res = nullptr;
            if (nm == "$floor") res = mk_real_floor(targs[0].term);
            else if (nm == "$ceiling") res = mk_real_ceiling(targs[0].term);
            else if (nm == "$truncate") res = mk_real_truncate(targs[0].term);
            else res = mk_real_round(targs[0].term);
            return {res, targs[0].sort, targs[0].kind};
        }
        throw TptpTranslationError("Unsupported TPTP defined term '" + nm + "' at line " + std::to_string(t.line));
    }

    TypedTerm translate_term(const TptpTerm& t,
                             VarEnv& env,
                             TptpLang lang) {
        switch (t.kind) {
            case TptpTerm::Kind::Var: {
                auto it = env.find(t.name);
                if (it == env.end()) {
                    throw TptpTranslationError("Unbound variable '" + t.name + "' in formula '" +
                                               cur_formula_name_ + "' at line " + std::to_string(t.line));
                }
                return {it->second.tv, it->second.tv->sort(), it->second.kind};
            }
            case TptpTerm::Kind::DistinctObj:
                return {get_distinct_obj_term(t.name), i_sort_, TptpSortKind::Other};
            case TptpTerm::Kind::IntLit:
                if (lang != TptpLang::TFF) {
                    return {get_fof_num_term(t.kind, t.name, t.line), i_sort_, TptpSortKind::Other};
                }
                return {make_int_literal(t.name), th_.int_sort(), TptpSortKind::Int};
            case TptpTerm::Kind::RatLit:
                if (lang != TptpLang::TFF) {
                    return {get_fof_num_term(t.kind, t.name, t.line), i_sort_, TptpSortKind::Other};
                }
                return {make_rat_literal(t.name, t.line), th_.real_sort(), TptpSortKind::Rat};
            case TptpTerm::Kind::RealLit:
                if (lang != TptpLang::TFF) {
                    return {get_fof_num_term(t.kind, t.name, t.line), i_sort_, TptpSortKind::Other};
                }
                return {make_real_literal(t.name, t.line), th_.real_sort(), TptpSortKind::Real};
            case TptpTerm::Kind::Ite: {
                Term* cond = translate_formula(*t.ite_cond, env, lang);
                TypedTerm t_br = translate_term(*t.args[0], env, lang);
                TypedTerm e_br = translate_term(*t.args[1], env, lang);
                if (!same_tptp_sort(t_br, e_br)) {
                    throw TptpTranslationError("Sort mismatch in $ite branches at line " +
                                               std::to_string(t.line) + ": " +
                                               format_tptp_sort(t_br.sort, t_br.kind) + " vs " +
                                               format_tptp_sort(e_br.sort, e_br.kind));
                }
                return {th_.mk_ite(cond, t_br.term, e_br.term), t_br.sort, t_br.kind};
            }
            case TptpTerm::Kind::Let: {
                // TPTP $let bindings are simultaneous (parallel): evaluate ALL RHSes
                // in the enclosing scope before installing any new local bindings.
                std::vector<std::pair<std::string, TypedTerm>> eval_terms;
                std::vector<std::pair<std::string, Term*>> eval_forms;
                for (const auto& b : t.let_bindings) {
                    if (!b.params.empty() || !b.type.arg_sorts.empty() || !b.type.arg_types.empty()) {
                        throw TptpGaveUpError("Parameterized $let definitions are not supported");
                    }
                    if (b.form_def) {
                        eval_forms.emplace_back(b.name, translate_formula(*b.form_def, env, lang));
                    } else if (b.term_def) {
                        TypedTerm tv = translate_term(*b.term_def, env, lang);
                        if (!b.type.ret_sort.empty()) {
                            Sort* exp_s = resolve_sort(b.type.ret_sort, b.line);
                            TptpSortKind exp_k = sort_kind_from_name(b.type.ret_sort);
                            if (tv.kind != exp_k || !tv.sort->real_sort()->equals_sort(exp_s->real_sort())) {
                                throw TptpTranslationError("Sort mismatch in $let binding for '" + b.name +
                                                           "' at line " + std::to_string(b.line));
                            }
                        }
                        eval_terms.emplace_back(b.name, tv);
                    }
                }
                struct SavedTermLet {
                    std::string name;
                    bool had_prev = false;
                    TypedTerm prev;
                };
                struct SavedFormLet {
                    std::string name;
                    bool had_prev = false;
                    Term* prev = nullptr;
                };
                std::vector<SavedTermLet> saved_t;
                std::vector<SavedFormLet> saved_f;
                for (const auto& [nm, fv] : eval_forms) {
                    auto it = let_form_env_.find(nm);
                    if (it != let_form_env_.end()) {
                        saved_f.push_back({nm, true, it->second});
                        it->second = fv;
                    } else {
                        saved_f.push_back({nm, false, nullptr});
                        let_form_env_.emplace(nm, fv);
                    }
                }
                for (const auto& [nm, tv] : eval_terms) {
                    auto it = let_term_env_.find(nm);
                    if (it != let_term_env_.end()) {
                        saved_t.push_back({nm, true, it->second});
                        it->second = tv;
                    } else {
                        saved_t.push_back({nm, false, TypedTerm{}});
                        let_term_env_.emplace(nm, tv);
                    }
                }
                struct LetRestoreGuard {
                    std::unordered_map<std::string, TypedTerm>& te;
                    std::unordered_map<std::string, Term*>& fe;
                    const std::vector<SavedTermLet>& st;
                    const std::vector<SavedFormLet>& sf;
                    ~LetRestoreGuard() {
                        for (auto it = st.rbegin(); it != st.rend(); ++it) {
                            if (it->had_prev) te[it->name] = it->prev;
                            else te.erase(it->name);
                        }
                        for (auto it = sf.rbegin(); it != sf.rend(); ++it) {
                            if (it->had_prev) fe[it->name] = it->prev;
                            else fe.erase(it->name);
                        }
                    }
                } let_guard{let_term_env_, let_form_env_, saved_t, saved_f};
                return translate_term(*t.args[0], env, lang);
            }
            case TptpTerm::Kind::App: {
                if (t.is_defined) {
                    return translate_defined_term(t, env, lang);
                }
                if (t.args.empty()) {
                    if (auto lit = let_term_env_.find(t.name); lit != let_term_env_.end()) {
                        return lit->second;
                    }
                }
                auto [fs, info] = get_or_declare_symbol(
                    t.name, static_cast<uint32_t>(t.args.size()), /*is_pred=*/false, t.line);
                std::vector<Term*> args;
                args.reserve(t.args.size());
                for (size_t i = 0; i < t.args.size(); ++i) {
                    TypedTerm arg = translate_term(*t.args[i], env, lang);
                    Sort* exp_sort = fs->param_sorts()[i]->real_sort();
                    TptpSortKind exp_kind = info ? info->param_kinds[i] : TptpSortKind::Other;
                    if (arg.kind != exp_kind || !arg.sort->real_sort()->equals_sort(exp_sort)) {
                        throw TptpTranslationError("Argument " + std::to_string(i + 1) +
                                                   " sort mismatch in call to '" + t.name + "' at line " +
                                                   std::to_string(t.line) + ": expected " +
                                                   format_tptp_sort(exp_sort, exp_kind) + ", got " +
                                                   format_tptp_sort(arg.sort, arg.kind));
                    }
                    args.push_back(arg.term);
                }
                TptpSortKind ret_kind = info ? info->ret_kind : TptpSortKind::Other;
                return {th_.term(fs, args), fs->return_sort(), ret_kind};
            }
        }
        throw TptpTranslationError("Internal error: unknown TptpTerm kind");
    }

    Term* translate_defined_pred(const TptpFormula& f,
                                 VarEnv& env,
                                 TptpLang lang) {
        const std::string& nm = f.pred_name;
        std::vector<TypedTerm> targs;
        targs.reserve(f.term_args.size());
        for (const auto& a : f.term_args) targs.push_back(translate_term(*a, env, lang));

        if (nm == "$less" || nm == "$lesseq" || nm == "$greater" || nm == "$greatereq") {
            if (targs.size() != 2) {
                throw TptpTranslationError("Expected 2 arguments to '" + nm + "' at line " + std::to_string(f.line));
            }
            check_same_numeric_sort(targs[0], targs[1], nm, f.line);
            const char* smt_op = (nm == "$less") ? smtlib::LT
                               : (nm == "$lesseq") ? smtlib::LEQ
                               : (nm == "$greater") ? smtlib::GT
                                                    : smtlib::GEQ;
            return th_.term(smt_op, std::array<Term*, 2>{targs[0].term, targs[1].term});
        }
        if (nm == "$distinct") {
            if (targs.size() < 2) return th_.true_term();
            std::vector<Term*> raw_args;
            raw_args.reserve(targs.size());
            raw_args.push_back(targs[0].term);
            for (size_t i = 1; i < targs.size(); ++i) {
                if (!same_tptp_sort(targs[0], targs[i])) {
                    throw TptpTranslationError("Sort mismatch in '$distinct' at line " + std::to_string(f.line));
                }
                raw_args.push_back(targs[i].term);
            }
            return th_.mk_distinct(raw_args);
        }
        if (nm == "$is_int") {
            if (targs.size() != 1 || !is_numeric_kind(targs[0].kind)) {
                throw TptpTranslationError("'$is_int' expects 1 numeric argument at line " + std::to_string(f.line));
            }
            if (targs[0].kind == TptpSortKind::Int) return th_.true_term();
            return th_.term(smtlib::IS_INT, std::array<Term*, 1>{targs[0].term});
        }
        if (nm == "$is_rat") {
            if (targs.size() != 1 || !is_numeric_kind(targs[0].kind)) {
                throw TptpTranslationError("'$is_rat' expects 1 numeric argument at line " + std::to_string(f.line));
            }
            if (targs[0].kind == TptpSortKind::Int || targs[0].kind == TptpSortKind::Rat) {
                return th_.true_term();
            }
            if (is_const_numeric_term(targs[0].term)) {
                return th_.true_term();
            }
            // Sound UNSAT-only over-approximation: model `$is_rat` on non-constant `$real`
            // as an uninterpreted predicate Real -> Bool and suppress SAT -> GaveUp.
            if (!is_rat_real_fn_) {
                std::string hname = make_unique_fun_name("tptp_is_rat_", "real");
                Sort* ps[1] = {th_.real_sort()};
                solver_.declare_fun(hname, ps, th_.bool_sort());
                is_rat_real_fn_ = th_.lookup_declared_fun(hname);
            }
            has_unmodeled_approx_ = true;
            return th_.term(is_rat_real_fn_, targs[0].term);
        }
        throw TptpTranslationError("Unsupported TPTP defined predicate '" + nm + "' at line " +
                                   std::to_string(f.line));
    }

    Term* translate_formula(const TptpFormula& f,
                            VarEnv& env,
                            TptpLang lang,
                            bool negated = false) {
        auto maybe_neg = [&](Term* t) -> Term* {
            return negated ? th_.mk_not(t) : t;
        };
        switch (f.kind) {
            case TptpFormula::Kind::True:
                return negated ? th_.false_term() : th_.true_term();
            case TptpFormula::Kind::False:
                return negated ? th_.true_term() : th_.false_term();
            case TptpFormula::Kind::BoolVar: {
                auto it = env.find(f.pred_name);
                if (it == env.end()) {
                    throw TptpTranslationError("Unbound variable '" + f.pred_name + "' in formula '" +
                                               cur_formula_name_ + "' at line " + std::to_string(f.line));
                }
                if (!it->second.tv->sort()->real_sort()->is_bool_sort()) {
                    throw TptpTranslationError("Non-boolean variable '" + f.pred_name +
                                               "' used in formula position at line " + std::to_string(f.line));
                }
                return maybe_neg(it->second.tv);
            }
            case TptpFormula::Kind::Pred: {
                if (f.is_defined_pred) {
                    return maybe_neg(translate_defined_pred(f, env, lang));
                }
                if (f.term_args.empty()) {
                    if (auto lfit = let_form_env_.find(f.pred_name); lfit != let_form_env_.end()) {
                        return maybe_neg(lfit->second);
                    }
                }
                auto [fs, info] = get_or_declare_symbol(
                    f.pred_name, static_cast<uint32_t>(f.term_args.size()), /*is_pred=*/true, f.line);
                std::vector<Term*> args;
                args.reserve(f.term_args.size());
                for (size_t i = 0; i < f.term_args.size(); ++i) {
                    TypedTerm arg = translate_term(*f.term_args[i], env, lang);
                    Sort* exp_sort = fs->param_sorts()[i]->real_sort();
                    TptpSortKind exp_kind = info ? info->param_kinds[i] : TptpSortKind::Other;
                    if (arg.kind != exp_kind || !arg.sort->real_sort()->equals_sort(exp_sort)) {
                        throw TptpTranslationError("Argument " + std::to_string(i + 1) +
                                                   " sort mismatch in predicate '" + f.pred_name + "' at line " +
                                                   std::to_string(f.line) + ": expected " +
                                                   format_tptp_sort(exp_sort, exp_kind) + ", got " +
                                                   format_tptp_sort(arg.sort, arg.kind));
                    }
                    args.push_back(arg.term);
                }
                return maybe_neg(th_.term(fs, args));
            }
            case TptpFormula::Kind::Eq:
            case TptpFormula::Kind::Neq: {
                TypedTerm lhs = translate_term(*f.term_args[0], env, lang);
                TypedTerm rhs = translate_term(*f.term_args[1], env, lang);
                if (!same_tptp_sort(lhs, rhs)) {
                    throw TptpTranslationError("Sort mismatch in equality at line " +
                                               std::to_string(f.line) + ": " +
                                               format_tptp_sort(lhs.sort, lhs.kind) + " vs " +
                                               format_tptp_sort(rhs.sort, rhs.kind));
                }
                Term* eq = th_.mk_eq(lhs.term, rhs.term);
                const bool want_eq = ((f.kind == TptpFormula::Kind::Eq) != negated);
                return want_eq ? eq : th_.mk_not(eq);
            }
            case TptpFormula::Kind::Not:
                return translate_formula(*f.sub[0], env, lang, !negated);
            case TptpFormula::Kind::And: {
                std::vector<Term*> args;
                args.reserve(f.sub.size());
                for (const auto& s : f.sub) args.push_back(translate_formula(*s, env, lang, negated));
                return negated ? th_.mk_or(args) : th_.mk_and(args);
            }
            case TptpFormula::Kind::Or: {
                std::vector<Term*> args;
                args.reserve(f.sub.size());
                for (const auto& s : f.sub) args.push_back(translate_formula(*s, env, lang, negated));
                return negated ? th_.mk_and(args) : th_.mk_or(args);
            }
            case TptpFormula::Kind::Implies: {
                if (negated) {
                    Term* a = translate_formula(*f.sub[0], env, lang, false);
                    Term* nb = translate_formula(*f.sub[1], env, lang, true);
                    return th_.mk_and(a, nb);
                }
                Term* a = translate_formula(*f.sub[0], env, lang, false);
                Term* b = translate_formula(*f.sub[1], env, lang, false);
                return th_.mk_implies(a, b);
            }
            case TptpFormula::Kind::ReverseImplies: {
                // `A <= B` means `B => A`.
                if (negated) {
                    Term* na = translate_formula(*f.sub[0], env, lang, true);
                    Term* b = translate_formula(*f.sub[1], env, lang, false);
                    return th_.mk_and(b, na);
                }
                Term* a = translate_formula(*f.sub[0], env, lang, false);
                Term* b = translate_formula(*f.sub[1], env, lang, false);
                return th_.mk_implies(b, a);
            }
            case TptpFormula::Kind::Iff: {
                Term* a = translate_formula(*f.sub[0], env, lang, false);
                Term* b = translate_formula(*f.sub[1], env, lang, false);
                return maybe_neg(th_.mk_eq(a, b));
            }
            case TptpFormula::Kind::Xor: {
                Term* a = translate_formula(*f.sub[0], env, lang, false);
                Term* b = translate_formula(*f.sub[1], env, lang, false);
                return maybe_neg(th_.mk_xor(a, b));
            }
            case TptpFormula::Kind::Nand: {
                if (negated) {
                    Term* a = translate_formula(*f.sub[0], env, lang, false);
                    Term* b = translate_formula(*f.sub[1], env, lang, false);
                    return th_.mk_and(a, b);
                }
                Term* na = translate_formula(*f.sub[0], env, lang, true);
                Term* nb = translate_formula(*f.sub[1], env, lang, true);
                return th_.mk_or(na, nb);
            }
            case TptpFormula::Kind::Nor: {
                if (negated) {
                    Term* a = translate_formula(*f.sub[0], env, lang, false);
                    Term* b = translate_formula(*f.sub[1], env, lang, false);
                    return th_.mk_or(a, b);
                }
                Term* na = translate_formula(*f.sub[0], env, lang, true);
                Term* nb = translate_formula(*f.sub[1], env, lang, true);
                return th_.mk_and(na, nb);
            }
            case TptpFormula::Kind::Ite: {
                Term* c = translate_formula(*f.sub[0], env, lang, false);
                Term* t = translate_formula(*f.sub[1], env, lang, false);
                Term* e = translate_formula(*f.sub[2], env, lang, false);
                return maybe_neg(th_.mk_ite(c, t, e));
            }
            case TptpFormula::Kind::Let: {
                // TPTP $let bindings are simultaneous (parallel): evaluate ALL RHSes
                // in the enclosing scope before installing any new local bindings.
                std::vector<std::pair<std::string, TypedTerm>> eval_terms;
                std::vector<std::pair<std::string, Term*>> eval_forms;
                for (const auto& b : f.let_bindings) {
                    if (!b.params.empty() || !b.type.arg_sorts.empty() || !b.type.arg_types.empty()) {
                        throw TptpGaveUpError("Parameterized $let definitions are not supported");
                    }
                    if (b.form_def) {
                        eval_forms.emplace_back(b.name, translate_formula(*b.form_def, env, lang, false));
                    } else if (b.term_def) {
                        TypedTerm tv = translate_term(*b.term_def, env, lang);
                        if (!b.type.ret_sort.empty()) {
                            Sort* exp_s = resolve_sort(b.type.ret_sort, b.line);
                            TptpSortKind exp_k = sort_kind_from_name(b.type.ret_sort);
                            if (tv.kind != exp_k || !tv.sort->real_sort()->equals_sort(exp_s->real_sort())) {
                                throw TptpTranslationError("Sort mismatch in $let binding for '" + b.name +
                                                           "' at line " + std::to_string(b.line));
                            }
                        }
                        eval_terms.emplace_back(b.name, tv);
                    }
                }
                struct SavedTermLet {
                    std::string name;
                    bool had_prev = false;
                    TypedTerm prev;
                };
                struct SavedFormLet {
                    std::string name;
                    bool had_prev = false;
                    Term* prev = nullptr;
                };
                std::vector<SavedTermLet> saved_t;
                std::vector<SavedFormLet> saved_f;
                for (const auto& [nm, fv] : eval_forms) {
                    auto it = let_form_env_.find(nm);
                    if (it != let_form_env_.end()) {
                        saved_f.push_back({nm, true, it->second});
                        it->second = fv;
                    } else {
                        saved_f.push_back({nm, false, nullptr});
                        let_form_env_.emplace(nm, fv);
                    }
                }
                for (const auto& [nm, tv] : eval_terms) {
                    auto it = let_term_env_.find(nm);
                    if (it != let_term_env_.end()) {
                        saved_t.push_back({nm, true, it->second});
                        it->second = tv;
                    } else {
                        saved_t.push_back({nm, false, TypedTerm{}});
                        let_term_env_.emplace(nm, tv);
                    }
                }
                struct LetRestoreGuard {
                    std::unordered_map<std::string, TypedTerm>& te;
                    std::unordered_map<std::string, Term*>& fe;
                    const std::vector<SavedTermLet>& st;
                    const std::vector<SavedFormLet>& sf;
                    ~LetRestoreGuard() {
                        for (auto it = st.rbegin(); it != st.rend(); ++it) {
                            if (it->had_prev) te[it->name] = it->prev;
                            else te.erase(it->name);
                        }
                        for (auto it = sf.rbegin(); it != sf.rend(); ++it) {
                            if (it->had_prev) fe[it->name] = it->prev;
                            else fe.erase(it->name);
                        }
                    }
                } let_guard{let_term_env_, let_form_env_, saved_t, saved_f};
                return translate_formula(*f.sub[0], env, lang, negated);
            }
            case TptpFormula::Kind::Forall:
            case TptpFormula::Kind::Exists: {
                struct SavedVar {
                    std::string name;
                    bool had_prev = false;
                    BoundVarInfo prev;
                };
                std::vector<SavedVar> saved;
                saved.reserve(f.bound_vars.size());
                // Deduplicate same-name variables in a single binder list (later occurrence shadows earlier).
                std::unordered_map<std::string, TermVariable*> local_last;
                std::vector<std::string> order;
                order.reserve(f.bound_vars.size());
                for (const auto& bv : f.bound_vars) {
                    Sort* s = resolve_sort(bv.sort_name, bv.line);
                    if (s->real_sort()->equals_sort(i_sort_->real_sort())) reg_.used_i_sort = true;
                    TptpSortKind sk = sort_kind_from_name(bv.sort_name);
                    TermVariable* tv = th_.create_fresh_term_variable(bv.name, s);
                    BoundVarInfo bvi{tv, sk};
                    auto it = env.find(bv.name);
                    if (it != env.end()) {
                        saved.push_back({bv.name, true, it->second});
                        it->second = bvi;
                    } else {
                        saved.push_back({bv.name, false, BoundVarInfo{}});
                        env.emplace(bv.name, bvi);
                    }
                    if (local_last.find(bv.name) == local_last.end()) {
                        order.push_back(bv.name);
                    }
                    local_last[bv.name] = tv;
                }

                std::vector<TermVariable*> bound_tvs;
                bound_tvs.reserve(order.size());
                for (const auto& nm : order) bound_tvs.push_back(local_last[nm]);

                Term* body = translate_formula(*f.sub[0], env, lang, negated);

                // Restore shadowed bindings in reverse order.
                for (auto it = saved.rbegin(); it != saved.rend(); ++it) {
                    if (it->had_prev) env[it->name] = it->prev;
                    else env.erase(it->name);
                }

                const bool make_forall = ((f.kind == TptpFormula::Kind::Forall) != negated);
                return make_forall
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
    std::unordered_map<std::string, ExplicitFunInfo> explicit_funs_;
    std::unordered_map<ImplicitSymKey, FunctionSymbol*, ImplicitSymKeyHash> implicit_funs_;
    std::unordered_map<std::string, FunctionSymbol*> div0_funs_;
    std::unordered_map<std::string, Term*> distinct_obj_map_;
    std::vector<Term*> distinct_obj_terms_;
    std::unordered_map<std::string, Term*> fof_int_map_;
    std::vector<Term*> fof_int_terms_;
    std::unordered_map<std::string, Term*> fof_rat_map_;
    std::vector<Term*> fof_rat_terms_;
    std::unordered_map<std::string, Term*> fof_real_map_;
    std::vector<Term*> fof_real_terms_;
    std::unordered_set<std::string> used_sort_names_;
    std::unordered_set<std::string> used_fun_names_;
    std::unordered_map<std::string, TypedTerm> let_term_env_;
    std::unordered_map<std::string, Term*> let_form_env_;
    FunctionSymbol* is_rat_real_fn_ = nullptr;
    bool has_unmodeled_approx_ = false;
    TptpSymbolRegistry reg_;
};

// ---- SZS FiniteModel Emitter ----

void emit_szs_finite_model(std::ostream& out,
                           std::string_view source_label,
                           HelixSolver& solver,
                           const OptionMap& options,
                           const TptpSymbolRegistry& reg,
                           bool is_pure_fo) {
    Theory& th = solver.theory();
    std::vector<std::pair<Sort*, std::vector<Term*>>> raw_universes;
    std::vector<ModelBuilder::FuncInterpData> raw_interps;
    std::function<Term*(Term*)> eval_fn;

    if (const fmb::FmbSolver* fmb = solver.active_fmb_solver()) {
        raw_universes = fmb->get_model_sort_universes();
        raw_interps = fmb->get_model_func_interps(th);
        eval_fn = [fmb, &th](Term* t) -> Term* { return fmb->evaluate(th, t); };
    } else if (is_pure_fo && (options.produce_models() || options.model_check_mode())) {
        try {
            raw_universes = solver.get_model_sort_universes();
            raw_interps = solver.get_model_func_interps();
            eval_fn = [&solver](Term* t) -> Term* {
                std::array<Term*, 1> arr{t};
                auto res = solver.get_value(arr);
                return res.empty() ? nullptr : res[0].value;
            };
        } catch (...) {
            return;
        }
    } else {
        return;
    }

    // Index sort universes by canonical real_sort().
    std::unordered_map<const Sort*, std::vector<Term*>> sort_elems;
    std::unordered_map<const Sort*, std::unordered_set<Term*>> sort_elem_sets;
    std::vector<const Sort*> active_sorts;
    std::unordered_set<const Sort*> active_sort_set;

    auto ensure_sort_tracked = [&](const Sort* rs) {
        if (!rs || rs->is_bool_sort()) return;
        auto sit = reg.sort_to_tptp.find(rs);
        if (sit == reg.sort_to_tptp.end()) return;
        if (reg.is_typed_tff && sit->second == "$i" && !reg.used_i_sort) return;
        if (active_sort_set.insert(rs).second) {
            active_sorts.push_back(rs);
        }
    };

    auto add_elem = [&](const Sort* rs, Term* e) {
        if (!rs || !e || rs->is_bool_sort()) return;
        ensure_sort_tracked(rs);
        if (!active_sort_set.count(rs)) return;
        if (sort_elem_sets[rs].insert(e).second) {
            sort_elems[rs].push_back(e);
        }
    };

    for (const auto& [s, elems] : raw_universes) {
        if (!s) continue;
        const Sort* rs = s->real_sort();
        ensure_sort_tracked(rs);
        for (Term* e : elems) add_elem(rs, e);
    }

    // Ensure every sort referenced by user symbols or in sort_order is tracked.
    for (Sort* s : reg.sort_order) {
        if (!s) continue;
        const Sort* rs = s->real_sort();
        ensure_sort_tracked(rs);
    }
    for (const auto& sym : reg.user_syms) {
        if (!sym.fs) continue;
        for (Sort* ps : sym.fs->param_sorts()) ensure_sort_tracked(ps->real_sort());
        ensure_sort_tracked(sym.fs->return_sort()->real_sort());
    }

    // Map FuncInterpData by FunctionSymbol* and collect any referenced domain elements.
    std::unordered_map<const FunctionSymbol*, const ModelBuilder::FuncInterpData*> interp_map;
    for (const auto& fid : raw_interps) {
        if (!fid.fun) continue;
        interp_map[fid.fun] = &fid;
        const Sort* ret_rs = fid.fun->return_sort()->real_sort();
        if (fid.else_val && !ret_rs->is_bool_sort()) add_elem(ret_rs, fid.else_val);
        for (const auto& fe : fid.entries) {
            for (size_t i = 0; i < fe.args.size() && i < fid.fun->num_params(); ++i) {
                const Sort* prs = fid.fun->param_sorts()[i]->real_sort();
                if (fe.args[i] && !prs->is_bool_sort()) add_elem(prs, fe.args[i]);
            }
            if (fe.ret && !ret_rs->is_bool_sort()) add_elem(ret_rs, fe.ret);
        }
    }

    // Evaluate 0-arity constants upfront so their values are guaranteed in sort_elems.
    std::unordered_map<const FunctionSymbol*, Term*> nullary_vals;
    for (const auto& sym : reg.user_syms) {
        if (!sym.fs || sym.arity != 0) continue;
        Term* val = eval_fn(th.term(sym.fs));
        nullary_vals[sym.fs] = val;
        if (val && !sym.is_pred) {
            add_elem(sym.fs->return_sort()->real_sort(), val);
        }
    }

    // Assign fresh valid TPTP lower-word names to every domain element per sort.
    std::unordered_set<std::string> used_names = reg.reserved_tptp_names;
    std::unordered_map<const Sort*, std::vector<std::string>> sort_elem_names;
    std::unordered_map<const Sort*, std::unordered_map<Term*, std::string>> term_to_elem_name;

    auto alloc_elem_name = [&](const std::string& prefix, size_t idx) -> std::string {
        std::string cand = prefix + std::to_string(idx);
        uint32_t bump = 0;
        while (!used_names.insert(cand).second) {
            cand = prefix + std::to_string(idx) + "_" + std::to_string(++bump);
        }
        return cand;
    };

    for (const Sort* rs : active_sorts) {
        const std::string& tname = reg.sort_to_tptp.at(rs);
        std::string pfx;
        if (!reg.is_typed_tff) {
            pfx = "fmb_";
        } else {
            std::string san = sanitize_ident(tname);
            if (!san.empty() && san[0] == '_' && !tname.empty() && tname[0] == '$') san.erase(0, 1);
            pfx = "fmb_" + san + "_";
        }
        auto& elems = sort_elems[rs];
        auto& names = sort_elem_names[rs];
        if (elems.empty()) {
            names.push_back(alloc_elem_name(pfx, 0));
        } else {
            names.reserve(elems.size());
            for (size_t i = 0; i < elems.size(); ++i) {
                std::string nm = alloc_elem_name(pfx, i);
                term_to_elem_name[rs][elems[i]] = nm;
                names.push_back(std::move(nm));
            }
        }
    }

    std::unordered_set<std::string> used_formula_names;
    auto alloc_fname = [&](const std::string& prefix, std::string_view raw) -> std::string {
        std::string san = sanitize_ident(raw);
        if (!san.empty() && san[0] == '_' && !raw.empty() && raw[0] == '$') san.erase(0, 1);
        std::string base = prefix + san;
        std::string cand = base;
        uint32_t bump = 0;
        while (!used_formula_names.insert(cand).second) {
            cand = base + "_" + std::to_string(++bump);
        }
        return cand;
    };

    const char* lang_kw = reg.is_typed_tff ? "tff" : "fof";
    out << "% SZS output start FiniteModel for " << source_label << "\n";

    // 1. Emit TFF type declarations for finite domain elements and fi_domain axioms.
    for (const Sort* rs : active_sorts) {
        const std::string& tname = reg.sort_to_tptp.at(rs);
        const std::string sort_str = format_tptp_sort_name(tname);
        const auto& names = sort_elem_names[rs];
        if (names.empty()) continue;

        if (reg.is_typed_tff) {
            for (const std::string& en : names) {
                std::string fnm = alloc_fname("", en + "_type");
                out << "tff(" << fnm << ", type, " << en << " : " << sort_str << ").\n";
            }
        }

        std::string dom_fname = alloc_fname("fmb_domain_", tname);
        out << lang_kw << "(" << dom_fname << ", fi_domain, ";
        if (names.size() == 1) {
            if (reg.is_typed_tff) {
                out << "! [X : " << sort_str << "] : (X = " << names[0] << ")";
            } else {
                out << "! [X] : (X = " << names[0] << ")";
            }
        } else {
            out << "( ( ";
            if (reg.is_typed_tff) {
                out << "! [X : " << sort_str << "] : (";
            } else {
                out << "! [X] : (";
            }
            for (size_t i = 0; i < names.size(); ++i) {
                if (i > 0) out << " | ";
                out << "X = " << names[i];
            }
            out << ") )";
            if (names.size() <= 24) {
                for (size_t i = 0; i < names.size(); ++i) {
                    for (size_t j = i + 1; j < names.size(); ++j) {
                        out << " & " << names[i] << " != " << names[j];
                    }
                }
            } else {
                out << " & $distinct(";
                for (size_t i = 0; i < names.size(); ++i) {
                    if (i > 0) out << ", ";
                    out << names[i];
                }
                out << ")";
            }
            out << " )";
        }
        out << ").\n";
    }

    auto lookup_elem_str = [&](const Sort* rs, Term* val) -> std::string {
        if (rs->is_bool_sort()) {
            return (val == th.true_term()) ? "$true" : "$false";
        }
        auto mit = term_to_elem_name.find(rs);
        if (val && mit != term_to_elem_name.end()) {
            auto eit = mit->second.find(val);
            if (eit != mit->second.end()) return eit->second;
        }
        const auto& names = sort_elem_names[rs];
        return names.empty() ? "fmb_0" : names[0];
    };

    // 2. Emit fi_functors and fi_predicates for every user symbol.
    for (const auto& sym : reg.user_syms) {
        if (!sym.fs) continue;
        const Sort* ret_rs = sym.fs->return_sort()->real_sort();
        if (!ret_rs->is_bool_sort() && !active_sort_set.count(ret_rs)) continue;
        bool params_ok = true;
        for (Sort* ps : sym.fs->param_sorts()) {
            const Sort* prs = ps->real_sort();
            if (!prs->is_bool_sort() && !active_sort_set.count(prs)) {
                params_ok = false;
                break;
            }
        }
        if (!params_ok) continue;

        const char* role_kw = sym.is_pred ? "fi_predicates" : "fi_functors";
        const std::string fnm = alloc_fname(sym.is_pred ? "fmb_pred_" : "fmb_fun_", sym.tptp_name);
        const std::string sym_str = format_tptp_atom(sym.tptp_name);

        if (sym.arity == 0) {
            Term* val = nullary_vals[sym.fs];
            out << lang_kw << "(" << fnm << ", " << role_kw << ", ";
            if (sym.is_pred) {
                bool bv = (val == th.true_term());
                out << "(" << sym_str << " <=> " << (bv ? "$true" : "$false") << ")";
            } else {
                out << sym_str << " = " << lookup_elem_str(ret_rs, val);
            }
            out << ").\n";
            continue;
        }

        const ModelBuilder::FuncInterpData* fid = nullptr;
        if (auto iit = interp_map.find(sym.fs); iit != interp_map.end()) {
            fid = iit->second;
        }

        // Compute Cartesian product size of parameter domains.
        uint64_t total_tuples = 1;
        std::vector<size_t> dom_sizes;
        dom_sizes.reserve(sym.arity);
        for (Sort* ps : sym.fs->param_sorts()) {
            const Sort* prs = ps->real_sort();
            size_t dsz = prs->is_bool_sort() ? 2u : sort_elem_names[prs].size();
            if (dsz == 0) dsz = 1;
            dom_sizes.push_back(dsz);
            if (total_tuples <= 64) total_tuples *= dsz;
        }

        auto arg_term_at = [&](size_t param_idx, size_t elem_idx) -> Term* {
            const Sort* prs = sym.fs->param_sorts()[param_idx]->real_sort();
            if (prs->is_bool_sort()) {
                return (elem_idx == 1) ? static_cast<Term*>(th.true_term())
                                       : static_cast<Term*>(th.false_term());
            }
            const auto& elems = sort_elems[prs];
            return (elem_idx < elems.size()) ? elems[elem_idx] : nullptr;
        };

        auto arg_name_at = [&](size_t param_idx, size_t elem_idx) -> std::string {
            const Sort* prs = sym.fs->param_sorts()[param_idx]->real_sort();
            if (prs->is_bool_sort()) {
                return (elem_idx == 1) ? "$true" : "$false";
            }
            const auto& names = sort_elem_names[prs];
            return (elem_idx < names.size()) ? names[elem_idx] : "fmb_0";
        };

        if (total_tuples <= 64) {
            out << lang_kw << "(" << fnm << ", " << role_kw << ", ";
            if (total_tuples > 1) out << "( ";
            std::vector<size_t> coords(sym.arity, 0);
            for (uint64_t t_idx = 0; t_idx < total_tuples; ++t_idx) {
                if (t_idx > 0) out << " & ";
                Term* ret_val = fid ? fid->else_val : nullptr;
                if (fid) {
                    for (const auto& fe : fid->entries) {
                        if (fe.args.size() != sym.arity) continue;
                        bool match = true;
                        for (size_t i = 0; i < sym.arity; ++i) {
                            if (fe.args[i] != arg_term_at(i, coords[i])) {
                                match = false;
                                break;
                            }
                        }
                        if (match) {
                            ret_val = fe.ret;
                            break;
                        }
                    }
                }
                if (sym.is_pred) out << "(";
                out << sym_str << "(";
                for (size_t i = 0; i < sym.arity; ++i) {
                    if (i > 0) out << ", ";
                    out << arg_name_at(i, coords[i]);
                }
                out << ")";
                if (sym.is_pred) {
                    bool bv = (ret_val == th.true_term());
                    out << " <=> " << (bv ? "$true" : "$false") << ")";
                } else {
                    out << " = " << lookup_elem_str(ret_rs, ret_val);
                }
                size_t pos = sym.arity;
                while (pos > 0) {
                    --pos;
                    if (++coords[pos] < dom_sizes[pos]) break;
                    coords[pos] = 0;
                }
            }
            if (total_tuples > 1) out << " )";
            out << ").\n";
        } else {
            // Compact quantified representation for large tables (> 64 tuples).
            out << lang_kw << "(" << fnm << ", " << role_kw << ", ! [";
            for (size_t i = 0; i < sym.arity; ++i) {
                if (i > 0) out << ", ";
                out << "X" << i;
                if (reg.is_typed_tff) {
                    const Sort* prs = sym.fs->param_sorts()[i]->real_sort();
                    std::string psn = prs->is_bool_sort() ? "$o" : reg.sort_to_tptp.at(prs);
                    out << " : " << format_tptp_sort_name(psn);
                }
            }
            out << "] : (";
            auto emit_app_vars = [&]() {
                out << sym_str << "(";
                for (size_t i = 0; i < sym.arity; ++i) {
                    if (i > 0) out << ", ";
                    out << "X" << i;
                }
                out << ")";
            };
            auto emit_rhs = [&](Term* rv) {
                if (sym.is_pred) {
                    bool bv = (rv == th.true_term());
                    out << "(";
                    emit_app_vars();
                    out << " <=> " << (bv ? "$true" : "$false") << ")";
                } else {
                    emit_app_vars();
                    out << " = " << lookup_elem_str(ret_rs, rv);
                }
            };

            Term* def_val = fid ? fid->else_val : nullptr;
            if (!fid || fid->entries.empty()) {
                emit_rhs(def_val);
            } else {
                for (size_t ei = 0; ei < fid->entries.size(); ++ei) {
                    const auto& fe = fid->entries[ei];
                    out << "((";
                    for (size_t i = 0; i < sym.arity; ++i) {
                        if (i > 0) out << " & ";
                        const Sort* prs = sym.fs->param_sorts()[i]->real_sort();
                        if (prs->is_bool_sort()) {
                            out << "(X" << i << " <=> "
                                << (fe.args[i] == th.true_term() ? "$true" : "$false") << ")";
                        } else {
                            out << "X" << i << " = " << lookup_elem_str(prs, fe.args[i]);
                        }
                    }
                    out << ") => ";
                    emit_rhs(fe.ret);
                    out << ") & ";
                }
                out << "(~(";
                for (size_t ei = 0; ei < fid->entries.size(); ++ei) {
                    if (ei > 0) out << " | ";
                    const auto& fe = fid->entries[ei];
                    out << "(";
                    for (size_t i = 0; i < sym.arity; ++i) {
                        if (i > 0) out << " & ";
                        const Sort* prs = sym.fs->param_sorts()[i]->real_sort();
                        if (prs->is_bool_sort()) {
                            out << "(X" << i << " <=> "
                                << (fe.args[i] == th.true_term() ? "$true" : "$false") << ")";
                        } else {
                            out << "X" << i << " = " << lookup_elem_str(prs, fe.args[i]);
                        }
                    }
                    out << ")";
                }
                out << ") => ";
                emit_rhs(def_val);
                out << ")";
            }
            out << ")).\n";
        }
    }

    out << "% SZS output end FiniteModel for " << source_label << "\n";
    out.flush();
}

// ---- SZS Proof (TSTP) Emitter ----

void emit_szs_proof(std::ostream& out,
                    std::string_view source_label,
                    const HelixSolver& solver,
                    const TptpProblem& orig_problem) {
    std::string side_proof = solver.last_side_engine_tstp_proof(source_label);
    if (!side_proof.empty()) {
        if (side_proof.find("% SZS output start Proof") != std::string::npos) {
            out << side_proof;
            if (side_proof.back() != '\n') out << "\n";
        } else {
            out << "% SZS output start Proof for " << source_label << "\n";
            out << side_proof;
            if (side_proof.back() != '\n') out << "\n";
            out << "% SZS output end Proof for " << source_label << "\n";
        }
        out.flush();
        return;
    }

    // Fallback valid TSTP derivation summary referencing input formula names.
    bool saw_tff = false;
    bool all_cnf = true;
    std::vector<std::string> input_names;
    for (const auto& item : orig_problem.items) {
        if (item.lang == TptpLang::TFF) saw_tff = true;
        if (item.role == TptpRole::Type || !item.formula) continue;
        if (item.lang != TptpLang::CNF) all_cnf = false;
        input_names.push_back(format_tptp_formula_name(item.name));
    }
    const char* lang_kw = saw_tff ? "tff" : (all_cnf && !input_names.empty() ? "cnf" : "fof");

    out << "% SZS output start Proof for " << source_label << "\n";
    out << lang_kw << "(helix_refutation, plain, $false,\n"
        << "    inference(helix_smt, [status(thm)], [";
    for (size_t i = 0; i < input_names.size(); ++i) {
        if (i > 0) out << ", ";
        out << input_names[i];
    }
    out << "])).\n";
    out << "% SZS output end Proof for " << source_label << "\n";
    out.flush();
}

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

LBool TptpDriver::run_pure_fo_strategy(size_t num_formulas, bool unsat_only) {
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

    // Reserve a guaranteed core CDCL(T) budget for Stage 5 whenever timeout >= 300ms
    // so FO/FMB deep stages never starve core E-matching / instantiation (e.g. NUM443+4.p).
    // At 1500ms: reserves 550ms (+ 140ms quick core sprint in Stage 2.5 = 690ms cumulative).
    // At >= 2200ms: reserves >= 25% of total timeout.
    const int64_t core_reserve_ms =
        (orig_timeout_ms >= 300)
            ? std::max<int64_t>(orig_timeout_ms / 4,
                                std::min<int64_t>(550, (orig_timeout_ms * 37) / 100))
            : 0;

    auto avail_before_core = [&]() -> int64_t {
        if (orig_timeout_ms <= 0) return -1;
        int64_t rem = remaining_ms();
        return (rem > core_reserve_ms) ? (rem - core_reserve_ms) : 0;
    };

    // Stage 1: Quick Superposition + AVATAR sprint (solves most Theorems, CNF refutations,
    // and complete-saturation pure-FO SATs in <50ms).
    const int64_t quick_fo_ms = (orig_timeout_ms > 0)
                                    ? std::min<int64_t>(200, std::max<int64_t>(50, orig_timeout_ms / 7))
                                    : 250;
    LBool res = run_slice("only", "off", prefer_sine, quick_fo_ms);
    if (res != LBool::UNKNOWN || solver_.is_cancelled()) return res;

    // Stage 2: Quick Finite Model Builder sprint (skipped in unsat_only mode where SAT -> GaveUp).
    const int64_t quick_fmb_ms = (orig_timeout_ms > 0)
                                     ? std::min<int64_t>(160, std::max<int64_t>(40, orig_timeout_ms / 9))
                                     : 250;
    if (!unsat_only) {
        res = run_slice("off", "only", false, quick_fmb_ms);
        if (res != LBool::UNKNOWN || solver_.is_cancelled()) return res;
    }

    // Stage 2.5: Quick Core CDCL(T) sprint (solves fast E-matching theorems like SET/SWV/PUZ
    // in ~10-40ms and starts incremental CDCL(T) progress that Stage 5 resumes seamlessly).
    if (orig_timeout_ms <= 0 || remaining_ms() > core_reserve_ms + 30) {
        const int64_t quick_core_ms = (orig_timeout_ms > 0)
                                          ? std::min<int64_t>(140, std::max<int64_t>(30, orig_timeout_ms / 11))
                                          : 200;
        res = run_slice("off", "off", false, quick_core_ms);
        if (res != LBool::UNKNOWN || solver_.is_cancelled()) return res;
    }

    // Stage 3: Deeper Superposition (strictly bounded by `avail_before_core()` so Stage 5
    // always retains `core_reserve_ms`, and never repeating a shorter prefix of Stage 1).
    {
        int64_t avail = avail_before_core();
        if (orig_timeout_ms <= 0 || avail > 50) {
            int64_t deep_fo_ms = 3500;
            if (orig_timeout_ms > 0) {
                const bool has_sine_followup = !prefer_sine && num_formulas >= 25;
                deep_fo_ms = has_sine_followup ? std::max<int64_t>(100, (avail * 7) / 10)
                                               : std::max<int64_t>(100, (avail * 3) / 4);
                deep_fo_ms = std::min(deep_fo_ms, avail);
            }
            if (orig_timeout_ms <= 0 || prefer_sine || deep_fo_ms >= quick_fo_ms + 80) {
                res = run_slice("only", "off", false, deep_fo_ms);
                if (res != LBool::UNKNOWN || solver_.is_cancelled()) return res;
            }
        }
    }
    if (!prefer_sine && num_formulas >= 25) {
        int64_t avail = avail_before_core();
        if (orig_timeout_ms <= 0 || avail > 60) {
            const int64_t sine_fo_ms = (orig_timeout_ms > 0)
                                           ? std::min<int64_t>(1000, avail)
                                           : 1000;
            res = run_slice("only", "off", true, sine_fo_ms);
            if (res != LBool::UNKNOWN || solver_.is_cancelled()) return res;
        }
    }

    // Stage 4: Deeper Finite Model Builder (only when remaining budget above `core_reserve_ms`
    // meaningfully exceeds Stage 2's `quick_fmb_ms`, preventing wasted shorter-prefix repeats).
    if (!unsat_only) {
        int64_t avail = avail_before_core();
        if (orig_timeout_ms <= 0 || avail >= quick_fmb_ms + 80) {
            const int64_t deep_fmb_ms = (orig_timeout_ms > 0) ? avail : 2500;
            res = run_slice("off", "only", false, deep_fmb_ms);
            if (res != LBool::UNKNOWN || solver_.is_cancelled()) return res;
        }
    }

    // Stage 5: Core HelixSolver CDCL(T) + E-matching / enumerative instantiation fallback
    // (guaranteed to retain >= core_reserve_ms when orig_timeout_ms >= 300ms).
    if (orig_timeout_ms <= 0 || remaining_ms() > 10) {
        res = run_slice("off", "off", false, orig_timeout_ms > 0 ? remaining_ms() : 0);
        if (res != LBool::UNKNOWN) return res;
    }

    return LBool::UNKNOWN;
}

LBool TptpDriver::run_arith_quant_strategy(size_t num_formulas) {
    const int64_t orig_timeout_ms = options_.timeout_ms();
    const SideEngineMode orig_fo = options_.fo_sup_mode();
    const bool orig_sine = options_.fo_sine();

    struct OptionRestoreGuard {
        HelixSolver& solver;
        int64_t timeout_ms;
        SideEngineMode fo_mode;
        bool fo_sine;
        ~OptionRestoreGuard() {
            solver.set_option(smtlib::TIMEOUT, timeout_ms);
            solver.set_option(smtlib::FO_SUP_MODE, side_mode_to_string(fo_mode));
            solver.set_option(smtlib::FO_SINE, fo_sine);
        }
    } restore_guard{solver_, orig_timeout_ms, orig_fo, orig_sine};

    const auto start = std::chrono::steady_clock::now();
    const auto deadline = start + std::chrono::milliseconds(orig_timeout_ms);

    auto remaining_ms = [&]() -> int64_t {
        if (orig_timeout_ms <= 0) return -1;
        auto now = std::chrono::steady_clock::now();
        if (now >= deadline) return 0;
        return std::chrono::duration_cast<std::chrono::milliseconds>(deadline - now).count();
    };

    // Quick Superposition + AVATAR-modulo-Helix sprint (UNSAT-only, solves many TF0 arithmetic
    // theorems like DAT091_1.p in <20ms while preserving 75%+ of timeout for core CDCL(T)).
    const int64_t quick_fo_ms = (orig_timeout_ms > 0)
                                    ? std::min<int64_t>(250, std::max<int64_t>(50, orig_timeout_ms / 4))
                                    : 250;
    solver_.set_option(smtlib::FO_SUP_MODE, std::string("only"));
    solver_.set_option(smtlib::FO_SINE, num_formulas >= 80);
    solver_.set_option(smtlib::TIMEOUT, quick_fo_ms);
    LBool res = solver_.check_sat();
    if (res != LBool::UNKNOWN || solver_.is_cancelled()) return res;

    // Fallback to core HelixSolver CDCL(T) with remaining timeout.
    int64_t rem = remaining_ms();
    if (orig_timeout_ms > 0 && rem <= 0) return LBool::UNKNOWN;
    solver_.set_option(smtlib::FO_SUP_MODE, std::string("off"));
    solver_.set_option(smtlib::FO_SINE, false);
    solver_.set_option(smtlib::TIMEOUT, orig_timeout_ms > 0 ? rem : orig_timeout_ms);
    return solver_.check_sat();
}

TptpSolveResult TptpDriver::solve_problem(const TptpProblem& problem) {
    TptpSolveResult result;
    const bool prev_tptp_proof_trace = solver_.tptp_proof_trace();
    const bool prev_tptp_allow_fo_sat = solver_.tptp_allow_fo_sat();
    struct TptpFlagsRestoreGuard {
        HelixSolver& solver;
        bool prev_proof_trace;
        bool prev_allow_fo_sat;
        ~TptpFlagsRestoreGuard() {
            solver.set_tptp_proof_trace(prev_proof_trace);
            solver.set_tptp_allow_fo_sat(prev_allow_fo_sat);
        }
    } flags_guard{solver_, prev_tptp_proof_trace, prev_tptp_allow_fo_sat};

    try {
        if (problem.has_unsupported_thf) {
            throw TptpGaveUpError("THF higher-order formulas are not supported");
        }

        const std::string source_label = format_szs_source_name(problem.source_name);

        // Preserve original problem statistics for reporting.
        size_t orig_num_formulas = 0;
        size_t orig_num_type_decls = 0;
        bool orig_has_conjecture = false;
        bool orig_unmodeled_subrole = false;
        for (const auto& item : problem.items) {
            if (!item.subrole.empty()) orig_unmodeled_subrole = true;
            if (item.role == TptpRole::Type) {
                ++orig_num_type_decls;
            } else {
                ++orig_num_formulas;
                if (item.role == TptpRole::Conjecture) orig_has_conjecture = true;
            }
        }

        // Run sound TF1 monomorphization if the problem uses polymorphic / parameterized types.
        Tf1MonoResult mono_res;
        const TptpProblem* active_problem = &problem;
        bool poly_approximated = false;
        if (problem_uses_tf1(problem)) {
            Tf1Monomorphizer mono;
            mono_res = mono.run(problem);
            active_problem = &mono_res.mono_problem;
            poly_approximated = mono_res.poly_approximated;
        }

        ProblemProfile prof = analyze_problem(*active_problem);
        result.has_conjecture = orig_has_conjecture;
        result.num_formulas = orig_num_formulas;
        result.num_type_decls = orig_num_type_decls;

        TptpTranslator translator(solver_, prof);
        translator.translate_and_assert(*active_problem);

        if (cfg_.print_proof) {
            solver_.set_tptp_proof_trace(true);
        }

        const bool is_pure_fo = !prof.has_int && !prof.has_real;
        const bool user_override =
            cfg_.respect_user_side_engines ||
            options_.fo_sup_mode() != SideEngineMode::OFF ||
            options_.fmb_mode() != SideEngineMode::OFF ||
            options_.induct_mode() != SideEngineMode::OFF ||
            options_.produce_proofs() ||
            options_.produce_unsat_cores();

        const bool unsat_only_approx =
            poly_approximated || orig_unmodeled_subrole ||
            prof.has_unmodeled_subrole || translator.has_unmodeled_approx();

        // Item A wiring: allow FoSolver complete-saturation SAT strictly on pure-FO,
        // non-approximated TPTP problems when no model / assignment is requested.
        const bool allow_fo_sat =
            is_pure_fo && !unsat_only_approx &&
            !cfg_.print_model &&
            !options_.produce_models() &&
            !options_.model_check_mode() &&
            !options_.produce_assignments();
        solver_.set_tptp_allow_fo_sat(allow_fo_sat);

        LBool res = LBool::UNKNOWN;
        if (is_pure_fo && prof.has_quant && !user_override) {
            res = run_pure_fo_strategy(prof.num_formulas, unsat_only_approx);
        } else if (!is_pure_fo && prof.has_quant && !user_override) {
            res = run_arith_quant_strategy(prof.num_formulas);
        } else {
            res = solver_.check_sat();
        }

        // CRITICAL SOUNDNESS GUARD:
        // Monomorphization (and unmodeled datatype/modal subroles / $is_rat over-approx)
        // are UNSAT-sound only. Never report Satisfiable / CounterSatisfiable when approximated!
        if (res == LBool::SAT && unsat_only_approx) {
            res = LBool::UNKNOWN;
        }

        result.solver_result = res;
        result.szs = lbool_to_szs(res, orig_has_conjecture);
        result.ok = true;
        if (cfg_.print_szs) {
            out_ << "% SZS status " << szs_status_to_string(result.szs) << "\n";
            out_.flush();
        }
        if (cfg_.print_model &&
            (result.szs == SzsStatus::Satisfiable || result.szs == SzsStatus::CounterSatisfiable)) {
            emit_szs_finite_model(out_, source_label, solver_, options_,
                                  translator.registry(), is_pure_fo);
        }
        if (cfg_.print_proof &&
            (result.szs == SzsStatus::Theorem || result.szs == SzsStatus::Unsatisfiable)) {
            emit_szs_proof(out_, source_label, solver_, problem);
        }
    } catch (const TptpGaveUpError&) {
        result.ok = true;
        result.solver_result = LBool::UNKNOWN;
        result.szs = SzsStatus::GaveUp;
        if (cfg_.print_szs) {
            out_ << "% SZS status GaveUp\n";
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

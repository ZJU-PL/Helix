#include "induct/induct_solver.hpp"

#include "induct/induct_internal.hpp"
#include "induct/induct_oracle.hpp"
#include "logic/function_symbol.hpp"
#include "logic/smtlib_constants.hpp"
#include "logic/term_utils.hpp"

#include <algorithm>
#include <cctype>
#include <cstdint>
#include <sstream>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <vector>

namespace helix::induct {

using detail::unwrap_annot;

namespace {

// ============================================================================
// TSTP Formula & Comment Formatting Helpers (for InductProofTrace)
// ============================================================================

std::string sanitize_tstp_comment(std::string_view raw, size_t max_len = 512) {
    std::string out;
    out.reserve(std::min(raw.size(), max_len) + 8);
    for (size_t i = 0; i < raw.size(); ++i) {
        if (out.size() >= max_len) {
            out.append(" ...");
            break;
        }
        char c = raw[i];
        if (c == '\n' || c == '\r' || c == '\t') {
            if (out.empty() || out.back() != ' ') out.push_back(' ');
        } else {
            out.push_back(c);
        }
    }
    return out;
}

std::string sanitize_tstp_lower_ident(std::string_view raw, std::string_view fallback) {
    std::string out;
    out.reserve(raw.size() + 2);
    for (unsigned char c : raw) {
        if (std::isalnum(c)) {
            out.push_back(static_cast<char>(std::tolower(c)));
        } else if (c == '_' || c == '-' || c == '.') {
            if (!out.empty() && out.back() != '_') out.push_back('_');
        }
    }
    while (!out.empty() && out.back() == '_') out.pop_back();
    if (out.empty()) return std::string(fallback);
    if (!(out[0] >= 'a' && out[0] <= 'z')) {
        out.insert(out.begin(), 's');
        out.insert(out.begin() + 1, '_');
    }
    if (out.size() > 48) out.resize(48);
    return out;
}

std::string tstp_atomic_word(std::string_view s) {
    if (s.empty()) return "'sym'";
    bool is_lower = (s[0] >= 'a' && s[0] <= 'z');
    if (is_lower) {
        for (unsigned char c : s) {
            if (!(std::isalnum(c) || c == '_')) {
                is_lower = false;
                break;
            }
        }
    }
    if (is_lower) return std::string(s);

    std::string out;
    out.reserve(s.size() + 4);
    out.push_back('\'');
    for (char c : s) {
        if (c == '\n' || c == '\r') {
            out.push_back(' ');
        } else if (c == '\\' || c == '\'') {
            out.push_back('\\');
            out.push_back(c);
        } else {
            out.push_back(c);
        }
    }
    out.push_back('\'');
    return out;
}

std::string_view tester_ctor_name_str(const FunctionSymbol* fn) noexcept {
    if (!fn || !fn->is_tester()) return {};
    if (!fn->indices().empty()) return fn->indices()[0];
    std::string_view nm = fn->name();
    if (nm.size() > 3 && nm.substr(0, 3) == "is-") return nm.substr(3);
    return {};
}

class TstpTermPrinter {
public:
    std::string format_formula(const Term* t) {
        budget_ = 4096;
        return print_formula(t, 0);
    }

private:
    static constexpr int kMaxDepth = 48;

    std::string assign_var(const TermVariable* v) {
        std::string base;
        if (v) {
            for (unsigned char c : v->name()) {
                if (std::isalnum(c) || c == '_') base.push_back(static_cast<char>(c));
            }
        }
        if (base.empty() || !std::isalpha(static_cast<unsigned char>(base[0]))) {
            base = "V" + base;
        } else {
            base[0] = static_cast<char>(std::toupper(static_cast<unsigned char>(base[0])));
        }
        if (base.size() > 24) base.resize(24);
        std::string cand = base;
        while (used_var_names_.count(cand)) {
            cand = base + "_" + std::to_string(var_ctr_++);
        }
        used_var_names_.insert(cand);
        return cand;
    }

    std::string lookup_var(const TermVariable* v) {
        if (auto it = var_map_.find(v); it != var_map_.end()) return it->second;
        std::string name = assign_var(v);
        var_map_[v] = name;
        return name;
    }

    std::string print_formula(const Term* t, int depth) {
        if (!t) return "$true";
        t = unwrap_annot(const_cast<Term*>(t));
        if (!t) return "$true";
        if (depth >= kMaxDepth || budget_ <= 0) return "'smt_formula_truncated'";
        budget_ -= 4;

        switch (t->kind()) {
            case TermKind::Constant:
                return "holds(" + print_term(t, depth + 1) + ")";
            case TermKind::Variable: {
                const TermVariable* tv = t->as_var();
                if (auto it = let_subst_.find(tv); it != let_subst_.end()) {
                    return print_formula(it->second, depth + 1);
                }
                if (auto it = str_subst_.find(tv); it != str_subst_.end()) {
                    return "holds(" + it->second + ")";
                }
                return "holds(" + lookup_var(tv) + ")";
            }
            case TermKind::Annotated:
                return print_formula(t->as_annot()->subterm(), depth + 1);
            case TermKind::Let: {
                const auto* lt = t->as_let();
                std::vector<std::pair<const TermVariable*, std::optional<const Term*>>> saved;
                saved.reserve(lt->variables().size());
                for (size_t i = 0; i < lt->variables().size() && i < lt->values().size(); ++i) {
                    const TermVariable* v = lt->variables()[i];
                    auto it = let_subst_.find(v);
                    saved.emplace_back(v, it == let_subst_.end() ? std::nullopt : std::optional<const Term*>(it->second));
                    let_subst_[v] = lt->values()[i];
                }
                std::string res = print_formula(lt->subterm(), depth + 1);
                for (const auto& [v, old] : saved) {
                    if (old) let_subst_[v] = *old;
                    else let_subst_.erase(v);
                }
                return res;
            }
            case TermKind::Quantified: {
                const auto* q = t->as_quant();
                auto qvars = q->variables();
                if (qvars.empty()) return print_formula(q->subformula(), depth + 1);
                std::vector<std::pair<const TermVariable*, std::optional<std::string>>> saved;
                std::vector<std::string> names;
                saved.reserve(qvars.size());
                names.reserve(qvars.size());
                for (TermVariable* v : qvars) {
                    auto it = var_map_.find(v);
                    saved.emplace_back(v, it == var_map_.end() ? std::nullopt : std::optional<std::string>(it->second));
                    std::string vn = assign_var(v);
                    var_map_[v] = vn;
                    names.push_back(std::move(vn));
                }
                std::string out;
                out.push_back(q->is_forall() ? '!' : '?');
                out.push_back('[');
                for (size_t i = 0; i < names.size(); ++i) {
                    if (i > 0) out.append(", ");
                    out.append(names[i]);
                }
                out.append("]: (");
                out.append(print_formula(q->subformula(), depth + 1));
                out.push_back(')');
                for (const auto& [v, old] : saved) {
                    if (old) var_map_[v] = *old;
                    else var_map_.erase(v);
                }
                return out;
            }
            case TermKind::Match:
                return print_match(t->as_match(), /*as_formula=*/true, depth + 1);
            case TermKind::Lambda:
                return "'smt_lambda'";
            case TermKind::Application: {
                const auto* app = t->as_app();
                const FunctionSymbol* fn = app->function();
                const std::string_view nm = fn->name();
                auto params = app->parameters();

                if (nm == smtlib::TRUE_SYM) return "$true";
                if (nm == smtlib::FALSE_SYM) return "$false";
                if (nm == smtlib::NOT && params.size() == 1) {
                    Term* inner = unwrap_annot(params[0]);
                    if (inner && inner->is_application() &&
                        inner->as_app()->function()->name() == smtlib::EQUALS &&
                        inner->as_app()->num_params() == 2 &&
                        !inner->as_app()->parameters()[0]->sort()->real_sort()->is_bool_sort()) {
                        return "(" + print_term(inner->as_app()->parameters()[0], depth + 1) +
                               " != " + print_term(inner->as_app()->parameters()[1], depth + 1) + ")";
                    }
                    return "~(" + print_formula(params[0], depth + 1) + ")";
                }
                if (nm == smtlib::AND) {
                    if (params.empty()) return "$true";
                    if (params.size() == 1) return print_formula(params[0], depth + 1);
                    std::string out = "(";
                    for (size_t i = 0; i < params.size(); ++i) {
                        if (i > 0) out.append(" & ");
                        out.append(print_formula(params[i], depth + 1));
                    }
                    out.push_back(')');
                    return out;
                }
                if (nm == smtlib::OR) {
                    if (params.empty()) return "$false";
                    if (params.size() == 1) return print_formula(params[0], depth + 1);
                    std::string out = "(";
                    for (size_t i = 0; i < params.size(); ++i) {
                        if (i > 0) out.append(" | ");
                        out.append(print_formula(params[i], depth + 1));
                    }
                    out.push_back(')');
                    return out;
                }
                if (nm == smtlib::IMPLIES && params.size() >= 2) {
                    std::string res = print_formula(params.back(), depth + 1);
                    for (size_t i = params.size() - 1; i > 0; --i) {
                        res = "(" + print_formula(params[i - 1], depth + 1) + " => " + res + ")";
                    }
                    return res;
                }
                if (nm == smtlib::XOR && params.size() == 2) {
                    return "(" + print_formula(params[0], depth + 1) + " <~> " +
                           print_formula(params[1], depth + 1) + ")";
                }
                if (nm == smtlib::ITE && params.size() == 3) {
                    std::string c = print_formula(params[0], depth + 1);
                    std::string a = print_formula(params[1], depth + 1);
                    std::string b = print_formula(params[2], depth + 1);
                    return "((" + c + " => " + a + ") & (~(" + c + ") => " + b + "))";
                }
                if (nm == smtlib::EQUALS && params.size() >= 2) {
                    const bool is_bool = params[0]->sort()->real_sort()->is_bool_sort();
                    std::string out = params.size() > 2 ? "(" : "";
                    for (size_t i = 0; i + 1 < params.size(); ++i) {
                        if (i > 0) out.append(" & ");
                        if (is_bool) {
                            out.append("(" + print_formula(params[i], depth + 1) + " <=> " +
                                       print_formula(params[i + 1], depth + 1) + ")");
                        } else {
                            out.append("(" + print_term(params[i], depth + 1) + " = " +
                                       print_term(params[i + 1], depth + 1) + ")");
                        }
                    }
                    if (params.size() > 2) out.push_back(')');
                    return out;
                }
                if (nm == smtlib::DISTINCT && params.size() >= 2) {
                    const bool is_bool = params[0]->sort()->real_sort()->is_bool_sort();
                    std::vector<std::string> pairs;
                    for (size_t i = 0; i < params.size(); ++i) {
                        for (size_t j = i + 1; j < params.size(); ++j) {
                            if (is_bool) {
                                pairs.push_back("(" + print_formula(params[i], depth + 1) + " <~> " +
                                                print_formula(params[j], depth + 1) + ")");
                            } else {
                                pairs.push_back("(" + print_term(params[i], depth + 1) + " != " +
                                                print_term(params[j], depth + 1) + ")");
                            }
                        }
                    }
                    if (pairs.size() == 1) return pairs[0];
                    std::string out = "(";
                    for (size_t i = 0; i < pairs.size(); ++i) {
                        if (i > 0) out.append(" & ");
                        out.append(pairs[i]);
                    }
                    out.push_back(')');
                    return out;
                }
                if ((nm == smtlib::LT || nm == smtlib::LEQ || nm == smtlib::GT || nm == smtlib::GEQ) &&
                    params.size() >= 2) {
                    std::string_view pred = "$less";
                    if (nm == smtlib::LEQ) pred = "$lesseq";
                    else if (nm == smtlib::GT) pred = "$greater";
                    else if (nm == smtlib::GEQ) pred = "$greatereq";
                    std::string out = params.size() > 2 ? "(" : "";
                    for (size_t i = 0; i + 1 < params.size(); ++i) {
                        if (i > 0) out.append(" & ");
                        out.append(pred);
                        out.push_back('(');
                        out.append(print_term(params[i], depth + 1));
                        out.append(", ");
                        out.append(print_term(params[i + 1], depth + 1));
                        out.push_back(')');
                    }
                    if (params.size() > 2) out.push_back(')');
                    return out;
                }
                if (fn->is_tester() && params.size() == 1) {
                    std::string_view cn = tester_ctor_name_str(fn);
                    std::string pred = tstp_atomic_word(cn.empty() ? std::string(nm) : ("is_" + std::string(cn)));
                    return pred + "(" + print_term(params[0], depth + 1) + ")";
                }
                std::string pname = format_fun_name(fn);
                if (params.empty()) return pname;
                std::string out = pname + "(";
                for (size_t i = 0; i < params.size(); ++i) {
                    if (i > 0) out.append(", ");
                    out.append(print_term(params[i], depth + 1));
                }
                out.push_back(')');
                return out;
            }
        }
        return "$true";
    }

    std::string print_term(const Term* t, int depth) {
        if (!t) return "'smt_nil'";
        t = unwrap_annot(const_cast<Term*>(t));
        if (!t) return "'smt_nil'";
        if (depth >= kMaxDepth || budget_ <= 0) return "'smt_term_truncated'";
        budget_ -= 3;

        switch (t->kind()) {
            case TermKind::Constant: {
                const auto* c = t->as_const();
                if (c->is_numeral()) return c->as_bigint().to_string();
                return tstp_atomic_word(c->to_string_direct());
            }
            case TermKind::Variable: {
                const TermVariable* tv = t->as_var();
                if (auto it = let_subst_.find(tv); it != let_subst_.end()) {
                    return print_term(it->second, depth + 1);
                }
                if (auto it = str_subst_.find(tv); it != str_subst_.end()) {
                    return it->second;
                }
                return lookup_var(tv);
            }
            case TermKind::Annotated:
                return print_term(t->as_annot()->subterm(), depth + 1);
            case TermKind::Let: {
                const auto* lt = t->as_let();
                std::vector<std::pair<const TermVariable*, std::optional<const Term*>>> saved;
                saved.reserve(lt->variables().size());
                for (size_t i = 0; i < lt->variables().size() && i < lt->values().size(); ++i) {
                    const TermVariable* v = lt->variables()[i];
                    auto it = let_subst_.find(v);
                    saved.emplace_back(v, it == let_subst_.end() ? std::nullopt : std::optional<const Term*>(it->second));
                    let_subst_[v] = lt->values()[i];
                }
                std::string res = print_term(lt->subterm(), depth + 1);
                for (const auto& [v, old] : saved) {
                    if (old) let_subst_[v] = *old;
                    else let_subst_.erase(v);
                }
                return res;
            }
            case TermKind::Quantified:
                return "$ite(" + print_formula(t, depth + 1) + ", '$true', '$false')";
            case TermKind::Match:
                return print_match(t->as_match(), /*as_formula=*/false, depth + 1);
            case TermKind::Lambda:
                return "'smt_lambda'";
            case TermKind::Application: {
                const auto* app = t->as_app();
                const FunctionSymbol* fn = app->function();
                const std::string_view nm = fn->name();
                auto params = app->parameters();

                if (nm == smtlib::TRUE_SYM) return "'$true'";
                if (nm == smtlib::FALSE_SYM) return "'$false'";
                if (nm == smtlib::ITE && params.size() == 3) {
                    return "$ite(" + print_formula(params[0], depth + 1) + ", " +
                           print_term(params[1], depth + 1) + ", " +
                           print_term(params[2], depth + 1) + ")";
                }
                if (nm == smtlib::NOT || nm == smtlib::AND || nm == smtlib::OR ||
                    nm == smtlib::IMPLIES || nm == smtlib::XOR || nm == smtlib::EQUALS ||
                    nm == smtlib::DISTINCT || nm == smtlib::LT || nm == smtlib::LEQ ||
                    nm == smtlib::GT || nm == smtlib::GEQ || fn->is_tester()) {
                    return "$ite(" + print_formula(t, depth + 1) + ", '$true', '$false')";
                }
                if (nm == smtlib::PLUS && params.size() >= 2) {
                    std::string acc = print_term(params[0], depth + 1);
                    for (size_t i = 1; i < params.size(); ++i) {
                        acc = "$sum(" + acc + ", " + print_term(params[i], depth + 1) + ")";
                    }
                    return acc;
                }
                if (nm == smtlib::MINUS && params.size() == 1) {
                    Term* inner = unwrap_annot(params[0]);
                    if (inner && inner->is_constant() && inner->as_const()->is_numeral()) {
                        return "-" + inner->as_const()->as_bigint().to_string();
                    }
                    return "$uminus(" + print_term(params[0], depth + 1) + ")";
                }
                if (nm == smtlib::MINUS && params.size() >= 2) {
                    std::string acc = print_term(params[0], depth + 1);
                    for (size_t i = 1; i < params.size(); ++i) {
                        acc = "$difference(" + acc + ", " + print_term(params[i], depth + 1) + ")";
                    }
                    return acc;
                }
                if (nm == smtlib::MUL && params.size() >= 2) {
                    std::string acc = print_term(params[0], depth + 1);
                    for (size_t i = 1; i < params.size(); ++i) {
                        acc = "$product(" + acc + ", " + print_term(params[i], depth + 1) + ")";
                    }
                    return acc;
                }
                if (nm == smtlib::DIV && params.size() == 2) {
                    return "$quotient_e(" + print_term(params[0], depth + 1) + ", " +
                           print_term(params[1], depth + 1) + ")";
                }
                if (nm == smtlib::MOD && params.size() == 2) {
                    return "$remainder_e(" + print_term(params[0], depth + 1) + ", " +
                           print_term(params[1], depth + 1) + ")";
                }
                std::string fname = format_fun_name(fn);
                if (params.empty()) return fname;
                std::string out = fname + "(";
                for (size_t i = 0; i < params.size(); ++i) {
                    if (i > 0) out.append(", ");
                    out.append(print_term(params[i], depth + 1));
                }
                out.push_back(')');
                return out;
            }
        }
        return "'smt_nil'";
    }

    std::string print_match(const MatchTerm* m, bool as_formula, int depth) {
        if (!m || m->cases().empty()) return as_formula ? "$true" : "'smt_match'";
        const std::string dt_str = print_term(m->data_term(), depth + 1);
        const Sort* dt_sort = m->data_term() ? m->data_term()->sort()->real_sort() : nullptr;

        auto print_case_body = [&](const MatchTerm::Case& mc) -> std::string {
            std::vector<std::pair<const TermVariable*, std::optional<std::string>>> saved;
            if (mc.constructor == nullptr) {
                if (mc.vars.size() == 1) {
                    const TermVariable* v = mc.vars[0];
                    auto it = str_subst_.find(v);
                    saved.emplace_back(v, it == str_subst_.end() ? std::nullopt : std::optional<std::string>(it->second));
                    str_subst_[v] = dt_str;
                }
            } else {
                const std::vector<std::string_view>* sel_names = nullptr;
                if (dt_sort && dt_sort->is_datatype_sort()) {
                    for (const auto& c : dt_sort->symbol()->dt_constructors()) {
                        if (c.name == mc.constructor->name()) {
                            sel_names = &c.selectors;
                            break;
                        }
                    }
                }
                for (size_t i = 0; i < mc.vars.size(); ++i) {
                    const TermVariable* v = mc.vars[i];
                    auto it = str_subst_.find(v);
                    saved.emplace_back(v, it == str_subst_.end() ? std::nullopt : std::optional<std::string>(it->second));
                    std::string sel = (sel_names && i < sel_names->size() && !(*sel_names)[i].empty())
                                          ? tstp_atomic_word((*sel_names)[i])
                                          : tstp_atomic_word("sel_" + std::to_string(i));
                    str_subst_[v] = sel + "(" + dt_str + ")";
                }
            }
            std::string body = as_formula ? print_formula(mc.body, depth + 1) : print_term(mc.body, depth + 1);
            for (const auto& [v, old] : saved) {
                if (old) str_subst_[v] = *old;
                else str_subst_.erase(v);
            }
            return body;
        };

        const auto& cases = m->cases();
        std::string acc = print_case_body(cases.back());
        for (size_t ci = cases.size() - 1; ci > 0; --ci) {
            const auto& mc = cases[ci - 1];
            std::string then_s = print_case_body(mc);
            if (!mc.constructor) {
                acc = std::move(then_s);
                continue;
            }
            std::string cond;
            if (mc.constructor->num_params() == 0) {
                cond = "(" + dt_str + " = " + format_fun_name(mc.constructor) + ")";
            } else {
                cond = tstp_atomic_word("is_" + std::string(mc.constructor->name())) + "(" + dt_str + ")";
            }
            if (as_formula) {
                acc = "((" + cond + " => " + then_s + ") & (~(" + cond + ") => " + acc + "))";
            } else {
                acc = "$ite(" + cond + ", " + then_s + ", " + acc + ")";
            }
        }
        return acc;
    }

    static std::string format_fun_name(const FunctionSymbol* fn) {
        if (!fn) return "'sym'";
        if (fn->indices().empty()) return tstp_atomic_word(fn->name());
        std::string full(fn->name());
        for (std::string_view idx : fn->indices()) {
            full.push_back('_');
            full.append(idx);
        }
        return tstp_atomic_word(full);
    }

    std::unordered_map<const TermVariable*, std::string> var_map_;
    std::unordered_set<std::string> used_var_names_;
    std::unordered_map<const TermVariable*, const Term*> let_subst_;
    std::unordered_map<const TermVariable*, std::string> str_subst_;
    uint32_t var_ctr_ = 0;
    int budget_ = 4096;
};

std::string format_term_tstp(const Term* t) {
    TstpTermPrinter p;
    return p.format_formula(t);
}

std::string format_term_smt_line(const Term* t) {
    if (!t) return "true";
    return sanitize_tstp_comment(t->to_string_direct());
}


} // namespace

void InductSolver::finalize_used_assertion_indices(InductOracle& oracle,
                                                   const SubgoalRecord& final_check_rec,
                                                   const ProvedLemma& main_lemma,
                                                   std::span<const ProvedLemma> stage25_lemmas,
                                                   std::span<Term* const> assertions) {
    used_assertion_indices_.clear();
    proof_trace_.clear();
    const size_t total_assertions = assertions.size();

    // Build unified table of proved lemmas: Stage 2.5 helpers [0..M-1], optional main lemma at M.
    std::vector<const ProvedLemma*> all_lemmas;
    all_lemmas.reserve(stage25_lemmas.size() + 1);
    for (const ProvedLemma& pl : stage25_lemmas) all_lemmas.push_back(&pl);
    const bool has_main_lemma = (main_lemma.universal_lemma != nullptr);
    const uint32_t main_lid = static_cast<uint32_t>(all_lemmas.size());
    if (has_main_lemma) all_lemmas.push_back(&main_lemma);

    std::unordered_set<uint32_t> used_in;
    std::unordered_set<uint32_t> visited_lids;
    std::vector<uint32_t> lemma_work;

    // 1. Extract core of the mandatory final black-box refutation check.
    std::unordered_set<uint32_t> final_in_raw;
    std::unordered_set<uint32_t> final_lids_raw;
    oracle.extract_subgoal_core(final_check_rec, final_in_raw, final_lids_raw, /*timeout_ms=*/180);

    for (uint32_t idx : final_in_raw) {
        if (idx < total_assertions) used_in.insert(idx);
    }
    for (uint32_t lid : final_lids_raw) {
        if (lid < all_lemmas.size() && visited_lids.insert(lid).second) {
            lemma_work.push_back(lid);
        }
    }

    // Per-lemma extracted subgoal premises (only populated when proof trace is enabled).
    struct SubgoalExtracted {
        std::vector<uint32_t> in_idxs;
        std::vector<uint32_t> dep_lids;
    };
    std::unordered_map<uint32_t, std::vector<SubgoalExtracted>> lemma_subgoal_cores;

    // 2. Transitively extract cores for every reachable proved lemma's subgoals.
    while (!lemma_work.empty()) {
        const uint32_t lid = lemma_work.back();
        lemma_work.pop_back();
        const ProvedLemma* pl = all_lemmas[lid];
        if (!pl) continue;

        std::vector<SubgoalExtracted> extracted;
        if (cfg_.enable_proof_trace) extracted.reserve(pl->subgoals.size());

        for (const SubgoalRecord& sr : pl->subgoals) {
            std::unordered_set<uint32_t> sr_in;
            std::unordered_set<uint32_t> sr_lids;
            oracle.extract_subgoal_core(sr, sr_in, sr_lids, /*timeout_ms=*/180);

            SubgoalExtracted se;
            for (uint32_t idx : sr_in) {
                if (idx < total_assertions) {
                    used_in.insert(idx);
                    if (cfg_.enable_proof_trace) se.in_idxs.push_back(idx);
                }
            }
            for (uint32_t dep : sr_lids) {
                // Strictly earlier lemma IDs enforce DAG acyclicity by construction.
                if (dep < lid) {
                    if (visited_lids.insert(dep).second) lemma_work.push_back(dep);
                    if (cfg_.enable_proof_trace) se.dep_lids.push_back(dep);
                }
            }
            if (cfg_.enable_proof_trace) {
                std::sort(se.in_idxs.begin(), se.in_idxs.end());
                se.in_idxs.erase(std::unique(se.in_idxs.begin(), se.in_idxs.end()), se.in_idxs.end());
                std::sort(se.dep_lids.begin(), se.dep_lids.end());
                se.dep_lids.erase(std::unique(se.dep_lids.begin(), se.dep_lids.end()), se.dep_lids.end());
                extracted.push_back(std::move(se));
            }
        }
        if (cfg_.enable_proof_trace) {
            lemma_subgoal_cores.emplace(lid, std::move(extracted));
        }
    }

    used_assertion_indices_.reserve(used_in.size());
    for (uint32_t idx : used_in) {
        if (idx < total_assertions) used_assertion_indices_.push_back(idx);
    }
    std::sort(used_assertion_indices_.begin(), used_assertion_indices_.end());
    used_assertion_indices_.erase(
        std::unique(used_assertion_indices_.begin(), used_assertion_indices_.end()),
        used_assertion_indices_.end());

    if (!cfg_.enable_proof_trace) return;

    // 3. Assemble structured, topologically ordered InductProofTrace.
    proof_trace_.input_assertions.reserve(used_assertion_indices_.size());
    for (uint32_t idx : used_assertion_indices_) {
        InductInputAssertionTrace iat;
        iat.input_index = idx;
        iat.smt_formula = format_term_smt_line(assertions[idx]);
        iat.tstp_formula = format_term_tstp(assertions[idx]);
        proof_trace_.input_assertions.push_back(std::move(iat));
    }

    std::vector<uint32_t> ordered_old_lids(visited_lids.begin(), visited_lids.end());
    std::sort(ordered_old_lids.begin(), ordered_old_lids.end());

    std::unordered_map<uint32_t, uint32_t> old_to_new;
    old_to_new.reserve(ordered_old_lids.size() * 2 + 1);
    for (size_t i = 0; i < ordered_old_lids.size(); ++i) {
        old_to_new[ordered_old_lids[i]] = static_cast<uint32_t>(i);
    }

    proof_trace_.lemmas.reserve(ordered_old_lids.size());
    for (size_t i = 0; i < ordered_old_lids.size(); ++i) {
        const uint32_t old_lid = ordered_old_lids[i];
        const ProvedLemma* pl = all_lemmas[old_lid];
        if (!pl || !pl->universal_lemma) continue;

        InductProofStep step;
        step.lemma_id = static_cast<uint32_t>(i);
        step.scheme = pl->scheme;
        step.scheme_target = pl->scheme_target;
        step.smt_formula = format_term_smt_line(pl->universal_lemma);
        step.tstp_formula = format_term_tstp(pl->universal_lemma);
        step.is_helper_lemma = !(has_main_lemma && old_lid == main_lid);

        const auto core_it = lemma_subgoal_cores.find(old_lid);
        step.subgoals.reserve(pl->subgoals.size());
        for (size_t si = 0; si < pl->subgoals.size(); ++si) {
            const SubgoalRecord& sr = pl->subgoals[si];
            InductSubgoalTrace sgt;
            sgt.label = sr.trace_label.empty() ? ("subgoal_" + std::to_string(si)) : sr.trace_label;
            sgt.smt_formula = format_term_smt_line(sr.trace_formula);
            sgt.tstp_formula = sr.trace_formula ? format_term_tstp(sr.trace_formula) : "$true";
            if (core_it != lemma_subgoal_cores.end() && si < core_it->second.size()) {
                sgt.premise_input_indices = core_it->second[si].in_idxs;
                for (uint32_t dep_old : core_it->second[si].dep_lids) {
                    if (auto mit = old_to_new.find(dep_old); mit != old_to_new.end() && mit->second < step.lemma_id) {
                        sgt.premise_lemma_ids.push_back(mit->second);
                    }
                }
                std::sort(sgt.premise_lemma_ids.begin(), sgt.premise_lemma_ids.end());
                sgt.premise_lemma_ids.erase(
                    std::unique(sgt.premise_lemma_ids.begin(), sgt.premise_lemma_ids.end()),
                    sgt.premise_lemma_ids.end());
            }
            step.subgoals.push_back(std::move(sgt));
        }
        proof_trace_.lemmas.push_back(std::move(step));
    }

    for (uint32_t idx : final_in_raw) {
        if (idx < total_assertions) proof_trace_.refutation_input_indices.push_back(idx);
    }
    std::sort(proof_trace_.refutation_input_indices.begin(), proof_trace_.refutation_input_indices.end());
    proof_trace_.refutation_input_indices.erase(
        std::unique(proof_trace_.refutation_input_indices.begin(), proof_trace_.refutation_input_indices.end()),
        proof_trace_.refutation_input_indices.end());

    for (uint32_t old_lid : final_lids_raw) {
        if (auto mit = old_to_new.find(old_lid); mit != old_to_new.end()) {
            proof_trace_.refutation_lemma_ids.push_back(mit->second);
        }
    }
    std::sort(proof_trace_.refutation_lemma_ids.begin(), proof_trace_.refutation_lemma_ids.end());
    proof_trace_.refutation_lemma_ids.erase(
        std::unique(proof_trace_.refutation_lemma_ids.begin(), proof_trace_.refutation_lemma_ids.end()),
        proof_trace_.refutation_lemma_ids.end());

    proof_trace_.valid = true;
}

std::string InductSolver::format_tstp_proof(std::string_view problem_name) const {
    if (!proof_trace_.valid) return {};

    std::ostringstream out;
    const std::string safe_prob = sanitize_tstp_comment(
        problem_name.empty() ? std::string_view("helix_problem") : problem_name, 128);
    out << "% Helix Induction Proof Skeleton for " << safe_prob << "\n";
    out << "% Input assertions: " << proof_trace_.input_assertions.size()
        << ", Proved lemmas: " << proof_trace_.lemmas.size() << "\n";

    // 1. Input assertions (axioms).
    for (const InductInputAssertionTrace& ax : proof_trace_.input_assertions) {
        out << "% ax_" << ax.input_index << " [smt]: " << sanitize_tstp_comment(ax.smt_formula) << "\n";
        out << "fof(ax_" << ax.input_index << ", axiom, " << ax.tstp_formula << ").\n";
    }

    auto emit_premise_list = [&](const std::vector<uint32_t>& in_idxs,
                                 const std::vector<uint32_t>& lem_ids) {
        out << "[";
        bool first = true;
        for (uint32_t idx : in_idxs) {
            if (!first) out << ", ";
            out << "ax_" << idx;
            first = false;
        }
        for (uint32_t lid : lem_ids) {
            if (!first) out << ", ";
            out << "lemma_" << lid;
            first = false;
        }
        out << "]";
    };

    // 2. Proved inductive lemmas (helper lemmas first, then main lemma) and their subgoals.
    for (const InductProofStep& step : proof_trace_.lemmas) {
        std::vector<std::string> subgoal_ids;
        subgoal_ids.reserve(step.subgoals.size());

        for (size_t si = 0; si < step.subgoals.size(); ++si) {
            const InductSubgoalTrace& sg = step.subgoals[si];
            std::string sg_id = "subgoal_" + std::to_string(step.lemma_id) + "_" +
                                std::to_string(si) + "_" + sanitize_tstp_lower_ident(sg.label, "case");
            subgoal_ids.push_back(sg_id);

            out << "% " << sg_id << " [smt]: " << sanitize_tstp_comment(sg.smt_formula) << "\n";
            out << "fof(" << sg_id << ", plain, " << sg.tstp_formula
                << ", inference(smt_oracle, [status(thm)], ";
            emit_premise_list(sg.premise_input_indices, sg.premise_lemma_ids);
            out << ")).\n";
        }

        const std::string_view sch_name = proof_scheme_name(step.scheme);
        out << "% lemma_" << step.lemma_id << (step.is_helper_lemma ? " [helper, " : " [main, ")
            << sch_name;
        if (!step.scheme_target.empty()) {
            out << " on " << sanitize_tstp_comment(step.scheme_target, 64);
        }
        out << "] [smt]: " << sanitize_tstp_comment(step.smt_formula) << "\n";

        out << "fof(lemma_" << step.lemma_id << ", plain, " << step.tstp_formula
            << ", inference(induction, [status(thm), scheme(" << sch_name;
        if (!step.scheme_target.empty()) {
            out << ", " << tstp_atomic_word(step.scheme_target);
        }
        out << ")], [";
        for (size_t si = 0; si < subgoal_ids.size(); ++si) {
            if (si > 0) out << ", ";
            out << subgoal_ids[si];
        }
        out << "])).\n";
    }

    // 3. Final black-box refutation check (`Axioms ∧ ProvedLemmas ∧ NegatedGoal => $false`).
    out << "fof(refutation, plain, $false, inference(smt_refutation, [status(thm)], ";
    emit_premise_list(proof_trace_.refutation_input_indices, proof_trace_.refutation_lemma_ids);
    out << ")).\n";

    return out.str();
}


} // namespace helix::induct

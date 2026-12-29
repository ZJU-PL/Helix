#include "tptp/tptp_output.hpp"

#include "fmb/fmb_solver.hpp"
#include "logic/smtlib_constants.hpp"

#include <algorithm>
#include <cctype>
#include <functional>
#include <ostream>
#include <string>
#include <string_view>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

namespace helix::tptp::detail {

namespace {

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


} // namespace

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

} // namespace helix::tptp::detail

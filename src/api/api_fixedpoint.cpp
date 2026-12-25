#include "api/api_context.hpp"
#include "logic/smtlib_constants.hpp"
#include "logic/term_utils.hpp"
#include "smtlib2/smtlib2_parser.hpp"

#include <cctype>
#include <fstream>
#include <sstream>
#include <string>
#include <unordered_set>
#include <vector>

namespace {

using namespace helix;
using namespace helix::api;

param_descrs_ref* mk_fp_param_descrs(context* ctx) {
    auto* d = new param_descrs_ref(*ctx);
    d->entries = {
        {"engine", HELIX_PK_SYMBOL, "CHC solving engine: 'auto' (default), 'portfolio', 'cegar', 'spacer', 'symex', 'kind', 'tpa', 'bit-ic3', or 'quic3'"},
        {"preprocess", HELIX_PK_BOOL, "enable CHC preprocessing passes with exact back-translation (default true)"},
        {"template_interp", HELIX_PK_BOOL, "enable template-guided interpolation for loop divergence prevention (default true)"},
        {"accel", HELIX_PK_BOOL, "enable linear loop acceleration (default true)"},
        {"bv_encoding", HELIX_PK_SYMBOL, "BitVec CHC encoding: 'auto' (default), 'int', or 'native'"},
        {"verify_solution", HELIX_PK_BOOL, "independently verify synthesized CHC invariants and counterexamples (default true)"},
        {"max_iterations", HELIX_PK_UINT, "maximum CEGAR refinements / Spacer levels (0 = unlimited)"},
        {"symex_max_depth", HELIX_PK_UINT, "maximum depth for fast forward symex / BMC stage (default 16)"},
        {"symex_timeout_ms", HELIX_PK_UINT, "time budget in ms for forward symex pre-stage (default 500)"},
        {"array_split", HELIX_PK_BOOL, "enable array relation-argument splitting in preprocessor (default true)"},
        {"adt_expand", HELIX_PK_BOOL, "enable ADT constructor expansion and size-argument extension (default true)"},
        {"global_guidance", HELIX_PK_BOOL, "enable GSpacer Global Guidance in Spacer engine (default true)"},
        {"bit_ic3", HELIX_PK_BOOL, "enable native bit-level IC3/PDR slice for pure BV CHCs (default true)"},
        {"quic3", HELIX_PK_BOOL, "enable Quic3 quantified array invariant slice for Array CHCs (default true)"},
        {"tpa", HELIX_PK_BOOL, "enable Transition Power Abstraction slice for linear arithmetic CHCs (default true)"},
        {"kind", HELIX_PK_BOOL, "enable k-induction slice for linear transition CHCs (default true)"},
        {"timeout", HELIX_PK_UINT, "timeout in milliseconds (0 = no timeout)"},
        {"sat_solver", HELIX_PK_SYMBOL, "external SAT backend: 'auto' (default), 'cadical', 'kissat', or 'cms'"},
    };
    return d;
}

std::string normalize_param_key(std::string_view raw) {
    std::string k;
    k.reserve(raw.size());
    for (char ch : raw) {
        if (ch == ':') continue;
        if (ch == '-') k.push_back('_');
        else k.push_back(static_cast<char>(std::tolower(static_cast<unsigned char>(ch))));
    }
    if (k.rfind("chc.", 0) == 0) k.erase(0, 4);
    else if (k.rfind("fp.", 0) == 0) k.erase(0, 3);
    else if (k.rfind("chc_", 0) == 0) k.erase(0, 4);
    else if (k.rfind("fp_", 0) == 0) k.erase(0, 3);
    return k;
}

std::string param_val_to_str(context* ctx, const param_val& v) {
    if (std::holds_alternative<symbol_ref*>(v)) {
        return ctx->symbol_name_str(std::get<symbol_ref*>(v));
    }
    if (std::holds_alternative<std::string>(v)) {
        return std::get<std::string>(v);
    }
    return "";
}

bool param_val_to_bool(context* ctx, const param_val& v, bool& out) {
    if (std::holds_alternative<bool>(v)) {
        out = std::get<bool>(v);
        return true;
    }
    std::string s = param_val_to_str(ctx, v);
    if (s == "true" || s == "1") { out = true; return true; }
    if (s == "false" || s == "0") { out = false; return true; }
    return false;
}

bool param_val_to_uint(const param_val& v, uint64_t& out) {
    if (std::holds_alternative<unsigned>(v)) {
        out = std::get<unsigned>(v);
        return true;
    }
    return false;
}

// Split a string into top-level balanced S-expressions (preserving strings, quoted symbols, ignoring comments).
// Returns false and populates `out_error` on unbalanced parentheses, unterminated literals, or bare tokens.
bool split_top_level_sexprs(std::string_view text,
                            std::vector<std::string>& out,
                            std::string& out_error) {
    out.clear();
    const size_t n = text.size();
    size_t i = 0;
    while (i < n) {
        while (i < n && std::isspace(static_cast<unsigned char>(text[i]))) ++i;
        if (i >= n) break;
        if (text[i] == ';') {
            while (i < n && text[i] != '\n') ++i;
            continue;
        }
        if (text[i] != '(') {
            out_error = std::string("unexpected top-level token starting with '") + text[i] + "'";
            return false;
        }
        size_t start = i;
        int depth = 0;
        bool in_str = false;
        bool in_bar = false;
        while (i < n) {
            char c = text[i];
            if (in_str) {
                if (c == '"' && i + 1 < n && text[i + 1] == '"') {
                    i += 2;
                    continue;
                }
                if (c == '"') in_str = false;
                ++i;
            } else if (in_bar) {
                if (c == '|') in_bar = false;
                ++i;
            } else if (c == ';') {
                while (i < n && text[i] != '\n') ++i;
            } else if (c == '"') {
                in_str = true;
                ++i;
            } else if (c == '|') {
                in_bar = true;
                ++i;
            } else if (c == '(') {
                ++depth;
                ++i;
            } else if (c == ')') {
                --depth;
                ++i;
                if (depth == 0) break;
            } else {
                ++i;
            }
        }
        if (in_str) {
            out_error = "unterminated string literal in fixedpoint input";
            return false;
        }
        if (in_bar) {
            out_error = "unterminated quoted symbol in fixedpoint input";
            return false;
        }
        if (depth != 0) {
            out_error = "unbalanced parentheses in fixedpoint input";
            return false;
        }
        out.emplace_back(text.substr(start, i - start));
    }
    return true;
}

// Extract direct child sub-expressions of a parenthesized list `(...)`.
std::vector<std::string> split_list_elems(std::string_view expr) {
    if (expr.size() < 2 || expr.front() != '(' || expr.back() != ')') return {};
    std::string_view inner = expr.substr(1, expr.size() - 2);
    std::vector<std::string> elems;
    const size_t n = inner.size();
    size_t i = 0;
    while (i < n) {
        while (i < n && std::isspace(static_cast<unsigned char>(inner[i]))) ++i;
        if (i >= n) break;
        if (inner[i] == ';') {
            while (i < n && inner[i] != '\n') ++i;
            continue;
        }
        size_t start = i;
        if (inner[i] == '(') {
            int depth = 0;
            bool in_str = false;
            bool in_bar = false;
            while (i < n) {
                char c = inner[i];
                if (in_str) {
                    if (c == '"' && i + 1 < n && inner[i + 1] == '"') { i += 2; continue; }
                    if (c == '"') in_str = false;
                    ++i;
                } else if (in_bar) {
                    if (c == '|') in_bar = false;
                    ++i;
                } else if (c == ';') {
                    while (i < n && inner[i] != '\n') ++i;
                } else if (c == '"') { in_str = true; ++i; }
                else if (c == '|') { in_bar = true; ++i; }
                else if (c == '(') { ++depth; ++i; }
                else if (c == ')') { --depth; ++i; if (depth == 0) break; }
                else ++i;
            }
        } else if (inner[i] == '"') {
            ++i;
            while (i < n) {
                if (inner[i] == '"' && i + 1 < n && inner[i + 1] == '"') { i += 2; continue; }
                if (inner[i] == '"') { ++i; break; }
                ++i;
            }
        } else if (inner[i] == '|') {
            ++i;
            while (i < n && inner[i] != '|') ++i;
            if (i < n) ++i;
        } else {
            while (i < n && !std::isspace(static_cast<unsigned char>(inner[i])) &&
                   inner[i] != '(' && inner[i] != ')' && inner[i] != ';') {
                ++i;
            }
        }
        elems.emplace_back(inner.substr(start, i - start));
    }
    return elems;
}

std::string unquote_sym(std::string_view s) {
    if (s.size() >= 2 && s.front() == '|' && s.back() == '|') {
        return std::string(s.substr(1, s.size() - 2));
    }
    return std::string(s);
}

// Parse standard `(set-logic HORN)` or Fixedpoint `(declare-rel)`/`(declare-var)`/`(rule)`/`(query)` script.
bool import_fixedpoint_content(context* ctx,
                               chc::ChcSolver* solver,
                               const std::string& content,
                               std::vector<Term*>& out_queries) {
    out_queries.clear();

    std::vector<std::string> sexprs;
    std::string split_err;
    if (!split_top_level_sexprs(content, sexprs, split_err)) {
        ctx->set_error(HELIX_PARSER_ERROR, split_err);
        return false;
    }
    std::vector<std::pair<std::string, std::string>> decl_vars; // (name, sort_str)
    std::vector<std::string> rel_names;
    std::unordered_map<std::string, std::vector<std::string>> rel_sorts;
    std::vector<std::pair<std::string, std::string>> rule_tags; // (tag_name, rule_name)
    std::vector<std::string> query_tags;
    std::ostringstream smt_buf;
    size_t rule_idx = 0;
    size_t query_idx = 0;

    auto wrap_vars = [&](const std::string& quant, const std::string& body) -> std::string {
        if (decl_vars.empty()) return body;
        std::ostringstream os;
        os << "(" << quant << " (";
        for (size_t i = 0; i < decl_vars.size(); ++i) {
            if (i > 0) os << " ";
            os << "(" << decl_vars[i].first << " " << decl_vars[i].second << ")";
        }
        os << ") " << body << ")";
        return os.str();
    };

    for (const std::string& se : sexprs) {
        auto elems = split_list_elems(se);
        if (elems.empty()) continue;
        const std::string& cmd = elems[0];

        if (cmd == "check-sat" || cmd == "get-model" || cmd == "get-value" ||
            cmd == "get-proof" || cmd == "get-unsat-core" || cmd == "exit" ||
            cmd == "set-logic" || cmd == "set-info" || cmd == "set-option") {
            continue;
        }
        if (cmd == "declare-rel" && elems.size() >= 3) {
            std::string rn = unquote_sym(elems[1]);
            rel_names.push_back(rn);
            rel_sorts[rn] = split_list_elems(elems[2]);
            smt_buf << "(declare-fun " << elems[1] << " " << elems[2] << " Bool)\n";
            continue;
        }
        if (cmd == "declare-var" && elems.size() >= 3) {
            decl_vars.emplace_back(elems[1], elems[2]);
            continue;
        }
        if (cmd == "rule" && elems.size() >= 2) {
            std::string tag = "@__helix_fp_rule_" + std::to_string(rule_idx++);
            std::string rname = (elems.size() >= 3) ? unquote_sym(elems[2]) : "";
            rule_tags.emplace_back(tag, rname);
            smt_buf << "(assert (! " << wrap_vars("forall", elems[1]) << " :named " << tag << "))\n";
            continue;
        }
        if (cmd == "query" && elems.size() >= 2) {
            std::string tag = "@__helix_fp_query_" + std::to_string(query_idx++);
            query_tags.push_back(tag);
            std::string qbody = elems[1];
            auto sit = rel_sorts.find(unquote_sym(qbody));
            if (sit != rel_sorts.end() && !sit->second.empty()) {
                std::ostringstream qos;
                qos << "(exists (";
                for (size_t qi = 0; qi < sit->second.size(); ++qi) {
                    if (qi > 0) qos << " ";
                    qos << "(@__fpq_" << qi << " " << sit->second[qi] << ")";
                }
                qos << ") (" << qbody;
                for (size_t qi = 0; qi < sit->second.size(); ++qi) {
                    qos << " @__fpq_" << qi;
                }
                qos << "))";
                qbody = qos.str();
            } else {
                qbody = wrap_vars("exists", qbody);
            }
            smt_buf << "(assert (! " << qbody << " :named " << tag << "))\n";
            continue;
        }
        smt_buf << se << "\n";
    }

    // Collect names declared by the script itself so pre-seeding `tmp` from `ctx`
    // never collides with repeated `(declare-rel)` / `(declare-fun)` on the same Context.
    std::unordered_set<std::string> script_decl_funs;
    std::unordered_set<std::string> script_decl_sorts;
    for (const std::string& se : sexprs) {
        auto elems = split_list_elems(se);
        if (elems.size() < 2) continue;
        const std::string& cmd = elems[0];
        if (cmd == "declare-rel" || cmd == "declare-fun" || cmd == "declare-const" ||
            cmd == "define-fun" || cmd == "define-fun-rec") {
            script_decl_funs.insert(unquote_sym(elems[1]));
        } else if (cmd == "declare-sort" || cmd == "define-sort" || cmd == "declare-datatype") {
            script_decl_sorts.insert(unquote_sym(elems[1]));
        } else if (cmd == "declare-datatypes" && elems.size() >= 2) {
            for (const std::string& dt_decl : split_list_elems(elems[1])) {
                auto parts = split_list_elems(dt_decl);
                if (!parts.empty()) script_decl_sorts.insert(unquote_sym(parts[0]));
            }
        }
    }

    HelixSolver tmp;
    tmp.set_option(":print-success", false);
    tmp.set_option(":continue-on-error", false);
    tmp.set_option(":produce-assertions", true);
    tmp.theory().set_logic(Logics::all_logic());

    // Pre-seed tmp only with ctx declarations not re-declared by the script itself.
    translator tr_in(ctx->theory(), tmp.theory());
    for (const auto& e : ctx->theory().declared_sorts()) {
        SortSymbol* cs = e.value;
        if (!cs || cs->is_internal()) continue;
        if (script_decl_sorts.count(std::string(cs->name()))) continue;
        if (cs->is_datatype()) {
            if (cs->num_params() == 0) {
                (void)tr_in.translate_sort(ctx->theory().get_sort(cs->name()));
            } else {
                std::vector<Sort*> dummy_args(cs->num_params(), ctx->theory().int_sort());
                (void)tr_in.translate_sort(ctx->theory().get_sort(cs, {}, dummy_args));
            }
        } else if (!tmp.theory().lookup_sort_symbol(cs->name())) {
            tmp.theory().declare_sort(cs->name(), cs->num_params());
        }
    }
    for (FunctionSymbol* cf : ctx->theory().all_declared_funs_order()) {
        if (!cf || !cf->is_uninterpreted() || cf->is_defined() || cf->is_intern() ||
            cf->is_constructor() || cf->is_selector() || cf->is_tester()) {
            continue;
        }
        if (script_decl_funs.count(std::string(cf->name()))) continue;
        (void)tr_in.translate_fun(cf);
    }

    std::string script = smt_buf.str();
    if (!script.empty()) {
        std::istringstream iss(script);
        std::ostringstream sink;
        SMTLIB2Parser parser(tmp, tmp.options(), sink);
        try {
            parser.parse_stream(iss);
        } catch (const std::exception& ex) {
            ctx->set_error(HELIX_PARSER_ERROR, ex.what());
            return false;
        }
    }

    // Bind symbols in `tmp` that already exist with matching signature in `ctx`;
    // if a symbol name exists in `ctx` with a DIFFERENT signature, allocate/reuse a proper
    // overload in `ctx` (matching `Helix_mk_func_decl`) so signatures never collide!
    translator tr_out(tmp.theory(), ctx->theory());
    for (const auto& e : tmp.theory().declared_sorts()) {
        SortSymbol* ts = e.value;
        if (!ts || ts->is_internal()) continue;
        if (SortSymbol* cs = ctx->theory().lookup_sort_symbol(ts->name())) {
            if (ts->num_params() == 0 && cs->num_params() == 0) {
                tr_out.bind_sort(tmp.theory().get_sort(ts->name()), ctx->theory().get_sort(cs->name()));
            }
        }
    }
    for (FunctionSymbol* tf : tmp.theory().all_declared_funs_order()) {
        if (!tf || !tf->is_uninterpreted() || tf->is_defined() || tf->is_intern() ||
            tf->is_constructor() || tf->is_selector() || tf->is_tester()) {
            continue;
        }
        std::vector<Sort*> c_params;
        c_params.reserve(tf->num_params());
        for (Sort* ps : tf->param_sorts()) c_params.push_back(tr_out.translate_sort(ps));
        Sort* c_ret = tr_out.translate_sort(tf->return_sort());
        std::string nm(tf->name());
        if (FunctionSymbol* existing = ctx->theory().lookup_declared_fun(nm)) {
            if (existing->matches_signature(nm, {}, c_params, c_ret)) {
                tr_out.bind_fun(tf, existing);
            } else if (FunctionSymbol* ov = ctx->find_fun_overload(nm, c_params, c_ret)) {
                tr_out.bind_fun(tf, ov);
            } else {
                std::string mangled;
                do {
                    mangled = nm + "!" + std::to_string(ctx->next_fresh_id());
                } while (ctx->theory().lookup_declared_fun(mangled));
                FunctionSymbol* f = ctx->theory().declare_fun(mangled, c_params, c_ret);
                ctx->register_fun_overload(nm, f, true);
                tr_out.bind_fun(tf, f);
            }
        }
    }
    tr_out.clone_declarations();

    // Register relations explicitly declared via `(declare-rel ...)` or Bool-returning uninterpreted funs
    std::unordered_set<std::string> explicit_rels(rel_names.begin(), rel_names.end());
    for (FunctionSymbol* tf : tmp.theory().all_declared_funs_order()) {
        if (!tf || !tf->is_uninterpreted() || tf->is_defined() || tf->is_intern()) continue;
        if (!tf->return_sort()->is_bool_sort()) continue;
        if (explicit_rels.count(std::string(tf->name())) || rel_names.empty()) {
            FunctionSymbol* cf = tr_out.translate_fun(tf);
            if (cf) solver->register_relation(cf);
        }
    }

    // Resolve tagged rules & queries via HelixSolver::lookup_named_term (since assert_term strips :named
    // from get_assertions() and records named formulas in the named table).
    std::unordered_set<Term*, TermPtrHash, TermPtrEq> handled_bare;
    for (const auto& [tag, rname] : rule_tags) {
        if (Term* t = tmp.lookup_named_term(tag)) {
            Term* bare = strip_annotations(t);
            handled_bare.insert(bare);
            if (Term* ct = tr_out.translate_term(bare)) {
                solver->add_rule(ct, rname);
            }
        }
    }
    for (const std::string& tag : query_tags) {
        if (Term* t = tmp.lookup_named_term(tag)) {
            Term* bare = strip_annotations(t);
            handled_bare.insert(bare);
            if (Term* ct = tr_out.translate_term(bare)) {
                out_queries.push_back(ct);
            }
        }
    }

    // Any remaining untagged assertions (e.g., standard `(set-logic HORN)` `(assert ...)`) go as axioms
    for (Term* ta : tmp.get_assertions()) {
        if (!ta) continue;
        Term* bare = strip_annotations(ta);
        if (handled_bare.count(bare)) continue;
        if (Term* ct = tr_out.translate_term(bare)) {
            solver->assert_axiom(ct);
        }
    }

    return true;
}

} // namespace

extern "C" {

Helix_fixedpoint HELIX_API Helix_mk_fixedpoint(Helix_context c) {
    HELIX_RESET_ERR_RET(c, nullptr);
    HELIX_API_TRY
        auto* ctx = to_ctx(c);
        auto* fp = new fixedpoint_ref(*ctx, ctx->theory());
        return of_fp(fp);
    HELIX_API_CATCH(c, nullptr)
}

void HELIX_API Helix_fixedpoint_inc_ref(Helix_context, Helix_fixedpoint d) {
    if (d) to_fp(d)->inc_ref();
}

void HELIX_API Helix_fixedpoint_dec_ref(Helix_context, Helix_fixedpoint d) {
    if (d) to_fp(d)->dec_ref();
}

void HELIX_API Helix_fixedpoint_add_rule(Helix_context c, Helix_fixedpoint d,
                                         Helix_ast rule, Helix_symbol name) {
    HELIX_RESET_ERR(c);
    if (!d) { to_ctx(c)->set_error(HELIX_INVALID_ARG, "null fixedpoint handle"); return; }
    HELIX_API_TRY
        Term* t = get_term(c, rule);
        if (!t) return;
        std::string nm = name ? to_ctx(c)->symbol_name_str(to_sym(name)) : "";
        to_fp(d)->solver->add_rule(t, nm);
    HELIX_API_CATCH_VOID(c)
}

void HELIX_API Helix_fixedpoint_add_fact(Helix_context c, Helix_fixedpoint d,
                                         Helix_func_decl r,
                                         unsigned num_args, unsigned args[]) {
    HELIX_RESET_ERR(c);
    if (!d) { to_ctx(c)->set_error(HELIX_INVALID_ARG, "null fixedpoint handle"); return; }
    HELIX_API_TRY
        FunctionSymbol* fn = get_fun(c, r);
        if (!fn) return;
        if (num_args != fn->num_params()) {
            to_ctx(c)->set_error(HELIX_INVALID_ARG, "fact argument count mismatch with relation arity");
            return;
        }
        Theory& th = to_ctx(c)->theory();
        std::vector<Term*> targs;
        targs.reserve(num_args);
        for (unsigned i = 0; i < num_args; ++i) {
            Sort* s = fn->param_sorts()[i]->real_sort();
            if (s->is_int_sort()) {
                targs.push_back(th.numeral(static_cast<int64_t>(args[i]), s));
            } else if (s->is_bitvec_sort()) {
                targs.push_back(th.bitvec_const(BigInt(static_cast<uint64_t>(args[i])), s->bitvec_width()));
            } else if (s->is_bool_sort()) {
                targs.push_back(args[i] ? th.true_term() : th.false_term());
            } else if (s->is_real_sort()) {
                targs.push_back(th.constant(Rational::value_of(static_cast<int64_t>(args[i])), s));
            } else {
                to_ctx(c)->set_error(HELIX_INVALID_ARG, "unsupported sort for unsigned fact argument; use Helix_fixedpoint_add_fact_ast");
                return;
            }
        }
        to_fp(d)->solver->add_fact(fn, targs);
    HELIX_API_CATCH_VOID(c)
}

void HELIX_API Helix_fixedpoint_add_fact_ast(Helix_context c, Helix_fixedpoint d,
                                             Helix_func_decl r,
                                             unsigned num_args, Helix_ast const args[]) {
    HELIX_RESET_ERR(c);
    if (!d) { to_ctx(c)->set_error(HELIX_INVALID_ARG, "null fixedpoint handle"); return; }
    HELIX_API_TRY
        FunctionSymbol* fn = get_fun(c, r);
        if (!fn) return;
        if (num_args != fn->num_params()) {
            to_ctx(c)->set_error(HELIX_INVALID_ARG, "fact argument count mismatch with relation arity");
            return;
        }
        std::vector<Term*> targs;
        targs.reserve(num_args);
        for (unsigned i = 0; i < num_args; ++i) {
            Term* t = get_term(c, args[i]);
            if (!t) return;
            targs.push_back(t);
        }
        to_fp(d)->solver->add_fact(fn, targs);
    HELIX_API_CATCH_VOID(c)
}

void HELIX_API Helix_fixedpoint_assert(Helix_context c, Helix_fixedpoint d, Helix_ast axiom) {
    HELIX_RESET_ERR(c);
    if (!d) { to_ctx(c)->set_error(HELIX_INVALID_ARG, "null fixedpoint handle"); return; }
    HELIX_API_TRY
        Term* t = get_term(c, axiom);
        if (!t) return;
        to_fp(d)->solver->assert_axiom(t);
    HELIX_API_CATCH_VOID(c)
}

void HELIX_API Helix_fixedpoint_register_relation(Helix_context c, Helix_fixedpoint d,
                                                  Helix_func_decl f) {
    HELIX_RESET_ERR(c);
    if (!d) { to_ctx(c)->set_error(HELIX_INVALID_ARG, "null fixedpoint handle"); return; }
    HELIX_API_TRY
        FunctionSymbol* fn = get_fun(c, f);
        if (!fn) return;
        to_fp(d)->solver->register_relation(fn);
    HELIX_API_CATCH_VOID(c)
}

Helix_lbool HELIX_API Helix_fixedpoint_query(Helix_context c, Helix_fixedpoint d,
                                             Helix_ast query) {
    HELIX_RESET_ERR_RET(c, HELIX_L_UNDEF);
    if (!d) { to_ctx(c)->set_error(HELIX_INVALID_ARG, "null fixedpoint handle"); return HELIX_L_UNDEF; }
    HELIX_API_TRY
        Term* q = get_term(c, query);
        if (!q) return HELIX_L_UNDEF;
        return of_lbool(to_fp(d)->solver->query(q));
    HELIX_API_CATCH(c, HELIX_L_UNDEF)
}

Helix_lbool HELIX_API Helix_fixedpoint_query_relations(Helix_context c, Helix_fixedpoint d,
                                                       unsigned num_relations,
                                                       Helix_func_decl const relations[]) {
    HELIX_RESET_ERR_RET(c, HELIX_L_UNDEF);
    if (!d) { to_ctx(c)->set_error(HELIX_INVALID_ARG, "null fixedpoint handle"); return HELIX_L_UNDEF; }
    HELIX_API_TRY
        std::vector<FunctionSymbol*> fns;
        fns.reserve(num_relations);
        for (unsigned i = 0; i < num_relations; ++i) {
            FunctionSymbol* fn = get_fun(c, relations[i]);
            if (!fn) return HELIX_L_UNDEF;
            fns.push_back(fn);
        }
        return of_lbool(to_fp(d)->solver->query_relations(fns));
    HELIX_API_CATCH(c, HELIX_L_UNDEF)
}

Helix_ast HELIX_API Helix_fixedpoint_get_answer(Helix_context c, Helix_fixedpoint d) {
    HELIX_RESET_ERR_RET(c, nullptr);
    if (!d) { to_ctx(c)->set_error(HELIX_INVALID_ARG, "null fixedpoint handle"); return nullptr; }
    HELIX_API_TRY
        Term* ans = to_fp(d)->solver->get_answer();
        return ans ? of_ast_ref(to_ctx(c)->wrap_term(ans)) : nullptr;
    HELIX_API_CATCH(c, nullptr)
}

Helix_string HELIX_API Helix_fixedpoint_get_reason_unknown(Helix_context c, Helix_fixedpoint d) {
    HELIX_RESET_ERR_RET(c, "");
    if (!d) { to_ctx(c)->set_error(HELIX_INVALID_ARG, "null fixedpoint handle"); return ""; }
    HELIX_API_TRY
        return to_ctx(c)->mk_external_string(to_fp(d)->solver->last_reason_unknown());
    HELIX_API_CATCH(c, "")
}

void HELIX_API Helix_fixedpoint_update_rule(Helix_context c, Helix_fixedpoint d,
                                            Helix_ast a, Helix_symbol name) {
    HELIX_RESET_ERR(c);
    if (!d) { to_ctx(c)->set_error(HELIX_INVALID_ARG, "null fixedpoint handle"); return; }
    HELIX_API_TRY
        Term* t = get_term(c, a);
        if (!t) return;
        std::string nm = name ? to_ctx(c)->symbol_name_str(to_sym(name)) : "";
        to_fp(d)->solver->update_rule(t, nm);
    HELIX_API_CATCH_VOID(c)
}

unsigned HELIX_API Helix_fixedpoint_get_num_levels(Helix_context c, Helix_fixedpoint d,
                                                   Helix_func_decl pred) {
    HELIX_RESET_ERR_RET(c, 0);
    if (!d) { to_ctx(c)->set_error(HELIX_INVALID_ARG, "null fixedpoint handle"); return 0; }
    HELIX_API_TRY
        FunctionSymbol* fn = get_fun(c, pred);
        if (!fn) return 0;
        return to_fp(d)->solver->get_num_levels(fn);
    HELIX_API_CATCH(c, 0)
}

Helix_ast HELIX_API Helix_fixedpoint_get_cover_delta(Helix_context c, Helix_fixedpoint d,
                                                     int level, Helix_func_decl pred) {
    HELIX_RESET_ERR_RET(c, nullptr);
    if (!d) { to_ctx(c)->set_error(HELIX_INVALID_ARG, "null fixedpoint handle"); return nullptr; }
    HELIX_API_TRY
        auto* ctx = to_ctx(c);
        FunctionSymbol* fn = get_fun(c, pred);
        if (!fn) return nullptr;
        auto* solver = to_fp(d)->solver.get();
        Term* raw = solver->get_cover_delta(level, fn);
        if (!raw) return nullptr;

        // Map internal canonical relation parameters to de Bruijn bound variables Var(0..k-1)
        // so callers can apply `Helix_substitute_vars` directly.
        const std::vector<TermVariable*>* params = nullptr;
        if (const auto* inv = solver->last_solution().find_by_fn(fn)) {
            params = &inv->params;
        } else if (const auto* prob = solver->last_problem()) {
            if (auto rid = prob->find_rel(fn)) {
                params = &prob->rels[*rid].canonical_params;
            }
        }
        if (params && !params->empty()) {
            std::unordered_map<TermVariable*, Term*> subst;
            size_t n = std::min(params->size(), static_cast<size_t>(fn->num_params()));
            for (size_t i = 0; i < n; ++i) {
                subst[(*params)[i]] = ctx->mk_bound_var(static_cast<unsigned>(i), fn->param_sorts()[i]);
            }
            raw = substitute_term(ctx->theory(), raw, subst);
        }
        return of_ast_ref(ctx->wrap_term(raw));
    HELIX_API_CATCH(c, nullptr)
}

void HELIX_API Helix_fixedpoint_add_cover(Helix_context c, Helix_fixedpoint d,
                                          int level, Helix_func_decl pred, Helix_ast property) {
    HELIX_RESET_ERR(c);
    if (!d) { to_ctx(c)->set_error(HELIX_INVALID_ARG, "null fixedpoint handle"); return; }
    HELIX_API_TRY
        auto* ctx = to_ctx(c);
        FunctionSymbol* fn = get_fun(c, pred);
        Term* prop = get_term(c, property);
        if (!fn || !prop) return;
        // Pass de Bruijn bound variables Var(0..k-1) matching `pred`'s parameter sorts so
        // ChcSolver maps them accurately to canonical relation params (symmetric with get_cover_delta).
        std::vector<TermVariable*> formal_vars;
        formal_vars.reserve(fn->num_params());
        for (unsigned i = 0; i < fn->num_params(); ++i) {
            Term* bv = ctx->mk_bound_var(i, fn->param_sorts()[i]);
            formal_vars.push_back(bv && bv->is_variable() ? bv->as_var() : nullptr);
        }
        to_fp(d)->solver->add_cover(level, fn, prop, std::move(formal_vars));
    HELIX_API_CATCH_VOID(c)
}

Helix_ast_vector HELIX_API Helix_fixedpoint_get_rules(Helix_context c, Helix_fixedpoint d) {
    HELIX_RESET_ERR_RET(c, nullptr);
    if (!d) { to_ctx(c)->set_error(HELIX_INVALID_ARG, "null fixedpoint handle"); return nullptr; }
    HELIX_API_TRY
        return of_ast_vec(wrap_term_vec(to_ctx(c), to_fp(d)->solver->get_rules()));
    HELIX_API_CATCH(c, nullptr)
}

Helix_ast_vector HELIX_API Helix_fixedpoint_get_assertions(Helix_context c, Helix_fixedpoint d) {
    HELIX_RESET_ERR_RET(c, nullptr);
    if (!d) { to_ctx(c)->set_error(HELIX_INVALID_ARG, "null fixedpoint handle"); return nullptr; }
    HELIX_API_TRY
        return of_ast_vec(wrap_term_vec(to_ctx(c), to_fp(d)->solver->get_assertions()));
    HELIX_API_CATCH(c, nullptr)
}

void HELIX_API Helix_fixedpoint_set_params(Helix_context c, Helix_fixedpoint d, Helix_params p) {
    HELIX_RESET_ERR(c);
    if (!d || !p) { to_ctx(c)->set_error(HELIX_INVALID_ARG, "null fixedpoint or params handle"); return; }
    HELIX_API_TRY
        auto* ctx = to_ctx(c);
        auto& cp = to_fp(d)->solver->params();
        for (const auto& [raw_k, val] : to_params(p)->entries) {
            std::string k = normalize_param_key(raw_k);
            bool bv = false;
            uint64_t uv = 0;
            if (k == "engine") {
                std::string s = param_val_to_str(ctx, val);
                for (char& ch : s) ch = static_cast<char>(std::tolower(static_cast<unsigned char>(ch)));
                if (s == "bit_ic3") s = "bit-ic3";
                if (!s.empty()) cp.engine = s;
            } else if (k == "preprocess") {
                if (param_val_to_bool(ctx, val, bv)) cp.preprocess = bv;
            } else if (k == "template_interp") {
                if (param_val_to_bool(ctx, val, bv)) cp.template_interp = bv;
            } else if (k == "accel") {
                if (param_val_to_bool(ctx, val, bv)) cp.accel = bv;
            } else if (k == "bv_encoding") {
                std::string s = param_val_to_str(ctx, val);
                if (!s.empty()) cp.bv_encoding = s;
            } else if (k == "verify_solution") {
                if (param_val_to_bool(ctx, val, bv)) cp.verify_solution = bv;
            } else if (k == "max_iterations") {
                if (param_val_to_uint(val, uv)) cp.max_iterations = static_cast<uint32_t>(uv);
            } else if (k == "symex_max_depth") {
                if (param_val_to_uint(val, uv)) cp.symex_max_depth = static_cast<uint32_t>(uv);
            } else if (k == "symex_timeout_ms") {
                if (param_val_to_uint(val, uv)) cp.symex_timeout_ms = static_cast<int64_t>(uv);
            } else if (k == "array_split") {
                if (param_val_to_bool(ctx, val, bv)) cp.array_split = bv;
            } else if (k == "adt_expand") {
                if (param_val_to_bool(ctx, val, bv)) cp.adt_expand = bv;
            } else if (k == "global_guidance" || k == "use_global_guidance") {
                if (param_val_to_bool(ctx, val, bv)) cp.use_global_guidance = bv;
            } else if (k == "bit_ic3" || k == "enable_bit_ic3") {
                if (param_val_to_bool(ctx, val, bv)) cp.enable_bit_ic3 = bv;
            } else if (k == "quic3" || k == "enable_quic3") {
                if (param_val_to_bool(ctx, val, bv)) cp.enable_quic3 = bv;
            } else if (k == "tpa" || k == "enable_tpa") {
                if (param_val_to_bool(ctx, val, bv)) cp.enable_tpa = bv;
            } else if (k == "kind" || k == "enable_kind") {
                if (param_val_to_bool(ctx, val, bv)) cp.enable_kind = bv;
            } else if (k == "timeout") {
                if (param_val_to_uint(val, uv)) cp.timeout_ms = static_cast<int64_t>(uv);
            } else if (k == "sat_solver") {
                std::string s = param_val_to_str(ctx, val);
                if (!s.empty()) cp.sat_solver = s;
            }
        }
    HELIX_API_CATCH_VOID(c)
}

Helix_param_descrs HELIX_API Helix_fixedpoint_get_param_descrs(Helix_context c, Helix_fixedpoint d) {
    HELIX_RESET_ERR_RET(c, nullptr);
    if (!d) { to_ctx(c)->set_error(HELIX_INVALID_ARG, "null fixedpoint handle"); return nullptr; }
    HELIX_API_TRY
        return of_pd(mk_fp_param_descrs(to_ctx(c)));
    HELIX_API_CATCH(c, nullptr)
}

Helix_string HELIX_API Helix_fixedpoint_get_help(Helix_context c, Helix_fixedpoint d) {
    HELIX_RESET_ERR_RET(c, "");
    if (!d) { to_ctx(c)->set_error(HELIX_INVALID_ARG, "null fixedpoint handle"); return ""; }
    HELIX_API_TRY
        auto* ctx = to_ctx(c);
        param_descrs_ref* desc = mk_fp_param_descrs(ctx);
        std::ostringstream os;
        for (const auto& e : desc->entries) {
            os << "  :" << e.name << " - " << e.doc << "\n";
        }
        if (ctx->user_ref_count()) { desc->inc_ref(); desc->dec_ref(); }
        return ctx->mk_external_string(os.str());
    HELIX_API_CATCH(c, "")
}

Helix_stats HELIX_API Helix_fixedpoint_get_statistics(Helix_context c, Helix_fixedpoint d) {
    HELIX_RESET_ERR_RET(c, nullptr);
    if (!d) { to_ctx(c)->set_error(HELIX_INVALID_ARG, "null fixedpoint handle"); return nullptr; }
    HELIX_API_TRY
        auto* ctx = to_ctx(c);
        const auto& cs = to_fp(d)->solver->stats();
        auto* st = new stats_ref(*ctx);
        st->entries.push_back({"solve_calls", true, cs.solve_calls, 0.0});
        st->entries.push_back({"cegar_refinements", true, cs.cegar_refinements, 0.0});
        st->entries.push_back({"cegar_preds", true, cs.cegar_preds, 0.0});
        st->entries.push_back({"symex_states", true, cs.symex_states, 0.0});
        st->entries.push_back({"spacer_lemmas", true, cs.spacer_lemmas, 0.0});
        st->entries.push_back({"spacer_max_level", true, cs.spacer_max_level, 0.0});
        st->entries.push_back({"time", false, 0, cs.last_time_sec});
        st->raw_text = "(:solve_calls " + std::to_string(cs.solve_calls) +
                       " :cegar_refinements " + std::to_string(cs.cegar_refinements) +
                       " :cegar_preds " + std::to_string(cs.cegar_preds) +
                       " :symex_states " + std::to_string(cs.symex_states) +
                       " :spacer_lemmas " + std::to_string(cs.spacer_lemmas) + ")";
        return of_stats(st);
    HELIX_API_CATCH(c, nullptr)
}

Helix_string HELIX_API Helix_fixedpoint_to_string(Helix_context c, Helix_fixedpoint d,
                                                  unsigned num_queries, Helix_ast queries[]) {
    HELIX_RESET_ERR_RET(c, "");
    if (!d) { to_ctx(c)->set_error(HELIX_INVALID_ARG, "null fixedpoint handle"); return ""; }
    HELIX_API_TRY
        std::vector<Term*> qs;
        qs.reserve(num_queries);
        for (unsigned i = 0; i < num_queries; ++i) {
            Term* q = get_term(c, queries[i]);
            if (!q) return "";
            qs.push_back(q);
        }
        return to_ctx(c)->mk_external_string(to_fp(d)->solver->to_string(qs));
    HELIX_API_CATCH(c, "")
}

Helix_ast_vector HELIX_API Helix_fixedpoint_from_string(Helix_context c, Helix_fixedpoint d,
                                                        Helix_string s) {
    HELIX_RESET_ERR_RET(c, nullptr);
    if (!d || !s) { to_ctx(c)->set_error(HELIX_INVALID_ARG, "null fixedpoint handle or string"); return nullptr; }
    HELIX_API_TRY
        std::vector<Term*> qs;
        if (!import_fixedpoint_content(to_ctx(c), to_fp(d)->solver.get(), std::string(s), qs)) {
            return nullptr;
        }
        return of_ast_vec(wrap_term_vec(to_ctx(c), qs));
    HELIX_API_CATCH(c, nullptr)
}

Helix_ast_vector HELIX_API Helix_fixedpoint_from_file(Helix_context c, Helix_fixedpoint d,
                                                      Helix_string s) {
    HELIX_RESET_ERR_RET(c, nullptr);
    if (!d || !s) { to_ctx(c)->set_error(HELIX_INVALID_ARG, "null fixedpoint handle or file name"); return nullptr; }
    HELIX_API_TRY
        std::ifstream ifs(s);
        if (!ifs.is_open()) {
            to_ctx(c)->set_error(HELIX_FILE_ACCESS_ERROR, std::string("cannot open file: ") + s);
            return nullptr;
        }
        std::ostringstream buf;
        buf << ifs.rdbuf();
        std::vector<Term*> qs;
        if (!import_fixedpoint_content(to_ctx(c), to_fp(d)->solver.get(), buf.str(), qs)) {
            return nullptr;
        }
        return of_ast_vec(wrap_term_vec(to_ctx(c), qs));
    HELIX_API_CATCH(c, nullptr)
}

void HELIX_API Helix_fixedpoint_push(Helix_context c, Helix_fixedpoint d) {
    HELIX_RESET_ERR(c);
    if (!d) { to_ctx(c)->set_error(HELIX_INVALID_ARG, "null fixedpoint handle"); return; }
    HELIX_API_TRY
        to_fp(d)->solver->push();
    HELIX_API_CATCH_VOID(c)
}

void HELIX_API Helix_fixedpoint_pop(Helix_context c, Helix_fixedpoint d) {
    HELIX_RESET_ERR(c);
    if (!d) { to_ctx(c)->set_error(HELIX_INVALID_ARG, "null fixedpoint handle"); return; }
    HELIX_API_TRY
        to_fp(d)->solver->pop();
    HELIX_API_CATCH_VOID(c)
}

} // extern "C"

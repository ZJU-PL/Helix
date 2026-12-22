#include "api/api_context.hpp"
#include "smtlib2/smtlib2_parser.hpp"

#include <cstdlib>
#include <fstream>
#include <sstream>
#include <string>
#include <vector>

namespace {

using namespace helix;
using namespace helix::api;

void sync_logic_if_needed(solver_ref* sr) {
    if (!sr->logic_name.empty()) {
        if (!sr->solver->theory().has_logic() ||
            sr->solver->theory().logic().name() != sr->logic_name) {
            sr->solver->set_logic(sr->logic_name);
        }
    } else if (!sr->solver->theory().has_logic()) {
        sr->solver->theory().set_logic(Logics::all_logic());
    }
}

void parse_smtlib_stats(const std::string& raw, std::vector<stat_entry>& out) {
    out.clear();
    size_t i = 0, n = raw.size();
    while (i < n) {
        if (raw[i] == ':') {
            size_t ks = i++;
            while (i < n && !std::isspace(static_cast<unsigned char>(raw[i])) && raw[i] != '(' && raw[i] != ')') ++i;
            std::string key = raw.substr(ks + 1, i - ks - 1);
            while (i < n && std::isspace(static_cast<unsigned char>(raw[i]))) ++i;
            if (i >= n || raw[i] == ')') break;
            if (raw[i] == '(') {
                int depth = 1;
                ++i;
                while (i < n && depth > 0) {
                    if (raw[i] == '(') ++depth;
                    else if (raw[i] == ')') --depth;
                    ++i;
                }
                continue;
            }
            size_t vs = i;
            while (i < n && !std::isspace(static_cast<unsigned char>(raw[i])) && raw[i] != ')') ++i;
            std::string vstr = raw.substr(vs, i - vs);
            bool is_int = !vstr.empty();
            for (char ch : vstr) {
                if (!std::isdigit(static_cast<unsigned char>(ch))) { is_int = false; break; }
            }
            if (is_int) {
                stat_entry e;
                e.key = std::move(key);
                e.is_uint = true;
                e.uint_val = std::strtoull(vstr.c_str(), nullptr, 10);
                out.push_back(std::move(e));
            } else {
                char* endp = nullptr;
                double dv = std::strtod(vstr.c_str(), &endp);
                if (endp && *endp == '\0') {
                    stat_entry e;
                    e.key = std::move(key);
                    e.is_uint = false;
                    e.double_val = dv;
                    out.push_back(std::move(e));
                }
            }
        } else {
            ++i;
        }
    }
}

Term* ctx_to_solver_term(context* ctx, solver_ref* sr, Term* t) {
    if (!sr->owns_solver) return t;
    translator tr(ctx->theory(), sr->solver->theory());
    tr.clone_declarations();
    return tr.translate_term(t);
}

Term* solver_to_ctx_term(context* ctx, solver_ref* sr, Term* t) {
    if (!sr->owns_solver || !t) return t;
    translator tr(sr->solver->theory(), ctx->theory());
    return tr.translate_term(t);
}

ast_vector_ref* wrap_term_vec(context* ctx, const std::vector<Term*>& terms) {
    auto* vec = new ast_vector_ref(*ctx);
    vec->items.reserve(terms.size());
    for (Term* t : terms) {
        ast_ref* ar = ctx->wrap_term(t);
        if (ar && ctx->user_ref_count()) ar->inc_ref();
        vec->items.push_back(ar);
    }
    return vec;
}

const char* reason_unknown_str(ReasonUnknown r) {
    switch (r) {
        case ReasonUnknown::NONE: return "";
        case ReasonUnknown::MEMOUT: return "memout";
        case ReasonUnknown::TIMEOUT: return "timeout";
        case ReasonUnknown::INCOMPLETE: return "incomplete";
        case ReasonUnknown::CANCELLED: return "cancelled";
        case ReasonUnknown::CRASHED: return "crashed";
        case ReasonUnknown::RESOURCE_OUT: return "resource out";
    }
    return "unknown";
}

} // namespace

extern "C" {

// =========================================================================
// Parsing (standalone AST extraction matching Z3_parse_smtlib2_*)
// =========================================================================

Helix_ast_vector HELIX_API Helix_parse_smtlib2_string(Helix_context c, Helix_string str) {
    HELIX_RESET_ERR_RET(c, nullptr);
    if (!str) { to_ctx(c)->set_error(HELIX_INVALID_ARG, "null SMT-LIB string"); return nullptr; }
    HELIX_API_TRY
        auto* ctx = to_ctx(c);
        HelixSolver tmp;
        tmp.set_option(":print-success", false);
        tmp.set_option(":continue-on-error", false);
        tmp.set_option(":produce-assertions", true);
        std::ostringstream out;
        SMTLIB2Parser parser(tmp, tmp.options(), out);
        int rc = parser.parse_string(str, "<api-string>");
        if (rc != 0) {
            ctx->set_error(HELIX_PARSER_ERROR, "failed to parse SMT-LIB2 string");
            return nullptr;
        }
        translator tr(tmp.theory(), ctx->theory());
        tr.clone_declarations();
        std::vector<Term*> asserts;
        for (Term* a : tmp.get_assertions()) asserts.push_back(tr.translate_term(a));
        return of_ast_vec(wrap_term_vec(ctx, asserts));
    HELIX_API_CATCH(c, nullptr)
}

Helix_ast_vector HELIX_API Helix_parse_smtlib2_file(Helix_context c, Helix_string file_name) {
    HELIX_RESET_ERR_RET(c, nullptr);
    if (!file_name) { to_ctx(c)->set_error(HELIX_INVALID_ARG, "null file name"); return nullptr; }
    HELIX_API_TRY
        std::ifstream ifs(file_name);
        if (!ifs.is_open()) {
            to_ctx(c)->set_error(HELIX_FILE_ACCESS_ERROR, std::string("cannot open file: ") + file_name);
            return nullptr;
        }
        std::ostringstream buf;
        buf << ifs.rdbuf();
        return Helix_parse_smtlib2_string(c, buf.str().c_str());
    HELIX_API_CATCH(c, nullptr)
}

// =========================================================================
// Solver
// =========================================================================

Helix_solver HELIX_API Helix_mk_solver(Helix_context c) {
    HELIX_RESET_ERR_RET(c, nullptr);
    HELIX_API_TRY
        return of_solver(to_ctx(c)->mk_solver(""));
    HELIX_API_CATCH(c, nullptr)
}

Helix_solver HELIX_API Helix_mk_solver_for_logic(Helix_context c, Helix_symbol logic) {
    HELIX_RESET_ERR_RET(c, nullptr);
    if (!logic) { to_ctx(c)->set_error(HELIX_INVALID_ARG, "null logic symbol"); return nullptr; }
    HELIX_API_TRY
        auto* ctx = to_ctx(c);
        return of_solver(ctx->mk_solver(ctx->symbol_name_str(to_sym(logic))));
    HELIX_API_CATCH(c, nullptr)
}

void HELIX_API Helix_solver_inc_ref(Helix_context c, Helix_solver s) {
    HELIX_RESET_ERR(c);
    if (s) to_solver(s)->inc_ref();
}

void HELIX_API Helix_solver_dec_ref(Helix_context c, Helix_solver s) {
    HELIX_RESET_ERR(c);
    if (s) to_solver(s)->dec_ref();
}

void HELIX_API Helix_solver_set_params(Helix_context c, Helix_solver s, Helix_params p) {
    HELIX_RESET_ERR(c);
    if (!s || !p) { to_ctx(c)->set_error(HELIX_INVALID_ARG, "null solver or params"); return; }
    HELIX_API_TRY
        to_ctx(c)->apply_params(*to_solver(s)->solver, *to_params(p));
    HELIX_API_CATCH_VOID(c)
}

void HELIX_API Helix_solver_push(Helix_context c, Helix_solver s) {
    HELIX_RESET_ERR(c);
    if (!s) { to_ctx(c)->set_error(HELIX_INVALID_ARG, "null solver"); return; }
    HELIX_API_TRY
        auto* sr = to_solver(s);
        sync_logic_if_needed(sr);
        sr->tracked_marks.push_back(sr->tracked_assertions.size());
        sr->solver->push(1);
        ++sr->model_epoch;
    HELIX_API_CATCH_VOID(c)
}

void HELIX_API Helix_solver_pop(Helix_context c, Helix_solver s, unsigned n) {
    HELIX_RESET_ERR(c);
    if (!s) { to_ctx(c)->set_error(HELIX_INVALID_ARG, "null solver"); return; }
    if (n == 0) return;
    HELIX_API_TRY
        auto* sr = to_solver(s);
        if (n > sr->solver->stack_level()) {
            to_ctx(c)->set_error(HELIX_INVALID_USAGE, "pop count exceeds stack level");
            return;
        }
        for (unsigned i = 0; i < n; ++i) {
            if (!sr->tracked_marks.empty()) {
                sr->tracked_assertions.resize(sr->tracked_marks.back());
                sr->tracked_marks.pop_back();
            }
        }
        sr->solver->pop(n);
        ++sr->model_epoch;
    HELIX_API_CATCH_VOID(c)
}

void HELIX_API Helix_solver_reset(Helix_context c, Helix_solver s) {
    HELIX_RESET_ERR(c);
    if (!s) { to_ctx(c)->set_error(HELIX_INVALID_ARG, "null solver"); return; }
    HELIX_API_TRY
        auto* sr = to_solver(s);
        sr->tracked_assertions.clear();
        sr->tracked_marks.clear();
        sr->solver->reset();
        sr->solver->set_option(":print-success", false);
        sr->solver->set_option(":produce-models", true);
        sr->solver->set_option(":produce-assertions", true);
        sr->solver->set_option(":produce-unsat-assumptions", true);
        to_ctx(c)->apply_config_to(*sr->solver);
        if (!sr->logic_name.empty()) {
            sr->solver->set_logic(sr->logic_name);
        } else {
            sr->solver->theory().set_logic(Logics::all_logic());
        }
        ++sr->model_epoch;
    HELIX_API_CATCH_VOID(c)
}

void HELIX_API Helix_solver_reset_assertions(Helix_context c, Helix_solver s) {
    HELIX_RESET_ERR(c);
    if (!s) { to_ctx(c)->set_error(HELIX_INVALID_ARG, "null solver"); return; }
    HELIX_API_TRY
        auto* sr = to_solver(s);
        sr->tracked_assertions.clear();
        sr->tracked_marks.clear();
        sr->solver->reset_assertions();
        ++sr->model_epoch;
    HELIX_API_CATCH_VOID(c)
}

unsigned HELIX_API Helix_solver_get_num_scopes(Helix_context c, Helix_solver s) {
    HELIX_RESET_ERR_RET(c, 0);
    if (!s) return 0;
    return to_solver(s)->solver->stack_level();
}

void HELIX_API Helix_solver_assert(Helix_context c, Helix_solver s, Helix_ast a) {
    HELIX_RESET_ERR(c);
    if (!s) { to_ctx(c)->set_error(HELIX_INVALID_ARG, "null solver"); return; }
    HELIX_API_TRY
        Term* t = get_term(c, a);
        if (!t) return;
        auto* sr = to_solver(s);
        sync_logic_if_needed(sr);
        Term* st = ctx_to_solver_term(to_ctx(c), sr, t);
        sr->solver->assert_term(st);
        ++sr->model_epoch;
    HELIX_API_CATCH_VOID(c)
}

void HELIX_API Helix_solver_assert_and_track(Helix_context c, Helix_solver s,
                                             Helix_ast a, Helix_ast p) {
    HELIX_RESET_ERR(c);
    if (!s) { to_ctx(c)->set_error(HELIX_INVALID_ARG, "null solver"); return; }
    HELIX_API_TRY
        auto* ctx = to_ctx(c);
        Term* ta = get_term(c, a);
        Term* tp = get_term(c, p);
        if (!ta || !tp) return;
        if (!tp->is_application() || tp->as_app()->num_params() != 0 || !tp->sort()->is_bool_sort()) {
            ctx->set_error(HELIX_INVALID_ARG, "tracking literal must be a Boolean constant");
            return;
        }
        auto* sr = to_solver(s);
        sync_logic_if_needed(sr);
        sr->solver->set_option(":produce-unsat-cores", true);
        std::string nm(tp->as_app()->function()->name());
        Annotation ann;
        ann.key = ctx->theory().intern_string(smtlib::NAMED);
        ann.value = ctx->theory().intern_string(nm);
        Term* labeled = ctx->theory().annotated_term({&ann, 1}, ta);
        Term* st = ctx_to_solver_term(ctx, sr, labeled);
        sr->solver->assert_term(st);
        sr->tracked_assertions.emplace_back(ta, tp);
        ++sr->model_epoch;
    HELIX_API_CATCH_VOID(c)
}

Helix_ast_vector HELIX_API Helix_solver_get_assertions(Helix_context c, Helix_solver s) {
    HELIX_RESET_ERR_RET(c, nullptr);
    if (!s) { to_ctx(c)->set_error(HELIX_INVALID_ARG, "null solver"); return nullptr; }
    HELIX_API_TRY
        auto* ctx = to_ctx(c);
        auto* sr = to_solver(s);
        std::vector<Term*> out;
        if (sr->owns_solver) {
            translator tr(sr->solver->theory(), ctx->theory());
            for (Term* a : sr->solver->get_assertions()) {
                out.push_back(tr.translate_term(a));
            }
        } else {
            out = sr->solver->get_assertions();
        }
        return of_ast_vec(wrap_term_vec(ctx, out));
    HELIX_API_CATCH(c, nullptr)
}

Helix_lbool HELIX_API Helix_solver_check(Helix_context c, Helix_solver s) {
    HELIX_RESET_ERR_RET(c, HELIX_L_UNDEF);
    if (!s) { to_ctx(c)->set_error(HELIX_INVALID_ARG, "null solver"); return HELIX_L_UNDEF; }
    HELIX_API_TRY
        auto* sr = to_solver(s);
        sync_logic_if_needed(sr);
        ++sr->model_epoch;
        return of_lbool(sr->solver->check_sat());
    HELIX_API_CATCH(c, HELIX_L_UNDEF)
}

Helix_lbool HELIX_API Helix_solver_check_assumptions(Helix_context c, Helix_solver s,
                                                     unsigned num_assumptions,
                                                     Helix_ast const assumptions[]) {
    HELIX_RESET_ERR_RET(c, HELIX_L_UNDEF);
    if (!s || (num_assumptions > 0 && !assumptions)) {
        to_ctx(c)->set_error(HELIX_INVALID_ARG, "invalid check_assumptions arguments");
        return HELIX_L_UNDEF;
    }
    HELIX_API_TRY
        auto* ctx = to_ctx(c);
        auto* sr = to_solver(s);
        sync_logic_if_needed(sr);
        sr->solver->set_option(":produce-unsat-assumptions", true);
        std::vector<Term*> as;
        as.reserve(num_assumptions);
        for (unsigned i = 0; i < num_assumptions; ++i) {
            Term* t = get_term(c, assumptions[i]);
            if (!t) return HELIX_L_UNDEF;
            as.push_back(ctx_to_solver_term(ctx, sr, t));
        }
        ++sr->model_epoch;
        return of_lbool(sr->solver->check_sat_assuming(as));
    HELIX_API_CATCH(c, HELIX_L_UNDEF)
}

Helix_model HELIX_API Helix_solver_get_model(Helix_context c, Helix_solver s) {
    HELIX_RESET_ERR_RET(c, nullptr);
    if (!s) { to_ctx(c)->set_error(HELIX_INVALID_ARG, "null solver"); return nullptr; }
    HELIX_API_TRY
        auto* ctx = to_ctx(c);
        auto* sr = to_solver(s);
        std::string model_str = sr->solver->get_model_string();
        std::vector<std::pair<FunctionSymbol*, Term*>> interps;
        std::unordered_map<FunctionSymbol*, Term*> interp_map;
        // Snapshot 0-ary uninterpreted declared constants before allocating model_ref
        // so exceptions cannot leave a leaked object or dangling refcount on sr.
        std::vector<FunctionSymbol*> const_funs;
        std::vector<Term*> const_terms;
        for (FunctionSymbol* f : sr->solver->theory().all_declared_funs_order()) {
            if (f->num_params() != 0 || !f->is_uninterpreted() || f->is_defined() ||
                f->is_constructor() || f->is_selector() || f->is_tester()) continue;
            const_funs.push_back(f);
            const_terms.push_back(sr->solver->theory().term(f));
        }
        if (!const_terms.empty()) {
            auto vals = sr->solver->get_value(const_terms);
            interps.reserve(vals.size());
            if (sr->owns_solver) {
                translator tr(sr->solver->theory(), ctx->theory());
                for (size_t i = 0; i < vals.size(); ++i) {
                    Term* cv = tr.translate_term(vals[i].value);
                    FunctionSymbol* cf = tr.translate_fun(const_funs[i]);
                    interps.emplace_back(cf, cv);
                    interp_map.emplace(cf, cv);
                }
            } else {
                for (size_t i = 0; i < vals.size(); ++i) {
                    interps.emplace_back(const_funs[i], vals[i].value);
                    interp_map.emplace(const_funs[i], vals[i].value);
                }
            }
        }
        auto* mr = new model_ref(*ctx);
        mr->src_solver = sr;
        if (ctx->user_ref_count()) sr->inc_ref();
        mr->epoch = sr->model_epoch;
        mr->model_string = std::move(model_str);
        mr->const_interps = std::move(interps);
        mr->const_interp_map = std::move(interp_map);
        return of_model(mr);
    HELIX_API_CATCH(c, nullptr)
}

Helix_ast HELIX_API Helix_solver_get_proof(Helix_context c, Helix_solver s) {
    HELIX_RESET_ERR_RET(c, nullptr);
    if (!s) { to_ctx(c)->set_error(HELIX_INVALID_ARG, "null solver"); return nullptr; }
    HELIX_API_TRY
        auto* ctx = to_ctx(c);
        auto* sr = to_solver(s);
        Term* p = sr->solver->get_proof();
        return p ? of_ast_ref(ctx->wrap_term(solver_to_ctx_term(ctx, sr, p))) : nullptr;
    HELIX_API_CATCH(c, nullptr)
}

Helix_string HELIX_API Helix_solver_get_proof_string(Helix_context c, Helix_solver s) {
    HELIX_RESET_ERR_RET(c, "");
    if (!s) { to_ctx(c)->set_error(HELIX_INVALID_ARG, "null solver"); return ""; }
    HELIX_API_TRY
        return to_ctx(c)->mk_external_string(to_solver(s)->solver->get_proof_string());
    HELIX_API_CATCH(c, "")
}

Helix_ast_vector HELIX_API Helix_solver_get_unsat_core(Helix_context c, Helix_solver s) {
    HELIX_RESET_ERR_RET(c, nullptr);
    if (!s) { to_ctx(c)->set_error(HELIX_INVALID_ARG, "null solver"); return nullptr; }
    HELIX_API_TRY
        auto* ctx = to_ctx(c);
        auto* sr = to_solver(s);
        std::vector<Term*> core;
        if (sr->owns_solver) {
            translator tr(sr->solver->theory(), ctx->theory());
            for (Term* t : sr->solver->get_unsat_core()) {
                core.push_back(tr.translate_term(t));
            }
        } else {
            core = sr->solver->get_unsat_core();
        }
        return of_ast_vec(wrap_term_vec(ctx, core));
    HELIX_API_CATCH(c, nullptr)
}

Helix_ast_vector HELIX_API Helix_solver_get_unsat_assumptions(Helix_context c, Helix_solver s) {
    HELIX_RESET_ERR_RET(c, nullptr);
    if (!s) { to_ctx(c)->set_error(HELIX_INVALID_ARG, "null solver"); return nullptr; }
    HELIX_API_TRY
        auto* ctx = to_ctx(c);
        auto* sr = to_solver(s);
        std::vector<Term*> out;
        if (sr->owns_solver) {
            translator tr(sr->solver->theory(), ctx->theory());
            for (Term* t : sr->solver->get_unsat_assumptions()) {
                out.push_back(tr.translate_term(t));
            }
        } else {
            out = sr->solver->get_unsat_assumptions();
        }
        return of_ast_vec(wrap_term_vec(ctx, out));
    HELIX_API_CATCH(c, nullptr)
}

Helix_ast_vector HELIX_API Helix_solver_get_interpolants(Helix_context c, Helix_solver s,
                                                         unsigned num_partitions,
                                                         Helix_ast const partitions[],
                                                         int const start_of_subtree[]) {
    HELIX_RESET_ERR_RET(c, nullptr);
    if (!s || (num_partitions > 0 && (!partitions || !start_of_subtree))) {
        to_ctx(c)->set_error(HELIX_INVALID_ARG, "invalid get_interpolants arguments");
        return nullptr;
    }
    HELIX_API_TRY
        auto* ctx = to_ctx(c);
        auto* sr = to_solver(s);
        std::vector<Term*> parts;
        std::vector<int> starts;
        parts.reserve(num_partitions);
        starts.reserve(num_partitions);
        if (sr->owns_solver) {
            translator tr(ctx->theory(), sr->solver->theory());
            tr.clone_declarations();
            for (unsigned i = 0; i < num_partitions; ++i) {
                Term* t = get_term(c, partitions[i]);
                if (!t) return nullptr;
                parts.push_back(tr.translate_term(t));
                starts.push_back(start_of_subtree[i]);
            }
        } else {
            for (unsigned i = 0; i < num_partitions; ++i) {
                Term* t = get_term(c, partitions[i]);
                if (!t) return nullptr;
                parts.push_back(t);
                starts.push_back(start_of_subtree[i]);
            }
        }
        std::vector<Term*> itps;
        auto raw_itps = sr->solver->get_interpolants(parts, starts);
        if (sr->owns_solver) {
            translator tr(sr->solver->theory(), ctx->theory());
            for (Term* t : raw_itps) itps.push_back(tr.translate_term(t));
        } else {
            itps = std::move(raw_itps);
        }
        return of_ast_vec(wrap_term_vec(ctx, itps));
    HELIX_API_CATCH(c, nullptr)
}

Helix_string HELIX_API Helix_solver_get_reason_unknown(Helix_context c, Helix_solver s) {
    HELIX_RESET_ERR_RET(c, "");
    if (!s) return "";
    return to_ctx(c)->mk_external_string(reason_unknown_str(to_solver(s)->solver->reason_unknown()));
}

Helix_stats HELIX_API Helix_solver_get_statistics(Helix_context c, Helix_solver s) {
    HELIX_RESET_ERR_RET(c, nullptr);
    if (!s) { to_ctx(c)->set_error(HELIX_INVALID_ARG, "null solver"); return nullptr; }
    HELIX_API_TRY
        auto* ctx = to_ctx(c);
        std::string raw = to_solver(s)->solver->all_statistics();
        std::vector<stat_entry> entries;
        parse_smtlib_stats(raw, entries);
        auto* st = new stats_ref(*ctx);
        st->raw_text = std::move(raw);
        st->entries = std::move(entries);
        return of_stats(st);
    HELIX_API_CATCH(c, nullptr)
}

void HELIX_API Helix_solver_interrupt(Helix_context, Helix_solver s) {
    if (s && to_solver(s)->solver) to_solver(s)->solver->request_cancel();
}

void HELIX_API Helix_solver_from_string(Helix_context c, Helix_solver s, Helix_string str) {
    HELIX_RESET_ERR(c);
    if (!s || !str) { to_ctx(c)->set_error(HELIX_INVALID_ARG, "null solver or string"); return; }
    HELIX_API_TRY
        auto* sr = to_solver(s);
        std::ostringstream out;
        OptionMap& opts = sr->solver->options();
        bool prev_coe = opts.continue_on_error();
        opts.set(":continue-on-error", false);
        SMTLIB2Parser parser(*sr->solver, opts, out);
        int rc = parser.parse_string(str, "<api-solver-string>");
        opts.set(":continue-on-error", prev_coe);
        if (rc != 0) {
            to_ctx(c)->set_error(HELIX_PARSER_ERROR, "failed to load SMT-LIB2 string into solver");
        } else if (sr->solver->theory().has_logic()) {
            sr->logic_name = std::string(sr->solver->theory().logic().name());
        }
        ++sr->model_epoch;
    HELIX_API_CATCH_VOID(c)
}

void HELIX_API Helix_solver_from_file(Helix_context c, Helix_solver s, Helix_string file_name) {
    HELIX_RESET_ERR(c);
    if (!s || !file_name) { to_ctx(c)->set_error(HELIX_INVALID_ARG, "null solver or file name"); return; }
    HELIX_API_TRY
        std::ifstream ifs(file_name);
        if (!ifs.is_open()) {
            to_ctx(c)->set_error(HELIX_FILE_ACCESS_ERROR, std::string("cannot open file: ") + file_name);
            return;
        }
        std::ostringstream buf;
        buf << ifs.rdbuf();
        Helix_solver_from_string(c, s, buf.str().c_str());
    HELIX_API_CATCH_VOID(c)
}

Helix_string HELIX_API Helix_solver_to_string(Helix_context c, Helix_solver s) {
    HELIX_RESET_ERR_RET(c, "");
    if (!s) return "";
    HELIX_API_TRY
        auto* ctx = to_ctx(c);
        auto* sr = to_solver(s);
        std::ostringstream os;
        if (!sr->logic_name.empty()) {
            os << "(set-logic " << sr->logic_name << ")\n";
        } else if (sr->solver->theory().has_logic()) {
            os << "(set-logic " << sr->solver->theory().logic().name() << ")\n";
        }
        for (const auto& e : sr->solver->theory().declared_sorts()) {
            SortSymbol* ss = e.value;
            if (ss->is_internal() || ss->is_datatype()) continue;
            os << "(declare-sort " << ss->name() << " " << ss->num_params() << ")\n";
        }
        for (FunctionSymbol* f : sr->solver->theory().all_declared_funs_order()) {
            if (!f->is_uninterpreted() || f->is_defined() ||
                f->is_constructor() || f->is_selector() || f->is_tester()) continue;
            os << "(declare-fun " << f->name() << " (";
            bool first = true;
            for (Sort* ps : f->param_sorts()) {
                if (!first) os << " ";
                first = false;
                os << ps->to_string();
            }
            os << ") " << f->return_sort()->to_string() << ")\n";
        }
        for (Term* a : sr->solver->get_assertions()) {
            os << "(assert " << ctx->format_term(a) << ")\n";
        }
        return ctx->mk_external_string(os.str());
    HELIX_API_CATCH(c, "")
}

// =========================================================================
// Model
// =========================================================================

void HELIX_API Helix_model_inc_ref(Helix_context c, Helix_model m) {
    HELIX_RESET_ERR(c);
    if (m) to_model(m)->inc_ref();
}

void HELIX_API Helix_model_dec_ref(Helix_context c, Helix_model m) {
    HELIX_RESET_ERR(c);
    if (m) to_model(m)->dec_ref();
}

bool HELIX_API Helix_model_eval(Helix_context c, Helix_model m, Helix_ast t,
                                bool /*model_completion*/, Helix_ast* v) {
    HELIX_RESET_ERR_RET(c, false);
    if (!m || !v) { to_ctx(c)->set_error(HELIX_INVALID_ARG, "null model or output pointer"); return false; }
    HELIX_API_TRY
        auto* ctx = to_ctx(c);
        auto* mr = to_model(m);
        Term* term = get_term(c, t);
        if (!term) return false;
        if (mr->src_solver && mr->epoch == mr->src_solver->model_epoch) {
            Term* st = ctx_to_solver_term(ctx, mr->src_solver, term);
            Term* query[1] = {st};
            auto res = mr->src_solver->solver->get_value(query);
            if (res.empty() || !res[0].value) return false;
            *v = of_ast_ref(ctx->wrap_term(solver_to_ctx_term(ctx, mr->src_solver, res[0].value)));
            return true;
        }
        // Snapshot fallback for 0-ary declared constants after solver state changed.
        if (term->is_application() && term->as_app()->num_params() == 0) {
            auto it = mr->const_interp_map.find(term->as_app()->function());
            if (it != mr->const_interp_map.end()) {
                *v = of_ast_ref(ctx->wrap_term(it->second));
                return true;
            }
        }
        ctx->set_error(HELIX_INVALID_USAGE, "model is stale for complex expression evaluation after solver modification");
        return false;
    HELIX_API_CATCH(c, false)
}

Helix_ast HELIX_API Helix_model_get_const_interp(Helix_context c, Helix_model m,
                                                 Helix_func_decl a) {
    HELIX_RESET_ERR_RET(c, nullptr);
    if (!m) { to_ctx(c)->set_error(HELIX_INVALID_ARG, "null model"); return nullptr; }
    FunctionSymbol* f = get_fun(c, a);
    if (!f) return nullptr;
    auto it = to_model(m)->const_interp_map.find(f);
    if (it == to_model(m)->const_interp_map.end()) return nullptr;
    HELIX_API_TRY
        return of_ast_ref(to_ctx(c)->wrap_term(it->second));
    HELIX_API_CATCH(c, nullptr)
}

bool HELIX_API Helix_model_has_interp(Helix_context c, Helix_model m, Helix_func_decl a) {
    HELIX_RESET_ERR_RET(c, false);
    if (!m) return false;
    FunctionSymbol* f = get_fun(c, a);
    if (!f) return false;
    return to_model(m)->const_interp_map.count(f) != 0;
}

unsigned HELIX_API Helix_model_get_num_consts(Helix_context c, Helix_model m) {
    HELIX_RESET_ERR_RET(c, 0);
    return m ? static_cast<unsigned>(to_model(m)->const_interps.size()) : 0;
}

Helix_func_decl HELIX_API Helix_model_get_const_decl(Helix_context c, Helix_model m, unsigned i) {
    HELIX_RESET_ERR_RET(c, nullptr);
    if (!m || i >= to_model(m)->const_interps.size()) {
        to_ctx(c)->set_error(HELIX_IOB, "model const index out of bounds");
        return nullptr;
    }
    HELIX_API_TRY
        return of_fun_ref(to_ctx(c)->wrap_fun(to_model(m)->const_interps[i].first));
    HELIX_API_CATCH(c, nullptr)
}

Helix_string HELIX_API Helix_model_to_string(Helix_context c, Helix_model m) {
    HELIX_RESET_ERR_RET(c, "");
    if (!m) return "";
    return to_ctx(c)->mk_external_string(to_model(m)->model_string);
}

// =========================================================================
// Statistics
// =========================================================================

void HELIX_API Helix_stats_inc_ref(Helix_context c, Helix_stats s) {
    HELIX_RESET_ERR(c);
    if (s) to_stats(s)->inc_ref();
}

void HELIX_API Helix_stats_dec_ref(Helix_context c, Helix_stats s) {
    HELIX_RESET_ERR(c);
    if (s) to_stats(s)->dec_ref();
}

unsigned HELIX_API Helix_stats_size(Helix_context c, Helix_stats s) {
    HELIX_RESET_ERR_RET(c, 0);
    return s ? static_cast<unsigned>(to_stats(s)->entries.size()) : 0;
}

Helix_string HELIX_API Helix_stats_get_key(Helix_context c, Helix_stats s, unsigned idx) {
    HELIX_RESET_ERR_RET(c, "");
    if (!s || idx >= to_stats(s)->entries.size()) {
        to_ctx(c)->set_error(HELIX_IOB, "stats index out of bounds");
        return "";
    }
    return to_stats(s)->entries[idx].key.c_str();
}

bool HELIX_API Helix_stats_is_uint(Helix_context c, Helix_stats s, unsigned idx) {
    HELIX_RESET_ERR_RET(c, false);
    if (!s || idx >= to_stats(s)->entries.size()) {
        to_ctx(c)->set_error(HELIX_IOB, "stats index out of bounds");
        return false;
    }
    return to_stats(s)->entries[idx].is_uint;
}

bool HELIX_API Helix_stats_is_double(Helix_context c, Helix_stats s, unsigned idx) {
    HELIX_RESET_ERR_RET(c, false);
    if (!s || idx >= to_stats(s)->entries.size()) {
        to_ctx(c)->set_error(HELIX_IOB, "stats index out of bounds");
        return false;
    }
    return !to_stats(s)->entries[idx].is_uint;
}

unsigned HELIX_API Helix_stats_get_uint_value(Helix_context c, Helix_stats s, unsigned idx) {
    HELIX_RESET_ERR_RET(c, 0);
    if (!s || idx >= to_stats(s)->entries.size()) {
        to_ctx(c)->set_error(HELIX_IOB, "stats index out of bounds");
        return 0;
    }
    const auto& e = to_stats(s)->entries[idx];
    if (!e.is_uint) { to_ctx(c)->set_error(HELIX_INVALID_ARG, "stat is not uint"); return 0; }
    return static_cast<unsigned>(e.uint_val);
}

double HELIX_API Helix_stats_get_double_value(Helix_context c, Helix_stats s, unsigned idx) {
    HELIX_RESET_ERR_RET(c, 0.0);
    if (!s || idx >= to_stats(s)->entries.size()) {
        to_ctx(c)->set_error(HELIX_IOB, "stats index out of bounds");
        return 0.0;
    }
    const auto& e = to_stats(s)->entries[idx];
    if (e.is_uint) return static_cast<double>(e.uint_val);
    return e.double_val;
}

Helix_string HELIX_API Helix_stats_to_string(Helix_context c, Helix_stats s) {
    HELIX_RESET_ERR_RET(c, "");
    if (!s) return "";
    return to_ctx(c)->mk_external_string(to_stats(s)->raw_text);
}

} // extern "C"

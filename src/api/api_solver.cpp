#include "api/api_context.hpp"
#include "convert/lambda_lift.hpp"
#include "logic/bigint.hpp"
#include "logic/pb_utils.hpp"
#include "logic/term_utils.hpp"
#ifdef HELIX_HAS_LIBPOLY
#include "mcsat/helix_mcsat_bridge.hpp"
#endif
#include "model/mbp/mbp.hpp"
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

} // namespace

namespace helix::api {

Term* ctx_to_solver_term(context* ctx, solver_ref* sr, Term* t) {
    if (!sr->owns_solver) return t;
    translator tr(ctx->theory(), sr->solver->theory());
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

model_ref* snapshot_model(context* ctx, HelixSolver& hs, bool translate) {
    std::string model_str = hs.get_model_string();
    // Snapshot 0-ary uninterpreted constants, n-ary UF interpretations, and
    // uninterpreted sort universes before allocating model_ref / func_interp_ref
    // so exceptions cannot leave leaked objects or dangling refcounts on sr.
    std::vector<std::pair<FunctionSymbol*, Term*>> interps;
    std::unordered_map<FunctionSymbol*, Term*> interp_map;
    struct SnapFi {
        FunctionSymbol* fun = nullptr;
        std::vector<std::pair<std::vector<Term*>, Term*>> entries;
        Term* else_val = nullptr;
    };
    std::vector<SnapFi> fi_snaps;
    std::vector<std::pair<Sort*, std::vector<Term*>>> sort_univs;

    translator tr(hs.theory(), ctx->theory());
    std::vector<FunctionSymbol*> const_funs;
    std::vector<Term*> const_terms;
    for (FunctionSymbol* f : hs.theory().all_declared_funs_order()) {
        if (f->num_params() != 0 || !f->is_uninterpreted() || f->is_defined() ||
            f->is_constructor() || f->is_selector() || f->is_tester()) continue;
        const_funs.push_back(f);
        const_terms.push_back(hs.theory().term(f));
    }
    if (!const_terms.empty()) {
        auto vals = hs.get_value(const_terms);
        interps.reserve(vals.size());
        for (size_t i = 0; i < vals.size(); ++i) {
            Term* cv = translate ? tr.translate_term(vals[i].value) : vals[i].value;
            FunctionSymbol* cf = translate ? tr.translate_fun(const_funs[i]) : const_funs[i];
            interps.emplace_back(cf, cv);
            interp_map.emplace(cf, cv);
        }
    }
    auto raw_fis = hs.get_model_func_interps();
    fi_snaps.reserve(raw_fis.size());
    for (const auto& rf : raw_fis) {
        SnapFi sf;
        sf.fun = translate ? tr.translate_fun(rf.fun) : rf.fun;
        sf.else_val = translate ? tr.translate_term(rf.else_val) : rf.else_val;
        sf.entries.reserve(rf.entries.size());
        for (const auto& e : rf.entries) {
            std::vector<Term*> args;
            args.reserve(e.args.size());
            for (Term* a : e.args) args.push_back(translate ? tr.translate_term(a) : a);
            Term* rv = translate ? tr.translate_term(e.ret) : e.ret;
            sf.entries.emplace_back(std::move(args), rv);
        }
        fi_snaps.push_back(std::move(sf));
    }
    auto raw_univs = hs.get_model_sort_universes();
    sort_univs.reserve(raw_univs.size());
    for (const auto& [s, u] : raw_univs) {
        Sort* ts = translate ? tr.translate_sort(s) : s;
        std::vector<Term*> tu;
        tu.reserve(u.size());
        for (Term* t : u) tu.push_back(translate ? tr.translate_term(t) : t);
        sort_univs.emplace_back(ts, std::move(tu));
    }

    auto raw_dz = hs.get_model_div_zero_interps();
    std::vector<ModelBuilder::DivZeroEntry> dz_snaps;
    dz_snaps.reserve(raw_dz.size());
    for (const auto& e : raw_dz) {
        Term* tv = e.value ? (translate ? tr.translate_term(e.value) : e.value) : nullptr;
        if (tv) dz_snaps.push_back({e.op, e.dividend, tv});
    }
    auto fp_partial_snaps = hs.get_model_fp_partial_interps();
    auto raw_specrels = hs.get_model_specrel_interps();
    std::unordered_map<FunctionSymbol*, specrels::SpecialRelationsTheory::RelModelData> sr_snaps;
    sr_snaps.reserve(raw_specrels.size());
    for (const auto& rm : raw_specrels) {
        if (!rm.decl) continue;
        specrels::SpecialRelationsTheory::RelModelData sm = rm;
        sm.decl = translate ? tr.translate_fun(rm.decl) : rm.decl;
        sm.tc_base = (rm.tc_base && translate) ? tr.translate_fun(rm.tc_base) : rm.tc_base;
        if (translate) {
            for (Term*& v : sm.values) v = tr.translate_term(v);
        }
        sr_snaps[sm.decl] = std::move(sm);
    }

    auto* mr = new model_ref(*ctx);
    mr->model_string = std::move(model_str);
    mr->const_interps = std::move(interps);
    mr->const_interp_map = std::move(interp_map);
    mr->div_zero_interps = std::move(dz_snaps);
    mr->fp_partial_interps = std::move(fp_partial_snaps);
    mr->specrel_models = std::move(sr_snaps);
    for (auto& sf : fi_snaps) {
        auto* fi = new func_interp_ref(*ctx);
        fi->owner_mutated = mr->mutated;
        fi->fun = sf.fun;
        fi->else_val = sf.else_val;
        fi->entries.reserve(sf.entries.size());
        for (auto& [args, rv] : sf.entries) {
            auto* fe = new func_entry_ref(*ctx);
            fe->args = std::move(args);
            fe->value = rv;
            if (ctx->user_ref_count()) fe->inc_ref();
            fi->entries.push_back(fe);
        }
        if (ctx->user_ref_count()) fi->inc_ref();
        mr->func_interps.emplace_back(sf.fun, fi);
        mr->func_interp_map.emplace(sf.fun, fi);
    }
    for (auto& [s, u] : sort_univs) {
        mr->sort_universe_map[s] = u;
        mr->sort_universes.emplace_back(s, std::move(u));
    }
    return mr;
}

} // namespace helix::api

namespace {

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

Sort* register_sort_binding(Theory& dst_th, translator& tr_in,
                            std::vector<std::pair<Sort*, Sort*>>& bindings,
                            Sort* s, const std::string& alias) {
    Sort* ts = tr_in.translate_sort(s);
    if (!alias.empty() && alias != ts->name() && !dst_th.lookup_sort_symbol(alias)) {
        dst_th.define_sort(alias, {}, ts);
    }
    bindings.emplace_back(ts, s);
    return ts;
}

FunctionSymbol* register_fun_binding(Theory& dst_th, translator& tr_in,
                                     std::vector<std::pair<FunctionSymbol*, FunctionSymbol*>>& bindings,
                                     FunctionSymbol* f, const std::string& alias) {
    FunctionSymbol* tf = tr_in.translate_fun(f);
    if (!alias.empty() && alias != tf->name() && !dst_th.lookup_declared_fun(alias)) {
        std::vector<TermVariable*> pvars;
        std::vector<Term*> pterms;
        pvars.reserve(tf->num_params());
        pterms.reserve(tf->num_params());
        for (uint32_t pi = 0; pi < tf->num_params(); ++pi) {
            TermVariable* pv = dst_th.create_term_variable(
                "__hp_" + std::to_string(pi), tf->param_sorts()[pi]);
            pvars.push_back(pv);
            pterms.push_back(pv);
        }
        FunctionSymbol* af = dst_th.define_fun(
            alias, pvars, tf->return_sort(), dst_th.term(tf, pterms));
        bindings.emplace_back(af, f);
    }
    bindings.emplace_back(tf, f);
    return tf;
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
        parser.set_ignore_check(true);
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

Helix_ast_vector HELIX_API Helix_parse_smtlib2_string_with_decls(
    Helix_context c, Helix_string str,
    unsigned num_sorts, Helix_symbol const sort_names[], Helix_sort const sorts[],
    unsigned num_decls, Helix_symbol const decl_names[], Helix_func_decl const decls[]) {
    HELIX_RESET_ERR_RET(c, nullptr);
    if (!str || (num_sorts > 0 && (!sort_names || !sorts)) || (num_decls > 0 && (!decl_names || !decls))) {
        to_ctx(c)->set_error(HELIX_INVALID_ARG, "invalid parse_smtlib2_string_with_decls arguments");
        return nullptr;
    }
    HELIX_API_TRY
        auto* ctx = to_ctx(c);
        HelixSolver tmp;
        tmp.set_option(":print-success", false);
        tmp.set_option(":continue-on-error", false);
        tmp.set_option(":produce-assertions", true);
        tmp.theory().set_logic(Logics::all_logic());

        translator tr_in(ctx->theory(), tmp.theory());
        translator tr_out(tmp.theory(), ctx->theory());
        std::vector<std::pair<Sort*, Sort*>> sort_bindings;
        std::vector<std::pair<FunctionSymbol*, FunctionSymbol*>> fun_bindings;

        for (unsigned i = 0; i < num_sorts; ++i) {
            if (!sort_names[i]) {
                ctx->set_error(HELIX_INVALID_ARG, "null sort alias symbol");
                return nullptr;
            }
            Sort* s = get_sort(c, sorts[i]);
            if (!s) return nullptr;
            register_sort_binding(tmp.theory(), tr_in, sort_bindings, s,
                                  ctx->symbol_name_str(to_sym(sort_names[i])));
        }
        for (const auto& [ts, s] : sort_bindings) tr_out.bind_sort(ts, s);

        for (unsigned i = 0; i < num_decls; ++i) {
            if (!decl_names[i]) {
                ctx->set_error(HELIX_INVALID_ARG, "null decl alias symbol");
                return nullptr;
            }
            FunctionSymbol* f = get_fun(c, decls[i]);
            if (!f) return nullptr;
            register_fun_binding(tmp.theory(), tr_in, fun_bindings, f,
                                 ctx->symbol_name_str(to_sym(decl_names[i])));
        }
        for (const auto& [tf, f] : fun_bindings) tr_out.bind_fun(tf, f);

        std::ostringstream out;
        SMTLIB2Parser parser(tmp, tmp.options(), out);
        parser.set_ignore_check(true);
        int rc = parser.parse_string(str, "<api-string>");
        if (rc != 0) {
            ctx->set_error(HELIX_PARSER_ERROR, "failed to parse SMT-LIB2 string");
            return nullptr;
        }
        tr_out.clone_declarations();
        std::vector<Term*> asserts;
        for (Term* a : tmp.get_assertions()) asserts.push_back(tr_out.translate_term(a));
        return of_ast_vec(wrap_term_vec(ctx, asserts));
    HELIX_API_CATCH(c, nullptr)
}

Helix_ast_vector HELIX_API Helix_parse_smtlib2_file_with_decls(
    Helix_context c, Helix_string file_name,
    unsigned num_sorts, Helix_symbol const sort_names[], Helix_sort const sorts[],
    unsigned num_decls, Helix_symbol const decl_names[], Helix_func_decl const decls[]) {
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
        return Helix_parse_smtlib2_string_with_decls(
            c, buf.str().c_str(), num_sorts, sort_names, sorts, num_decls, decl_names, decls);
    HELIX_API_CATCH(c, nullptr)
}

Helix_parser_context HELIX_API Helix_mk_parser_context(Helix_context c) {
    HELIX_RESET_ERR_RET(c, nullptr);
    HELIX_API_TRY
        return of_pc(new parser_context_ref(*to_ctx(c)));
    HELIX_API_CATCH(c, nullptr)
}

void HELIX_API Helix_parser_context_inc_ref(Helix_context, Helix_parser_context pc) {
    if (pc) to_pc(pc)->inc_ref();
}

void HELIX_API Helix_parser_context_dec_ref(Helix_context, Helix_parser_context pc) {
    if (pc) to_pc(pc)->dec_ref();
}

void HELIX_API Helix_parser_context_add_sort(Helix_context c, Helix_parser_context pc, Helix_sort s) {
    HELIX_RESET_ERR(c);
    if (!pc) { to_ctx(c)->set_error(HELIX_INVALID_ARG, "null parser_context"); return; }
    HELIX_API_TRY
        auto* ctx = to_ctx(c);
        auto* pcr = to_pc(pc);
        Sort* sr = get_sort(c, s);
        if (!sr) return;
        translator tr_in(ctx->theory(), pcr->solver->theory());
        for (const auto& [ts, cs] : pcr->sort_bindings) tr_in.bind_sort(cs, ts);
        for (const auto& [tf, cf] : pcr->fun_bindings) tr_in.bind_fun(cf, tf);
        register_sort_binding(pcr->solver->theory(), tr_in, pcr->sort_bindings, sr, std::string());
    HELIX_API_CATCH_VOID(c)
}

void HELIX_API Helix_parser_context_add_decl(Helix_context c, Helix_parser_context pc, Helix_func_decl f) {
    HELIX_RESET_ERR(c);
    if (!pc) { to_ctx(c)->set_error(HELIX_INVALID_ARG, "null parser_context"); return; }
    HELIX_API_TRY
        auto* ctx = to_ctx(c);
        auto* pcr = to_pc(pc);
        FunctionSymbol* fn = get_fun(c, f);
        if (!fn) return;
        translator tr_in(ctx->theory(), pcr->solver->theory());
        for (const auto& [ts, cs] : pcr->sort_bindings) tr_in.bind_sort(cs, ts);
        for (const auto& [tf, cf] : pcr->fun_bindings) tr_in.bind_fun(cf, tf);
        register_fun_binding(pcr->solver->theory(), tr_in, pcr->fun_bindings, fn, std::string());
    HELIX_API_CATCH_VOID(c)
}

Helix_ast_vector HELIX_API Helix_parser_context_from_string(Helix_context c, Helix_parser_context pc,
                                                            Helix_string s) {
    HELIX_RESET_ERR_RET(c, nullptr);
    if (!pc || !s) { to_ctx(c)->set_error(HELIX_INVALID_ARG, "null parser_context or string"); return nullptr; }
    HELIX_API_TRY
        auto* ctx = to_ctx(c);
        auto* pcr = to_pc(pc);
        size_t prev_count = pcr->solver->get_assertions().size();
        std::ostringstream out;
        SMTLIB2Parser parser(*pcr->solver, pcr->solver->options(), out);
        parser.set_ignore_check(true);
        int rc = parser.parse_string(s, "<parser-context>");
        if (rc != 0) {
            ctx->set_error(HELIX_PARSER_ERROR, "failed to parse SMT-LIB2 string");
            return nullptr;
        }
        translator tr_out(pcr->solver->theory(), ctx->theory());
        for (const auto& [ts, cs] : pcr->sort_bindings) tr_out.bind_sort(ts, cs);
        for (const auto& [tf, cf] : pcr->fun_bindings) tr_out.bind_fun(tf, cf);
        tr_out.clone_declarations();
        std::vector<Term*> all_asserts = pcr->solver->get_assertions();
        size_t start = all_asserts.size() >= prev_count ? prev_count : 0;
        std::vector<Term*> asserts;
        asserts.reserve(all_asserts.size() - start);
        for (size_t i = start; i < all_asserts.size(); ++i) {
            asserts.push_back(tr_out.translate_term(all_asserts[i]));
        }
        return of_ast_vec(wrap_term_vec(ctx, asserts));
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

Helix_solver HELIX_API Helix_solver_translate(Helix_context source, Helix_solver s, Helix_context target) {
    HELIX_RESET_ERR_RET(target, nullptr);
    if (!source || !s) {
        to_ctx(target)->set_error(HELIX_INVALID_ARG, "null source context or solver");
        return nullptr;
    }
    HELIX_API_TRY
        auto* src_ctx = to_ctx(source);
        auto* dst_ctx = to_ctx(target);
        auto* src_sr = to_solver(s);
        std::string logic = src_sr->logic_name;
        if (logic.empty() && src_sr->solver->theory().has_logic()) {
            std::string_view ln = src_sr->solver->theory().logic().name();
            if (ln != "ALL") logic = std::string(ln);
        }
        solver_ref* dst_sr = dst_ctx->mk_solver(logic);
        static const char* const kCopyOpts[] = {
            smtlib::PRODUCE_MODELS,
            smtlib::PRODUCE_PROOFS,
            smtlib::PRODUCE_UNSAT_CORES,
            smtlib::PRODUCE_UNSAT_ASSUMPTIONS,
            smtlib::PRODUCE_INTERPOLANTS,
            smtlib::PRODUCE_ASSERTIONS,
            smtlib::TIMEOUT,
            smtlib::REPRODUCIBLE_RESOURCE_LIMIT,
            smtlib::RANDOM_SEED,
            smtlib::MODEL_CHECK_MODE,
            smtlib::PROOF_CHECK_MODE,
        };
        const OptionMap& src_opts = src_sr->solver->options();
        for (const char* opt : kCopyOpts) {
            if (src_opts.has_option(opt)) {
                dst_sr->solver->set_option(opt, src_opts.get(opt));
            }
        }
        translator tr_s(src_sr->solver->theory(), dst_sr->solver->theory());
        tr_s.clone_declarations();
        for (Term* a : src_sr->solver->get_assertions()) {
            dst_sr->solver->assert_term(tr_s.translate_term(a));
        }
        if (!src_sr->tracked_assertions.empty() || src_ctx->has_rec_defs()) {
            translator tr_c(src_ctx->theory(), dst_ctx->theory());
            src_ctx->copy_rec_defs_to(*dst_ctx, tr_c);
            dst_sr->tracked_assertions.reserve(src_sr->tracked_assertions.size());
            for (const auto& [ta, tp] : src_sr->tracked_assertions) {
                dst_sr->tracked_assertions.emplace_back(tr_c.translate_term(ta), tr_c.translate_term(tp));
            }
        }
        dst_sr->model_epoch = 1;
        return of_solver(dst_sr);
    HELIX_API_CATCH(target, nullptr)
}

void HELIX_API Helix_solver_inc_ref(Helix_context, Helix_solver s) {
    if (s) to_solver(s)->inc_ref();
}

void HELIX_API Helix_solver_dec_ref(Helix_context, Helix_solver s) {
    if (s) to_solver(s)->dec_ref();
}

void HELIX_API Helix_solver_set_params(Helix_context c, Helix_solver s, Helix_params p) {
    HELIX_RESET_ERR(c);
    if (!s || !p) { to_ctx(c)->set_error(HELIX_INVALID_ARG, "null solver or params"); return; }
    HELIX_API_TRY
        auto* ctx = to_ctx(c);
        param_descrs_ref* d = mk_solver_param_descrs(ctx);
        bool ok = validate_params(ctx, to_params(p)->entries, *d);
        if (ctx->user_ref_count()) { d->inc_ref(); d->dec_ref(); }
        if (!ok) return;
        ctx->apply_params(*to_solver(s)->solver, *to_params(p));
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
        drop_rec_axioms_above(sr, sr->solver->stack_level());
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
        sr->rec_axioms.clear();
        sr->cube_active = false;
        sr->last_check_had_assumptions = false;
        pp_solver_reset_results(sr);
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
        sr->rec_axioms.clear();
        sr->cube_active = false;
        sr->last_check_had_assumptions = false;
        pp_solver_reset_results(sr);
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
        if (sr->uprop && to_ctx(c)->user_prop_funs_.size() > sr->uprop->synced_funs) {
            auto* ctx = to_ctx(c);
            translator tr(ctx->theory(), sr->solver->theory());
            for (size_t i = sr->uprop->synced_funs; i < ctx->user_prop_funs_.size(); ++i) {
                FunctionSymbol* fn = ctx->user_prop_funs_[i];
                FunctionSymbol* sfn = sr->owns_solver ? tr.translate_fun(fn) : fn;
                if (sfn) sr->solver->register_user_prop_created_fun(sfn);
            }
            sr->uprop->synced_funs = ctx->user_prop_funs_.size();
        }
        ensure_rec_axioms(to_ctx(c), sr, t);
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
        if (!tp->is_application() || tp->as_app()->num_params() != 0 ||
            !tp->as_app()->function()->is_uninterpreted() || !tp->sort()->is_bool_sort()) {
            ctx->set_error(HELIX_INVALID_ARG, "tracking literal must be an uninterpreted Boolean constant");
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
        ensure_rec_axioms(ctx, sr, ta);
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
        sr->last_check_had_assumptions = false;
        ++sr->model_epoch;
        if (sr->is_pp()) return pp_solver_check(to_ctx(c), sr, {});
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
        std::vector<Term*> ctx_as;
        as.reserve(num_assumptions);
        ctx_as.reserve(num_assumptions);
        for (unsigned i = 0; i < num_assumptions; ++i) {
            Term* t = get_term(c, assumptions[i]);
            if (!t) return HELIX_L_UNDEF;
            ctx_as.push_back(t);
        }
        sr->last_check_had_assumptions = (num_assumptions > 0);
        ++sr->model_epoch;
        if (sr->is_pp()) return pp_solver_check(ctx, sr, ctx_as);
        for (Term* t : ctx_as) {
            ensure_rec_axioms(ctx, sr, t);
            as.push_back(ctx_to_solver_term(ctx, sr, t));
        }
        return of_lbool(sr->solver->check_sat_assuming(as));
    HELIX_API_CATCH(c, HELIX_L_UNDEF)
}

Helix_model HELIX_API Helix_solver_get_model(Helix_context c, Helix_solver s) {
    HELIX_RESET_ERR_RET(c, nullptr);
    if (!s) { to_ctx(c)->set_error(HELIX_INVALID_ARG, "null solver"); return nullptr; }
    HELIX_API_TRY
        auto* ctx = to_ctx(c);
        auto* sr = to_solver(s);
        if (sr->is_pp()) {
            if (!sr->pp_model || sr->pp_epoch != sr->model_epoch) {
                ctx->set_error(HELIX_INVALID_USAGE, "there is no current model");
                return nullptr;
            }
            model_ref* mr = convert_model(ctx, sr->pp_model, sr->imported_mc);
            return of_model(mr);
        }
        model_ref* mr = snapshot_model(ctx, *sr->solver, sr->owns_solver);
        if (!sr->imported_mc.empty()) {
            model_ref* conv = convert_model(ctx, mr, sr->imported_mc);
            if (!ctx->user_ref_count()) {
                // Non-RC contexts own every object until deletion; the intermediate snapshot is
                // simply left to the context.
            } else {
                mr->inc_ref();
                mr->dec_ref();
            }
            return of_model(conv);
        }
        mr->src_solver = sr;
        if (ctx->user_ref_count()) sr->inc_ref();
        mr->epoch = sr->model_epoch;
        return of_model(mr);
    HELIX_API_CATCH(c, nullptr)
}

Helix_ast HELIX_API Helix_solver_get_proof(Helix_context c, Helix_solver s) {
    HELIX_RESET_ERR_RET(c, nullptr);
    if (!s) { to_ctx(c)->set_error(HELIX_INVALID_ARG, "null solver"); return nullptr; }
    HELIX_API_TRY
        auto* ctx = to_ctx(c);
        auto* sr = to_solver(s);
        if (sr->is_pp()) {
            if (!sr->solver->options().produce_proofs()) {
                ctx->set_error(HELIX_INVALID_USAGE, "Proof production is not enabled");
                return nullptr;
            }
            if (sr->pp_result != HELIX_L_FALSE || sr->pp_epoch != sr->model_epoch || !sr->pp_last) {
                ctx->set_error(HELIX_INVALID_USAGE, "No proof available (formula is not unsat)");
                return nullptr;
            }
            Term* p = sr->pp_last->get_proof();
            if (!p) return nullptr;
            translator tr(sr->pp_last->theory(), ctx->theory());
            return of_ast_ref(ctx->wrap_term(tr.translate_term(p)));
        }
        Term* p = sr->solver->get_proof();
        return p ? of_ast_ref(ctx->wrap_term(solver_to_ctx_term(ctx, sr, p))) : nullptr;
    HELIX_API_CATCH(c, nullptr)
}

Helix_string HELIX_API Helix_solver_get_proof_string(Helix_context c, Helix_solver s) {
    HELIX_RESET_ERR_RET(c, "");
    if (!s) { to_ctx(c)->set_error(HELIX_INVALID_ARG, "null solver"); return ""; }
    HELIX_API_TRY
        auto* ctx = to_ctx(c);
        auto* sr = to_solver(s);
        if (sr->is_pp()) {
            if (!sr->solver->options().produce_proofs()) {
                ctx->set_error(HELIX_INVALID_USAGE, "Proof production is not enabled");
                return "";
            }
            if (sr->pp_result != HELIX_L_FALSE || sr->pp_epoch != sr->model_epoch || !sr->pp_last) {
                ctx->set_error(HELIX_INVALID_USAGE, "No proof available (formula is not unsat)");
                return "";
            }
            return ctx->mk_external_string(sr->pp_last->get_proof_string());
        }
        return ctx->mk_external_string(sr->solver->get_proof_string());
    HELIX_API_CATCH(c, "")
}

Helix_ast_vector HELIX_API Helix_solver_get_unsat_core(Helix_context c, Helix_solver s) {
    HELIX_RESET_ERR_RET(c, nullptr);
    if (!s) { to_ctx(c)->set_error(HELIX_INVALID_ARG, "null solver"); return nullptr; }
    HELIX_API_TRY
        auto* ctx = to_ctx(c);
        auto* sr = to_solver(s);
        const bool want_tracked = sr->solver->options().produce_unsat_cores();
        const bool want_assumps = sr->last_check_had_assumptions &&
                                  sr->solver->options().produce_unsat_assumptions();
        if (!want_tracked && !want_assumps) {
            return of_ast_vec(new ast_vector_ref(*ctx));
        }
        std::vector<Term*> core;
        std::unordered_set<Term*> seen;
        auto push_unique = [&](Term* t) {
            if (t && seen.insert(t).second) core.push_back(t);
        };
        if (sr->is_pp()) {
            if (sr->pp_result != HELIX_L_FALSE || sr->pp_epoch != sr->model_epoch) {
                return of_ast_vec(new ast_vector_ref(*ctx));
            }
            if (sr->pp_last) {
                translator tr(sr->pp_last->theory(), ctx->theory());
                if (want_tracked) {
                    for (Term* t : sr->pp_last->get_unsat_core()) push_unique(tr.translate_term(t));
                }
                if (want_assumps) {
                    for (Term* t : sr->pp_last->get_unsat_assumptions()) push_unique(tr.translate_term(t));
                }
            } else {
                if (want_tracked) {
                    for (const auto& [ta, tp] : sr->tracked_assertions) push_unique(tp);
                }
                if (want_assumps) {
                    for (Term* t : sr->pp_core) push_unique(t);
                }
            }
            return of_ast_vec(wrap_term_vec(ctx, core));
        }
        if (sr->owns_solver) {
            translator tr(sr->solver->theory(), ctx->theory());
            if (want_tracked) {
                for (Term* t : sr->solver->get_unsat_core()) push_unique(tr.translate_term(t));
            }
            if (want_assumps) {
                for (Term* t : sr->solver->get_unsat_assumptions()) push_unique(tr.translate_term(t));
            }
        } else {
            if (want_tracked) {
                for (Term* t : sr->solver->get_unsat_core()) push_unique(t);
            }
            if (want_assumps) {
                for (Term* t : sr->solver->get_unsat_assumptions()) push_unique(t);
            }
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
        if (sr->is_pp()) {
            if (sr->pp_result == HELIX_L_FALSE && sr->pp_epoch == sr->model_epoch) {
                if (sr->pp_last) {
                    translator tr(sr->pp_last->theory(), ctx->theory());
                    for (Term* t : sr->pp_last->get_unsat_assumptions()) out.push_back(tr.translate_term(t));
                } else {
                    out = sr->pp_core;
                }
            }
            return of_ast_vec(wrap_term_vec(ctx, out));
        }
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

void HELIX_API Helix_solver_block_model(Helix_context c, Helix_solver s,
                                        Helix_block_models_mode mode) {
    HELIX_RESET_ERR(c);
    if (!s) { to_ctx(c)->set_error(HELIX_INVALID_ARG, "null solver"); return; }
    HELIX_API_TRY
        auto* sr = to_solver(s);
        sync_logic_if_needed(sr);
        BlockModelsMode bm = (mode == HELIX_BLOCK_MODELS_LITERALS)
            ? BlockModelsMode::LITERALS
            : BlockModelsMode::VALUES;
        sr->solver->block_model(bm);
        ++sr->model_epoch;
    HELIX_API_CATCH_VOID(c)
}

void HELIX_API Helix_solver_block_model_values(Helix_context c, Helix_solver s,
                                               unsigned num_terms,
                                               Helix_ast const terms[]) {
    HELIX_RESET_ERR(c);
    if (!s) { to_ctx(c)->set_error(HELIX_INVALID_ARG, "null solver"); return; }
    if (num_terms == 0 || !terms) {
        to_ctx(c)->set_error(HELIX_INVALID_ARG, "block_model_values requires at least one term");
        return;
    }
    HELIX_API_TRY
        auto* ctx = to_ctx(c);
        auto* sr = to_solver(s);
        sync_logic_if_needed(sr);
        std::vector<Term*> st;
        st.reserve(num_terms);
        for (unsigned i = 0; i < num_terms; ++i) {
            if (!terms[i] || !to_ast_ref(terms[i])->term) {
                ctx->set_error(HELIX_INVALID_ARG, "null term in block_model_values");
                return;
            }
            st.push_back(ctx_to_solver_term(ctx, sr, to_ast_ref(terms[i])->term));
        }
        sr->solver->block_model_values(st);
        ++sr->model_epoch;
    HELIX_API_CATCH_VOID(c)
}

Helix_string HELIX_API Helix_solver_get_model_core_string(Helix_context c, Helix_solver s,
                                                          Helix_model_cores_mode mode) {
    HELIX_RESET_ERR_RET(c, "");
    if (!s) { to_ctx(c)->set_error(HELIX_INVALID_ARG, "null solver"); return ""; }
    HELIX_API_TRY
        auto* ctx = to_ctx(c);
        auto* sr = to_solver(s);
        ModelCoresMode mc = ModelCoresMode::NONE;
        if (mode == HELIX_MODEL_CORES_SIMPLE) mc = ModelCoresMode::SIMPLE;
        else if (mode == HELIX_MODEL_CORES_NON_IMPLIED) mc = ModelCoresMode::NON_IMPLIED;
        return ctx->mk_external_string(sr->solver->get_model_core_string(mc));
    HELIX_API_CATCH(c, "")
}

Helix_lbool HELIX_API Helix_solver_get_timeout_core(Helix_context c, Helix_solver s,
                                                    unsigned num_assumptions,
                                                    Helix_ast const assumptions[],
                                                    Helix_ast_vector* out_core) {
    HELIX_RESET_ERR_RET(c, HELIX_L_UNDEF);
    if (!s) { to_ctx(c)->set_error(HELIX_INVALID_ARG, "null solver"); return HELIX_L_UNDEF; }
    if (num_assumptions > 0 && !assumptions) {
        to_ctx(c)->set_error(HELIX_INVALID_ARG, "null assumptions array");
        return HELIX_L_UNDEF;
    }
    HELIX_API_TRY
        auto* ctx = to_ctx(c);
        auto* sr = to_solver(s);
        sync_logic_if_needed(sr);
        std::vector<Term*> sa;
        sa.reserve(num_assumptions);
        for (unsigned i = 0; i < num_assumptions; ++i) {
            if (!assumptions[i] || !to_ast_ref(assumptions[i])->term) {
                ctx->set_error(HELIX_INVALID_ARG, "null assumption in get_timeout_core");
                return HELIX_L_UNDEF;
            }
            sa.push_back(ctx_to_solver_term(ctx, sr, to_ast_ref(assumptions[i])->term));
        }
        TimeoutCoreResult tc = sr->solver->get_timeout_core(sa);
        ++sr->model_epoch;
        if (out_core) {
            std::vector<Term*> ctx_core;
            ctx_core.reserve(tc.core.size());
            for (Term* t : tc.core) {
                Term* stripped = strip_annotations(t);
                ctx_core.push_back(solver_to_ctx_term(ctx, sr, stripped ? stripped : t));
            }
            *out_core = of_ast_vec(wrap_term_vec(ctx, ctx_core));
        }
        if (tc.status == LBool::SAT) return HELIX_L_TRUE;
        if (tc.status == LBool::UNSAT) return HELIX_L_FALSE;
        return HELIX_L_UNDEF;
    HELIX_API_CATCH(c, HELIX_L_UNDEF)
}

void HELIX_API Helix_solver_register_on_clause(Helix_context c, Helix_solver s,
                                               void* user_ctx,
                                               Helix_on_clause_eh on_clause_eh) {
    HELIX_RESET_ERR(c);
    if (!s) { to_ctx(c)->set_error(HELIX_INVALID_ARG, "null solver"); return; }
    HELIX_API_TRY
        auto* ctx = to_ctx(c);
        auto* sr = to_solver(s);
        sr->on_clause_user_ctx = user_ctx;
        sr->on_clause_eh = on_clause_eh;
        if (!sr->solver) return;
        if (!on_clause_eh) {
            sr->solver->set_on_clause_callback(nullptr);
            return;
        }
        sr->solver->set_on_clause_callback(
            [ctx, sr](std::span<Term* const> lits, std::span<const uint32_t> deps) {
                if (!sr->on_clause_eh) return;
                std::vector<Term*> ctx_lits;
                ctx_lits.reserve(lits.size());
                if (sr->owns_solver) {
                    translator tr(sr->solver->theory(), ctx->theory());
                    for (Term* t : lits) ctx_lits.push_back(tr.translate_term(t));
                } else {
                    for (Term* t : lits) ctx_lits.push_back(t);
                }
                ast_vector_ref* vec = wrap_term_vec(ctx, ctx_lits);
                ctx->hold(vec);
                std::vector<unsigned> udeps(deps.begin(), deps.end());
                sr->on_clause_eh(sr->on_clause_user_ctx, nullptr,
                                 static_cast<unsigned>(udeps.size()),
                                 udeps.empty() ? nullptr : udeps.data(),
                                 of_ast_vec(vec));
                ctx->release(vec);
            });
    HELIX_API_CATCH_VOID(c)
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
    auto* sr = to_solver(s);
    if (sr->is_pp()) {
        if (sr->pp_last && sr->pp_result == HELIX_L_UNDEF && sr->pp_reason.empty()) {
            return to_ctx(c)->mk_external_string(reason_unknown_str(sr->pp_last->reason_unknown()));
        }
        return to_ctx(c)->mk_external_string(sr->pp_result == HELIX_L_UNDEF ? sr->pp_reason : std::string());
    }
    return to_ctx(c)->mk_external_string(reason_unknown_str(sr->solver->reason_unknown()));
}

Helix_ast HELIX_API Helix_solver_congruence_root(Helix_context c, Helix_solver s, Helix_ast a) {
    HELIX_RESET_ERR_RET(c, nullptr);
    if (!s) { to_ctx(c)->set_error(HELIX_INVALID_ARG, "null solver"); return nullptr; }
    HELIX_API_TRY
        auto* ctx = to_ctx(c);
        auto* sr = to_solver(s);
        Term* t = get_term(c, a);
        if (!t) return nullptr;
        Term* st = ctx_to_solver_term(ctx, sr, t);
        Term* root = sr->solver->congruence_root(st);
        return of_ast_ref(ctx->wrap_term(solver_to_ctx_term(ctx, sr, root)));
    HELIX_API_CATCH(c, nullptr)
}

Helix_ast HELIX_API Helix_solver_congruence_next(Helix_context c, Helix_solver s, Helix_ast a) {
    HELIX_RESET_ERR_RET(c, nullptr);
    if (!s) { to_ctx(c)->set_error(HELIX_INVALID_ARG, "null solver"); return nullptr; }
    HELIX_API_TRY
        auto* ctx = to_ctx(c);
        auto* sr = to_solver(s);
        Term* t = get_term(c, a);
        if (!t) return nullptr;
        Term* st = ctx_to_solver_term(ctx, sr, t);
        Term* nxt = sr->solver->congruence_next(st);
        return of_ast_ref(ctx->wrap_term(solver_to_ctx_term(ctx, sr, nxt)));
    HELIX_API_CATCH(c, nullptr)
}

Helix_ast HELIX_API Helix_solver_congruence_explain(Helix_context c, Helix_solver s,
                                                    Helix_ast a, Helix_ast b) {
    HELIX_RESET_ERR_RET(c, nullptr);
    if (!s) { to_ctx(c)->set_error(HELIX_INVALID_ARG, "null solver"); return nullptr; }
    HELIX_API_TRY
        auto* ctx = to_ctx(c);
        auto* sr = to_solver(s);
        Term* ta = get_term(c, a);
        Term* tb = get_term(c, b);
        if (!ta || !tb) return nullptr;
        Term* sa = ctx_to_solver_term(ctx, sr, ta);
        Term* sb = ctx_to_solver_term(ctx, sr, tb);
        Term* exp = sr->solver->congruence_explain(sa, sb);
        return of_ast_ref(ctx->wrap_term(solver_to_ctx_term(ctx, sr, exp)));
    HELIX_API_CATCH(c, nullptr)
}

Helix_ast_vector HELIX_API Helix_solver_get_units(Helix_context c, Helix_solver s) {
    HELIX_RESET_ERR_RET(c, nullptr);
    if (!s) { to_ctx(c)->set_error(HELIX_INVALID_ARG, "null solver"); return nullptr; }
    HELIX_API_TRY
        auto* ctx = to_ctx(c);
        auto* sr = to_solver(s);
        std::vector<Term*> out;
        auto raw = sr->solver->get_units();
        if (sr->owns_solver) {
            translator tr(sr->solver->theory(), ctx->theory());
            out.reserve(raw.size());
            for (Term* t : raw) out.push_back(tr.translate_term(t));
        } else {
            out = std::move(raw);
        }
        return of_ast_vec(wrap_term_vec(ctx, out));
    HELIX_API_CATCH(c, nullptr)
}

Helix_ast_vector HELIX_API Helix_solver_get_non_units(Helix_context c, Helix_solver s) {
    HELIX_RESET_ERR_RET(c, nullptr);
    if (!s) { to_ctx(c)->set_error(HELIX_INVALID_ARG, "null solver"); return nullptr; }
    HELIX_API_TRY
        auto* ctx = to_ctx(c);
        auto* sr = to_solver(s);
        std::vector<Term*> out;
        auto raw = sr->solver->get_non_units();
        if (sr->owns_solver) {
            translator tr(sr->solver->theory(), ctx->theory());
            out.reserve(raw.size());
            for (Term* t : raw) out.push_back(tr.translate_term(t));
        } else {
            out = std::move(raw);
        }
        return of_ast_vec(wrap_term_vec(ctx, out));
    HELIX_API_CATCH(c, nullptr)
}

Helix_ast_vector HELIX_API Helix_solver_get_trail(Helix_context c, Helix_solver s) {
    HELIX_RESET_ERR_RET(c, nullptr);
    if (!s) { to_ctx(c)->set_error(HELIX_INVALID_ARG, "null solver"); return nullptr; }
    HELIX_API_TRY
        auto* ctx = to_ctx(c);
        auto* sr = to_solver(s);
        std::vector<Term*> out;
        auto raw = sr->solver->get_trail();
        if (sr->owns_solver) {
            translator tr(sr->solver->theory(), ctx->theory());
            out.reserve(raw.size());
            for (Term* t : raw) out.push_back(tr.translate_term(t));
        } else {
            out = std::move(raw);
        }
        return of_ast_vec(wrap_term_vec(ctx, out));
    HELIX_API_CATCH(c, nullptr)
}

void HELIX_API Helix_solver_get_levels(Helix_context c, Helix_solver s,
                                       Helix_ast_vector literals, unsigned sz, unsigned levels[]) {
    HELIX_RESET_ERR(c);
    if (!s || !literals || (sz > 0 && !levels)) {
        to_ctx(c)->set_error(HELIX_INVALID_ARG, "invalid get_levels arguments");
        return;
    }
    HELIX_API_TRY
        auto* ctx = to_ctx(c);
        auto* sr = to_solver(s);
        auto* av = to_ast_vec(literals);
        if (sz > av->items.size()) {
            ctx->set_error(HELIX_IOB, "get_levels size exceeds literal vector length");
            return;
        }
        std::vector<Term*> slts;
        slts.reserve(sz);
        for (unsigned i = 0; i < sz; ++i) {
            Term* t = get_term(c, of_ast_ref(av->items[i]));
            if (!t) return;
            slts.push_back(ctx_to_solver_term(ctx, sr, t));
        }
        auto lvls = sr->solver->get_trail_levels(slts);
        for (unsigned i = 0; i < sz; ++i) levels[i] = lvls[i];
    HELIX_API_CATCH_VOID(c)
}

Helix_stats HELIX_API Helix_solver_get_statistics(Helix_context c, Helix_solver s) {
    HELIX_RESET_ERR_RET(c, nullptr);
    if (!s) { to_ctx(c)->set_error(HELIX_INVALID_ARG, "null solver"); return nullptr; }
    HELIX_API_TRY
        auto* ctx = to_ctx(c);
        auto* sr = to_solver(s);
        std::string raw = (sr->is_pp() && sr->pp_last) ? sr->pp_last->all_statistics()
                                                       : sr->solver->all_statistics();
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
        auto* ctx = to_ctx(c);
        auto* sr = to_solver(s);
        // If the solver is pristine (no explicit logic, no assertions, no user declarations),
        // reset its Theory before parsing so `(set-logic QF_LRA)` / `(set-logic QF_UF)` in the
        // script starts cleanly without pre-loaded `ALL` symbols (such as `Int` or `mod`).
        bool pristine = sr->logic_name.empty() &&
                        sr->solver->get_assertions().empty() &&
                        sr->solver->stack_level() == 0 &&
                        sr->solver->num_initial_values() == 0 &&
                        sr->tracked_assertions.empty();
        if (pristine) {
            for (const auto& e : sr->solver->theory().declared_sorts()) {
                if (!e.value->is_internal()) { pristine = false; break; }
            }
        }
        if (pristine) {
            for (const auto& e : sr->solver->theory().declared_funs()) {
                if (e.value && !e.value->is_intern()) { pristine = false; break; }
            }
        }
        struct SavedOpts {
            int64_t timeout = 0;
            int64_t rlimit = 0;
            int64_t seed = 0;
            bool proofs = false;
            bool cores = false;
            bool interps = false;
            bool partial = false;
            bool mcheck = false;
            std::string sat;
            std::string profile;
        };
        auto capture_opts = [](const OptionMap& prev) -> SavedOpts {
            return SavedOpts{
                prev.timeout_ms(),
                prev.resource_limit(),
                prev.random_seed(),
                prev.produce_proofs(),
                prev.produce_unsat_cores(),
                prev.produce_interpolants(),
                prev.models_partial(),
                prev.model_check_mode(),
                prev.sat_solver(),
                prev.sat_profile(),
            };
        };
        auto restore_opts = [&](HelixSolver& target, const SavedOpts& so) {
            target.set_option(":print-success", false);
            target.set_option(":produce-models", true);
            target.set_option(":produce-assertions", true);
            target.set_option(":produce-unsat-assumptions", true);
            ctx->apply_config_to(target);
            if (so.timeout > 0) target.set_option(":timeout", so.timeout);
            if (so.rlimit > 0) target.set_option(":reproducible-resource-limit", so.rlimit);
            if (so.seed != 0) target.set_option(":random-seed", so.seed);
            if (so.proofs) target.set_option(":produce-proofs", true);
            if (so.cores) target.set_option(":produce-unsat-cores", true);
            if (so.interps) target.set_option(":produce-interpolants", true);
            if (so.partial) target.set_option(":models-partial", true);
            if (so.mcheck) target.set_option(":model-check-mode", true);
            if (!so.sat.empty()) target.set_option(":sat-solver", so.sat);
            if (!so.profile.empty()) target.set_option(":sat-profile", so.profile);
        };
        const SavedOpts saved_opts = capture_opts(sr->solver->options());
        if (pristine) {
            sr->solver->reset();
            restore_opts(*sr->solver, saved_opts);
        }
        const uint32_t base_level = sr->solver->stack_level();
        const size_t base_assert_count = sr->solver->get_assertions().size();
        std::ostringstream out;
        OptionMap& opts = sr->solver->options();
        bool prev_coe = opts.continue_on_error();
        opts.set(":continue-on-error", false);
        SMTLIB2Parser parser(*sr->solver, opts, out);
        parser.set_ignore_check(true);
        int rc = parser.parse_string(str, "<api-solver-string>");
        opts.set(":continue-on-error", prev_coe);
        if (!sr->solver->theory().has_logic()) {
            sr->solver->theory().set_logic(Logics::all_logic());
        }
        // Match Z3's Z3_solver_from_string: flatten any unclosed (push) scopes left by the
        // script while keeping all surviving declarations and assertions at the entry scope level.
        if (rc == 0 && sr->solver->stack_level() > base_level) {
            if (base_level == 0 && sr->owns_solver) {
                const SavedOpts post_opts = capture_opts(sr->solver->options());
                auto flat = std::make_unique<HelixSolver>();
                restore_opts(*flat, post_opts);
                flat->theory().set_logic(sr->solver->theory().logic());
                translator tr(sr->solver->theory(), flat->theory());
                tr.clone_declarations();
                for (Term* a : sr->solver->get_assertions()) {
                    flat->assert_term(tr.translate_term(a));
                }
                sr->owned_solver = std::move(flat);
                sr->solver = sr->owned_solver.get();
            } else {
                HelixSolver bridge;
                bridge.theory().set_logic(sr->solver->theory().logic());
                translator tr_out(sr->solver->theory(), bridge.theory());
                tr_out.clone_declarations();
                auto cur_asserts = sr->solver->get_assertions();
                std::vector<Term*> added;
                if (cur_asserts.size() >= base_assert_count) {
                    added.reserve(cur_asserts.size() - base_assert_count);
                    for (size_t i = base_assert_count; i < cur_asserts.size(); ++i) {
                        added.push_back(tr_out.translate_term(cur_asserts[i]));
                    }
                }
                sr->solver->pop(sr->solver->stack_level() - base_level);
                const size_t after_pop = sr->solver->get_assertions().size();
                const size_t skip = (after_pop >= base_assert_count) ? (after_pop - base_assert_count) : 0;
                translator tr_in(bridge.theory(), sr->solver->theory());
                tr_in.clone_declarations();
                for (size_t i = skip; i < added.size(); ++i) {
                    sr->solver->assert_term(tr_in.translate_term(added[i]));
                }
            }
        }
        if (rc != 0) {
            std::string detail = out.str();
            while (!detail.empty() && (detail.back() == '\n' || detail.back() == '\r' || detail.back() == ' ')) {
                detail.pop_back();
            }
            ctx->set_error(HELIX_PARSER_ERROR,
                           detail.empty() ? std::string("failed to load SMT-LIB2 string into solver")
                                          : ("failed to load SMT-LIB2 string into solver: " + detail));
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
        std::vector<SortSymbol*> dt_syms;
        for (const auto& e : sr->solver->theory().declared_sorts()) {
            SortSymbol* ss = e.value;
            if (ss->is_internal()) continue;
            if (ss->is_datatype()) dt_syms.push_back(ss);
            else os << "(declare-sort " << ss->name() << " " << ss->num_params() << ")\n";
        }
        if (!dt_syms.empty()) {
            os << "(declare-datatypes (";
            for (size_t i = 0; i < dt_syms.size(); ++i) {
                if (i > 0) os << " ";
                os << "(" << dt_syms[i]->name() << " " << dt_syms[i]->num_params() << ")";
            }
            os << ") (";
            for (size_t i = 0; i < dt_syms.size(); ++i) {
                if (i > 0) os << " ";
                SortSymbol* ss = dt_syms[i];
                if (ss->num_params() > 0) {
                    os << "(par (";
                    for (size_t pi = 0; pi < ss->dt_params().size(); ++pi) {
                        if (pi > 0) os << " ";
                        os << ss->dt_params()[pi]->name();
                    }
                    os << ") ";
                }
                os << "(";
                for (size_t ci = 0; ci < ss->dt_constructors().size(); ++ci) {
                    if (ci > 0) os << " ";
                    const auto& dc = ss->dt_constructors()[ci];
                    os << "(" << dc.name;
                    for (size_t si = 0; si < dc.selectors.size(); ++si) {
                        os << " (" << dc.selectors[si] << " " << dc.selector_sorts[si]->to_string() << ")";
                    }
                    os << ")";
                }
                os << ")";
                if (ss->num_params() > 0) os << ")";
            }
            os << "))\n";
        }
        std::vector<Term*> asserts = sr->solver->get_assertions();
        std::unordered_set<std::string> named_labels;
        std::unordered_set<std::string> used_zero_arg_names;
        {
            std::vector<Term*> stk(asserts.begin(), asserts.end());
            std::unordered_set<Term*> seen;
            while (!stk.empty()) {
                Term* cur = stk.back();
                stk.pop_back();
                if (!cur || !seen.insert(cur).second) continue;
                switch (cur->kind()) {
                    case TermKind::Annotated: {
                        auto* at = cur->as_annot();
                        for (const auto& ann : at->annotations()) {
                            if (ann.key == smtlib::NAMED) {
                                if (auto* sv = std::get_if<std::string_view>(&ann.value)) {
                                    named_labels.emplace(*sv);
                                }
                            }
                        }
                        stk.push_back(at->subterm());
                        break;
                    }
                    case TermKind::Application: {
                        auto* app = cur->as_app();
                        if (app->num_params() == 0 && app->function()->is_uninterpreted()) {
                            used_zero_arg_names.emplace(app->function()->name());
                        }
                        for (Term* p : app->parameters()) stk.push_back(p);
                        break;
                    }
                    case TermKind::Let: {
                        auto* lt = cur->as_let();
                        for (Term* v : lt->values()) stk.push_back(v);
                        stk.push_back(lt->subterm());
                        break;
                    }
                    case TermKind::Quantified:
                        stk.push_back(cur->as_quant()->subformula());
                        break;
                    case TermKind::Lambda:
                        stk.push_back(cur->as_lambda()->subterm());
                        break;
                    case TermKind::Match: {
                        auto* mt = cur->as_match();
                        stk.push_back(mt->data_term());
                        for (const auto& mc : mt->cases()) stk.push_back(mc.body);
                        break;
                    }
                    case TermKind::Constant:
                    case TermKind::Variable:
                        break;
                }
            }
        }

        for (FunctionSymbol* f : sr->solver->theory().all_declared_funs_order()) {
            if (f->is_constructor() || f->is_selector() || f->is_tester()) continue;
            if (f->is_defined() && f->definition()) {
                os << "(define-fun " << print_term::quote_identifier(f->name()) << " (";
                auto dvars = f->definition_vars();
                for (size_t i = 0; i < dvars.size(); ++i) {
                    if (i > 0) os << " ";
                    os << "(" << print_term::quote_identifier(dvars[i]->name()) << " "
                       << dvars[i]->sort()->to_string() << ")";
                }
                os << ") " << f->return_sort()->to_string() << " "
                   << ctx->format_term(f->definition()) << ")\n";
                continue;
            }
            if (!f->is_uninterpreted() || f->is_defined()) continue;
            if (f->num_params() == 0 && named_labels.count(std::string(f->name())) &&
                !used_zero_arg_names.count(std::string(f->name()))) {
                continue;
            }
            os << "(declare-fun " << print_term::quote_identifier(f->name()) << " (";
            bool first = true;
            for (Sort* ps : f->param_sorts()) {
                if (!first) os << " ";
                first = false;
                os << ps->to_string();
            }
            os << ") " << f->return_sort()->to_string() << ")\n";
        }
        std::unordered_set<std::string> emitted_named;
        for (Term* a : asserts) {
            Term* to_print = a;
            if (a && a->is_annotated()) {
                std::string lbl;
                for (const auto& ann : a->as_annot()->annotations()) {
                    if (ann.key == smtlib::NAMED) {
                        if (auto* sv = std::get_if<std::string_view>(&ann.value)) lbl = *sv;
                    }
                }
                if (!lbl.empty() && (used_zero_arg_names.count(lbl) || !emitted_named.insert(lbl).second)) {
                    to_print = a->as_annot()->subterm();
                }
            }
            os << "(assert " << ctx->format_term(to_print) << ")\n";
        }
        return ctx->mk_external_string(os.str());
    HELIX_API_CATCH(c, "")
}

} // extern "C"

namespace {

Term* default_val_for_sort_rec(Theory& th, Sort* sort, std::unordered_set<Sort*>& visiting) {
    Sort* rs = sort->real_sort();
    if (rs->is_bool_sort()) return th.false_term();
    if (rs->is_int_sort()) return th.numeral(0, rs);
    if (rs->is_real_sort()) return th.constant(Rational::zero(), rs);
    if (rs->is_bitvec_sort()) return th.bitvec_const(BigInt(0), rs->bitvec_width());
    if (rs->is_fp_sort()) return th.fp_pos_zero(rs->fp_exp_width(), rs->fp_sig_width());
    if (rs->is_rm_sort()) return th.rm_const(fp::RoundingMode::RNE);
    if (rs->is_finite_field_sort()) return th.ff_const(BigInt(0), rs->ff_order());
    if (rs->is_array_sort()) {
        if (visiting.size() >= 16 || !visiting.insert(rs).second) {
            return th.term(th.get_or_create_model_value("@0", rs));
        }
        Term* elem = default_val_for_sort_rec(th, rs->args()[1], visiting);
        visiting.erase(rs);
        return th.term(th.get_const_array_fun(rs), elem);
    }
    if (rs->is_datatype_sort()) {
        if (visiting.size() >= 16 || !visiting.insert(rs).second) {
            return th.term(th.get_or_create_model_value("@0", rs));
        }
        const auto& ctors = rs->symbol()->dt_constructors();
        for (const auto& dc : ctors) {
            if (dc.selector_sorts.empty()) {
                visiting.erase(rs);
                return th.term(th.get_function_with_result(dc.name, {}, rs, {}));
            }
        }
        for (const auto& dc : ctors) {
            bool hits_cycle = false;
            for (Sort* s : dc.selector_sorts) {
                Sort* ms = s->map_sort(rs->args())->real_sort();
                if (visiting.count(ms)) { hits_cycle = true; break; }
            }
            if (!hits_cycle) {
                std::vector<Term*> args;
                std::vector<Sort*> ss;
                args.reserve(dc.selector_sorts.size());
                ss.reserve(dc.selector_sorts.size());
                for (Sort* s : dc.selector_sorts) {
                    Sort* ms = s->map_sort(rs->args())->real_sort();
                    ss.push_back(ms);
                    args.push_back(default_val_for_sort_rec(th, ms, visiting));
                }
                visiting.erase(rs);
                return th.term(th.get_function_with_result(dc.name, {}, rs, ss), args);
            }
        }
        visiting.erase(rs);
        return th.term(th.get_or_create_model_value("@0", rs));
    }
    return th.term(th.get_or_create_model_value("@0", rs));
}

Term* default_val_for_sort(Theory& th, Sort* sort) {
    std::unordered_set<Sort*> visiting;
    return default_val_for_sort_rec(th, sort, visiting);
}

} // namespace

namespace helix::api {

namespace {

bool snapshot_values_equal(Term* a, Term* b);

void snapshot_unwrap_array(Term* t, Term*& base_out, std::vector<std::pair<Term*, Term*>>& entries) {
    Term* cur = t;
    while (cur && cur->is_application()) {
        auto* app = cur->as_app();
        if (app->function()->name() != smtlib::STORE || app->num_params() != 3) break;
        Term* k = app->param(1);
        Term* v = app->param(2);
        bool seen = false;
        for (const auto& [ek, _] : entries) {
            if (snapshot_values_equal(ek, k)) { seen = true; break; }
        }
        if (!seen) entries.emplace_back(k, v);
        cur = app->param(0);
    }
    base_out = cur;
}

bool snapshot_values_equal(Term* a, Term* b) {
    if (a == b) return true;
    if (!a || !b) return false;
#ifdef HELIX_HAS_LIBPOLY
    const bool a_ro = helix::mcsat::is_root_obj_term(a);
    const bool b_ro = helix::mcsat::is_root_obj_term(b);
    if (a_ro || b_ro) {
        helix::mcsat::McsatValue va, vb;
        const bool ok_a = a_ro ? helix::mcsat::root_obj_to_mcsat_value(a, va)
                               : (a->is_constant() && a->sort()->is_numeric_sort() &&
                                  ((va = helix::mcsat::McsatValue::from_rational(a->as_const()->rational())), true));
        const bool ok_b = b_ro ? helix::mcsat::root_obj_to_mcsat_value(b, vb)
                               : (b->is_constant() && b->sort()->is_numeric_sort() &&
                                  ((vb = helix::mcsat::McsatValue::from_rational(b->as_const()->rational())), true));
        return ok_a && ok_b && va == vb;
    }
#endif
    if (a->is_constant() && b->is_constant()) {
        if (a->sort()->is_numeric_sort() && b->sort()->is_numeric_sort()) {
            return a->as_const()->rational() == b->as_const()->rational();
        }
        if (a->as_const()->is_fp() && b->as_const()->is_fp()) {
            return a->sort()->real_sort()->equals_sort(b->sort()->real_sort()) &&
                   a->as_const()->as_bigint() == b->as_const()->as_bigint();
        }
    }
    fp::RoundingMode rma, rmb;
    if (Theory::is_rm_const(a, &rma) && Theory::is_rm_const(b, &rmb)) {
        return rma == rmb;
    }
    if (a->is_application() && b->is_application()) {
        auto* aa = a->as_app();
        auto* ab = b->as_app();
        if (aa->function()->is_constructor() && ab->function()->is_constructor()) {
            if (aa->function() != ab->function() || aa->num_params() != ab->num_params()) return false;
            for (size_t i = 0; i < aa->num_params(); ++i) {
                if (!snapshot_values_equal(aa->param(i), ab->param(i))) return false;
            }
            return true;
        }
    }
    Sort* sa = a->sort()->real_sort();
    Sort* sb = b->sort()->real_sort();
    if (!sa->is_array_sort() || !sb->is_array_sort() || !sa->equals_sort(sb)) return false;

    Term* ba = nullptr;
    Term* bb = nullptr;
    std::vector<std::pair<Term*, Term*>> ea, eb;
    snapshot_unwrap_array(a, ba, ea);
    snapshot_unwrap_array(b, bb, eb);

    auto is_const_arr = [](Term* t, Term*& def_out) -> bool {
        if (t && t->is_application() && t->as_app()->function()->name() == smtlib::CONST_SYM &&
            t->as_app()->num_params() == 1) {
            def_out = t->as_app()->param(0);
            return true;
        }
        return false;
    };
    Term* da = nullptr;
    Term* db = nullptr;
    bool ca = is_const_arr(ba, da);
    bool cb = is_const_arr(bb, db);

    auto find_entry = [](const std::vector<std::pair<Term*, Term*>>& es, Term* idx) -> Term* {
        for (const auto& [k, v] : es) {
            if (snapshot_values_equal(k, idx)) return v;
        }
        return nullptr;
    };

    // Finite-domain exact check for Bool-indexed arrays (domain size = 2).
    Sort* idx_s = sa->args()[0]->real_sort();
    if (ca && cb && idx_s->is_bool_sort()) {
        auto lookup_bool = [&](const std::vector<std::pair<Term*, Term*>>& es, Term* def, bool bval) -> Term* {
            for (const auto& [k, v] : es) {
                if (k->is_application() && k->as_app()->num_params() == 0) {
                    std::string_view nm = k->as_app()->function()->name();
                    if ((bval && nm == smtlib::TRUE_SYM) || (!bval && nm == smtlib::FALSE_SYM)) return v;
                }
            }
            return def;
        };
        return snapshot_values_equal(lookup_bool(ea, da, false), lookup_bool(eb, db, false)) &&
               snapshot_values_equal(lookup_bool(ea, da, true), lookup_bool(eb, db, true));
    }

    if (ca && cb) {
        if (!snapshot_values_equal(da, db)) return false;
    } else if (!snapshot_values_equal(ba, bb)) {
        return false;
    }

    for (const auto& [k, va] : ea) {
        Term* vb = find_entry(eb, k);
        if (vb) {
            if (!snapshot_values_equal(va, vb)) return false;
        } else if (cb) {
            if (!snapshot_values_equal(va, db)) return false;
        } else {
            return false;
        }
    }
    for (const auto& [k, vb] : eb) {
        if (find_entry(ea, k)) continue;
        if (ca) {
            if (!snapshot_values_equal(vb, da)) return false;
        } else {
            return false;
        }
    }
    return true;
}

Term* eval_snapshot_impl(Theory& th, const model_ref& mr, Term* t, bool completion, bool& ok);

thread_local unsigned g_snap_eval_depth = 0;
thread_local unsigned g_snap_rec_depth = 0;
thread_local std::unordered_map<Term*, Term*>* g_snap_memo = nullptr;

Term* eval_snapshot_rec(Theory& th, const model_ref& mr, Term* t, bool completion, bool& ok) {
    if (!t) { ok = false; return nullptr; }
    constexpr unsigned kMaxEvalDepth = 2048;
    if (g_snap_eval_depth >= kMaxEvalDepth) { ok = false; return nullptr; }
    if (g_snap_memo && t->free_vars().empty()) {
        if (auto it = g_snap_memo->find(t); it != g_snap_memo->end()) return it->second;
    }
    struct DepthGuard {
        unsigned& d;
        explicit DepthGuard(unsigned& r) : d(r) { ++d; }
        ~DepthGuard() { --d; }
    } depth_guard(g_snap_eval_depth);

    Term* res = eval_snapshot_impl(th, mr, t, completion, ok);
    if (ok && res && g_snap_memo && t->free_vars().empty()) {
        (*g_snap_memo)[t] = res;
    }
    return res;
}

} // namespace

Term* eval_snapshot(Theory& th, const model_ref& mr, Term* t, bool completion, bool& ok) {
    if (!t) { ok = false; return nullptr; }
    if (g_snap_eval_depth > 0) {
        return eval_snapshot_rec(th, mr, t, completion, ok);
    }
    std::unordered_map<Term*, Term*> local_memo;
    std::unordered_map<Term*, Term*>* prev_memo = g_snap_memo;
    g_snap_memo = &local_memo;
    struct MemoGuard {
        std::unordered_map<Term*, Term*>*& slot;
        std::unordered_map<Term*, Term*>* prev;
        ~MemoGuard() { slot = prev; }
    } memo_guard{g_snap_memo, prev_memo};
    return eval_snapshot_rec(th, mr, t, completion, ok);
}

namespace {

Term* eval_snapshot_impl(Theory& th, const model_ref& mr, Term* t, bool completion, bool& ok) {
    if (t->is_annotated()) return eval_snapshot(th, mr, t->as_annot()->subterm(), completion, ok);
    if (t->is_let()) return eval_snapshot(th, mr, formula_unlet(t), completion, ok);
    if (t->is_match()) {
        auto* mt = t->as_match();
        Term* dv = eval_snapshot(th, mr, mt->data_term(), completion, ok);
        if (!ok) return nullptr;
        if (dv && dv->is_application() && dv->as_app()->function()->is_constructor()) {
            auto* dapp = dv->as_app();
            FunctionSymbol* dfn = dapp->function();
            for (const auto& mc : mt->cases()) {
                if (!mc.constructor) {
                    std::unordered_map<TermVariable*, Term*> sub;
                    if (!mc.vars.empty()) sub[mc.vars[0]] = dv;
                    return eval_snapshot(th, mr, substitute_term(th, mc.body, sub), completion, ok);
                }
                if (mc.constructor->name() == dfn->name()) {
                    std::unordered_map<TermVariable*, Term*> sub;
                    for (size_t k = 0; k < mc.vars.size() && k < dapp->num_params(); ++k) {
                        sub[mc.vars[k]] = dapp->param(k);
                    }
                    return eval_snapshot(th, mr, substitute_term(th, mc.body, sub), completion, ok);
                }
            }
        }
        ok = false;
        return nullptr;
    }
    if (t->is_constant()) return ModelBuilder::normalize_constant(th, t);
    if (!t->is_application()) { ok = false; return nullptr; }
    auto* app = t->as_app();
    FunctionSymbol* fn = app->function();
    std::string_view name = fn->name();
    auto ps = app->parameters();

    if (const rec_def* rd = mr.ctx().find_rec(fn); rd && rd->defined && rd->vars.size() == ps.size()) {
        constexpr unsigned kMaxRecDepth = 200;
        if (g_snap_rec_depth >= kMaxRecDepth) { ok = false; return nullptr; }
        struct RecGuard {
            unsigned& d;
            explicit RecGuard(unsigned& r) : d(r) { ++d; }
            ~RecGuard() { --d; }
        } rec_guard(g_snap_rec_depth);
        std::unordered_map<TermVariable*, Term*> sub;
        for (size_t i = 0; i < ps.size(); ++i) {
            Term* av = eval_snapshot(th, mr, ps[i], completion, ok);
            if (!ok) return nullptr;
            sub[rd->vars[i]] = av;
        }
        return eval_snapshot(th, mr, substitute_term(th, rd->body, sub), completion, ok);
    }
    if (fn->is_defined()) {
        std::unordered_map<TermVariable*, Term*> sub;
        for (size_t i = 0; i < fn->definition_vars().size() && i < ps.size(); ++i) {
            Term* av = eval_snapshot(th, mr, ps[i], completion, ok);
            if (!ok) return nullptr;
            sub[fn->definition_vars()[i]] = av;
        }
        return eval_snapshot(th, mr, substitute_term(th, fn->definition(), sub), completion, ok);
    }
    if (fn->is_model_value()) return app;
#ifdef HELIX_HAS_LIBPOLY
    if (helix::mcsat::is_root_obj_term(app)) return app;
#endif
    // Uninterpreted user symbols (e.g. `(declare-fun mod () Bool)` in QF_UF) must be
    // resolved via the model snapshot before matching built-in operator names.
    if (fn->is_uninterpreted() && !fn->is_constructor() && !fn->is_selector() && !fn->is_tester()) {
        if (fn->num_params() == 0) {
            if (auto it = mr.const_interp_map.find(fn); it != mr.const_interp_map.end()) {
                return ModelBuilder::normalize_constant(th, it->second);
            }
            if (completion) return default_val_for_sort(th, fn->return_sort());
            ok = false;
            return nullptr;
        }
        std::vector<Term*> av;
        av.reserve(ps.size());
        for (Term* p : ps) {
            Term* v = eval_snapshot(th, mr, p, completion, ok);
            if (!ok) return nullptr;
            av.push_back(v);
        }
        if (auto it = mr.func_interp_map.find(fn); it != mr.func_interp_map.end() && it->second) {
            func_interp_ref* fi = it->second;
            for (func_entry_ref* e : fi->entries) {
                if (!e || e->args.size() != av.size()) continue;
                bool match = true;
                for (size_t k = 0; k < av.size(); ++k) {
                    if (!snapshot_values_equal(e->args[k], av[k])) { match = false; break; }
                }
                if (match) return ModelBuilder::normalize_constant(th, e->value);
            }
            if (fi->else_val) return ModelBuilder::normalize_constant(th, fi->else_val);
        }
        if (completion) return default_val_for_sort(th, fn->return_sort());
        ok = false;
        return nullptr;
    }
    if (fn->is_special_relation() && ps.size() == 2) {
        Term* va = eval_snapshot(th, mr, ps[0], completion, ok);
        if (!ok) return nullptr;
        Term* vb = eval_snapshot(th, mr, ps[1], completion, ok);
        if (!ok) return nullptr;
        auto vals_eq = [](Term* a, Term* b) { return snapshot_values_equal(a, b); };
        auto eval_base = [&](FunctionSymbol* base, Term* a, Term* b) -> Term* {
            bool bok = true;
            Term* r = eval_snapshot(th, mr, th.term(base, a, b), completion, bok);
            return (bok && r) ? r : th.false_term();
        };
        return specrels::SpecialRelationsTheory::evaluate_model_data(
            th, mr.specrel_models, fn, va, vb, vals_eq, eval_base);
    }
    if (name == smtlib::TRUE_SYM) return th.true_term();
    if (name == smtlib::FALSE_SYM) return th.false_term();
    fp::RoundingMode rm_val;
    if (Theory::is_rm_const(app, &rm_val)) return th.rm_const(rm_val);
    if (name == smtlib::NOT && ps.size() == 1) {
        Term* v = eval_snapshot(th, mr, ps[0], completion, ok);
        if (!ok) return nullptr;
        return v == th.true_term() ? th.false_term() : th.true_term();
    }
    if (name == smtlib::AND) {
        for (Term* p : ps) {
            Term* v = eval_snapshot(th, mr, p, completion, ok);
            if (!ok) return nullptr;
            if (v == th.false_term()) return th.false_term();
        }
        return th.true_term();
    }
    if (name == smtlib::OR) {
        for (Term* p : ps) {
            Term* v = eval_snapshot(th, mr, p, completion, ok);
            if (!ok) return nullptr;
            if (v == th.true_term()) return th.true_term();
        }
        return th.false_term();
    }
    if (name == smtlib::IMPLIES && !ps.empty()) {
        for (size_t i = 0; i + 1 < ps.size(); ++i) {
            Term* v = eval_snapshot(th, mr, ps[i], completion, ok);
            if (!ok) return nullptr;
            if (v == th.false_term()) return th.true_term();
        }
        return eval_snapshot(th, mr, ps.back(), completion, ok);
    }
    if (name == smtlib::XOR) {
        bool res = false;
        for (Term* p : ps) {
            Term* v = eval_snapshot(th, mr, p, completion, ok);
            if (!ok) return nullptr;
            if (v == th.true_term()) res = !res;
        }
        return res ? th.true_term() : th.false_term();
    }
    if (name == smtlib::ITE && ps.size() == 3) {
        Term* c = eval_snapshot(th, mr, ps[0], completion, ok);
        if (!ok) return nullptr;
        return eval_snapshot(th, mr, c == th.true_term() ? ps[1] : ps[2], completion, ok);
    }
    if (pb::is_pb_op(name)) {
        std::vector<uint8_t> bvals;
        bvals.reserve(ps.size());
        for (Term* p : ps) {
            Term* v = eval_snapshot(th, mr, p, completion, ok);
            if (!ok) return nullptr;
            if (v == th.true_term()) bvals.push_back(1);
            else if (v == th.false_term()) bvals.push_back(0);
            else { ok = false; return nullptr; }
        }
        return pb::eval_pb(name, fn->indices(), bvals) ? th.true_term() : th.false_term();
    }
    if (name == smtlib::EQUALS) {
        Term* prev = eval_snapshot(th, mr, ps[0], completion, ok);
        if (!ok) return nullptr;
        for (size_t i = 1; i < ps.size(); ++i) {
            Term* cur = eval_snapshot(th, mr, ps[i], completion, ok);
            if (!ok) return nullptr;
            if (!snapshot_values_equal(prev, cur)) return th.false_term();
            prev = cur;
        }
        return th.true_term();
    }
    if (name == smtlib::DISTINCT) {
        std::vector<Term*> vals;
        vals.reserve(ps.size());
        for (Term* p : ps) {
            Term* v = eval_snapshot(th, mr, p, completion, ok);
            if (!ok) return nullptr;
            vals.push_back(v);
        }
        for (size_t i = 0; i < vals.size(); ++i) {
            for (size_t j = i + 1; j < vals.size(); ++j) {
                if (snapshot_values_equal(vals[i], vals[j])) return th.false_term();
            }
        }
        return th.true_term();
    }
    if (name == smtlib::PLUS || name == smtlib::MINUS || name == smtlib::MUL ||
        name == smtlib::DIVIDE || name == smtlib::DIV || name == smtlib::MOD ||
        name == smtlib::ABS || name == smtlib::TO_REAL || name == smtlib::TO_INT ||
        name == smtlib::IS_INT || name == smtlib::DIVISIBLE || name == smtlib::LEQ ||
        name == smtlib::LT || name == smtlib::GEQ || name == smtlib::GT) {
        std::vector<Term*> vs;
        vs.reserve(ps.size());
        bool any_root_obj = false;
        for (Term* p : ps) {
            Term* v = eval_snapshot(th, mr, p, completion, ok);
            if (!ok) return nullptr;
#ifdef HELIX_HAS_LIBPOLY
            if (helix::mcsat::is_root_obj_term(v)) {
                any_root_obj = true;
                vs.push_back(v);
                continue;
            }
#endif
            if (!v->is_constant()) { ok = false; return nullptr; }
            vs.push_back(v);
        }
#ifdef HELIX_HAS_LIBPOLY
        if (any_root_obj) {
            std::vector<helix::mcsat::McsatValue> mvs;
            mvs.reserve(vs.size());
            for (Term* v : vs) {
                helix::mcsat::McsatValue mv;
                if (v->is_constant() && v->sort()->is_numeric_sort()) {
                    mv = helix::mcsat::McsatValue::from_rational(v->as_const()->rational());
                } else if (!helix::mcsat::root_obj_to_mcsat_value(v, mv)) {
                    ok = false;
                    return nullptr;
                }
                mvs.push_back(std::move(mv));
            }
            auto finish_arith = [&](const helix::mcsat::McsatValue& val, Sort* s) -> Term* {
                Term* res = helix::mcsat::mcsat_value_to_helix_term(th, val, s);
                return (res && res->is_constant()) ? ModelBuilder::normalize_constant(th, res) : res;
            };
            if (name == smtlib::PLUS) {
                helix::mcsat::McsatValue acc = mvs[0];
                lp_value_t tmp;
                lp_value_construct_none(&tmp);
                for (size_t i = 1; i < mvs.size(); ++i) {
                    lp_value_add(&tmp, &acc.lp_value(), &mvs[i].lp_value());
                    helix::mcsat::normalize_lp_value(tmp);
                    lp_value_swap(&acc.lp_value(), &tmp);
                }
                lp_value_destruct(&tmp);
                return finish_arith(acc, app->sort());
            }
            if (name == smtlib::MINUS) {
                helix::mcsat::McsatValue acc = mvs[0];
                lp_value_t tmp;
                lp_value_construct_none(&tmp);
                if (mvs.size() == 1) {
                    lp_value_neg(&tmp, &acc.lp_value());
                    helix::mcsat::normalize_lp_value(tmp);
                    lp_value_swap(&acc.lp_value(), &tmp);
                } else {
                    for (size_t i = 1; i < mvs.size(); ++i) {
                        lp_value_sub(&tmp, &acc.lp_value(), &mvs[i].lp_value());
                        helix::mcsat::normalize_lp_value(tmp);
                        lp_value_swap(&acc.lp_value(), &tmp);
                    }
                }
                lp_value_destruct(&tmp);
                return finish_arith(acc, app->sort());
            }
            if (name == smtlib::MUL) {
                helix::mcsat::McsatValue acc = mvs[0];
                lp_value_t tmp;
                lp_value_construct_none(&tmp);
                for (size_t i = 1; i < mvs.size(); ++i) {
                    lp_value_mul(&tmp, &acc.lp_value(), &mvs[i].lp_value());
                    helix::mcsat::normalize_lp_value(tmp);
                    lp_value_swap(&acc.lp_value(), &tmp);
                }
                lp_value_destruct(&tmp);
                return finish_arith(acc, app->sort());
            }
            if (name == smtlib::DIVIDE) {
                helix::mcsat::McsatValue acc = mvs[0];
                lp_value_t tmp;
                lp_value_construct_none(&tmp);
                for (size_t i = 1; i < mvs.size(); ++i) {
                    if (lp_value_sgn(&mvs[i].lp_value()) == 0) {
                        lp_value_destruct(&tmp);
                        if (acc.is_rational()) {
                            Rational ar = acc.to_rational();
                            for (const auto& e : mr.div_zero_interps) {
                                if (e.op == smtlib::DIVIDE && e.dividend == ar && e.value) return e.value;
                            }
                        }
                        ok = completion;
                        return completion ? th.constant(Rational::zero(), app->sort()) : nullptr;
                    }
                    lp_value_div(&tmp, &acc.lp_value(), &mvs[i].lp_value());
                    helix::mcsat::normalize_lp_value(tmp);
                    lp_value_swap(&acc.lp_value(), &tmp);
                }
                lp_value_destruct(&tmp);
                return finish_arith(acc, app->sort());
            }
            if (name == smtlib::ABS && mvs.size() == 1) {
                helix::mcsat::McsatValue acc = mvs[0];
                if (lp_value_sgn(&acc.lp_value()) < 0) {
                    lp_value_t tmp;
                    lp_value_construct_none(&tmp);
                    lp_value_neg(&tmp, &acc.lp_value());
                    helix::mcsat::normalize_lp_value(tmp);
                    lp_value_swap(&acc.lp_value(), &tmp);
                    lp_value_destruct(&tmp);
                }
                return finish_arith(acc, app->sort());
            }
            if (name == smtlib::TO_REAL && mvs.size() == 1) {
                return finish_arith(mvs[0], th.real_sort());
            }
            if (name == smtlib::TO_INT && mvs.size() == 1) {
                return th.numeral(mvs[0].to_bigint(), th.int_sort());
            }
            if (name == smtlib::IS_INT && mvs.size() == 1) {
                return mvs[0].is_integer() ? th.true_term() : th.false_term();
            }
            if (name == smtlib::LEQ || name == smtlib::LT ||
                name == smtlib::GEQ || name == smtlib::GT) {
                for (size_t i = 0; i + 1 < mvs.size(); ++i) {
                    const int c = lp_value_cmp(&mvs[i].lp_value(), &mvs[i + 1].lp_value());
                    const bool pass = (name == smtlib::LEQ) ? (c <= 0)
                                    : (name == smtlib::LT)  ? (c < 0)
                                    : (name == smtlib::GEQ) ? (c >= 0)
                                                            : (c > 0);
                    if (!pass) return th.false_term();
                }
                return th.true_term();
            }
            ok = false;
            return nullptr;
        }
#else
        (void)any_root_obj;
#endif
        if (name == smtlib::PLUS) {
            Rational s = Rational::zero();
            for (Term* v : vs) s = s.add(v->as_const()->rational());
            return ModelBuilder::normalize_constant(th, th.constant(s, app->sort()));
        }
        if (name == smtlib::MINUS) {
            if (vs.size() == 1) return ModelBuilder::normalize_constant(th, th.constant(vs[0]->as_const()->rational().negate(), app->sort()));
            Rational acc = vs[0]->as_const()->rational();
            for (size_t i = 1; i < vs.size(); ++i) acc = acc.sub(vs[i]->as_const()->rational());
            return ModelBuilder::normalize_constant(th, th.constant(acc, app->sort()));
        }
        if (name == smtlib::MUL) {
            Rational p = Rational::one();
            for (Term* v : vs) p = p.mul(v->as_const()->rational());
            return ModelBuilder::normalize_constant(th, th.constant(p, app->sort()));
        }
        if (name == smtlib::DIVIDE) {
            Rational acc = vs[0]->as_const()->rational();
            for (size_t i = 1; i < vs.size(); ++i) {
                Rational d = vs[i]->as_const()->rational();
                if (d.is_zero()) {
                    for (const auto& e : mr.div_zero_interps) {
                        if (e.op == smtlib::DIVIDE && e.dividend == acc && e.value) return e.value;
                    }
                    ok = completion;
                    return completion ? th.constant(Rational::zero(), app->sort()) : nullptr;
                }
                acc = acc.div(d);
            }
            return ModelBuilder::normalize_constant(th, th.constant(acc, app->sort()));
        }
        if (name == smtlib::DIV) {
            BigInt acc = vs[0]->as_const()->rational().numerator();
            for (size_t i = 1; i < vs.size(); ++i) {
                BigInt d = vs[i]->as_const()->rational().numerator();
                if (d.is_zero()) {
                    Rational ar = Rational::value_of(acc, BigInt(1));
                    for (const auto& e : mr.div_zero_interps) {
                        if (e.op == smtlib::DIV && e.dividend == ar && e.value) return e.value;
                    }
                    ok = completion;
                    return completion ? th.numeral(0, th.int_sort()) : nullptr;
                }
                acc = BigInt::smt_div(acc, d);
            }
            return th.numeral(acc, th.int_sort());
        }
        if (name == smtlib::MOD && vs.size() == 2) {
            BigInt a = vs[0]->as_const()->rational().numerator();
            BigInt b = vs[1]->as_const()->rational().numerator();
            if (b.is_zero()) {
                Rational ar = Rational::value_of(a, BigInt(1));
                for (const auto& e : mr.div_zero_interps) {
                    if (e.op == smtlib::MOD && e.dividend == ar && e.value) return e.value;
                }
                ok = completion;
                return completion ? th.numeral(0, th.int_sort()) : nullptr;
            }
            return th.numeral(BigInt::smt_mod(a, b), th.int_sort());
        }
        if (name == smtlib::ABS && vs.size() == 1) return ModelBuilder::normalize_constant(th, th.constant(vs[0]->as_const()->rational().abs(), app->sort()));
        if (name == smtlib::TO_REAL && vs.size() == 1) return th.constant(vs[0]->as_const()->rational(), th.real_sort());
        if (name == smtlib::TO_INT && vs.size() == 1) return th.numeral(vs[0]->as_const()->rational().floor().numerator(), th.int_sort());
        if (name == smtlib::IS_INT && vs.size() == 1) return vs[0]->as_const()->rational().is_integral() ? th.true_term() : th.false_term();
        if (name == smtlib::DIVISIBLE && !fn->indices().empty() && vs.size() == 1) {
            BigInt k(fn->indices()[0]);
            BigInt a = vs[0]->as_const()->rational().numerator();
            if (k.is_zero()) return a.is_zero() ? th.true_term() : th.false_term();
            return BigInt::smt_mod(a, k).is_zero() ? th.true_term() : th.false_term();
        }
        for (size_t i = 0; i + 1 < vs.size(); ++i) {
            int c = vs[i]->as_const()->rational().compare_to(vs[i + 1]->as_const()->rational());
            bool pass = (name == smtlib::LEQ) ? (c <= 0) : (name == smtlib::LT) ? (c < 0) :
                        (name == smtlib::GEQ) ? (c >= 0) : (c > 0);
            if (!pass) return th.false_term();
        }
        return th.true_term();
    }
    if (name == smtlib::SELECT && ps.size() == 2) {
        Term* arr = eval_snapshot(th, mr, ps[0], completion, ok);
        if (!ok) return nullptr;
        Term* idx = eval_snapshot(th, mr, ps[1], completion, ok);
        if (!ok) return nullptr;
        while (arr && arr->is_application()) {
            auto* aa = arr->as_app();
            if (aa->function()->name() == smtlib::STORE && aa->num_params() == 3) {
                if (snapshot_values_equal(aa->param(1), idx)) return aa->param(2);
                arr = aa->param(0);
            } else if (aa->function()->name() == smtlib::CONST_SYM && aa->num_params() == 1) {
                return aa->param(0);
            } else {
                break;
            }
        }
        return completion ? default_val_for_sort(th, app->sort()) : (ok = false, nullptr);
    }
    if (name == smtlib::STORE && ps.size() == 3) {
        Term* base = eval_snapshot(th, mr, ps[0], completion, ok);
        Term* idx = eval_snapshot(th, mr, ps[1], completion, ok);
        Term* val = eval_snapshot(th, mr, ps[2], completion, ok);
        if (!ok) return nullptr;
        std::vector<std::pair<Term*, Term*>> entries;
        entries.emplace_back(idx, val);
        Term* cur = base;
        while (cur->is_application() && cur->as_app()->function()->name() == smtlib::STORE) {
            auto* sa = cur->as_app();
            bool seen = false;
            for (const auto& [k, _] : entries) if (snapshot_values_equal(k, sa->param(1))) { seen = true; break; }
            if (!seen) entries.emplace_back(sa->param(1), sa->param(2));
            cur = sa->param(0);
        }
        Term* bdef = (cur->is_application() && cur->as_app()->function()->name() == smtlib::CONST_SYM)
            ? cur->as_app()->param(0) : nullptr;
        std::vector<std::pair<Term*, Term*>> filt;
        for (auto& [k, v] : entries) if (!bdef || !snapshot_values_equal(v, bdef)) filt.emplace_back(k, v);
        std::sort(filt.begin(), filt.end(), [](const auto& a, const auto& b) {
            return a.first->to_string() < b.first->to_string();
        });
        Term* res = cur;
        for (auto& [k, v] : filt) res = th.term(fn, res, k, v);
        return res;
    }
    if (name == smtlib::CONST_SYM && app->sort()->is_array_sort() && ps.size() == 1) {
        Term* v = eval_snapshot(th, mr, ps[0], completion, ok);
        return ok ? th.term(fn, v) : nullptr;
    }
    if (fn->is_constructor()) {
        std::vector<Term*> av;
        for (Term* p : ps) {
            Term* v = eval_snapshot(th, mr, p, completion, ok);
            if (!ok) return nullptr;
            av.push_back(v);
        }
        return th.term(fn, av);
    }
    if (fn->is_selector() && ps.size() == 1) {
        Term* dv = eval_snapshot(th, mr, ps[0], completion, ok);
        if (!ok) return nullptr;
        if (dv->is_application() && dv->as_app()->function()->is_constructor()) {
            SortSymbol* dsym = dv->sort()->real_sort()->symbol();
            for (const auto& dc : dsym->dt_constructors()) {
                if (dc.name != dv->as_app()->function()->name()) continue;
                for (size_t k = 0; k < dc.selectors.size(); ++k) {
                    if (dc.selectors[k] == name) return dv->as_app()->param(k);
                }
            }
        }
        return completion ? default_val_for_sort(th, app->sort()) : (ok = false, nullptr);
    }
    if (fn->is_tester() && !fn->indices().empty() && ps.size() == 1) {
        Term* dv = eval_snapshot(th, mr, ps[0], completion, ok);
        if (!ok) return nullptr;
        if (dv->is_application() && dv->as_app()->function()->is_constructor()) {
            return dv->as_app()->function()->name() == fn->indices()[0] ? th.true_term() : th.false_term();
        }
        return th.false_term();
    }
    // Full BitVec ops, comparisons, overflow predicates, and BV<->Int conversions (shared with ModelBuilder)
    if (Term* bv_res = ModelBuilder::eval_bv_app(th, app, [&](Term* p) -> Term* {
            bool cok = true;
            Term* r = eval_snapshot(th, mr, p, completion, cok);
            if (!cok) ok = false;
            return r;
        })) {
        return ok ? bv_res : nullptr;
    }
    // FiniteField operations (shared with ModelBuilder)
    if (Term* ff_res = ModelBuilder::eval_ff_app(th, app, [&](Term* p) -> Term* {
            bool cok = true;
            Term* r = eval_snapshot(th, mr, p, completion, cok);
            if (!cok) ok = false;
            return r;
        })) {
        return ok ? ff_res : nullptr;
    }
    // Full FloatingPoint ops, comparisons, predicates, and conversions (shared with ModelBuilder)
    if (Term* fp_res = ModelBuilder::eval_fp_app(th, app, [&](Term* p) -> Term* {
            bool cok = true;
            Term* r = eval_snapshot(th, mr, p, completion, cok);
            if (!cok) ok = false;
            return r;
        }, completion, &mr.fp_partial_interps)) {
        return ok ? fp_res : nullptr;
    }
    if (fn->is_uninterpreted()) {
        if (fn->num_params() == 0) {
            if (auto it = mr.const_interp_map.find(fn); it != mr.const_interp_map.end()) {
                return ModelBuilder::normalize_constant(th, it->second);
            }
            if (completion) return default_val_for_sort(th, fn->return_sort());
            ok = false;
            return nullptr;
        }
        std::vector<Term*> av;
        av.reserve(ps.size());
        for (Term* p : ps) {
            Term* v = eval_snapshot(th, mr, p, completion, ok);
            if (!ok) return nullptr;
            av.push_back(v);
        }
        if (auto it = mr.func_interp_map.find(fn); it != mr.func_interp_map.end() && it->second) {
            func_interp_ref* fi = it->second;
            for (func_entry_ref* e : fi->entries) {
                if (!e || e->args.size() != av.size()) continue;
                bool match = true;
                for (size_t k = 0; k < av.size(); ++k) {
                    if (!snapshot_values_equal(e->args[k], av[k])) { match = false; break; }
                }
                if (match) return ModelBuilder::normalize_constant(th, e->value);
            }
            if (fi->else_val) return ModelBuilder::normalize_constant(th, fi->else_val);
        }
        if (completion) return default_val_for_sort(th, fn->return_sort());
        ok = false;
        return nullptr;
    }
    ok = false;
    return nullptr;
}

bool term_contains_quantifier(Term* root) {
    if (!root) return false;
    std::unordered_set<Term*> seen;
    std::vector<Term*> stk{root};
    while (!stk.empty()) {
        Term* t = stk.back();
        stk.pop_back();
        if (!t || !seen.insert(t).second) continue;
        switch (t->kind()) {
            case TermKind::Quantified:
                return true;
            case TermKind::Application:
                for (Term* p : t->as_app()->parameters()) stk.push_back(p);
                break;
            case TermKind::Let:
                for (Term* v : t->as_let()->values()) stk.push_back(v);
                stk.push_back(t->as_let()->subterm());
                break;
            case TermKind::Lambda:
                stk.push_back(t->as_lambda()->subterm());
                break;
            case TermKind::Annotated:
                stk.push_back(t->as_annot()->subterm());
                break;
            case TermKind::Match:
                stk.push_back(t->as_match()->data_term());
                for (const auto& mc : t->as_match()->cases()) stk.push_back(mc.body);
                break;
            case TermKind::Constant:
            case TermKind::Variable:
                break;
        }
    }
    return false;
}

Term* eval_with_quantifiers_rec(Theory& th, const model_ref& mr, Term* t, bool completion,
                                std::unordered_map<Term*, Term*>& memo, unsigned depth) {
    if (!t) return nullptr;
    if (auto it = memo.find(t); it != memo.end()) return it->second;
    if (depth >= 2048) return t;
    auto save = [&](Term* r) -> Term* {
        memo[t] = r;
        return r;
    };
    if (t->is_variable()) return save(t);
    if (t->is_constant()) return save(ModelBuilder::normalize_constant(th, t));
#ifdef HELIX_HAS_LIBPOLY
    if (helix::mcsat::is_root_obj_term(t)) return save(t);
#endif
    if (t->is_annotated()) {
        return save(eval_with_quantifiers_rec(th, mr, t->as_annot()->subterm(), completion, memo, depth + 1));
    }
    if (t->is_let()) {
        return save(eval_with_quantifiers_rec(th, mr, formula_unlet(t), completion, memo, depth + 1));
    }
    // Ground quantifier-free subterms can be evaluated directly via eval_snapshot.
    if (t->free_vars().empty() && !term_contains_quantifier(t)) {
        bool ok = true;
        Term* ev = eval_snapshot(th, mr, t, completion, ok);
        if (ok && ev) return save(ev);
        return save(t);
    }
    if (t->is_quantified()) {
        auto* q = t->as_quant();
        Term* eb = eval_with_quantifiers_rec(th, mr, q->subformula(), completion, memo, depth + 1);
        if (!eb) return save(t);
        if (eb == th.true_term() || eb == th.false_term()) return save(eb);
        auto fvs = eb->free_vars();
        std::unordered_set<TermVariable*> fvset(fvs.begin(), fvs.end());
        std::vector<TermVariable*> used;
        for (TermVariable* v : q->variables()) {
            if (fvset.count(v)) used.push_back(v);
        }
        if (used.empty()) return save(eb);
        return save(q->is_forall() ? th.forall(used, eb) : th.exists(used, eb));
    }
    if (!t->is_application()) return save(t);

    auto* app = t->as_app();
    FunctionSymbol* fn = app->function();
    std::string_view name = fn->name();
    auto ps = app->parameters();

    if (fn->is_intern() && !fn->is_uninterpreted_internal()) {
        if (name == smtlib::NOT && ps.size() == 1) {
            Term* v = eval_with_quantifiers_rec(th, mr, ps[0], completion, memo, depth + 1);
            if (v == th.true_term()) return save(th.false_term());
            if (v == th.false_term()) return save(th.true_term());
            return save(th.term(fn, v));
        }
        if (name == smtlib::AND) {
            std::vector<Term*> rem;
            for (Term* p : ps) {
                Term* v = eval_with_quantifiers_rec(th, mr, p, completion, memo, depth + 1);
                if (v == th.false_term()) return save(th.false_term());
                if (v != th.true_term()) rem.push_back(v);
            }
            if (rem.empty()) return save(th.true_term());
            if (rem.size() == 1) return save(rem[0]);
            return save(th.term(fn, rem));
        }
        if (name == smtlib::OR) {
            std::vector<Term*> rem;
            for (Term* p : ps) {
                Term* v = eval_with_quantifiers_rec(th, mr, p, completion, memo, depth + 1);
                if (v == th.true_term()) return save(th.true_term());
                if (v != th.false_term()) rem.push_back(v);
            }
            if (rem.empty()) return save(th.false_term());
            if (rem.size() == 1) return save(rem[0]);
            return save(th.term(fn, rem));
        }
        if (name == smtlib::IMPLIES && ps.size() >= 2) {
            std::vector<Term*> rem;
            for (size_t i = 0; i + 1 < ps.size(); ++i) {
                Term* v = eval_with_quantifiers_rec(th, mr, ps[i], completion, memo, depth + 1);
                if (v == th.false_term()) return save(th.true_term());
                if (v != th.true_term()) rem.push_back(v);
            }
            Term* cons = eval_with_quantifiers_rec(th, mr, ps.back(), completion, memo, depth + 1);
            if (cons == th.true_term()) return save(th.true_term());
            if (rem.empty()) return save(cons);
            rem.push_back(cons);
            return save(th.term(fn, rem));
        }
        if (name == smtlib::ITE && ps.size() == 3) {
            Term* vc = eval_with_quantifiers_rec(th, mr, ps[0], completion, memo, depth + 1);
            if (vc == th.true_term()) return save(eval_with_quantifiers_rec(th, mr, ps[1], completion, memo, depth + 1));
            if (vc == th.false_term()) return save(eval_with_quantifiers_rec(th, mr, ps[2], completion, memo, depth + 1));
            Term* va = eval_with_quantifiers_rec(th, mr, ps[1], completion, memo, depth + 1);
            Term* vb = eval_with_quantifiers_rec(th, mr, ps[2], completion, memo, depth + 1);
            if (va == vb) return save(va);
            return save(th.term(fn, vc, va, vb));
        }
        if (name == smtlib::XOR) {
            bool parity = false;
            std::vector<Term*> rem;
            for (Term* p : ps) {
                Term* v = eval_with_quantifiers_rec(th, mr, p, completion, memo, depth + 1);
                if (v == th.true_term()) parity = !parity;
                else if (v != th.false_term()) rem.push_back(v);
            }
            if (rem.empty()) return save(parity ? th.true_term() : th.false_term());
            Term* acc = rem.size() == 1 ? rem[0] : th.term(fn, rem);
            return save(parity ? th.mk_not(acc) : acc);
        }
    }

    std::vector<Term*> av;
    av.reserve(ps.size());
    bool any_sym = false;
    for (Term* p : ps) {
        Term* v = eval_with_quantifiers_rec(th, mr, p, completion, memo, depth + 1);
        av.push_back(v);
        if (!v || !v->free_vars().empty() || term_contains_quantifier(v)) any_sym = true;
    }
    if (fn->is_intern() && !fn->is_uninterpreted_internal()) {
        if (name == smtlib::EQUALS && av.size() >= 2) {
            bool all_same = true;
            for (size_t i = 1; i < av.size(); ++i) {
                if (av[i] != av[0]) { all_same = false; break; }
            }
            if (all_same) return save(th.true_term());
        }
        if (name == smtlib::DISTINCT && av.size() >= 2) {
            for (size_t i = 0; i < av.size(); ++i) {
                for (size_t j = i + 1; j < av.size(); ++j) {
                    if (av[i] == av[j]) return save(th.false_term());
                }
            }
        }
    }
    Term* rebuilt = av.empty() ? t : th.term(fn, av);
    if (!any_sym && rebuilt->free_vars().empty() && !term_contains_quantifier(rebuilt)) {
        bool ok = true;
        Term* ev = eval_snapshot(th, mr, rebuilt, completion, ok);
        if (ok && ev) return save(ev);
    }
    return save(rebuilt);
}

Term* eval_with_quantifiers(Theory& th, const model_ref& mr, Term* t, bool completion) {
    std::unordered_map<Term*, Term*> memo;
    return eval_with_quantifiers_rec(th, mr, t, completion, memo, 0);
}

} // namespace

} // namespace helix::api

namespace {

std::string format_model_snapshot(context& ctx, const model_ref& mr) {
    std::ostringstream os;
    os << "(";
    bool first = true;
    for (const auto& [fn, val] : mr.const_interps) {
        if (!first) os << "\n ";
        first = false;
        os << "(define-fun " << print_term::quote_identifier(fn->name()) << " () "
           << fn->return_sort()->to_string() << "\n  "
           << ctx.format_term(ModelBuilder::normalize_constant(ctx.theory(), val)) << ")";
    }
    for (const auto& [fn, fi] : mr.func_interps) {
        if (!fi) continue;
        if (!first) os << "\n ";
        first = false;
        os << "(define-fun " << print_term::quote_identifier(fn->name()) << " (";
        std::vector<std::string> pnames;
        for (uint32_t i = 0; i < fn->num_params(); ++i) {
            if (i > 0) os << " ";
            std::string pn = "x" + std::to_string(i);
            pnames.push_back(pn);
            os << "(" << pn << " " << fn->param_sorts()[i]->to_string() << ")";
        }
        os << ") " << fn->return_sort()->to_string() << "\n  ";
        for (auto rit = fi->entries.rbegin(); rit != fi->entries.rend(); ++rit) {
            func_entry_ref* e = *rit;
            os << "(ite (and";
            for (uint32_t i = 0; i < fn->num_params() && i < e->args.size(); ++i) {
                os << " (= " << pnames[i] << " "
                   << ctx.format_term(ModelBuilder::normalize_constant(ctx.theory(), e->args[i])) << ")";
            }
            os << ") " << ctx.format_term(ModelBuilder::normalize_constant(ctx.theory(), e->value)) << " ";
        }
        Term* ev = fi->else_val ? fi->else_val : default_val_for_sort(ctx.theory(), fn->return_sort());
        os << ctx.format_term(ModelBuilder::normalize_constant(ctx.theory(), ev));
        for (size_t i = 0; i < fi->entries.size(); ++i) os << ")";
        os << ")";
    }
    os << ")";
    return os.str();
}

} // namespace

extern "C" {

// =========================================================================
// Model, Function Interpretations & Function Entries
// =========================================================================

Helix_model HELIX_API Helix_mk_model(Helix_context c) {
    HELIX_RESET_ERR_RET(c, nullptr);
    HELIX_API_TRY
        auto* ctx = to_ctx(c);
        auto* mr = new model_ref(*ctx);
        *mr->mutated = true;
        return of_model(mr);
    HELIX_API_CATCH(c, nullptr)
}

void HELIX_API Helix_model_inc_ref(Helix_context, Helix_model m) {
    if (m) to_model(m)->inc_ref();
}

void HELIX_API Helix_model_dec_ref(Helix_context, Helix_model m) {
    if (m) to_model(m)->dec_ref();
}

Helix_model HELIX_API Helix_model_translate(Helix_context c, Helix_model m, Helix_context dst) {
    HELIX_RESET_ERR_RET(dst, nullptr);
    if (!c || !m) {
        to_ctx(dst)->set_error(HELIX_INVALID_ARG, "null context or model");
        return nullptr;
    }
    HELIX_API_TRY
        auto* src_ctx = to_ctx(c);
        auto* dst_ctx = to_ctx(dst);
        auto* src_mr = to_model(m);
        translator tr(src_ctx->theory(), dst_ctx->theory());
        src_ctx->copy_rec_defs_to(*dst_ctx, tr);
        auto* dst_mr = new model_ref(*dst_ctx);
        *dst_mr->mutated = true;
        for (const auto& [fn, val] : src_mr->const_interps) {
            FunctionSymbol* df = tr.translate_fun(fn);
            Term* dv = tr.translate_term(val);
            dst_mr->const_interps.emplace_back(df, dv);
            dst_mr->const_interp_map[df] = dv;
        }
        for (const auto& [fn, fi] : src_mr->func_interps) {
            if (!fi) continue;
            FunctionSymbol* df = tr.translate_fun(fn);
            auto* dfi = new func_interp_ref(*dst_ctx);
            dfi->owner_mutated = dst_mr->mutated;
            dfi->fun = df;
            dfi->else_val = fi->else_val ? tr.translate_term(fi->else_val) : nullptr;
            for (func_entry_ref* e : fi->entries) {
                if (!e) continue;
                auto* dfe = new func_entry_ref(*dst_ctx);
                dfe->args.reserve(e->args.size());
                for (Term* a : e->args) dfe->args.push_back(tr.translate_term(a));
                dfe->value = tr.translate_term(e->value);
                if (dst_ctx->user_ref_count()) dfe->inc_ref();
                dfi->entries.push_back(dfe);
            }
            if (dst_ctx->user_ref_count()) dfi->inc_ref();
            dst_mr->func_interps.emplace_back(df, dfi);
            dst_mr->func_interp_map[df] = dfi;
        }
        for (const auto& [s, u] : src_mr->sort_universes) {
            Sort* ds = tr.translate_sort(s);
            std::vector<Term*> du;
            du.reserve(u.size());
            for (Term* t : u) du.push_back(tr.translate_term(t));
            dst_mr->sort_universe_map[ds] = du;
            dst_mr->sort_universes.emplace_back(ds, std::move(du));
        }
        dst_mr->div_zero_interps.reserve(src_mr->div_zero_interps.size());
        for (const auto& e : src_mr->div_zero_interps) {
            if (e.value) dst_mr->div_zero_interps.push_back({e.op, e.dividend, tr.translate_term(e.value)});
        }
        dst_mr->fp_partial_interps = src_mr->fp_partial_interps;
        for (const auto& [sdecl, sm] : src_mr->specrel_models) {
            specrels::SpecialRelationsTheory::RelModelData dm = sm;
            dm.decl = tr.translate_fun(sdecl);
            dm.tc_base = sm.tc_base ? tr.translate_fun(sm.tc_base) : nullptr;
            for (Term*& v : dm.values) v = tr.translate_term(v);
            dst_mr->specrel_models[dm.decl] = std::move(dm);
        }
        return of_model(dst_mr);
    HELIX_API_CATCH(dst, nullptr)
}

bool HELIX_API Helix_model_eval(Helix_context c, Helix_model m, Helix_ast t,
                                bool model_completion, Helix_ast* v) {
    HELIX_RESET_ERR_RET(c, false);
    if (!m || !v) { to_ctx(c)->set_error(HELIX_INVALID_ARG, "null model or output pointer"); return false; }
    HELIX_API_TRY
        auto* ctx = to_ctx(c);
        auto* mr = to_model(m);
        Term* term = get_term(c, t);
        if (!term) return false;
        if (term_contains_quantifier(term)) {
            Term* ev = eval_with_quantifiers(ctx->theory(), *mr, beta_reduce_selects(ctx->theory(), term), model_completion);
            if (ev) {
                *v = of_ast_ref(ctx->wrap_term(ev));
                return true;
            }
            return false;
        }
        if (!*mr->mutated && mr->src_solver && mr->epoch == mr->src_solver->model_epoch &&
            !term_uses_rec_fun(ctx, term)) {
            Term* st = ctx_to_solver_term(ctx, mr->src_solver, term);
            Term* query[1] = {st};
            auto res = mr->src_solver->solver->get_value(query);
            if (res.empty() || !res[0].value) return false;
            *v = of_ast_ref(ctx->wrap_term(solver_to_ctx_term(ctx, mr->src_solver, res[0].value)));
            return true;
        }
        bool ok = true;
        Term* ev = eval_snapshot(ctx->theory(), *mr, beta_reduce_selects(ctx->theory(), term), model_completion, ok);
        if (ok && ev) {
            *v = of_ast_ref(ctx->wrap_term(ev));
            return true;
        }
        if (!model_completion && !ok) return false;
        ctx->set_error(HELIX_INVALID_USAGE, "model is stale or cannot evaluate expression");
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

Helix_func_interp HELIX_API Helix_model_get_func_interp(Helix_context c, Helix_model m,
                                                        Helix_func_decl f) {
    HELIX_RESET_ERR_RET(c, nullptr);
    if (!m) { to_ctx(c)->set_error(HELIX_INVALID_ARG, "null model"); return nullptr; }
    FunctionSymbol* fn = get_fun(c, f);
    if (!fn) return nullptr;
    auto it = to_model(m)->func_interp_map.find(fn);
    if (it == to_model(m)->func_interp_map.end()) return nullptr;
    return of_fi(it->second);
}

bool HELIX_API Helix_model_has_interp(Helix_context c, Helix_model m, Helix_func_decl a) {
    HELIX_RESET_ERR_RET(c, false);
    if (!m) return false;
    FunctionSymbol* f = get_fun(c, a);
    if (!f) return false;
    auto* mr = to_model(m);
    return mr->const_interp_map.count(f) != 0 || mr->func_interp_map.count(f) != 0;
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

unsigned HELIX_API Helix_model_get_num_funcs(Helix_context c, Helix_model m) {
    HELIX_RESET_ERR_RET(c, 0);
    return m ? static_cast<unsigned>(to_model(m)->func_interps.size()) : 0;
}

Helix_func_decl HELIX_API Helix_model_get_func_decl(Helix_context c, Helix_model m, unsigned i) {
    HELIX_RESET_ERR_RET(c, nullptr);
    if (!m || i >= to_model(m)->func_interps.size()) {
        to_ctx(c)->set_error(HELIX_IOB, "model func index out of bounds");
        return nullptr;
    }
    HELIX_API_TRY
        return of_fun_ref(to_ctx(c)->wrap_fun(to_model(m)->func_interps[i].first));
    HELIX_API_CATCH(c, nullptr)
}

void HELIX_API Helix_model_add_const_interp(Helix_context c, Helix_model m,
                                            Helix_func_decl f, Helix_ast a) {
    HELIX_RESET_ERR(c);
    if (!m) { to_ctx(c)->set_error(HELIX_INVALID_ARG, "null model"); return; }
    HELIX_API_TRY
        FunctionSymbol* fn = get_fun(c, f);
        Term* val = get_term(c, a);
        if (!fn || !val) return;
        if (fn->num_params() != 0) {
            to_ctx(c)->set_error(HELIX_INVALID_ARG, "add_const_interp requires 0-arity func_decl");
            return;
        }
        if (!val->sort()->real_sort()->equals_sort(fn->return_sort()->real_sort())) {
            to_ctx(c)->set_error(HELIX_SORT_ERROR, "value sort does not match constant sort");
            return;
        }
        auto* mr = to_model(m);
        *mr->mutated = true;
        auto it = mr->const_interp_map.find(fn);
        if (it != mr->const_interp_map.end()) {
            it->second = val;
            for (auto& [k, v] : mr->const_interps) {
                if (k == fn) { v = val; break; }
            }
        } else {
            mr->const_interps.emplace_back(fn, val);
            mr->const_interp_map.emplace(fn, val);
        }
    HELIX_API_CATCH_VOID(c)
}

Helix_func_interp HELIX_API Helix_model_add_func_interp(Helix_context c, Helix_model m,
                                                        Helix_func_decl f, Helix_ast default_value) {
    HELIX_RESET_ERR_RET(c, nullptr);
    if (!m) { to_ctx(c)->set_error(HELIX_INVALID_ARG, "null model"); return nullptr; }
    HELIX_API_TRY
        auto* ctx = to_ctx(c);
        FunctionSymbol* fn = get_fun(c, f);
        Term* def = get_term(c, default_value);
        if (!fn || !def) return nullptr;
        if (fn->num_params() == 0) {
            ctx->set_error(HELIX_INVALID_ARG, "add_func_interp requires arity >= 1 func_decl");
            return nullptr;
        }
        if (!def->sort()->real_sort()->equals_sort(fn->return_sort()->real_sort())) {
            ctx->set_error(HELIX_SORT_ERROR, "default value sort does not match function return sort");
            return nullptr;
        }
        auto* mr = to_model(m);
        auto* fi = new func_interp_ref(*ctx);
        fi->owner_mutated = mr->mutated;
        fi->fun = fn;
        fi->else_val = def;
        if (ctx->user_ref_count()) fi->inc_ref();
        *mr->mutated = true;
        auto it = mr->func_interp_map.find(fn);
        if (it != mr->func_interp_map.end()) {
            func_interp_ref* old = it->second;
            it->second = fi;
            for (auto& [k, v] : mr->func_interps) {
                if (k == fn) { v = fi; break; }
            }
            if (old && ctx->user_ref_count()) old->dec_ref();
        } else {
            mr->func_interps.emplace_back(fn, fi);
            mr->func_interp_map.emplace(fn, fi);
        }
        return of_fi(fi);
    HELIX_API_CATCH(c, nullptr)
}

unsigned HELIX_API Helix_model_get_num_sorts(Helix_context c, Helix_model m) {
    HELIX_RESET_ERR_RET(c, 0);
    return m ? static_cast<unsigned>(to_model(m)->sort_universes.size()) : 0;
}

Helix_sort HELIX_API Helix_model_get_sort(Helix_context c, Helix_model m, unsigned i) {
    HELIX_RESET_ERR_RET(c, nullptr);
    if (!m || i >= to_model(m)->sort_universes.size()) {
        to_ctx(c)->set_error(HELIX_IOB, "model sort index out of bounds");
        return nullptr;
    }
    HELIX_API_TRY
        return of_sort_ref(to_ctx(c)->wrap_sort(to_model(m)->sort_universes[i].first));
    HELIX_API_CATCH(c, nullptr)
}

Helix_ast_vector HELIX_API Helix_model_get_sort_universe(Helix_context c, Helix_model m, Helix_sort s) {
    HELIX_RESET_ERR_RET(c, nullptr);
    if (!m) { to_ctx(c)->set_error(HELIX_INVALID_ARG, "null model"); return nullptr; }
    HELIX_API_TRY
        auto* ctx = to_ctx(c);
        Sort* sr = get_sort(c, s);
        if (!sr) return nullptr;
        auto it = to_model(m)->sort_universe_map.find(sr->real_sort());
        if (it == to_model(m)->sort_universe_map.end()) {
            return of_ast_vec(new ast_vector_ref(*ctx));
        }
        return of_ast_vec(wrap_term_vec(ctx, it->second));
    HELIX_API_CATCH(c, nullptr)
}

Helix_ast HELIX_API Helix_qe_model_project(Helix_context c, Helix_model m,
                                           unsigned num_bounds, Helix_app const bounds[],
                                           Helix_ast body) {
    HELIX_RESET_ERR_RET(c, nullptr);
    if (!m || (num_bounds > 0 && !bounds)) {
        to_ctx(c)->set_error(HELIX_INVALID_ARG, "invalid qe_model_project arguments");
        return nullptr;
    }
    HELIX_API_TRY
        auto* ctx = to_ctx(c);
        auto* mr = to_model(m);
        Term* bterm = get_term(c, body);
        if (!bterm) return nullptr;
        if (!bterm->sort()->is_bool_sort()) {
            ctx->set_error(HELIX_SORT_ERROR, "qe_model_project body must be Boolean");
            return nullptr;
        }
        std::vector<Term*> elim;
        elim.reserve(num_bounds);
        for (unsigned i = 0; i < num_bounds; ++i) {
            Term* bt = get_term(c, reinterpret_cast<Helix_ast>(bounds[i]));
            if (!bt) return nullptr;
            if (!bt->is_application() || bt->as_app()->num_params() != 0 ||
                !bt->as_app()->function()->is_uninterpreted()) {
                ctx->set_error(HELIX_INVALID_ARG, "qe_model_project bounds must be uninterpreted constants");
                return nullptr;
            }
            elim.push_back(bt);
        }
        const bool live = !*mr->mutated && mr->src_solver && mr->epoch == mr->src_solver->model_epoch;
        auto eval_fn = [&](Term* t) -> Term* {
            bool ok = true;
            Term* v = eval_snapshot(ctx->theory(), *mr, t, true, ok);
            if (ok && v) return v;
            if (live) {
                Term* st = ctx_to_solver_term(ctx, mr->src_solver, t);
                Term* query[1] = {st};
                auto res = mr->src_solver->solver->get_value(query);
                if (!res.empty() && res[0].value) {
                    return solver_to_ctx_term(ctx, mr->src_solver, res[0].value);
                }
            }
            return default_val_for_sort(ctx->theory(), t->sort());
        };
        Term* formulas[1] = {bterm};
        Term* proj = mbp::generalize_model(ctx->theory(), eval_fn, formulas, elim,
                                           mbp::GenMode::PROJ_LOCAL);
        return of_ast_ref(ctx->wrap_term(proj));
    HELIX_API_CATCH(c, nullptr)
}

Helix_ast HELIX_API Helix_model_extrapolate(Helix_context c, Helix_model m, Helix_ast fml) {
    HELIX_RESET_ERR_RET(c, nullptr);
    if (!m || !fml) {
        to_ctx(c)->set_error(HELIX_INVALID_ARG, "null model or formula in model_extrapolate");
        return nullptr;
    }
    HELIX_API_TRY
        auto* ctx = to_ctx(c);
        auto* mr = to_model(m);
        Term* fterm = get_term(c, fml);
        if (!fterm) return nullptr;
        if (!fterm->sort()->is_bool_sort()) {
            ctx->set_error(HELIX_SORT_ERROR, "model_extrapolate formula must be Boolean");
            return nullptr;
        }
        const bool live = !*mr->mutated && mr->src_solver && mr->epoch == mr->src_solver->model_epoch;
        auto eval_fn = [&](Term* t) -> Term* {
            bool ok = true;
            Term* v = eval_snapshot(ctx->theory(), *mr, t, true, ok);
            if (ok && v) return v;
            if (live) {
                Term* st = ctx_to_solver_term(ctx, mr->src_solver, t);
                Term* query[1] = {st};
                auto res = mr->src_solver->solver->get_value(query);
                if (!res.empty() && res[0].value) {
                    return solver_to_ctx_term(ctx, mr->src_solver, res[0].value);
                }
            }
            return default_val_for_sort(ctx->theory(), t->sort());
        };
        Theory& th = ctx->theory();
        Term* formulas[1] = {fterm};
        std::vector<Term*> lits;
        Term* res = nullptr;
        if (!mbp::collect_implicant_cube(th, eval_fn, formulas, lits)) {
            res = th.false_term();
        } else if (lits.empty()) {
            res = th.true_term();
        } else if (lits.size() == 1) {
            res = lits[0];
        } else {
            res = th.mk_and(lits);
        }
        return of_ast_ref(ctx->wrap_term(res));
    HELIX_API_CATCH(c, nullptr)
}

Helix_string HELIX_API Helix_model_to_string(Helix_context c, Helix_model m) {
    HELIX_RESET_ERR_RET(c, "");
    if (!m) return "";
    HELIX_API_TRY
        auto* ctx = to_ctx(c);
        auto* mr = to_model(m);
        if (*mr->mutated || mr->model_string.empty()) {
            return ctx->mk_external_string(format_model_snapshot(*ctx, *mr));
        }
        return ctx->mk_external_string(mr->model_string);
    HELIX_API_CATCH(c, "")
}

// =========================================================================
// Function Interpretations & Function Entries
// =========================================================================

void HELIX_API Helix_func_interp_inc_ref(Helix_context, Helix_func_interp f) {
    if (f) to_fi(f)->inc_ref();
}

void HELIX_API Helix_func_interp_dec_ref(Helix_context, Helix_func_interp f) {
    if (f) to_fi(f)->dec_ref();
}

unsigned HELIX_API Helix_func_interp_get_num_entries(Helix_context c, Helix_func_interp f) {
    HELIX_RESET_ERR_RET(c, 0);
    return f ? static_cast<unsigned>(to_fi(f)->entries.size()) : 0;
}

Helix_func_entry HELIX_API Helix_func_interp_get_entry(Helix_context c, Helix_func_interp f, unsigned i) {
    HELIX_RESET_ERR_RET(c, nullptr);
    if (!f || i >= to_fi(f)->entries.size()) {
        to_ctx(c)->set_error(HELIX_IOB, "func_interp entry index out of bounds");
        return nullptr;
    }
    return of_fe(to_fi(f)->entries[i]);
}

Helix_ast HELIX_API Helix_func_interp_get_else(Helix_context c, Helix_func_interp f) {
    HELIX_RESET_ERR_RET(c, nullptr);
    if (!f) { to_ctx(c)->set_error(HELIX_INVALID_ARG, "null func_interp"); return nullptr; }
    HELIX_API_TRY
        Term* ev = to_fi(f)->else_val;
        return ev ? of_ast_ref(to_ctx(c)->wrap_term(ev)) : nullptr;
    HELIX_API_CATCH(c, nullptr)
}

void HELIX_API Helix_func_interp_add_entry(Helix_context c, Helix_func_interp f,
                                           Helix_ast_vector args, Helix_ast value) {
    HELIX_RESET_ERR(c);
    if (!f || !args) { to_ctx(c)->set_error(HELIX_INVALID_ARG, "null func_interp or args"); return; }
    HELIX_API_TRY
        auto* ctx = to_ctx(c);
        auto* fi = to_fi(f);
        auto* av = to_ast_vec(args);
        Term* val = get_term(c, value);
        if (!val) return;
        if (!fi->fun || av->items.size() != fi->fun->num_params()) {
            ctx->set_error(HELIX_INVALID_ARG, "func_interp entry arity mismatch");
            return;
        }
        std::vector<Term*> arg_terms;
        arg_terms.reserve(av->items.size());
        for (size_t i = 0; i < av->items.size(); ++i) {
            Term* at = get_term(c, of_ast_ref(av->items[i]));
            if (!at) return;
            if (!at->sort()->real_sort()->equals_sort(fi->fun->param_sorts()[i]->real_sort())) {
                ctx->set_error(HELIX_SORT_ERROR, "func_interp entry argument sort mismatch");
                return;
            }
            arg_terms.push_back(ModelBuilder::normalize_constant(ctx->theory(), at));
        }
        if (!val->sort()->real_sort()->equals_sort(fi->fun->return_sort()->real_sort())) {
            ctx->set_error(HELIX_SORT_ERROR, "func_interp entry value sort mismatch");
            return;
        }
        val = ModelBuilder::normalize_constant(ctx->theory(), val);
        if (fi->owner_mutated) *fi->owner_mutated = true;
        for (func_entry_ref* e : fi->entries) {
            if (e && e->args == arg_terms) {
                e->value = val;
                return;
            }
        }
        auto* fe = new func_entry_ref(*ctx);
        fe->args = std::move(arg_terms);
        fe->value = val;
        if (ctx->user_ref_count()) fe->inc_ref();
        fi->entries.push_back(fe);
    HELIX_API_CATCH_VOID(c)
}

void HELIX_API Helix_func_interp_set_else(Helix_context c, Helix_func_interp f, Helix_ast value) {
    HELIX_RESET_ERR(c);
    if (!f) { to_ctx(c)->set_error(HELIX_INVALID_ARG, "null func_interp"); return; }
    HELIX_API_TRY
        auto* fi = to_fi(f);
        Term* val = get_term(c, value);
        if (!val) return;
        if (fi->fun && !val->sort()->real_sort()->equals_sort(fi->fun->return_sort()->real_sort())) {
            to_ctx(c)->set_error(HELIX_SORT_ERROR, "func_interp else value sort mismatch");
            return;
        }
        fi->else_val = val;
        if (fi->owner_mutated) *fi->owner_mutated = true;
    HELIX_API_CATCH_VOID(c)
}

void HELIX_API Helix_func_entry_inc_ref(Helix_context, Helix_func_entry e) {
    if (e) to_fe(e)->inc_ref();
}

void HELIX_API Helix_func_entry_dec_ref(Helix_context, Helix_func_entry e) {
    if (e) to_fe(e)->dec_ref();
}

Helix_ast HELIX_API Helix_func_entry_get_value(Helix_context c, Helix_func_entry e) {
    HELIX_RESET_ERR_RET(c, nullptr);
    if (!e) { to_ctx(c)->set_error(HELIX_INVALID_ARG, "null func_entry"); return nullptr; }
    HELIX_API_TRY
        return of_ast_ref(to_ctx(c)->wrap_term(to_fe(e)->value));
    HELIX_API_CATCH(c, nullptr)
}

unsigned HELIX_API Helix_func_entry_get_num_args(Helix_context c, Helix_func_entry e) {
    HELIX_RESET_ERR_RET(c, 0);
    return e ? static_cast<unsigned>(to_fe(e)->args.size()) : 0;
}

Helix_ast HELIX_API Helix_func_entry_get_arg(Helix_context c, Helix_func_entry e, unsigned i) {
    HELIX_RESET_ERR_RET(c, nullptr);
    if (!e || i >= to_fe(e)->args.size()) {
        to_ctx(c)->set_error(HELIX_IOB, "func_entry arg index out of bounds");
        return nullptr;
    }
    HELIX_API_TRY
        return of_ast_ref(to_ctx(c)->wrap_term(to_fe(e)->args[i]));
    HELIX_API_CATCH(c, nullptr)
}

// =========================================================================
// Statistics
// =========================================================================

void HELIX_API Helix_stats_inc_ref(Helix_context, Helix_stats s) {
    if (s) to_stats(s)->inc_ref();
}

void HELIX_API Helix_stats_dec_ref(Helix_context, Helix_stats s) {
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

// =========================================================================
// User Propagator C API
// =========================================================================

void HELIX_API Helix_solver_propagate_init(Helix_context c, Helix_solver s,
                                           void* user_ctx,
                                           Helix_push_eh push_eh,
                                           Helix_pop_eh pop_eh,
                                           Helix_fresh_eh fresh_eh) {
    HELIX_RESET_ERR(c);
    HELIX_API_TRY
        if (!s) { to_ctx(c)->set_error(HELIX_INVALID_ARG, "null solver"); return; }
        context* ctx = to_ctx(c);
        solver_ref* sr = to_solver(s);
        sync_logic_if_needed(sr);
        sr->uprop = std::make_unique<solver_ref::user_prop_bridge>();
        auto* br = sr->uprop.get();
        br->ctx = ctx;
        br->sr = sr;
        br->user_ctx = user_ctx;
        br->push_eh = push_eh;
        br->pop_eh = pop_eh;
        br->fresh_eh = fresh_eh;

        UserPropagatorTheory::PushCallback psh;
        if (push_eh) {
            psh = [push_eh](void* uctx, void* cb) { push_eh(uctx, cb); };
        }
        UserPropagatorTheory::PopCallback ppop;
        if (pop_eh) {
            ppop = [pop_eh](void* uctx, void* cb, unsigned n) { pop_eh(uctx, cb, n); };
        }
        sr->solver->init_user_propagator(user_ctx, static_cast<void*>(br),
                                         std::move(psh), std::move(ppop));
        // Register any custom user-propagator function declarations already declared on `ctx`
        if (!ctx->user_prop_funs_.empty()) {
            translator tr(ctx->theory(), sr->solver->theory());
            for (FunctionSymbol* fn : ctx->user_prop_funs_) {
                FunctionSymbol* sfn = sr->owns_solver ? tr.translate_fun(fn) : fn;
                if (sfn) sr->solver->register_user_prop_created_fun(sfn);
            }
            br->synced_funs = ctx->user_prop_funs_.size();
        }
    HELIX_API_CATCH_VOID(c)
}

} // extern "C"

namespace {
// RAII ref-count pin for AST handles passed into user-propagator callbacks so concurrent
// GC / deferred dec_ref can never reclaim an argument while a callback is executing.
struct UPropAstPin {
    context* ctx = nullptr;
    ast_ref* a = nullptr;
    ast_ref* b = nullptr;
    UPropAstPin(context* c, ast_ref* x, ast_ref* y = nullptr) : ctx(c), a(x), b(y) {
        if (ctx && ctx->user_ref_count()) {
            if (a) a->inc_ref();
            if (b) b->inc_ref();
        }
    }
    ~UPropAstPin() {
        if (ctx && ctx->user_ref_count()) {
            if (b) b->dec_ref();
            if (a) a->dec_ref();
        }
    }
};
} // namespace

extern "C" {

void HELIX_API Helix_solver_propagate_fixed(Helix_context c, Helix_solver s, Helix_fixed_eh fixed_eh) {
    HELIX_RESET_ERR(c);
    HELIX_API_TRY
        if (!s || !to_solver(s)->uprop) {
            to_ctx(c)->set_error(HELIX_INVALID_ARG, "user propagator not initialized");
            return;
        }
        auto* br = to_solver(s)->uprop.get();
        br->fixed_eh = fixed_eh;
        if (!fixed_eh) {
            br->sr->solver->set_user_prop_fixed(nullptr);
            return;
        }
        br->sr->solver->set_user_prop_fixed(
            [br, fixed_eh](void* uctx, void* cb, Term* expr, Term* val) {
                Term* ce = solver_to_ctx_term(br->ctx, br->sr, expr);
                Term* cv = solver_to_ctx_term(br->ctx, br->sr, val);
                ast_ref* ae = br->ctx->wrap_term(ce);
                ast_ref* av = br->ctx->wrap_term(cv);
                UPropAstPin pin(br->ctx, ae, av);
                fixed_eh(uctx, cb, of_ast_ref(ae), of_ast_ref(av));
            });
    HELIX_API_CATCH_VOID(c)
}

void HELIX_API Helix_solver_propagate_final(Helix_context c, Helix_solver s, Helix_final_eh final_eh) {
    HELIX_RESET_ERR(c);
    HELIX_API_TRY
        if (!s || !to_solver(s)->uprop) {
            to_ctx(c)->set_error(HELIX_INVALID_ARG, "user propagator not initialized");
            return;
        }
        auto* br = to_solver(s)->uprop.get();
        br->final_eh = final_eh;
        if (!final_eh) {
            br->sr->solver->set_user_prop_final(nullptr);
            return;
        }
        br->sr->solver->set_user_prop_final(
            [final_eh](void* uctx, void* cb) { final_eh(uctx, cb); });
    HELIX_API_CATCH_VOID(c)
}

void HELIX_API Helix_solver_propagate_eq(Helix_context c, Helix_solver s, Helix_eq_eh eq_eh) {
    HELIX_RESET_ERR(c);
    HELIX_API_TRY
        if (!s || !to_solver(s)->uprop) {
            to_ctx(c)->set_error(HELIX_INVALID_ARG, "user propagator not initialized");
            return;
        }
        auto* br = to_solver(s)->uprop.get();
        br->eq_eh = eq_eh;
        if (!eq_eh) {
            br->sr->solver->set_user_prop_eq(nullptr);
            return;
        }
        br->sr->solver->set_user_prop_eq(
            [br, eq_eh](void* uctx, void* cb, Term* lx, Term* ly) {
                Term* cx = solver_to_ctx_term(br->ctx, br->sr, lx);
                Term* cy = solver_to_ctx_term(br->ctx, br->sr, ly);
                ast_ref* ax = br->ctx->wrap_term(cx);
                ast_ref* ay = br->ctx->wrap_term(cy);
                UPropAstPin pin(br->ctx, ax, ay);
                eq_eh(uctx, cb, of_ast_ref(ax), of_ast_ref(ay));
            });
    HELIX_API_CATCH_VOID(c)
}

void HELIX_API Helix_solver_propagate_diseq(Helix_context c, Helix_solver s, Helix_eq_eh diseq_eh) {
    HELIX_RESET_ERR(c);
    HELIX_API_TRY
        if (!s || !to_solver(s)->uprop) {
            to_ctx(c)->set_error(HELIX_INVALID_ARG, "user propagator not initialized");
            return;
        }
        auto* br = to_solver(s)->uprop.get();
        br->diseq_eh = diseq_eh;
        if (!diseq_eh) {
            br->sr->solver->set_user_prop_diseq(nullptr);
            return;
        }
        br->sr->solver->set_user_prop_diseq(
            [br, diseq_eh](void* uctx, void* cb, Term* lx, Term* ly) {
                Term* cx = solver_to_ctx_term(br->ctx, br->sr, lx);
                Term* cy = solver_to_ctx_term(br->ctx, br->sr, ly);
                ast_ref* ax = br->ctx->wrap_term(cx);
                ast_ref* ay = br->ctx->wrap_term(cy);
                UPropAstPin pin(br->ctx, ax, ay);
                diseq_eh(uctx, cb, of_ast_ref(ax), of_ast_ref(ay));
            });
    HELIX_API_CATCH_VOID(c)
}

void HELIX_API Helix_solver_propagate_created(Helix_context c, Helix_solver s, Helix_created_eh created_eh) {
    HELIX_RESET_ERR(c);
    HELIX_API_TRY
        if (!s || !to_solver(s)->uprop) {
            to_ctx(c)->set_error(HELIX_INVALID_ARG, "user propagator not initialized");
            return;
        }
        auto* br = to_solver(s)->uprop.get();
        br->created_eh = created_eh;
        if (br->ctx->user_prop_funs_.size() > br->synced_funs) {
            translator tr(br->ctx->theory(), br->sr->solver->theory());
            for (size_t i = br->synced_funs; i < br->ctx->user_prop_funs_.size(); ++i) {
                FunctionSymbol* fn = br->ctx->user_prop_funs_[i];
                FunctionSymbol* sfn = br->sr->owns_solver ? tr.translate_fun(fn) : fn;
                if (sfn) br->sr->solver->register_user_prop_created_fun(sfn);
            }
            br->synced_funs = br->ctx->user_prop_funs_.size();
        }
        if (!created_eh) {
            br->sr->solver->set_user_prop_created(nullptr);
            return;
        }
        br->sr->solver->set_user_prop_created(
            [br, created_eh](void* uctx, void* cb, Term* app) {
                Term* ca = solver_to_ctx_term(br->ctx, br->sr, app);
                ast_ref* aa = br->ctx->wrap_term(ca);
                UPropAstPin pin(br->ctx, aa);
                created_eh(uctx, cb, of_ast_ref(aa));
            });
    HELIX_API_CATCH_VOID(c)
}

void HELIX_API Helix_solver_propagate_decide(Helix_context c, Helix_solver s, Helix_decide_eh decide_eh) {
    HELIX_RESET_ERR(c);
    HELIX_API_TRY
        if (!s || !to_solver(s)->uprop) {
            to_ctx(c)->set_error(HELIX_INVALID_ARG, "user propagator not initialized");
            return;
        }
        auto* br = to_solver(s)->uprop.get();
        br->decide_eh = decide_eh;
        if (!decide_eh) {
            br->sr->solver->set_user_prop_decide(nullptr);
            return;
        }
        br->sr->solver->set_user_prop_decide(
            [br, decide_eh](void* uctx, void* cb, Term* t, unsigned bit, bool is_pos) {
                Term* ct = solver_to_ctx_term(br->ctx, br->sr, t);
                ast_ref* at = br->ctx->wrap_term(ct);
                UPropAstPin pin(br->ctx, at);
                decide_eh(uctx, cb, of_ast_ref(at), bit, is_pos);
            });
    HELIX_API_CATCH_VOID(c)
}

void HELIX_API Helix_solver_propagate_on_binding(Helix_context c, Helix_solver s,
                                                 Helix_on_binding_eh on_binding_eh) {
    HELIX_RESET_ERR(c);
    HELIX_API_TRY
        if (!s || !to_solver(s)->uprop) {
            to_ctx(c)->set_error(HELIX_INVALID_ARG, "user propagator not initialized");
            return;
        }
        auto* br = to_solver(s)->uprop.get();
        br->on_binding_eh = on_binding_eh;
        if (!on_binding_eh) {
            br->sr->solver->set_user_prop_on_binding(nullptr);
            return;
        }
        br->sr->solver->set_user_prop_on_binding(
            [br, on_binding_eh](void* uctx, void* cb, Term* q, Term* inst) -> bool {
                Term* cq = solver_to_ctx_term(br->ctx, br->sr, q);
                Term* ci = solver_to_ctx_term(br->ctx, br->sr, inst);
                ast_ref* aq = br->ctx->wrap_term(cq);
                ast_ref* ai = br->ctx->wrap_term(ci);
                UPropAstPin pin_q(br->ctx, aq);
                UPropAstPin pin_i(br->ctx, ai);
                return on_binding_eh(uctx, cb, of_ast_ref(aq), of_ast_ref(ai));
            });
    HELIX_API_CATCH_VOID(c)
}

void HELIX_API Helix_solver_propagate_register(Helix_context c, Helix_solver s, Helix_ast e) {
    HELIX_RESET_ERR(c);
    HELIX_API_TRY
        Term* te = get_term(c, e);
        if (!s || !te) {
            if (!s) to_ctx(c)->set_error(HELIX_INVALID_ARG, "null solver");
            return;
        }
        solver_ref* sr = to_solver(s);
        sync_logic_if_needed(sr);
        Term* se = ctx_to_solver_term(to_ctx(c), sr, te);
        sr->solver->register_user_prop_expr(se);
    HELIX_API_CATCH_VOID(c)
}

void HELIX_API Helix_solver_propagate_register_cb(Helix_context c, Helix_solver_callback cb, Helix_ast e) {
    HELIX_RESET_ERR(c);
    HELIX_API_TRY
        Term* te = get_term(c, e);
        if (!cb || !te) {
            if (!cb) to_ctx(c)->set_error(HELIX_INVALID_ARG, "null callback handle");
            return;
        }
        auto* br = static_cast<solver_ref::user_prop_bridge*>(cb);
        Term* se = ctx_to_solver_term(br->ctx, br->sr, te);
        br->sr->solver->register_user_prop_expr(se);
    HELIX_API_CATCH_VOID(c)
}

bool HELIX_API Helix_solver_propagate_consequence(Helix_context c, Helix_solver_callback cb,
                                                  unsigned num_fixed, Helix_ast const* fixed,
                                                  unsigned num_eqs, Helix_ast const* eq_lhs,
                                                  Helix_ast const* eq_rhs, Helix_ast conseq) {
    HELIX_RESET_ERR_RET(c, false);
    HELIX_API_TRY
        if (!cb) {
            to_ctx(c)->set_error(HELIX_INVALID_ARG, "null callback handle");
            return false;
        }
        auto* br = static_cast<solver_ref::user_prop_bridge*>(cb);
        UserPropagatorTheory* up = br->sr->solver->user_propagator();
        if (!up) return false;

        std::vector<Term*> s_fixed;
        s_fixed.reserve(num_fixed);
        for (unsigned i = 0; i < num_fixed; ++i) {
            if (fixed && fixed[i]) {
                Term* tf = get_term(c, fixed[i]);
                if (!tf) return false;
                s_fixed.push_back(ctx_to_solver_term(br->ctx, br->sr, tf));
            }
        }
        std::vector<std::pair<Term*, Term*>> s_eqs;
        s_eqs.reserve(num_eqs);
        for (unsigned i = 0; i < num_eqs; ++i) {
            if (eq_lhs && eq_rhs && eq_lhs[i] && eq_rhs[i]) {
                Term* tl = get_term(c, eq_lhs[i]);
                Term* tr = get_term(c, eq_rhs[i]);
                if (!tl || !tr) return false;
                s_eqs.emplace_back(ctx_to_solver_term(br->ctx, br->sr, tl),
                                   ctx_to_solver_term(br->ctx, br->sr, tr));
            }
        }
        Term* s_conseq = nullptr;
        if (conseq) {
            Term* tc = get_term(c, conseq);
            if (!tc) return false;
            s_conseq = ctx_to_solver_term(br->ctx, br->sr, tc);
        }
        return up->propagate_consequence(s_fixed, s_eqs, s_conseq);
    HELIX_API_CATCH(c, false)
}

bool HELIX_API Helix_solver_next_split(Helix_context c, Helix_solver_callback cb,
                                       Helix_ast t, unsigned idx, Helix_lbool phase) {
    HELIX_RESET_ERR_RET(c, false);
    HELIX_API_TRY
        if (!cb) {
            to_ctx(c)->set_error(HELIX_INVALID_ARG, "null callback handle");
            return false;
        }
        auto* br = static_cast<solver_ref::user_prop_bridge*>(cb);
        UserPropagatorTheory* up = br->sr->solver->user_propagator();
        if (!up) return false;
        Term* st = nullptr;
        if (t) {
            Term* tt = get_term(c, t);
            if (!tt) return false;
            st = ctx_to_solver_term(br->ctx, br->sr, tt);
        }
        int ph = (phase == HELIX_L_TRUE) ? 1 : ((phase == HELIX_L_FALSE) ? -1 : 0);
        return up->next_split(st, idx, ph);
    HELIX_API_CATCH(c, false)
}

Helix_func_decl HELIX_API Helix_solver_propagate_declare(Helix_context c, Helix_symbol name,
                                                         unsigned n, Helix_sort const* domain,
                                                         Helix_sort range) {
    HELIX_RESET_ERR_RET(c, nullptr);
    HELIX_API_TRY
        context* ctx = to_ctx(c);
        Helix_func_decl fd = Helix_mk_func_decl(c, name, n, domain, range);
        if (!fd) return nullptr;
        FunctionSymbol* fn = get_fun(c, fd);
        if (fn) {
            ctx->user_prop_funs_.push_back(fn);
        }
        return fd;
    HELIX_API_CATCH(c, nullptr)
}

} // extern "C"

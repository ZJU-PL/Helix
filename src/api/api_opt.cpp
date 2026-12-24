#include "api/api_context.hpp"
#include "smtlib2/smtlib2_parser.hpp"

#include <fstream>
#include <sstream>
#include <string>
#include <vector>

namespace {

using namespace helix;
using namespace helix::api;

param_descrs_ref* mk_opt_param_descrs(context* ctx) {
    auto* d = new param_descrs_ref(*ctx);
    d->entries = {
        {"priority", HELIX_PK_SYMBOL, "multi-objective priority: 'lex' (default), 'box', or 'pareto'"},
        {"maxsat_engine", HELIX_PK_SYMBOL, "MaxSMT engine: 'maxres' (default), 'rc2', or 'linear'"},
        {"optsmt_engine", HELIX_PK_SYMBOL, "OMT engine: 'basic' (default) or 'symba'"},
        {"optsmt_bisect_rounds", HELIX_PK_UINT, "max bisection rounds for non-linear Real objectives (default 64)"},
        {"elim_quantifiers", HELIX_PK_BOOL, "eliminate LRA quantifiers on hard constraints before optimizing (default true)"},
        {"maxlex_enable", HELIX_PK_BOOL, "use lexicographic weight decomposition for super-increasing MaxSMT weights (default true)"},
        {"enable_core_rotate", HELIX_PK_BOOL, "enable core rotation / model tightening in core-guided MaxSMT (default true)"},
        {"maxres_lp_relaxation", HELIX_PK_BOOL, "compute LP relaxation lower bound for pure propositional MaxSMT (default true)"},
        {"elim_01", HELIX_PK_BOOL, "fold constant and complementary soft constraints before MaxSMT (default true)"},
        {"pareto_cone_step", HELIX_PK_BOOL, "maximize objectives sequentially inside the dominating cone for continuous Real Pareto fronts (default true)"},
        {"timeout", HELIX_PK_UINT, "timeout in milliseconds (0 = no timeout)"},
        {"rlimit", HELIX_PK_UINT, "reproducible resource limit (0 = no limit)"},
        {"random_seed", HELIX_PK_UINT, "random seed"},
        {"logic", HELIX_PK_SYMBOL, "explicit SMT-LIB logic name"},
    };
    return d;
}

std::string param_val_as_string(context* ctx, const param_val& v) {
    if (std::holds_alternative<symbol_ref*>(v)) {
        return ctx->symbol_name_str(std::get<symbol_ref*>(v));
    }
    if (std::holds_alternative<std::string>(v)) {
        return std::get<std::string>(v);
    }
    return "";
}

model_ref* build_model_from_opt(context* ctx, const opt::OptModelSnapshot& snap) {
    auto* mr = new model_ref(*ctx);
    mr->model_string = snap.model_string;
    mr->const_interps = snap.const_interps;
    for (const auto& [fn, val] : snap.const_interps) {
        mr->const_interp_map[fn] = val;
    }
    for (const auto& rf : snap.func_interps) {
        auto* fi = new func_interp_ref(*ctx);
        fi->owner_mutated = mr->mutated;
        fi->fun = rf.fun;
        fi->else_val = rf.else_val;
        fi->entries.reserve(rf.entries.size());
        for (const auto& e : rf.entries) {
            auto* fe = new func_entry_ref(*ctx);
            fe->args = e.args;
            fe->value = e.ret;
            if (ctx->user_ref_count()) fe->inc_ref();
            fi->entries.push_back(fe);
        }
        if (ctx->user_ref_count()) fi->inc_ref();
        mr->func_interps.emplace_back(rf.fun, fi);
        mr->func_interp_map.emplace(rf.fun, fi);
    }
    for (const auto& [s, u] : snap.sort_universes) {
        mr->sort_universe_map[s] = u;
        mr->sort_universes.emplace_back(s, u);
    }
    mr->div_zero_interps = snap.div_zero_interps;
    return mr;
}

Rational parse_weight_string(const char* s) {
    if (!s || *s == '\0') throw SMTLIBException("null or empty soft constraint weight");
    std::string_view sv(s);
    if (sv.find('.') != std::string_view::npos) {
        return Rational::from_decimal_string(sv);
    }
    return Rational::from_string(sv);
}

} // namespace

extern "C" {

Helix_optimize HELIX_API Helix_mk_optimize(Helix_context c) {
    HELIX_RESET_ERR_RET(c, nullptr);
    HELIX_API_TRY
        auto* ctx = to_ctx(c);
        auto* o = new optimize_ref(*ctx, ctx->theory());
        return of_opt(o);
    HELIX_API_CATCH(c, nullptr)
}

void HELIX_API Helix_optimize_inc_ref(Helix_context, Helix_optimize o) {
    if (o) to_opt(o)->inc_ref();
}

void HELIX_API Helix_optimize_dec_ref(Helix_context, Helix_optimize o) {
    if (o) to_opt(o)->dec_ref();
}

void HELIX_API Helix_optimize_assert(Helix_context c, Helix_optimize o, Helix_ast a) {
    HELIX_RESET_ERR(c);
    if (!o) { to_ctx(c)->set_error(HELIX_INVALID_ARG, "null optimize handle"); return; }
    HELIX_API_TRY
        Term* t = get_term(c, a);
        if (!t) return;
        if (!t->sort()->is_bool_sort()) {
            to_ctx(c)->set_error(HELIX_SORT_ERROR, "optimize assertion must have sort Bool");
            return;
        }
        to_opt(o)->opt->add_hard(t);
    HELIX_API_CATCH_VOID(c)
}

void HELIX_API Helix_optimize_assert_and_track(Helix_context c, Helix_optimize o, Helix_ast a, Helix_ast t) {
    HELIX_RESET_ERR(c);
    if (!o) { to_ctx(c)->set_error(HELIX_INVALID_ARG, "null optimize handle"); return; }
    HELIX_API_TRY
        Term* fa = get_term(c, a);
        Term* ft = get_term(c, t);
        if (!fa || !ft) return;
        if (!fa->sort()->is_bool_sort() || !ft->sort()->is_bool_sort()) {
            to_ctx(c)->set_error(HELIX_SORT_ERROR, "tracked assertion and label must have sort Bool");
            return;
        }
        to_opt(o)->opt->add_hard_tracked(fa, ft);
    HELIX_API_CATCH_VOID(c)
}

unsigned HELIX_API Helix_optimize_assert_soft(Helix_context c, Helix_optimize o, Helix_ast a,
                                              Helix_string weight, Helix_symbol id) {
    HELIX_RESET_ERR_RET(c, 0);
    if (!o || !weight) {
        to_ctx(c)->set_error(HELIX_INVALID_ARG, "null optimize handle or weight");
        return 0;
    }
    HELIX_API_TRY
        auto* ctx = to_ctx(c);
        Term* fa = get_term(c, a);
        if (!fa) return 0;
        if (!fa->sort()->is_bool_sort()) {
            ctx->set_error(HELIX_SORT_ERROR, "soft constraint must have sort Bool");
            return 0;
        }
        Rational w = parse_weight_string(weight);
        std::string gid = id ? ctx->symbol_name_str(to_sym(id)) : "";
        return to_opt(o)->opt->add_soft(fa, w, gid);
    HELIX_API_CATCH(c, 0)
}

unsigned HELIX_API Helix_optimize_maximize(Helix_context c, Helix_optimize o, Helix_ast t) {
    HELIX_RESET_ERR_RET(c, 0);
    if (!o) { to_ctx(c)->set_error(HELIX_INVALID_ARG, "null optimize handle"); return 0; }
    HELIX_API_TRY
        Term* ft = get_term(c, t);
        if (!ft) return 0;
        return to_opt(o)->opt->add_objective(ft, true);
    HELIX_API_CATCH(c, 0)
}

unsigned HELIX_API Helix_optimize_minimize(Helix_context c, Helix_optimize o, Helix_ast t) {
    HELIX_RESET_ERR_RET(c, 0);
    if (!o) { to_ctx(c)->set_error(HELIX_INVALID_ARG, "null optimize handle"); return 0; }
    HELIX_API_TRY
        Term* ft = get_term(c, t);
        if (!ft) return 0;
        return to_opt(o)->opt->add_objective(ft, false);
    HELIX_API_CATCH(c, 0)
}

void HELIX_API Helix_optimize_push(Helix_context c, Helix_optimize o) {
    HELIX_RESET_ERR(c);
    if (!o) { to_ctx(c)->set_error(HELIX_INVALID_ARG, "null optimize handle"); return; }
    HELIX_API_TRY
        to_opt(o)->opt->push();
    HELIX_API_CATCH_VOID(c)
}

void HELIX_API Helix_optimize_pop(Helix_context c, Helix_optimize o) {
    HELIX_RESET_ERR(c);
    if (!o) { to_ctx(c)->set_error(HELIX_INVALID_ARG, "null optimize handle"); return; }
    HELIX_API_TRY
        to_opt(o)->opt->pop(1);
    HELIX_API_CATCH_VOID(c)
}

Helix_lbool HELIX_API Helix_optimize_check(Helix_context c, Helix_optimize o,
                                           unsigned num_assumptions, Helix_ast const assumptions[]) {
    HELIX_RESET_ERR_RET(c, HELIX_L_UNDEF);
    if (!o || (num_assumptions > 0 && !assumptions)) {
        to_ctx(c)->set_error(HELIX_INVALID_ARG, "invalid optimize_check arguments");
        return HELIX_L_UNDEF;
    }
    HELIX_API_TRY
        std::vector<Term*> as;
        as.reserve(num_assumptions);
        for (unsigned i = 0; i < num_assumptions; ++i) {
            Term* t = get_term(c, assumptions[i]);
            if (!t) return HELIX_L_UNDEF;
            if (!t->sort()->is_bool_sort()) {
                to_ctx(c)->set_error(HELIX_SORT_ERROR, "assumption must have sort Bool");
                return HELIX_L_UNDEF;
            }
            as.push_back(t);
        }
        return of_lbool(to_opt(o)->opt->optimize(as));
    HELIX_API_CATCH(c, HELIX_L_UNDEF)
}

Helix_ast_vector HELIX_API Helix_optimize_get_unsat_core(Helix_context c, Helix_optimize o) {
    HELIX_RESET_ERR_RET(c, nullptr);
    if (!o) { to_ctx(c)->set_error(HELIX_INVALID_ARG, "null optimize handle"); return nullptr; }
    HELIX_API_TRY
        return of_ast_vec(wrap_term_vec(to_ctx(c), to_opt(o)->opt->get_unsat_core()));
    HELIX_API_CATCH(c, nullptr)
}

Helix_string HELIX_API Helix_optimize_get_reason_unknown(Helix_context c, Helix_optimize o) {
    HELIX_RESET_ERR_RET(c, "");
    if (!o) { to_ctx(c)->set_error(HELIX_INVALID_ARG, "null optimize handle"); return ""; }
    HELIX_API_TRY
        return to_ctx(c)->mk_external_string(to_opt(o)->opt->reason_unknown());
    HELIX_API_CATCH(c, "")
}

Helix_model HELIX_API Helix_optimize_get_model(Helix_context c, Helix_optimize o) {
    HELIX_RESET_ERR_RET(c, nullptr);
    if (!o) { to_ctx(c)->set_error(HELIX_INVALID_ARG, "null optimize handle"); return nullptr; }
    HELIX_API_TRY
        auto* ctx = to_ctx(c);
        const auto& snap = to_opt(o)->opt->get_model();
        if (!snap.available) {
            ctx->set_error(HELIX_INVALID_USAGE, "model is not available");
            return nullptr;
        }
        return of_model(build_model_from_opt(ctx, snap));
    HELIX_API_CATCH(c, nullptr)
}

void HELIX_API Helix_optimize_set_params(Helix_context c, Helix_optimize o, Helix_params p) {
    HELIX_RESET_ERR(c);
    if (!o || !p) { to_ctx(c)->set_error(HELIX_INVALID_ARG, "null optimize handle or params"); return; }
    HELIX_API_TRY
        auto* ctx = to_ctx(c);
        param_descrs_ref* d = mk_opt_param_descrs(ctx);
        bool ok = validate_params(ctx, to_params(p)->entries, *d);
        if (ctx->user_ref_count()) { d->inc_ref(); d->dec_ref(); }
        if (!ok) return;
        auto& op = to_opt(o)->opt->params();
        for (const auto& [k, v] : to_params(p)->entries) {
            if (k == "priority") {
                op.priority = param_val_as_string(ctx, v);
            } else if (k == "maxsat_engine") {
                op.maxsat_engine = param_val_as_string(ctx, v);
            } else if (k == "optsmt_engine") {
                op.optsmt_engine = param_val_as_string(ctx, v);
            } else if (k == "optsmt_bisect_rounds") {
                if (std::holds_alternative<uint32_t>(v)) op.bisect_rounds = std::get<uint32_t>(v);
            } else if (k == "elim_quantifiers") {
                if (std::holds_alternative<bool>(v)) op.elim_quantifiers = std::get<bool>(v);
            } else if (k == "maxlex_enable") {
                if (std::holds_alternative<bool>(v)) op.maxlex_enable = std::get<bool>(v);
            } else if (k == "enable_core_rotate") {
                if (std::holds_alternative<bool>(v)) op.enable_core_rotate = std::get<bool>(v);
            } else if (k == "maxres_lp_relaxation") {
                if (std::holds_alternative<bool>(v)) op.maxres_lp_relaxation = std::get<bool>(v);
            } else if (k == "elim_01") {
                if (std::holds_alternative<bool>(v)) op.elim_01 = std::get<bool>(v);
            } else if (k == "pareto_cone_step") {
                if (std::holds_alternative<bool>(v)) op.pareto_cone_step = std::get<bool>(v);
            } else if (k == "timeout") {
                if (std::holds_alternative<uint32_t>(v)) op.timeout_ms = static_cast<int64_t>(std::get<uint32_t>(v));
            } else if (k == "rlimit") {
                if (std::holds_alternative<uint32_t>(v)) op.rlimit = static_cast<int64_t>(std::get<uint32_t>(v));
            } else if (k == "random_seed") {
                if (std::holds_alternative<uint32_t>(v)) op.random_seed = static_cast<int64_t>(std::get<uint32_t>(v));
            } else if (k == "logic") {
                op.logic = param_val_as_string(ctx, v);
            }
        }
    HELIX_API_CATCH_VOID(c)
}

Helix_param_descrs HELIX_API Helix_optimize_get_param_descrs(Helix_context c, Helix_optimize o) {
    HELIX_RESET_ERR_RET(c, nullptr);
    if (!o) { to_ctx(c)->set_error(HELIX_INVALID_ARG, "null optimize handle"); return nullptr; }
    HELIX_API_TRY
        return of_pd(mk_opt_param_descrs(to_ctx(c)));
    HELIX_API_CATCH(c, nullptr)
}

Helix_ast HELIX_API Helix_optimize_get_lower(Helix_context c, Helix_optimize o, unsigned idx) {
    HELIX_RESET_ERR_RET(c, nullptr);
    if (!o) { to_ctx(c)->set_error(HELIX_INVALID_ARG, "null optimize handle"); return nullptr; }
    HELIX_API_TRY
        auto* ctx = to_ctx(c);
        return of_ast_ref(ctx->wrap_term(to_opt(o)->opt->get_lower_term(idx)));
    HELIX_API_CATCH(c, nullptr)
}

Helix_ast HELIX_API Helix_optimize_get_upper(Helix_context c, Helix_optimize o, unsigned idx) {
    HELIX_RESET_ERR_RET(c, nullptr);
    if (!o) { to_ctx(c)->set_error(HELIX_INVALID_ARG, "null optimize handle"); return nullptr; }
    HELIX_API_TRY
        auto* ctx = to_ctx(c);
        return of_ast_ref(ctx->wrap_term(to_opt(o)->opt->get_upper_term(idx)));
    HELIX_API_CATCH(c, nullptr)
}

Helix_ast_vector HELIX_API Helix_optimize_get_lower_as_vector(Helix_context c, Helix_optimize o, unsigned idx) {
    HELIX_RESET_ERR_RET(c, nullptr);
    if (!o) { to_ctx(c)->set_error(HELIX_INVALID_ARG, "null optimize handle"); return nullptr; }
    HELIX_API_TRY
        return of_ast_vec(wrap_term_vec(to_ctx(c), to_opt(o)->opt->get_lower_vector(idx)));
    HELIX_API_CATCH(c, nullptr)
}

Helix_ast_vector HELIX_API Helix_optimize_get_upper_as_vector(Helix_context c, Helix_optimize o, unsigned idx) {
    HELIX_RESET_ERR_RET(c, nullptr);
    if (!o) { to_ctx(c)->set_error(HELIX_INVALID_ARG, "null optimize handle"); return nullptr; }
    HELIX_API_TRY
        return of_ast_vec(wrap_term_vec(to_ctx(c), to_opt(o)->opt->get_upper_vector(idx)));
    HELIX_API_CATCH(c, nullptr)
}

Helix_string HELIX_API Helix_optimize_to_string(Helix_context c, Helix_optimize o) {
    HELIX_RESET_ERR_RET(c, "");
    if (!o) { to_ctx(c)->set_error(HELIX_INVALID_ARG, "null optimize handle"); return ""; }
    HELIX_API_TRY
        return to_ctx(c)->mk_external_string(to_opt(o)->opt->to_string());
    HELIX_API_CATCH(c, "")
}

Helix_string HELIX_API Helix_optimize_get_help(Helix_context c, Helix_optimize o) {
    HELIX_RESET_ERR_RET(c, "");
    if (!o) { to_ctx(c)->set_error(HELIX_INVALID_ARG, "null optimize handle"); return ""; }
    HELIX_API_TRY
        auto* ctx = to_ctx(c);
        param_descrs_ref* d = mk_opt_param_descrs(ctx);
        std::ostringstream os;
        for (const auto& e : d->entries) {
            os << "  :" << e.name << " - " << e.doc << "\n";
        }
        if (ctx->user_ref_count()) { d->inc_ref(); d->dec_ref(); }
        return ctx->mk_external_string(os.str());
    HELIX_API_CATCH(c, "")
}

Helix_stats HELIX_API Helix_optimize_get_statistics(Helix_context c, Helix_optimize o) {
    HELIX_RESET_ERR_RET(c, nullptr);
    if (!o) { to_ctx(c)->set_error(HELIX_INVALID_ARG, "null optimize handle"); return nullptr; }
    HELIX_API_TRY
        auto* ctx = to_ctx(c);
        const auto& os = to_opt(o)->opt->stats();
        auto* st = new stats_ref(*ctx);
        st->entries.push_back({"check_calls", true, os.check_calls, 0.0});
        st->entries.push_back({"solver_checks", true, os.solver_checks, 0.0});
        st->entries.push_back({"worker_builds", true, os.worker_builds, 0.0});
        st->entries.push_back({"worker_reuses", true, os.worker_reuses, 0.0});
        st->entries.push_back({"time", false, 0, os.last_time_sec});
        st->raw_text = "(:check_calls " + std::to_string(os.check_calls) +
                       " :solver_checks " + std::to_string(os.solver_checks) +
                       " :worker_builds " + std::to_string(os.worker_builds) +
                       " :worker_reuses " + std::to_string(os.worker_reuses) + ")";
        return of_stats(st);
    HELIX_API_CATCH(c, nullptr)
}

void HELIX_API Helix_optimize_from_string(Helix_context c, Helix_optimize o, Helix_string s) {
    HELIX_RESET_ERR(c);
    if (!o || !s) { to_ctx(c)->set_error(HELIX_INVALID_ARG, "null optimize handle or string"); return; }
    HELIX_API_TRY
        auto* ctx = to_ctx(c);
        auto* opt_ptr = to_opt(o)->opt.get();
        HelixSolver tmp;
        tmp.set_option(":print-success", false);
        tmp.set_option(":continue-on-error", false);
        tmp.set_option(":produce-assertions", true);
        tmp.theory().set_logic(Logics::all_logic());

        // Pre-seed tmp with existing declarations in ctx so scripts can reference existing symbols.
        translator tr_in(ctx->theory(), tmp.theory());
        tr_in.clone_declarations();

        std::ostringstream out;
        SMTLIB2Parser parser(tmp, tmp.options(), out);
        parser.set_ignore_check(true);
        int rc = parser.parse_string(s, "<api-optimize-string>");
        if (rc != 0) {
            ctx->set_error(HELIX_PARSER_ERROR, "failed to parse SMT-LIB2 string into optimize");
            return;
        }
        if (tmp.theory().has_logic() && tmp.theory().logic().name() != "ALL") {
            opt_ptr->params().logic = std::string(tmp.theory().logic().name());
        }
        translator tr_out(tmp.theory(), ctx->theory());
        tr_out.clone_declarations();
        for (Term* a : tmp.get_assertions()) {
            opt_ptr->add_hard(tr_out.translate_term(a));
        }
        if (tmp.has_objectives()) {
            // Pull parsed maximize/minimize/assert-soft objectives from tmp's internal OptContext.
            if (auto* sub = tmp.opt_context()) {
                for (unsigned i = 0; i < sub->num_objectives(); ++i) {
                    const auto& so = sub->objective(i);
                    if (so.kind == opt::OptContext::ObjKind::MaxSmt) {
                        for (const auto& sc : so.softs) {
                            opt_ptr->add_soft(tr_out.translate_term(sc.formula), sc.weight, so.soft_id);
                        }
                    } else {
                        opt_ptr->add_objective(tr_out.translate_term(so.term),
                                               so.kind == opt::OptContext::ObjKind::Maximize);
                    }
                }
            }
        }
    HELIX_API_CATCH_VOID(c)
}

void HELIX_API Helix_optimize_from_file(Helix_context c, Helix_optimize o, Helix_string file_name) {
    HELIX_RESET_ERR(c);
    if (!o || !file_name) { to_ctx(c)->set_error(HELIX_INVALID_ARG, "null optimize handle or file name"); return; }
    HELIX_API_TRY
        std::ifstream ifs(file_name);
        if (!ifs.is_open()) {
            to_ctx(c)->set_error(HELIX_FILE_ACCESS_ERROR, std::string("cannot open file: ") + file_name);
            return;
        }
        std::ostringstream buf;
        buf << ifs.rdbuf();
        Helix_optimize_from_string(c, o, buf.str().c_str());
    HELIX_API_CATCH_VOID(c)
}

Helix_ast_vector HELIX_API Helix_optimize_get_assertions(Helix_context c, Helix_optimize o) {
    HELIX_RESET_ERR_RET(c, nullptr);
    if (!o) { to_ctx(c)->set_error(HELIX_INVALID_ARG, "null optimize handle"); return nullptr; }
    HELIX_API_TRY
        return of_ast_vec(wrap_term_vec(to_ctx(c), to_opt(o)->opt->get_hard_constraints()));
    HELIX_API_CATCH(c, nullptr)
}

Helix_ast_vector HELIX_API Helix_optimize_get_objectives(Helix_context c, Helix_optimize o) {
    HELIX_RESET_ERR_RET(c, nullptr);
    if (!o) { to_ctx(c)->set_error(HELIX_INVALID_ARG, "null optimize handle"); return nullptr; }
    HELIX_API_TRY
        auto* ctx = to_ctx(c);
        auto* opt_ptr = to_opt(o)->opt.get();
        std::vector<Term*> out;
        out.reserve(opt_ptr->num_objectives());
        for (unsigned i = 0; i < opt_ptr->num_objectives(); ++i) {
            out.push_back(opt_ptr->get_objective_term(i));
        }
        return of_ast_vec(wrap_term_vec(ctx, out));
    HELIX_API_CATCH(c, nullptr)
}

void HELIX_API Helix_optimize_set_initial_value(Helix_context c, Helix_optimize o, Helix_ast v, Helix_ast val) {
    HELIX_RESET_ERR(c);
    if (!o) { to_ctx(c)->set_error(HELIX_INVALID_ARG, "null optimize handle"); return; }
    HELIX_API_TRY
        Term* tv = get_term(c, v);
        Term* tval = get_term(c, val);
        if (!tv || !tval) return;
        to_opt(o)->opt->set_initial_value(tv, tval);
    HELIX_API_CATCH_VOID(c)
}

Helix_optimize HELIX_API Helix_optimize_translate(Helix_context c, Helix_optimize o, Helix_context target) {
    HELIX_RESET_ERR_RET(target, nullptr);
    if (!c || !o) {
        to_ctx(target)->set_error(HELIX_INVALID_ARG, "null source context or optimize handle");
        return nullptr;
    }
    HELIX_API_TRY
        auto* src_ctx = to_ctx(c);
        auto* dst_ctx = to_ctx(target);
        auto* dst_o = new optimize_ref(*dst_ctx, dst_ctx->theory());
        translator tr(src_ctx->theory(), dst_ctx->theory());
        tr.clone_declarations();
        dst_o->opt->clone_state_from(
            *to_opt(o)->opt,
            [&](Term* t) { return tr.translate_term(t); },
            [&](FunctionSymbol* f) { return tr.translate_fun(f); },
            [&](Sort* s) { return tr.translate_sort(s); });
        return of_opt(dst_o);
    HELIX_API_CATCH(target, nullptr)
}

} // extern "C"

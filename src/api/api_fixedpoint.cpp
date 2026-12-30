#include "api/api_context.hpp"
#include "chc/chc_parser.hpp"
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
        {"engine", HELIX_PK_SYMBOL, "CHC solving engine: 'auto' (default), 'portfolio', 'cegar', 'spacer', 'symex', 'kind', 'tpa', 'bit-ic3', 'quic3', or 'ice'"},
        {"preprocess", HELIX_PK_BOOL, "enable CHC preprocessing passes with exact back-translation (default true)"},
        {"template_interp", HELIX_PK_BOOL, "enable template-guided interpolation for loop divergence prevention (default true)"},
        {"accel", HELIX_PK_BOOL, "enable linear loop acceleration (default true)"},
        {"bv_encoding", HELIX_PK_SYMBOL, "BitVec CHC encoding: 'auto' (default), 'int', or 'native'"},
        {"verify_solution", HELIX_PK_BOOL, "independently verify synthesized CHC invariants and counterexamples (default true)"},
        {"max_iterations", HELIX_PK_UINT, "maximum refinement / level / k bound (0 = unlimited)"},
        {"symex_max_depth", HELIX_PK_UINT, "maximum depth for symex / BMC (0 = unlimited in single-engine symex; portfolio probe defaults to 16)"},
        {"symex_timeout_ms", HELIX_PK_UINT, "time budget in ms for forward symex pre-stage (default 500)"},
        {"array_split", HELIX_PK_BOOL, "enable array relation-argument splitting in preprocessor (default true)"},
        {"adt_expand", HELIX_PK_BOOL, "enable ADT constructor expansion and size-argument extension (default true)"},
        {"global_guidance", HELIX_PK_BOOL, "enable GSpacer Global Guidance in Spacer engine (default true)"},
        {"bit_ic3", HELIX_PK_BOOL, "enable native bit-level IC3/PDR slice for pure BV CHCs (default true)"},
        {"quic3", HELIX_PK_BOOL, "enable Quic3 quantified array invariant slice for Array CHCs (default true)"},
        {"tpa", HELIX_PK_BOOL, "enable Transition Power Abstraction slice for linear arithmetic CHCs (default true)"},
        {"kind", HELIX_PK_BOOL, "enable k-induction slice for linear transition CHCs (default true)"},
        {"ice", HELIX_PK_BOOL, "enable ICE-DT learning engine in portfolio (default true)"},
        {"portfolio_max_rounds", HELIX_PK_UINT, "maximum geometric escalation rounds in auto/portfolio mode (default 6; 0 = single round only)"},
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

// Parse standard `(set-logic HORN)` or Fixedpoint `(declare-rel)`/`(declare-var)`/`(rule)`/`(query)`
// script directly through the native SMTLIB2Parser.
bool import_fixedpoint_content(context* ctx,
                               chc::ChcSolver* solver,
                               const std::string& content,
                               std::vector<Term*>& out_queries) {
    out_queries.clear();

    // Collect names declared by the script itself using the native Lexer so pre-seeding `tmp`
    // from `ctx` never collides with repeated `(declare-rel)` / `(declare-fun)` on the same Context.
    std::unordered_set<std::string> script_decl_funs;
    std::unordered_set<std::string> script_decl_sorts;
    SMTLIB2Parser::collect_top_level_decl_names(content, script_decl_funs, script_decl_sorts);

    HelixSolver tmp;
    tmp.set_option(":print-success", false);
    tmp.set_option(":continue-on-error", false);
    tmp.set_option(":produce-assertions", true);
    tmp.set_option(":strict-logic-check", false);
    tmp.theory().set_logic(Logics::all_logic());

    // Pre-seed tmp only with ctx declarations not re-declared by the script itself.
    translator tr_in(ctx->theory(), tmp.theory());
    std::unordered_set<std::string> preseeded_dts;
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
            preseeded_dts.emplace(cs->name());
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

    std::ostringstream sink;
    SMTLIB2Parser parser(tmp, tmp.options(), sink);
    parser.set_ignore_check(true);
    parser.set_preseeded_datatypes(&preseeded_dts);
    int rc = parser.parse_string(content, "<fixedpoint-string>");
    std::string sink_str = sink.str();
    if (rc != 0 || parser.had_error() || sink_str.find("(error ") != std::string::npos) {
        while (!sink_str.empty() && (sink_str.back() == '\n' || sink_str.back() == '\r')) {
            sink_str.pop_back();
        }
        ctx->set_error(HELIX_PARSER_ERROR, sink_str.empty() ? "fixedpoint parse error" : sink_str);
        return false;
    }

    // Re-enable :produce-assertions in case the script executed `(set-option :produce-assertions false)`.
    tmp.set_option(":produce-assertions", true);
    std::unordered_set<Term*, TermPtrHash, TermPtrEq> rec_ax_set(
        tmp.rec_fun_axioms().begin(), tmp.rec_fun_axioms().end());
    std::vector<Term*> extra_axioms;
    for (Term* ta : tmp.get_assertions()) {
        if (ta && !rec_ax_set.count(ta)) extra_axioms.push_back(ta);
    }

    std::unordered_set<FunctionSymbol*> rec_fun_set;
    for (const RecFunDef& d : tmp.rec_fun_defs()) {
        if (d.fn) rec_fun_set.insert(d.fn);
    }

    chc::RecFunLowerResult lowered;
    const bool has_rec = !tmp.rec_fun_defs().empty();
    if (has_rec) {
        lowered = chc::ChcParser::lower_rec_funs_for_fixedpoint(
            tmp.theory(), tmp.fp_rels(), tmp.rec_fun_defs(),
            tmp.fp_rules(), extra_axioms, tmp.fp_recorded_queries());
        if (!lowered.ok) {
            ctx->set_error(HELIX_PARSER_ERROR,
                           lowered.error.empty() ? "failed to relationalize recursive functions"
                                                 : lowered.error);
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
        if (rec_fun_set.count(tf)) continue;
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
    if (has_rec) {
        for (FunctionSymbol* ir : lowered.internal_rels) {
            if (!ir) continue;
            std::vector<Sort*> c_params;
            c_params.reserve(ir->num_params());
            for (Sort* ps : ir->param_sorts()) c_params.push_back(tr_out.translate_sort(ps));
            FunctionSymbol* cir = ctx->theory().get_or_create_fresh_aux_fun(
                ir->name(), c_params, ctx->theory().bool_sort(),
                FunctionSymbol::INTERNAL | FunctionSymbol::UNINTERPRETEDINTERNAL);
            tr_out.bind_fun(ir, cir);
        }
    }
    tr_out.clone_declarations();

    // Register relations explicitly declared via `(declare-rel ...)` or Bool-returning uninterpreted funs
    if (!tmp.fp_rels_order().empty()) {
        for (FunctionSymbol* tf : tmp.fp_rels_order()) {
            if (!tf || rec_fun_set.count(tf)) continue;
            FunctionSymbol* cf = tr_out.translate_fun(tf);
            if (cf) solver->register_relation(cf);
        }
    } else {
        for (FunctionSymbol* tf : tmp.theory().all_declared_funs_order()) {
            if (!tf || !tf->is_uninterpreted() || tf->is_defined() || tf->is_intern()) continue;
            if (rec_fun_set.count(tf)) continue;
            if (!tf->return_sort()->is_bool_sort()) continue;
            FunctionSymbol* cf = tr_out.translate_fun(tf);
            if (cf) solver->register_relation(cf);
        }
    }

    if (has_rec) {
        for (FunctionSymbol* ir : lowered.internal_rels) {
            if (FunctionSymbol* cir = tr_out.translate_fun(ir)) {
                solver->register_relation(cir);
            }
        }
        for (Term* dc : lowered.def_clauses) {
            if (Term* ct = tr_out.translate_term(strip_annotations(dc))) {
                solver->add_rule(ct, "");
            }
        }
        for (size_t i = 0; i < lowered.rules.size(); ++i) {
            if (Term* ct = tr_out.translate_term(strip_annotations(lowered.rules[i]))) {
                solver->add_rule(ct, lowered.rule_names[i]);
            }
        }
        for (Term* ax : lowered.axioms) {
            if (Term* ct = tr_out.translate_term(strip_annotations(ax))) {
                solver->assert_axiom(ct);
            }
        }
        for (Term* q : lowered.queries) {
            if (Term* ct = tr_out.translate_term(strip_annotations(q))) {
                out_queries.push_back(ct);
            }
        }
    } else {
        for (const auto& re : tmp.fp_rules()) {
            if (Term* ct = tr_out.translate_term(strip_annotations(re.term))) {
                solver->add_rule(ct, re.name);
            }
        }
        for (Term* q : tmp.fp_recorded_queries()) {
            if (Term* ct = tr_out.translate_term(strip_annotations(q))) {
                out_queries.push_back(ct);
            }
        }
        for (Term* ta : extra_axioms) {
            if (Term* ct = tr_out.translate_term(strip_annotations(ta))) {
                solver->assert_axiom(ct);
            }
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
            } else if (k == "ice" || k == "enable_ice") {
                if (param_val_to_bool(ctx, val, bv)) cp.enable_ice = bv;
            } else if (k == "share_hints") {
                if (param_val_to_bool(ctx, val, bv)) cp.share_hints = bv;
            } else if (k == "portfolio_max_rounds") {
                if (param_val_to_uint(val, uv)) cp.portfolio_max_rounds = static_cast<uint32_t>(uv);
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
        st->entries.push_back({"chc.portfolio_rounds", true, cs.portfolio_rounds, 0.0});
        st->entries.push_back({"chc.portfolio_stages", true, cs.portfolio_stages, 0.0});
        st->entries.push_back({"time", false, 0, cs.last_time_sec});
        st->raw_text = "(:solve_calls " + std::to_string(cs.solve_calls) +
                       " :cegar_refinements " + std::to_string(cs.cegar_refinements) +
                       " :cegar_preds " + std::to_string(cs.cegar_preds) +
                       " :symex_states " + std::to_string(cs.symex_states) +
                       " :spacer_lemmas " + std::to_string(cs.spacer_lemmas) +
                       " :chc.portfolio_rounds " + std::to_string(cs.portfolio_rounds) +
                       " :chc.portfolio_stages " + std::to_string(cs.portfolio_stages) +
                       (!cs.winning_engine.empty()
                            ? (" :chc.winning_engine \"" + cs.winning_engine + "\"")
                            : "") +
                       ")";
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

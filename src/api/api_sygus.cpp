#include "api/api_context.hpp"
#include "logic/print_term.hpp"
#include "logic/term_utils.hpp"
#include "sygus/sygus_abduct.hpp"
#include "sygus/sygus_grammar.hpp"
#include "sygus/sygus_solver.hpp"
#include "util/timeout.hpp"

#include <memory>
#include <mutex>
#include <sstream>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

namespace {

using namespace helix;
using namespace helix::api;

// =========================================================================
// Internal ref-counted API objects for SyGuS grammars, SyGuS sessions,
// and persistent solver-attached abduction sessions.
// =========================================================================

struct GrammarRuleSpec {
    enum class Kind : uint8_t { TERM, OP_APP, ANY_CONSTANT, ANY_VARIABLE };
    Kind kind = Kind::TERM;
    Term* term = nullptr;             // ctx term when kind == TERM
    std::string op_name;              // operator name when kind == OP_APP
    std::vector<unsigned> op_arg_nts; // child NT indices when kind == OP_APP
};

struct GrammarNtSpec {
    Term* nt_term = nullptr; // ctx 0-ary const or TermVariable
    std::string name;
    Sort* sort = nullptr; // ctx sort
    std::vector<GrammarRuleSpec> rules;
};

struct sygus_grammar_ref final : public object {
    std::vector<Term*> bound_vars; // ctx 0-ary consts or TermVariables
    std::vector<GrammarNtSpec> nts;
    std::unordered_map<Term*, unsigned> nt_index;

    explicit sygus_grammar_ref(context& c) : object(c) {}
    ~sygus_grammar_ref() override = default;
};

struct sygus_ref final : public object {
    std::unique_ptr<HelixSolver> hs;
    std::unique_ptr<TimeoutHandler> timeout;
    std::unique_ptr<sygus::SygusSolver> sygus;
    std::string logic_name;

    // Context -> isolated SyGuS Theory mappings
    std::unordered_map<FunctionSymbol*, FunctionSymbol*> fun_ctx_to_dst;
    std::unordered_map<FunctionSymbol*, FunctionSymbol*> fun_dst_to_ctx;
    std::vector<std::pair<Term*, TermVariable*>> sygus_vars; // (ctx 0-ary term, dst TermVariable*)
    std::unordered_map<Term*, TermVariable*> sygus_var_map;

    // Optional ctx-side formal param terms per synth-fun (aligned with sygus->synth_funs())
    std::vector<std::vector<Term*>> synth_fun_ctx_params;

    struct ScopeMark {
        size_t vars_size = 0;
        size_t synth_params_size = 0;
    };
    std::vector<ScopeMark> scope_marks;

    sygus_ref(context& c, std::string logic)
        : object(c),
          hs(std::make_unique<HelixSolver>()),
          timeout(std::make_unique<TimeoutHandler>()),
          logic_name(std::move(logic)) {
        init_backend();
    }

    ~sygus_ref() override {
        // Destroy SygusSolver before HelixSolver/Theory and TimeoutHandler.
        sygus.reset();
        timeout.reset();
        hs.reset();
    }

    void init_backend() {
        sygus.reset();
        hs = std::make_unique<HelixSolver>();
        hs->set_option(":print-success", false);
        hs->set_option(":continue-on-error", false);
        hs->set_option(":strict-logic-check", false);
        ctx().apply_config_to(*hs);
        if (!logic_name.empty()) {
            hs->set_logic(logic_name);
        } else {
            hs->theory().set_logic(Logics::all_logic());
        }
        sygus = std::make_unique<sygus::SygusSolver>(hs->theory(), hs->options(), timeout.get());
        fun_ctx_to_dst.clear();
        fun_dst_to_ctx.clear();
        sygus_vars.clear();
        sygus_var_map.clear();
        synth_fun_ctx_params.clear();
        scope_marks.clear();
    }
};

// Persistent abduction session registered as a context-owned object so
// `~context()` cleanly destroys it with zero leaks, while owning its own
// isolated `HelixSolver` arena so destruction of `solver_ref` can never leave
// a dangling `Theory&` inside `SygusAbductSolver`.
struct abduct_session_obj;

struct AbductSessionKey {
    context* ctx = nullptr;
    solver_ref* sr = nullptr;
    bool operator==(const AbductSessionKey& o) const noexcept {
        return ctx == o.ctx && sr == o.sr;
    }
};

struct AbductSessionKeyHash {
    size_t operator()(const AbductSessionKey& k) const noexcept {
        size_t h1 = std::hash<const void*>{}(k.ctx);
        size_t h2 = std::hash<const void*>{}(k.sr);
        return h1 ^ (h2 + 0x9e3779b97f4a7c15ULL + (h1 << 6) + (h1 >> 2));
    }
};

std::mutex& abduct_sessions_mutex() {
    static std::mutex m;
    return m;
}

std::unordered_map<AbductSessionKey, abduct_session_obj*, AbductSessionKeyHash>&
abduct_sessions_map() {
    static std::unordered_map<AbductSessionKey, abduct_session_obj*, AbductSessionKeyHash> mp;
    return mp;
}

struct abduct_session_obj final : public object {
    solver_ref* owner_sr = nullptr;
    const HelixSolver* solver_ptr = nullptr;
    uint64_t model_epoch = 0;
    unsigned stack_level = 0;
    std::vector<Term*> raw_assertions; // solver-arena assertion snapshot for staleness check
    bool active = false;

    std::unique_ptr<HelixSolver> arena;
    std::unique_ptr<TimeoutHandler> timeout;
    std::unique_ptr<sygus::SygusAbductSolver> abduct;
    std::unordered_map<FunctionSymbol*, FunctionSymbol*> arena_to_ctx_fun;

    abduct_session_obj(context& c, solver_ref* sr)
        : object(c), owner_sr(sr), timeout(std::make_unique<TimeoutHandler>()) {}

    ~abduct_session_obj() override {
        {
            std::lock_guard<std::mutex> lk(abduct_sessions_mutex());
            auto& mp = abduct_sessions_map();
            auto it = mp.find(AbductSessionKey{&ctx(), owner_sr});
            if (it != mp.end() && it->second == this) {
                mp.erase(it);
            }
        }
        // Destroy SygusAbductSolver before arena (which owns Theory&).
        abduct.reset();
        timeout.reset();
        arena.reset();
    }

    void reset_session() {
        abduct.reset();
        arena.reset();
        arena_to_ctx_fun.clear();
        raw_assertions.clear();
        solver_ptr = nullptr;
        model_epoch = 0;
        stack_level = 0;
        active = false;
    }
};

inline sygus_grammar_ref* to_sygus_grammar(Helix_sygus_grammar g) noexcept {
    return reinterpret_cast<sygus_grammar_ref*>(g);
}
inline Helix_sygus_grammar of_sygus_grammar(sygus_grammar_ref* g) noexcept {
    return reinterpret_cast<Helix_sygus_grammar>(g);
}
inline sygus_ref* to_sygus(Helix_sygus s) noexcept {
    return reinterpret_cast<sygus_ref*>(s);
}
inline Helix_sygus of_sygus(sygus_ref* s) noexcept {
    return reinterpret_cast<Helix_sygus>(s);
}

inline Helix_synth_status of_synth_status(SynthStatus st) noexcept {
    switch (st) {
        case SynthStatus::SOLUTION:    return HELIX_SYNTH_SOLUTION;
        case SynthStatus::NO_SOLUTION: return HELIX_SYNTH_NO_SOLUTION;
        case SynthStatus::UNKNOWN:     return HELIX_SYNTH_UNKNOWN;
    }
    return HELIX_SYNTH_UNKNOWN;
}

bool extract_symbol_term_name(context* ctx, Term* t, std::string& out_name) {
    if (!t) return false;
    while (t->is_annotated()) t = t->as_annot()->subterm();
    if (t->is_variable()) {
        out_name = std::string(t->as_var()->name());
        return true;
    }
    if (t->is_application()) {
        auto* app = t->as_app();
        if (app->num_params() == 0 && !app->function()->is_intern()) {
            out_name = std::string(ctx->decl_display_name(app->function()));
            return true;
        }
    }
    return false;
}

// Declares or reuses a FunctionSymbol in `ctx->theory()` matching `(name, params, ret)`,
// allocating a mangled overload if `name` already exists with a different signature.
FunctionSymbol* get_or_declare_ctx_fun(context* ctx,
                                       const std::string& name,
                                       std::span<Sort* const> param_sorts,
                                       Sort* ret_sort) {
    Theory& th = ctx->theory();
    if (FunctionSymbol* existing = th.lookup_declared_fun(name)) {
        if (existing->matches_signature(name, {}, param_sorts, ret_sort)) {
            return existing;
        }
        if (FunctionSymbol* ov = ctx->find_fun_overload(name, param_sorts, ret_sort)) {
            return ov;
        }
        std::string mangled;
        do {
            mangled = name + "!" + std::to_string(ctx->next_fresh_id());
        } while (th.lookup_declared_fun(mangled));
        FunctionSymbol* f = th.declare_fun(mangled, param_sorts, ret_sort);
        ctx->register_fun_overload(name, f, true);
        return f;
    }
    FunctionSymbol* f = th.declare_fun(name, param_sorts, ret_sort);
    ctx->register_fun_overload(name, f, false);
    return f;
}

// Replaces whole subterms according to `repl` (used for mapping 0-ary consts to TermVariables
// and vice versa across Theory arenas).
Term* replace_whole_terms(Theory& th,
                          Term* root,
                          const std::unordered_map<Term*, Term*>& repl) {
    if (!root || repl.empty()) return root;
    std::unordered_map<Term*, Term*> memo;
    auto rec = [&](auto&& self, Term* t) -> Term* {
        if (!t) return nullptr;
        if (auto rit = repl.find(t); rit != repl.end()) return rit->second;
        if (auto mit = memo.find(t); mit != memo.end()) return mit->second;
        Term* res = t;
        switch (t->kind()) {
            case TermKind::Constant:
            case TermKind::Variable:
                break;
            case TermKind::Application: {
                auto* app = t->as_app();
                if (app->num_params() == 0) break;
                std::vector<Term*> args;
                args.reserve(app->num_params());
                bool ch = false;
                for (Term* p : app->parameters()) {
                    Term* np = self(self, p);
                    ch |= (np != p);
                    args.push_back(np);
                }
                if (ch) res = th.term(app->function(), args);
                break;
            }
            case TermKind::Let:
                res = self(self, formula_unlet(t));
                break;
            case TermKind::Quantified: {
                auto* q = t->as_quant();
                Term* nb = self(self, q->subformula());
                if (nb != q->subformula()) {
                    res = th.quantified_formula(q->quantifier(), q->variables(), nb);
                }
                break;
            }
            case TermKind::Lambda: {
                auto* lm = t->as_lambda();
                Term* nb = self(self, lm->subterm());
                if (nb != lm->subterm()) res = th.lambda(lm->variables(), nb);
                break;
            }
            case TermKind::Annotated: {
                auto* at = t->as_annot();
                Term* ns = self(self, at->subterm());
                if (ns != at->subterm()) res = th.annotated_term(at->annotations(), ns);
                break;
            }
            case TermKind::Match: {
                auto* mt = t->as_match();
                bool ch = false;
                Term* nd = self(self, mt->data_term());
                ch |= (nd != mt->data_term());
                std::vector<MatchTerm::Case> cases(mt->cases().begin(), mt->cases().end());
                for (auto& cs : cases) {
                    Term* nb = self(self, cs.body);
                    ch |= (nb != cs.body);
                    cs.body = nb;
                }
                if (ch) res = th.match(nd, cases);
                break;
            }
        }
        memo[t] = res;
        return res;
    };
    return rec(rec, root);
}

// Translates a `sygus_grammar_ref` (ctx terms) into a native `sygus::SygusGrammar` in `dst_th`.
// When `for_abduction == false`, `gref->bound_vars` become `formal_params` (`TermVariable*`s)
// aligned with `out_formal_params`. When `for_abduction == true`, `formal_params` is left empty
// and `bound_vars` are translated as 0-ary SMT constants so `SygusAbductSolver` generalizes and
// maps them back to the original assertion symbols automatically.
bool build_native_grammar(context* ctx,
                          const sygus_grammar_ref& gref,
                          Theory& dst_th,
                          translator& tr,
                          bool for_abduction,
                          sygus::SygusGrammar& out_g,
                          std::vector<TermVariable*>& out_formal_params) {
    out_g = sygus::SygusGrammar{};
    out_formal_params.clear();

    if (gref.nts.empty()) {
        ctx->set_error(HELIX_INVALID_ARG, "SyGuS grammar has no nonterminals");
        return false;
    }

    std::unordered_map<Term*, TermVariable*> bvar_to_fp;
    if (!for_abduction) {
        out_formal_params.reserve(gref.bound_vars.size());
        for (size_t i = 0; i < gref.bound_vars.size(); ++i) {
            Term* bv = gref.bound_vars[i];
            std::string nm;
            if (!extract_symbol_term_name(ctx, bv, nm)) {
                nm = "x" + std::to_string(i);
            }
            Sort* ds = tr.translate_sort(bv->sort());
            TermVariable* fp = dst_th.create_term_variable(nm, ds);
            out_formal_params.push_back(fp);
            bvar_to_fp[bv] = fp;
        }
        out_g.formal_params = out_formal_params;
    }

    // Register all nonterminals first (supports forward references across NTs).
    std::unordered_map<Term*, sygus::NtId> nt_map;
    for (const auto& nt : gref.nts) {
        Sort* ds = tr.translate_sort(nt.sort);
        sygus::NtId id = out_g.add_nonterminal(nt.name, ds);
        nt_map[nt.nt_term] = id;
    }
    out_g.start_nt = 0;

    // Convert each NT's production rules.
    for (sygus::NtId nt_id = 0; nt_id < gref.nts.size(); ++nt_id) {
        const auto& nt = gref.nts[nt_id];
        Sort* dst_nt_sort = out_g.nt(nt_id).sort;
        for (const auto& rspec : nt.rules) {
            if (rspec.kind == GrammarRuleSpec::Kind::ANY_CONSTANT) {
                out_g.add_rule(nt_id, sygus::GrammarRule::make_any_constant());
                continue;
            }
            if (rspec.kind == GrammarRuleSpec::Kind::OP_APP) {
                std::vector<sygus::NtId> child_nts;
                std::vector<Sort*> arg_sorts;
                child_nts.reserve(rspec.op_arg_nts.size());
                arg_sorts.reserve(rspec.op_arg_nts.size());
                for (unsigned cid : rspec.op_arg_nts) {
                    child_nts.push_back(static_cast<sygus::NtId>(cid));
                    arg_sorts.push_back(out_g.nt(cid).sort);
                }
                FunctionSymbol* dst_fn = nullptr;
                try {
                    dst_fn = dst_th.get_function_with_result(
                        rspec.op_name, {}, dst_nt_sort, arg_sorts);
                } catch (...) {
                    dst_fn = dst_th.get_function(rspec.op_name, arg_sorts);
                }
                if (dst_fn) {
                    out_g.add_rule(nt_id, sygus::GrammarRule::make_op(
                                              dst_fn, std::move(child_nts)));
                } else {
                    out_g.add_rule(nt_id, sygus::GrammarRule::make_op(
                                              rspec.op_name, std::move(child_nts), {},
                                              dst_nt_sort));
                }
                continue;
            }
            if (rspec.kind == GrammarRuleSpec::Kind::ANY_VARIABLE) {
                if (for_abduction) {
                    for (Term* bv : gref.bound_vars) {
                        Sort* ds = tr.translate_sort(bv->sort())->real_sort();
                        if (ds->equals_sort(dst_nt_sort->real_sort())) {
                            out_g.add_rule(nt_id, sygus::GrammarRule::make_constant(
                                                      tr.translate_term(bv)));
                        }
                    }
                } else {
                    for (TermVariable* fp : out_formal_params) {
                        if (fp->sort()->real_sort()->equals_sort(dst_nt_sort->real_sort())) {
                            out_g.add_rule(nt_id, sygus::GrammarRule::make_var(fp));
                        }
                    }
                }
                continue;
            }

            Term* rt = rspec.term;
            while (rt && rt->is_annotated()) rt = rt->as_annot()->subterm();
            if (!rt) continue;

            // Case 1: Direct chain rule `NT_a -> NT_b`.
            if (auto nit = nt_map.find(rt); nit != nt_map.end()) {
                out_g.add_rule(nt_id, sygus::GrammarRule::make_chain(
                                          dst_th, dst_nt_sort, nit->second));
                continue;
            }

            // Case 2: Direct formal parameter variable `NT -> x`.
            if (!for_abduction) {
                if (auto bit = bvar_to_fp.find(rt); bit != bvar_to_fp.end()) {
                    out_g.add_rule(nt_id, sygus::GrammarRule::make_var(bit->second));
                    continue;
                }
            }

            // Case 3: Direct operator application `op(NT_1, ..., NT_k)` where every child is an NT.
            if (rt->is_application()) {
                auto* app = rt->as_app();
                FunctionSymbol* fn = app->function();
                if (app->num_params() > 0 && !fn->is_defined()) {
                    bool all_nts = true;
                    std::vector<sygus::NtId> child_nts;
                    child_nts.reserve(app->num_params());
                    for (Term* p : app->parameters()) {
                        Term* up = p;
                        while (up && up->is_annotated()) up = up->as_annot()->subterm();
                        auto nit = nt_map.find(up);
                        if (nit == nt_map.end()) {
                            all_nts = false;
                            break;
                        }
                        child_nts.push_back(nit->second);
                    }
                    if (all_nts) {
                        FunctionSymbol* dst_fn = tr.translate_fun(fn);
                        out_g.add_rule(nt_id, sygus::GrammarRule::make_op(
                                                  dst_fn, std::move(child_nts)));
                        continue;
                    }
                }
            }

            // Case 4: General template / ground constant / compound expression over bound vars & NTs.
            std::vector<TermVariable*> slots;
            std::vector<sygus::NtId> arg_nts;
            auto convert_rec = [&](auto&& self, Term* cur) -> Term* {
                if (!cur) return nullptr;
                while (cur->is_annotated()) cur = cur->as_annot()->subterm();
                if (auto nit = nt_map.find(cur); nit != nt_map.end()) {
                    Sort* ds = out_g.nt(nit->second).sort;
                    TermVariable* slot = dst_th.create_fresh_term_variable("__sygus_slot", ds);
                    slots.push_back(slot);
                    arg_nts.push_back(nit->second);
                    return slot;
                }
                if (!for_abduction) {
                    if (auto bit = bvar_to_fp.find(cur); bit != bvar_to_fp.end()) {
                        return bit->second;
                    }
                }
                if (cur->is_application()) {
                    auto* app = cur->as_app();
                    if (app->num_params() > 0) {
                        std::vector<Term*> cargs;
                        cargs.reserve(app->num_params());
                        for (Term* p : app->parameters()) cargs.push_back(self(self, p));
                        FunctionSymbol* dst_fn = tr.translate_fun(app->function());
                        return dst_th.term(dst_fn, cargs);
                    }
                } else if (cur->is_let()) {
                    return self(self, formula_unlet(cur));
                }
                return tr.translate_term(cur);
            };

            Term* dst_payload = convert_rec(convert_rec, rt);
            if (slots.empty()) {
                if (dst_payload->is_variable()) {
                    out_g.add_rule(nt_id, sygus::GrammarRule::make_var(dst_payload));
                } else if (dst_payload->free_vars().empty()) {
                    out_g.add_rule(nt_id, sygus::GrammarRule::make_constant(dst_payload));
                } else {
                    out_g.add_rule(nt_id, sygus::GrammarRule::make_template(dst_payload, {}, {}));
                }
            } else {
                out_g.add_rule(nt_id, sygus::GrammarRule::make_template(
                                          dst_payload, std::move(slots), std::move(arg_nts)));
            }
        }
    }
    return true;
}

void bind_sygus_funs_in(const sygus_ref* sr, translator& tr) {
    for (const auto& [cf, df] : sr->fun_ctx_to_dst) {
        tr.bind_fun(cf, df);
    }
}

void bind_sygus_funs_out(const sygus_ref* sr, translator& tr) {
    for (const auto& [df, cf] : sr->fun_dst_to_ctx) {
        tr.bind_fun(df, cf);
    }
}

// Translates a ctx formula into `sr->hs->theory()`, binding synth/defined functions and
// substituting all declared SyGuS variables to their universal `TermVariable*`s.
Term* translate_sygus_formula(context* ctx, sygus_ref* sr, Term* ctx_fml) {
    translator tr(ctx->theory(), sr->hs->theory());
    bind_sygus_funs_in(sr, tr);
    Term* dst = tr.translate_term(ctx_fml);
    if (!sr->sygus_vars.empty()) {
        std::unordered_map<Term*, Term*> var_repl;
        var_repl.reserve(sr->sygus_vars.size() * 2 + 1);
        for (const auto& [cv, dtv] : sr->sygus_vars) {
            Term* dconst = tr.translate_term(cv);
            if (dconst && dtv) var_repl[dconst] = dtv;
        }
        dst = replace_whole_terms(sr->hs->theory(), dst, var_repl);
    }
    return dst;
}

FunctionSymbol* ensure_defined_fun_for_inv(context* ctx, sygus_ref* sr, FunctionSymbol* ctx_fn) {
    if (auto it = sr->fun_ctx_to_dst.find(ctx_fn); it != sr->fun_ctx_to_dst.end()) {
        return it->second;
    }
    // Check if ctx_fn was registered via Helix_add_rec_def.
    if (const rec_def* rd = ctx->find_rec(ctx_fn); rd && rd->defined && rd->body) {
        Theory& dth = sr->hs->theory();
        translator tr(ctx->theory(), dth);
        bind_sygus_funs_in(sr, tr);
        std::vector<TermVariable*> dvars;
        dvars.reserve(rd->vars.size());
        for (TermVariable* v : rd->vars) {
            Term* tv = tr.translate_term(v);
            if (!tv || !tv->is_variable()) return nullptr;
            dvars.push_back(tv->as_var());
        }
        Term* dbody = tr.translate_term(rd->body);
        Sort* dret = tr.translate_sort(ctx_fn->return_sort());
        std::string nm(ctx->decl_display_name(ctx_fn));
        FunctionSymbol* dfn = dth.define_fun(nm, dvars, dret, dbody);
        sr->fun_ctx_to_dst[ctx_fn] = dfn;
        sr->fun_dst_to_ctx[dfn] = ctx_fn;
        return dfn;
    }
    return nullptr;
}

// Shared implementation for Helix_sygus_synth_fun and Helix_sygus_synth_inv.
Helix_func_decl synth_fun_impl(Helix_context c,
                               Helix_sygus sy,
                               Helix_string name,
                               unsigned num_params,
                               Helix_sort const param_sorts[],
                               Sort* ctx_ret_sort,
                               Helix_sygus_grammar opt_grammar,
                               bool is_inv) {
    auto* ctx = to_ctx(c);
    auto* sr = to_sygus(sy);
    if (!name || !*name) {
        ctx->set_error(HELIX_INVALID_ARG, "empty synth-fun name");
        return nullptr;
    }
    if (num_params > 0 && !param_sorts) {
        ctx->set_error(HELIX_INVALID_ARG, "null param_sorts array");
        return nullptr;
    }

    std::vector<Sort*> ctx_psorts;
    ctx_psorts.reserve(num_params);
    for (unsigned i = 0; i < num_params; ++i) {
        Sort* ps = get_sort(c, param_sorts[i]);
        if (!ps) return nullptr;
        ctx_psorts.push_back(ps);
    }

    Theory& dth = sr->hs->theory();
    translator tr(ctx->theory(), dth);
    bind_sygus_funs_in(sr, tr);

    std::vector<Sort*> dst_psorts;
    dst_psorts.reserve(num_params);
    for (Sort* ps : ctx_psorts) dst_psorts.push_back(tr.translate_sort(ps));
    Sort* dst_ret = tr.translate_sort(ctx_ret_sort);

    std::vector<TermVariable*> dst_params;
    std::vector<Term*> ctx_param_terms;
    sygus::SygusGrammar native_g;
    const sygus::SygusGrammar* g_ptr = nullptr;

    if (opt_grammar) {
        auto* gref = to_sygus_grammar(opt_grammar);
        if (&gref->ctx() != ctx) {
            ctx->set_error(HELIX_INVALID_ARG, "grammar belongs to a different context");
            return nullptr;
        }
        if (gref->bound_vars.size() != num_params) {
            ctx->set_error(HELIX_INVALID_ARG,
                           "grammar bound variable count does not match synth_fun arity");
            return nullptr;
        }
        for (unsigned i = 0; i < num_params; ++i) {
            if (!gref->bound_vars[i]->sort()->real_sort()->equals_sort(
                    ctx_psorts[i]->real_sort())) {
                ctx->set_error(HELIX_SORT_ERROR,
                               "grammar bound variable sort does not match synth_fun parameter sort");
                return nullptr;
            }
        }
        if (!build_native_grammar(ctx, *gref, dth, tr, /*for_abduction=*/false,
                                  native_g, dst_params)) {
            return nullptr;
        }
        if (!native_g.start_sort() ||
            !native_g.start_sort()->real_sort()->equals_sort(dst_ret->real_sort())) {
            ctx->set_error(HELIX_SORT_ERROR,
                           "grammar start nonterminal sort does not match synth_fun return sort");
            return nullptr;
        }
        g_ptr = &native_g;
        ctx_param_terms = gref->bound_vars;
    } else {
        dst_params.reserve(num_params);
        for (unsigned i = 0; i < num_params; ++i) {
            dst_params.push_back(dth.create_term_variable("x" + std::to_string(i), dst_psorts[i]));
        }
    }

    FunctionSymbol* dst_fn = is_inv
        ? sr->sygus->synth_inv(name, dst_params, g_ptr)
        : sr->sygus->synth_fun(name, dst_params, dst_ret, g_ptr);
    if (!dst_fn) {
        ctx->set_error(HELIX_INTERNAL_FATAL, "failed to declare synth function");
        return nullptr;
    }

    FunctionSymbol* ctx_fn = get_or_declare_ctx_fun(ctx, name, ctx_psorts, ctx_ret_sort);
    sr->fun_ctx_to_dst[ctx_fn] = dst_fn;
    sr->fun_dst_to_ctx[dst_fn] = ctx_fn;
    sr->synth_fun_ctx_params.push_back(std::move(ctx_param_terms));
    return of_fun_ref(ctx->wrap_fun(ctx_fn));
}

sygus::RewriteLevel to_abduct_rewrite_level(SygusRewriterMode m) noexcept {
    switch (m) {
        case SygusRewriterMode::NONE:     return sygus::RewriteLevel::NONE;
        case SygusRewriterMode::BASIC:    return sygus::RewriteLevel::BASIC;
        case SygusRewriterMode::EXTENDED: return sygus::RewriteLevel::EXTENDED;
    }
    return sygus::RewriteLevel::EXTENDED;
}

abduct_session_obj* get_or_create_abduct_session(context* ctx, solver_ref* sr) {
    std::lock_guard<std::mutex> lk(abduct_sessions_mutex());
    auto& mp = abduct_sessions_map();
    AbductSessionKey key{ctx, sr};
    if (auto it = mp.find(key); it != mp.end()) {
        return it->second;
    }
    auto* obj = new abduct_session_obj(*ctx, sr);
    mp.emplace(key, obj);
    return obj;
}

abduct_session_obj* find_abduct_session(context* ctx, solver_ref* sr) {
    std::lock_guard<std::mutex> lk(abduct_sessions_mutex());
    auto& mp = abduct_sessions_map();
    auto it = mp.find(AbductSessionKey{ctx, sr});
    return it == mp.end() ? nullptr : it->second;
}

Term* translate_abduct_back(context* ctx, abduct_session_obj* sess, Term* arena_abduct) {
    if (!arena_abduct) return nullptr;
    translator tr_back(sess->arena->theory(), ctx->theory());
    for (const auto& [af, cf] : sess->arena_to_ctx_fun) {
        tr_back.bind_fun(af, cf);
    }
    return tr_back.translate_term(arena_abduct);
}

} // namespace

extern "C" {

// =========================================================================
// SyGuS Grammar C API
// =========================================================================

Helix_sygus_grammar HELIX_API Helix_mk_sygus_grammar(Helix_context c,
                                                     unsigned num_bound_vars,
                                                     Helix_ast const bound_vars[]) {
    HELIX_RESET_ERR_RET(c, nullptr);
    if (num_bound_vars > 0 && !bound_vars) {
        to_ctx(c)->set_error(HELIX_INVALID_ARG, "null bound_vars array");
        return nullptr;
    }
    HELIX_API_TRY
        auto* ctx = to_ctx(c);
        std::vector<Term*> bvars;
        bvars.reserve(num_bound_vars);
        for (unsigned i = 0; i < num_bound_vars; ++i) {
            Term* t = get_term(c, bound_vars[i]);
            if (!t) return nullptr;
            std::string nm;
            if (!extract_symbol_term_name(ctx, t, nm)) {
                ctx->set_error(HELIX_INVALID_ARG,
                               "grammar bound variable must be a constant or variable AST");
                return nullptr;
            }
            bvars.push_back(t);
        }
        auto* g = new sygus_grammar_ref(*ctx);
        g->bound_vars = std::move(bvars);
        return of_sygus_grammar(g);
    HELIX_API_CATCH(c, nullptr)
}

void HELIX_API Helix_sygus_grammar_inc_ref(Helix_context, Helix_sygus_grammar g) {
    if (g) to_sygus_grammar(g)->inc_ref();
}

void HELIX_API Helix_sygus_grammar_dec_ref(Helix_context, Helix_sygus_grammar g) {
    if (g) to_sygus_grammar(g)->dec_ref();
}

unsigned HELIX_API Helix_sygus_grammar_add_nt(Helix_context c, Helix_sygus_grammar g,
                                              Helix_ast nt) {
    HELIX_RESET_ERR_RET(c, 0);
    if (!g) { to_ctx(c)->set_error(HELIX_INVALID_ARG, "null grammar handle"); return 0; }
    HELIX_API_TRY
        auto* ctx = to_ctx(c);
        auto* gref = to_sygus_grammar(g);
        if (&gref->ctx() != ctx) {
            ctx->set_error(HELIX_INVALID_ARG, "grammar belongs to a different context");
            return 0;
        }
        Term* t = get_term(c, nt);
        if (!t) return 0;
        std::string nm;
        if (!extract_symbol_term_name(ctx, t, nm)) {
            ctx->set_error(HELIX_INVALID_ARG,
                           "grammar nonterminal must be a constant or variable AST");
            return 0;
        }
        if (auto it = gref->nt_index.find(t); it != gref->nt_index.end()) {
            return it->second;
        }
        unsigned id = static_cast<unsigned>(gref->nts.size());
        gref->nts.push_back(GrammarNtSpec{t, std::move(nm), t->sort(), {}});
        gref->nt_index.emplace(t, id);
        return id;
    HELIX_API_CATCH(c, 0)
}

void HELIX_API Helix_sygus_grammar_add_rule(Helix_context c, Helix_sygus_grammar g,
                                            Helix_ast nt, Helix_ast rule) {
    HELIX_RESET_ERR(c);
    if (!g) { to_ctx(c)->set_error(HELIX_INVALID_ARG, "null grammar handle"); return; }
    HELIX_API_TRY
        auto* ctx = to_ctx(c);
        auto* gref = to_sygus_grammar(g);
        if (&gref->ctx() != ctx) {
            ctx->set_error(HELIX_INVALID_ARG, "grammar belongs to a different context");
            return;
        }
        Term* nt_t = get_term(c, nt);
        Term* r_t = get_term(c, rule);
        if (!nt_t || !r_t) return;
        auto it = gref->nt_index.find(nt_t);
        if (it == gref->nt_index.end()) {
            ctx->set_error(HELIX_INVALID_ARG, "nonterminal not registered in grammar");
            return;
        }
        if (!r_t->sort()->real_sort()->equals_sort(nt_t->sort()->real_sort())) {
            ctx->set_error(HELIX_SORT_ERROR,
                           "grammar rule sort does not match nonterminal sort");
            return;
        }
        gref->nts[it->second].rules.push_back(
            GrammarRuleSpec{GrammarRuleSpec::Kind::TERM, r_t, {}, {}});
    HELIX_API_CATCH_VOID(c)
}

void HELIX_API Helix_sygus_grammar_add_op_rule(Helix_context c, Helix_sygus_grammar g,
                                               Helix_ast nt, Helix_string op_name,
                                               unsigned num_args, Helix_ast const arg_nts[]) {
    HELIX_RESET_ERR(c);
    if (!g || !op_name || !*op_name) {
        to_ctx(c)->set_error(HELIX_INVALID_ARG, "null grammar handle or empty operator name");
        return;
    }
    if (num_args > 0 && !arg_nts) {
        to_ctx(c)->set_error(HELIX_INVALID_ARG, "null arg_nts array");
        return;
    }
    HELIX_API_TRY
        auto* ctx = to_ctx(c);
        auto* gref = to_sygus_grammar(g);
        if (&gref->ctx() != ctx) {
            ctx->set_error(HELIX_INVALID_ARG, "grammar belongs to a different context");
            return;
        }
        Term* nt_t = get_term(c, nt);
        if (!nt_t) return;
        auto it = gref->nt_index.find(nt_t);
        if (it == gref->nt_index.end()) {
            ctx->set_error(HELIX_INVALID_ARG, "nonterminal not registered in grammar");
            return;
        }
        std::vector<unsigned> cids;
        cids.reserve(num_args);
        for (unsigned i = 0; i < num_args; ++i) {
            Term* at = get_term(c, arg_nts[i]);
            if (!at) return;
            auto ait = gref->nt_index.find(at);
            if (ait == gref->nt_index.end()) {
                ctx->set_error(HELIX_INVALID_ARG, "child nonterminal not registered in grammar");
                return;
            }
            cids.push_back(ait->second);
        }
        gref->nts[it->second].rules.push_back(
            GrammarRuleSpec{GrammarRuleSpec::Kind::OP_APP, nullptr, std::string(op_name),
                            std::move(cids)});
    HELIX_API_CATCH_VOID(c)
}

void HELIX_API Helix_sygus_grammar_add_any_constant(Helix_context c, Helix_sygus_grammar g,
                                                    Helix_ast nt) {
    HELIX_RESET_ERR(c);
    if (!g) { to_ctx(c)->set_error(HELIX_INVALID_ARG, "null grammar handle"); return; }
    HELIX_API_TRY
        auto* ctx = to_ctx(c);
        auto* gref = to_sygus_grammar(g);
        if (&gref->ctx() != ctx) {
            ctx->set_error(HELIX_INVALID_ARG, "grammar belongs to a different context");
            return;
        }
        Term* nt_t = get_term(c, nt);
        if (!nt_t) return;
        auto it = gref->nt_index.find(nt_t);
        if (it == gref->nt_index.end()) {
            ctx->set_error(HELIX_INVALID_ARG, "nonterminal not registered in grammar");
            return;
        }
        gref->nts[it->second].rules.push_back(
            GrammarRuleSpec{GrammarRuleSpec::Kind::ANY_CONSTANT, nullptr, {}, {}});
    HELIX_API_CATCH_VOID(c)
}

void HELIX_API Helix_sygus_grammar_add_any_variable(Helix_context c, Helix_sygus_grammar g,
                                                    Helix_ast nt) {
    HELIX_RESET_ERR(c);
    if (!g) { to_ctx(c)->set_error(HELIX_INVALID_ARG, "null grammar handle"); return; }
    HELIX_API_TRY
        auto* ctx = to_ctx(c);
        auto* gref = to_sygus_grammar(g);
        if (&gref->ctx() != ctx) {
            ctx->set_error(HELIX_INVALID_ARG, "grammar belongs to a different context");
            return;
        }
        Term* nt_t = get_term(c, nt);
        if (!nt_t) return;
        auto it = gref->nt_index.find(nt_t);
        if (it == gref->nt_index.end()) {
            ctx->set_error(HELIX_INVALID_ARG, "nonterminal not registered in grammar");
            return;
        }
        gref->nts[it->second].rules.push_back(
            GrammarRuleSpec{GrammarRuleSpec::Kind::ANY_VARIABLE, nullptr, {}, {}});
    HELIX_API_CATCH_VOID(c)
}

Helix_string HELIX_API Helix_sygus_grammar_to_string(Helix_context c, Helix_sygus_grammar g) {
    HELIX_RESET_ERR_RET(c, "");
    if (!g) { to_ctx(c)->set_error(HELIX_INVALID_ARG, "null grammar handle"); return ""; }
    HELIX_API_TRY
        auto* ctx = to_ctx(c);
        auto* gref = to_sygus_grammar(g);
        if (&gref->ctx() != ctx) {
            ctx->set_error(HELIX_INVALID_ARG, "grammar belongs to a different context");
            return "";
        }
        if (gref->nts.empty()) {
            return ctx->mk_external_string("(() ())");
        }
        HelixSolver tmp;
        tmp.theory().set_logic(Logics::all_logic());
        translator tr(ctx->theory(), tmp.theory());
        sygus::SygusGrammar native_g;
        std::vector<TermVariable*> fps;
        if (!build_native_grammar(ctx, *gref, tmp.theory(), tr, /*for_abduction=*/false,
                                  native_g, fps)) {
            return "";
        }
        return ctx->mk_external_string(native_g.to_string());
    HELIX_API_CATCH(c, "")
}

// =========================================================================
// SyGuS Solver C API
// =========================================================================

Helix_sygus HELIX_API Helix_mk_sygus(Helix_context c) {
    HELIX_RESET_ERR_RET(c, nullptr);
    HELIX_API_TRY
        auto* ctx = to_ctx(c);
        auto* sy = new sygus_ref(*ctx, "");
        return of_sygus(sy);
    HELIX_API_CATCH(c, nullptr)
}

Helix_sygus HELIX_API Helix_mk_sygus_for_logic(Helix_context c, Helix_string logic) {
    HELIX_RESET_ERR_RET(c, nullptr);
    HELIX_API_TRY
        auto* ctx = to_ctx(c);
        std::string lg = (logic && *logic) ? std::string(logic) : "";
        auto* sy = new sygus_ref(*ctx, std::move(lg));
        return of_sygus(sy);
    HELIX_API_CATCH(c, nullptr)
}

void HELIX_API Helix_sygus_inc_ref(Helix_context, Helix_sygus sy) {
    if (sy) to_sygus(sy)->inc_ref();
}

void HELIX_API Helix_sygus_dec_ref(Helix_context, Helix_sygus sy) {
    if (sy) to_sygus(sy)->dec_ref();
}

void HELIX_API Helix_sygus_set_params(Helix_context c, Helix_sygus sy, Helix_params p) {
    HELIX_RESET_ERR(c);
    if (!sy || !p) {
        to_ctx(c)->set_error(HELIX_INVALID_ARG, "null sygus or params handle");
        return;
    }
    HELIX_API_TRY
        auto* ctx = to_ctx(c);
        auto* sr = to_sygus(sy);
        if (&sr->ctx() != ctx) {
            ctx->set_error(HELIX_INVALID_ARG, "sygus handle belongs to a different context");
            return;
        }
        param_descrs_ref* d = mk_solver_param_descrs(ctx);
        bool ok = validate_params(ctx, to_params(p)->entries, *d);
        if (ctx->user_ref_count()) { d->inc_ref(); d->dec_ref(); }
        if (!ok) return;
        ctx->apply_params(*sr->hs, *to_params(p));
    HELIX_API_CATCH_VOID(c)
}

Helix_ast HELIX_API Helix_sygus_declare_var(Helix_context c, Helix_sygus sy,
                                            Helix_string name, Helix_sort sort) {
    HELIX_RESET_ERR_RET(c, nullptr);
    if (!sy || !name || !*name) {
        to_ctx(c)->set_error(HELIX_INVALID_ARG, "null sygus handle or empty var name");
        return nullptr;
    }
    HELIX_API_TRY
        auto* ctx = to_ctx(c);
        auto* sr = to_sygus(sy);
        if (&sr->ctx() != ctx) {
            ctx->set_error(HELIX_INVALID_ARG, "sygus handle belongs to a different context");
            return nullptr;
        }
        Sort* cs = get_sort(c, sort);
        if (!cs) return nullptr;
        FunctionSymbol* cfn = get_or_declare_ctx_fun(ctx, name, {}, cs);
        Term* cv = ctx->theory().term(cfn);
        if (!sr->sygus_var_map.count(cv)) {
            translator tr(ctx->theory(), sr->hs->theory());
            Sort* ds = tr.translate_sort(cs);
            TermVariable* dtv = sr->sygus->declare_sygus_var(name, ds);
            sr->sygus_vars.emplace_back(cv, dtv);
            sr->sygus_var_map.emplace(cv, dtv);
        }
        return of_ast_ref(ctx->wrap_term(cv));
    HELIX_API_CATCH(c, nullptr)
}

void HELIX_API Helix_sygus_declare_var_ast(Helix_context c, Helix_sygus sy, Helix_ast var) {
    HELIX_RESET_ERR(c);
    if (!sy) { to_ctx(c)->set_error(HELIX_INVALID_ARG, "null sygus handle"); return; }
    HELIX_API_TRY
        auto* ctx = to_ctx(c);
        auto* sr = to_sygus(sy);
        if (&sr->ctx() != ctx) {
            ctx->set_error(HELIX_INVALID_ARG, "sygus handle belongs to a different context");
            return;
        }
        Term* cv = get_term(c, var);
        if (!cv) return;
        std::string nm;
        if (!extract_symbol_term_name(ctx, cv, nm)) {
            ctx->set_error(HELIX_INVALID_ARG,
                           "sygus variable must be a 0-ary constant or variable AST");
            return;
        }
        if (!sr->sygus_var_map.count(cv)) {
            translator tr(ctx->theory(), sr->hs->theory());
            Sort* ds = tr.translate_sort(cv->sort());
            TermVariable* dtv = sr->sygus->declare_sygus_var(nm, ds);
            sr->sygus_vars.emplace_back(cv, dtv);
            sr->sygus_var_map.emplace(cv, dtv);
        }
    HELIX_API_CATCH_VOID(c)
}

Helix_func_decl HELIX_API Helix_sygus_synth_fun(Helix_context c, Helix_sygus sy,
                                                Helix_string name,
                                                unsigned num_params,
                                                Helix_sort const param_sorts[],
                                                Helix_sort ret_sort,
                                                Helix_sygus_grammar opt_grammar) {
    HELIX_RESET_ERR_RET(c, nullptr);
    if (!sy) { to_ctx(c)->set_error(HELIX_INVALID_ARG, "null sygus handle"); return nullptr; }
    HELIX_API_TRY
        auto* ctx = to_ctx(c);
        if (&to_sygus(sy)->ctx() != ctx) {
            ctx->set_error(HELIX_INVALID_ARG, "sygus handle belongs to a different context");
            return nullptr;
        }
        Sort* rsort = get_sort(c, ret_sort);
        if (!rsort) return nullptr;
        return synth_fun_impl(c, sy, name, num_params, param_sorts, rsort, opt_grammar, false);
    HELIX_API_CATCH(c, nullptr)
}

Helix_func_decl HELIX_API Helix_sygus_synth_inv(Helix_context c, Helix_sygus sy,
                                                Helix_string name,
                                                unsigned num_params,
                                                Helix_sort const param_sorts[],
                                                Helix_sygus_grammar opt_grammar) {
    HELIX_RESET_ERR_RET(c, nullptr);
    if (!sy) { to_ctx(c)->set_error(HELIX_INVALID_ARG, "null sygus handle"); return nullptr; }
    HELIX_API_TRY
        auto* ctx = to_ctx(c);
        if (&to_sygus(sy)->ctx() != ctx) {
            ctx->set_error(HELIX_INVALID_ARG, "sygus handle belongs to a different context");
            return nullptr;
        }
        return synth_fun_impl(c, sy, name, num_params, param_sorts,
                              ctx->theory().bool_sort(), opt_grammar, true);
    HELIX_API_CATCH(c, nullptr)
}

Helix_func_decl HELIX_API Helix_sygus_define_fun(Helix_context c, Helix_sygus sy,
                                                 Helix_string name,
                                                 unsigned num_params,
                                                 Helix_ast const params[],
                                                 Helix_sort ret_sort,
                                                 Helix_ast body) {
    HELIX_RESET_ERR_RET(c, nullptr);
    if (!sy || !name || !*name) {
        to_ctx(c)->set_error(HELIX_INVALID_ARG, "null sygus handle or empty function name");
        return nullptr;
    }
    if (num_params > 0 && !params) {
        to_ctx(c)->set_error(HELIX_INVALID_ARG, "null params array");
        return nullptr;
    }
    HELIX_API_TRY
        auto* ctx = to_ctx(c);
        auto* sr = to_sygus(sy);
        if (&sr->ctx() != ctx) {
            ctx->set_error(HELIX_INVALID_ARG, "sygus handle belongs to a different context");
            return nullptr;
        }
        Sort* cret = get_sort(c, ret_sort);
        Term* cbody = get_term(c, body);
        if (!cret || !cbody) return nullptr;
        if (!cbody->sort()->real_sort()->equals_sort(cret->real_sort())) {
            ctx->set_error(HELIX_SORT_ERROR, "define_fun body sort does not match return sort");
            return nullptr;
        }

        std::vector<Term*> cparams;
        std::vector<Sort*> cpsorts;
        cparams.reserve(num_params);
        cpsorts.reserve(num_params);
        for (unsigned i = 0; i < num_params; ++i) {
            Term* pt = get_term(c, params[i]);
            if (!pt) return nullptr;
            std::string pnm;
            if (!extract_symbol_term_name(ctx, pt, pnm)) {
                ctx->set_error(HELIX_INVALID_ARG,
                               "define_fun parameter must be a constant or variable AST");
                return nullptr;
            }
            cparams.push_back(pt);
            cpsorts.push_back(pt->sort());
        }

        Theory& dth = sr->hs->theory();
        translator tr(ctx->theory(), dth);
        bind_sygus_funs_in(sr, tr);

        std::vector<TermVariable*> dparams;
        std::unordered_map<Term*, Term*> param_repl;
        dparams.reserve(num_params);
        for (unsigned i = 0; i < num_params; ++i) {
            std::string pnm;
            extract_symbol_term_name(ctx, cparams[i], pnm);
            TermVariable* dtv = dth.create_term_variable(pnm, tr.translate_sort(cpsorts[i]));
            dparams.push_back(dtv);
            param_repl[tr.translate_term(cparams[i])] = dtv;
        }
        Term* dbody = replace_whole_terms(dth, tr.translate_term(cbody), param_repl);
        Sort* dret = tr.translate_sort(cret);
        FunctionSymbol* dst_fn = dth.define_fun(name, dparams, dret, dbody);

        FunctionSymbol* ctx_fn = get_or_declare_ctx_fun(ctx, name, cpsorts, cret);
        sr->fun_ctx_to_dst[ctx_fn] = dst_fn;
        sr->fun_dst_to_ctx[dst_fn] = ctx_fn;
        return of_fun_ref(ctx->wrap_fun(ctx_fn));
    HELIX_API_CATCH(c, nullptr)
}

void HELIX_API Helix_sygus_add_constraint(Helix_context c, Helix_sygus sy, Helix_ast fml) {
    HELIX_RESET_ERR(c);
    if (!sy) { to_ctx(c)->set_error(HELIX_INVALID_ARG, "null sygus handle"); return; }
    HELIX_API_TRY
        auto* ctx = to_ctx(c);
        auto* sr = to_sygus(sy);
        if (&sr->ctx() != ctx) {
            ctx->set_error(HELIX_INVALID_ARG, "sygus handle belongs to a different context");
            return;
        }
        Term* t = get_term(c, fml);
        if (!t) return;
        if (!t->sort()->real_sort()->is_bool_sort()) {
            ctx->set_error(HELIX_SORT_ERROR, "sygus constraint must have sort Bool");
            return;
        }
        sr->sygus->add_constraint(translate_sygus_formula(ctx, sr, t));
    HELIX_API_CATCH_VOID(c)
}

void HELIX_API Helix_sygus_add_assume(Helix_context c, Helix_sygus sy, Helix_ast fml) {
    HELIX_RESET_ERR(c);
    if (!sy) { to_ctx(c)->set_error(HELIX_INVALID_ARG, "null sygus handle"); return; }
    HELIX_API_TRY
        auto* ctx = to_ctx(c);
        auto* sr = to_sygus(sy);
        if (&sr->ctx() != ctx) {
            ctx->set_error(HELIX_INVALID_ARG, "sygus handle belongs to a different context");
            return;
        }
        Term* t = get_term(c, fml);
        if (!t) return;
        if (!t->sort()->real_sort()->is_bool_sort()) {
            ctx->set_error(HELIX_SORT_ERROR, "sygus assumption must have sort Bool");
            return;
        }
        sr->sygus->add_assume(translate_sygus_formula(ctx, sr, t));
    HELIX_API_CATCH_VOID(c)
}

void HELIX_API Helix_sygus_add_inv_constraint(Helix_context c, Helix_sygus sy,
                                              Helix_func_decl inv,
                                              Helix_func_decl pre,
                                              Helix_func_decl trans,
                                              Helix_func_decl post) {
    HELIX_RESET_ERR(c);
    if (!sy) { to_ctx(c)->set_error(HELIX_INVALID_ARG, "null sygus handle"); return; }
    HELIX_API_TRY
        auto* ctx = to_ctx(c);
        auto* sr = to_sygus(sy);
        if (&sr->ctx() != ctx) {
            ctx->set_error(HELIX_INVALID_ARG, "sygus handle belongs to a different context");
            return;
        }
        FunctionSymbol* cinv = get_fun(c, inv);
        FunctionSymbol* cpre = get_fun(c, pre);
        FunctionSymbol* ctrans = get_fun(c, trans);
        FunctionSymbol* cpost = get_fun(c, post);
        if (!cinv || !cpre || !ctrans || !cpost) return;

        auto iit = sr->fun_ctx_to_dst.find(cinv);
        if (iit == sr->fun_ctx_to_dst.end()) {
            ctx->set_error(HELIX_INVALID_ARG, "inv is not a synth-inv of this SyGuS handle");
            return;
        }
        FunctionSymbol* dpre = ensure_defined_fun_for_inv(ctx, sr, cpre);
        FunctionSymbol* dtrans = ensure_defined_fun_for_inv(ctx, sr, ctrans);
        FunctionSymbol* dpost = ensure_defined_fun_for_inv(ctx, sr, cpost);
        if (!dpre || !dtrans || !dpost) {
            ctx->set_error(HELIX_INVALID_ARG,
                           "pre, trans, and post must be defined functions (use Helix_sygus_define_fun)");
            return;
        }
        sr->sygus->add_inv_constraint(iit->second, dpre, dtrans, dpost);
    HELIX_API_CATCH_VOID(c)
}

void HELIX_API Helix_sygus_push(Helix_context c, Helix_sygus sy) {
    HELIX_RESET_ERR(c);
    if (!sy) { to_ctx(c)->set_error(HELIX_INVALID_ARG, "null sygus handle"); return; }
    HELIX_API_TRY
        auto* sr = to_sygus(sy);
        if (&sr->ctx() != to_ctx(c)) {
            to_ctx(c)->set_error(HELIX_INVALID_ARG, "sygus handle belongs to a different context");
            return;
        }
        sr->scope_marks.push_back({sr->sygus_vars.size(), sr->synth_fun_ctx_params.size()});
        sr->sygus->push(1);
    HELIX_API_CATCH_VOID(c)
}

void HELIX_API Helix_sygus_pop(Helix_context c, Helix_sygus sy, unsigned n) {
    HELIX_RESET_ERR(c);
    if (!sy) { to_ctx(c)->set_error(HELIX_INVALID_ARG, "null sygus handle"); return; }
    if (n == 0) return;
    HELIX_API_TRY
        auto* sr = to_sygus(sy);
        if (&sr->ctx() != to_ctx(c)) {
            to_ctx(c)->set_error(HELIX_INVALID_ARG, "sygus handle belongs to a different context");
            return;
        }
        if (n > sr->scope_marks.size()) {
            to_ctx(c)->set_error(HELIX_INVALID_USAGE, "sygus pop count exceeds push depth");
            return;
        }
        sygus_ref::ScopeMark mark;
        for (unsigned i = 0; i < n; ++i) {
            mark = sr->scope_marks.back();
            sr->scope_marks.pop_back();
        }
        while (sr->sygus_vars.size() > mark.vars_size) {
            sr->sygus_var_map.erase(sr->sygus_vars.back().first);
            sr->sygus_vars.pop_back();
        }
        if (sr->synth_fun_ctx_params.size() > mark.synth_params_size) {
            sr->synth_fun_ctx_params.resize(mark.synth_params_size);
        }
        sr->sygus->pop(n);
    HELIX_API_CATCH_VOID(c)
}

void HELIX_API Helix_sygus_reset(Helix_context c, Helix_sygus sy) {
    HELIX_RESET_ERR(c);
    if (!sy) { to_ctx(c)->set_error(HELIX_INVALID_ARG, "null sygus handle"); return; }
    HELIX_API_TRY
        auto* sr = to_sygus(sy);
        if (&sr->ctx() != to_ctx(c)) {
            to_ctx(c)->set_error(HELIX_INVALID_ARG, "sygus handle belongs to a different context");
            return;
        }
        sr->init_backend();
    HELIX_API_CATCH_VOID(c)
}

Helix_synth_status HELIX_API Helix_sygus_check_synth(Helix_context c, Helix_sygus sy) {
    HELIX_RESET_ERR_RET(c, HELIX_SYNTH_UNKNOWN);
    if (!sy) {
        to_ctx(c)->set_error(HELIX_INVALID_ARG, "null sygus handle");
        return HELIX_SYNTH_UNKNOWN;
    }
    HELIX_API_TRY
        auto* sr = to_sygus(sy);
        if (&sr->ctx() != to_ctx(c)) {
            to_ctx(c)->set_error(HELIX_INVALID_ARG, "sygus handle belongs to a different context");
            return HELIX_SYNTH_UNKNOWN;
        }
        sr->timeout->clear_timeout();
        sr->timeout->reset_cancel();
        if (sr->hs->options().timeout_ms() > 0) {
            sr->timeout->set_timeout_ms(sr->hs->options().timeout_ms());
        }
        SynthResult res = sr->sygus->check_synth();
        return of_synth_status(res.status);
    HELIX_API_CATCH(c, HELIX_SYNTH_UNKNOWN)
}

Helix_synth_status HELIX_API Helix_sygus_check_synth_next(Helix_context c, Helix_sygus sy) {
    HELIX_RESET_ERR_RET(c, HELIX_SYNTH_UNKNOWN);
    if (!sy) {
        to_ctx(c)->set_error(HELIX_INVALID_ARG, "null sygus handle");
        return HELIX_SYNTH_UNKNOWN;
    }
    HELIX_API_TRY
        auto* sr = to_sygus(sy);
        if (&sr->ctx() != to_ctx(c)) {
            to_ctx(c)->set_error(HELIX_INVALID_ARG, "sygus handle belongs to a different context");
            return HELIX_SYNTH_UNKNOWN;
        }
        sr->timeout->clear_timeout();
        sr->timeout->reset_cancel();
        if (sr->hs->options().timeout_ms() > 0) {
            sr->timeout->set_timeout_ms(sr->hs->options().timeout_ms());
        }
        SynthResult res = sr->sygus->check_synth_next();
        return of_synth_status(res.status);
    HELIX_API_CATCH(c, HELIX_SYNTH_UNKNOWN)
}

unsigned HELIX_API Helix_sygus_get_num_solutions(Helix_context c, Helix_sygus sy) {
    HELIX_RESET_ERR_RET(c, 0);
    if (!sy) { to_ctx(c)->set_error(HELIX_INVALID_ARG, "null sygus handle"); return 0; }
    HELIX_API_TRY
        auto* sr = to_sygus(sy);
        if (&sr->ctx() != to_ctx(c)) {
            to_ctx(c)->set_error(HELIX_INVALID_ARG, "sygus handle belongs to a different context");
            return 0;
        }
        const SynthResult& lr = sr->sygus->last_result();
        if (lr.status != SynthStatus::SOLUTION) return 0;
        return static_cast<unsigned>(lr.solutions.size());
    HELIX_API_CATCH(c, 0)
}

Helix_ast HELIX_API Helix_sygus_get_solution(Helix_context c, Helix_sygus sy, unsigned idx) {
    HELIX_RESET_ERR_RET(c, nullptr);
    if (!sy) { to_ctx(c)->set_error(HELIX_INVALID_ARG, "null sygus handle"); return nullptr; }
    HELIX_API_TRY
        auto* ctx = to_ctx(c);
        auto* sr = to_sygus(sy);
        if (&sr->ctx() != ctx) {
            ctx->set_error(HELIX_INVALID_ARG, "sygus handle belongs to a different context");
            return nullptr;
        }
        const SynthResult& lr = sr->sygus->last_result();
        if (lr.status != SynthStatus::SOLUTION) {
            ctx->set_error(HELIX_INVALID_USAGE, "no synthesis solution available");
            return nullptr;
        }
        if (idx >= lr.solutions.size()) {
            ctx->set_error(HELIX_IOB, "solution index out of bounds");
            return nullptr;
        }
        const SynthFunSolution& sol = lr.solutions[idx];
        translator tr_back(sr->hs->theory(), ctx->theory());
        bind_sygus_funs_out(sr, tr_back);

        // Translate body to ctx->theory(), replacing formal param TermVariables with
        // either the user's grammar bound_vars (when supplied) or clean 0-ary ctx consts.
        Term* cbody = tr_back.translate_term(sol.body);
        if (!sol.params.empty()) {
            std::unordered_map<Term*, Term*> param_repl;
            const std::vector<Term*>* user_params =
                (idx < sr->synth_fun_ctx_params.size() &&
                 sr->synth_fun_ctx_params[idx].size() == sol.params.size())
                    ? &sr->synth_fun_ctx_params[idx]
                    : nullptr;
            for (size_t pi = 0; pi < sol.params.size(); ++pi) {
                Term* translated_tv = tr_back.translate_term(sol.params[pi]);
                Term* target_t = nullptr;
                if (user_params) {
                    target_t = (*user_params)[pi];
                } else {
                    Sort* ps = tr_back.translate_sort(sol.params[pi]->sort());
                    FunctionSymbol* pfn =
                        get_or_declare_ctx_fun(ctx, std::string(sol.params[pi]->name()), {}, ps);
                    target_t = ctx->theory().term(pfn);
                }
                if (translated_tv && target_t) {
                    param_repl[translated_tv] = target_t;
                }
            }
            cbody = replace_whole_terms(ctx->theory(), cbody, param_repl);
        }
        return of_ast_ref(ctx->wrap_term(cbody));
    HELIX_API_CATCH(c, nullptr)
}

Helix_string HELIX_API Helix_sygus_get_solution_string(Helix_context c, Helix_sygus sy) {
    HELIX_RESET_ERR_RET(c, "");
    if (!sy) { to_ctx(c)->set_error(HELIX_INVALID_ARG, "null sygus handle"); return ""; }
    HELIX_API_TRY
        auto* ctx = to_ctx(c);
        auto* sr = to_sygus(sy);
        if (&sr->ctx() != ctx) {
            ctx->set_error(HELIX_INVALID_ARG, "sygus handle belongs to a different context");
            return "";
        }
        const SynthResult& lr = sr->sygus->last_result();
        if (lr.status != SynthStatus::SOLUTION) {
            return ctx->mk_external_string("");
        }
        std::ostringstream oss;
        for (size_t i = 0; i < lr.solutions.size(); ++i) {
            if (i > 0) oss << "\n";
            const auto& s = lr.solutions[i];
            oss << "(define-fun " << s.name << " (";
            for (size_t j = 0; j < s.params.size(); ++j) {
                if (j > 0) oss << " ";
                oss << "(" << s.params[j]->name() << " "
                    << s.params[j]->sort()->to_string() << ")";
            }
            oss << ") " << (s.ret_sort ? s.ret_sort->to_string() : "Bool") << " "
                << print_term::format_term(s.body, false) << ")";
        }
        return ctx->mk_external_string(oss.str());
    HELIX_API_CATCH(c, "")
}

// =========================================================================
// Solver Abduction C API
// =========================================================================

Helix_lbool HELIX_API Helix_solver_get_abduct(Helix_context c, Helix_solver s,
                                              Helix_string name, Helix_ast goal,
                                              Helix_sygus_grammar opt_grammar,
                                              Helix_ast* out_abduct) {
    HELIX_RESET_ERR_RET(c, HELIX_L_UNDEF);
    if (out_abduct) *out_abduct = nullptr;
    if (!s || !goal) {
        to_ctx(c)->set_error(HELIX_INVALID_ARG, "null solver or goal handle");
        return HELIX_L_UNDEF;
    }
    HELIX_API_TRY
        auto* ctx = to_ctx(c);
        auto* sr = to_solver(s);
        if (&sr->ctx() != ctx) {
            ctx->set_error(HELIX_INVALID_ARG, "solver belongs to a different context");
            return HELIX_L_UNDEF;
        }
        Term* cgoal = get_term(c, goal);
        if (!cgoal) return HELIX_L_UNDEF;
        if (!cgoal->sort()->real_sort()->is_bool_sort()) {
            ctx->set_error(HELIX_SORT_ERROR, "abduction goal must have sort Bool");
            return HELIX_L_UNDEF;
        }

        abduct_session_obj* sess = get_or_create_abduct_session(ctx, sr);
        sess->reset_session();

        sess->arena = std::make_unique<HelixSolver>();
        sess->arena->set_option(":print-success", false);
        sess->arena->set_option(":strict-logic-check", false);
        sess->arena->theory().set_logic(Logics::all_logic());

        Theory& ath = sess->arena->theory();
        const auto solver_asserts = sr->solver->get_assertions();

        // Translate assertions from solver->theory() -> ctx->theory() -> arena->theory() so
        // every declared symbol aligns cleanly with `cgoal` and `opt_grammar` in `ctx`.
        translator tr_to_arena(ctx->theory(), ath);
        std::vector<Term*> arena_asserts;
        arena_asserts.reserve(solver_asserts.size());
        for (Term* sa : solver_asserts) {
            Term* ca = solver_to_ctx_term(ctx, sr, sa);
            if (ca) arena_asserts.push_back(tr_to_arena.translate_term(ca));
        }
        Term* arena_goal = tr_to_arena.translate_term(cgoal);

        // Build reverse symbol table so returned abducts map cleanly back to exact ctx FunctionSymbols.
        for (FunctionSymbol* cf : ctx->theory().all_declared_funs_order()) {
            if (!cf || cf->is_intern() || cf->is_constructor() || cf->is_selector() ||
                cf->is_tester()) {
                continue;
            }
            if (FunctionSymbol* af = ath.lookup_declared_fun(cf->name())) {
                sess->arena_to_ctx_fun[af] = cf;
            }
        }

        sygus::SygusGrammar native_g;
        const sygus::SygusGrammar* g_ptr = nullptr;
        if (opt_grammar) {
            auto* gref = to_sygus_grammar(opt_grammar);
            if (&gref->ctx() != ctx) {
                ctx->set_error(HELIX_INVALID_ARG, "grammar belongs to a different context");
                return HELIX_L_UNDEF;
            }
            std::vector<TermVariable*> unused_fps;
            if (!build_native_grammar(ctx, *gref, ath, tr_to_arena, /*for_abduction=*/true,
                                      native_g, unused_fps)) {
                return HELIX_L_UNDEF;
            }
            if (!native_g.start_sort() || !native_g.start_sort()->real_sort()->is_bool_sort()) {
                ctx->set_error(HELIX_SORT_ERROR,
                               "abduction grammar start nonterminal must have sort Bool");
                return HELIX_L_UNDEF;
            }
            g_ptr = &native_g;
        }

        const OptionMap& sopts = sr->solver->options();
        sygus::SygusAbductOptions aopts;
        aopts.filter_mode = (sopts.sygus_filter_sol() == SygusFilterSolMode::WEAK)
                                ? SygusFilterSolMode::WEAK
                                : SygusFilterSolMode::STRONG;
        aopts.check_abducts = sopts.check_abducts();
        aopts.use_disj = false;
        aopts.add_const_grammar = sopts.sygus_add_const_grammar();
        aopts.min_grammar = sopts.sygus_min_grammar();
        aopts.rewriter_level = to_abduct_rewrite_level(sopts.sygus_rewriter());
        if (sopts.sygus_max_size() > 0) {
            aopts.max_size = static_cast<uint32_t>(sopts.sygus_max_size());
        }
        sess->timeout->clear_timeout();
        sess->timeout->reset_cancel();
        if (sopts.timeout_ms() > 0) {
            aopts.verify_timeout_ms = sopts.timeout_ms();
            sess->timeout->set_timeout_ms(sopts.timeout_ms());
        }
        aopts.timeout = sess->timeout.get();

        sess->abduct = std::make_unique<sygus::SygusAbductSolver>(ath, std::move(aopts));
        std::string ab_name = (name && *name) ? std::string(name) : "A";
        AbductResult res = sess->abduct->get_abduct(ab_name, arena_asserts, arena_goal, g_ptr);

        sess->solver_ptr = sr->solver;
        sess->model_epoch = sr->model_epoch;
        sess->stack_level = sr->solver->stack_level();
        sess->raw_assertions = solver_asserts;
        sess->active = true;

        if (res.status == LBool::SAT && res.abduct && out_abduct) {
            Term* ctx_abd = translate_abduct_back(ctx, sess, res.abduct);
            *out_abduct = of_ast_ref(ctx->wrap_term(ctx_abd));
        }
        return of_lbool(res.status);
    HELIX_API_CATCH(c, HELIX_L_UNDEF)
}

Helix_lbool HELIX_API Helix_solver_get_abduct_next(Helix_context c, Helix_solver s,
                                                   Helix_ast* out_abduct) {
    HELIX_RESET_ERR_RET(c, HELIX_L_UNDEF);
    if (out_abduct) *out_abduct = nullptr;
    if (!s) {
        to_ctx(c)->set_error(HELIX_INVALID_ARG, "null solver handle");
        return HELIX_L_UNDEF;
    }
    HELIX_API_TRY
        auto* ctx = to_ctx(c);
        auto* sr = to_solver(s);
        if (&sr->ctx() != ctx) {
            ctx->set_error(HELIX_INVALID_ARG, "solver belongs to a different context");
            return HELIX_L_UNDEF;
        }
        abduct_session_obj* sess = find_abduct_session(ctx, sr);
        if (!sess || !sess->active || !sess->abduct || !sess->arena) {
            return HELIX_L_UNDEF;
        }
        if (sess->solver_ptr != sr->solver ||
            sess->model_epoch != sr->model_epoch ||
            sess->stack_level != sr->solver->stack_level() ||
            sess->raw_assertions != sr->solver->get_assertions()) {
            sess->reset_session();
            return HELIX_L_UNDEF;
        }
        const OptionMap& sopts = sr->solver->options();
        sess->timeout->clear_timeout();
        sess->timeout->reset_cancel();
        if (sopts.timeout_ms() > 0) {
            sess->timeout->set_timeout_ms(sopts.timeout_ms());
        }
        AbductResult res = sess->abduct->get_abduct_next();
        if (res.status == LBool::SAT && res.abduct && out_abduct) {
            Term* ctx_abd = translate_abduct_back(ctx, sess, res.abduct);
            *out_abduct = of_ast_ref(ctx->wrap_term(ctx_abd));
        }
        return of_lbool(res.status);
    HELIX_API_CATCH(c, HELIX_L_UNDEF)
}

} // extern "C"

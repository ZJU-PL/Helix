#include "api/api_context.hpp"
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
    mr->fp_partial_interps = snap.fp_partial_interps;
    return mr;
}

std::string to_lower_ascii(std::string_view sv) {
    std::string out(sv);
    for (char& ch : out) ch = static_cast<char>(std::tolower(static_cast<unsigned char>(ch)));
    return out;
}

bool terms_alpha_eq(const Term* a, const Term* b,
                    std::unordered_map<const TermVariable*, const TermVariable*>& a2b,
                    std::unordered_map<const TermVariable*, const TermVariable*>& b2a) {
    if (!a || !b) return a == b;
    if (a->kind() != b->kind()) return false;
    if (a->sort()->real_sort() != b->sort()->real_sort()) return false;
    switch (a->kind()) {
        case TermKind::Constant: {
            const auto* ca = a->as_const();
            const auto* cb = b->as_const();
            if (ca->const_kind() != cb->const_kind()) return false;
            if (ca->is_string()) return ca->raw_string() == cb->raw_string();
            return ca->rational() == cb->rational();
        }
        case TermKind::Variable: {
            const auto* va = a->as_var();
            const auto* vb = b->as_var();
            auto ita = a2b.find(va);
            auto itb = b2a.find(vb);
            if (ita == a2b.end() && itb == b2a.end()) return va == vb;
            if (ita == a2b.end() || itb == b2a.end()) return false;
            return ita->second == vb && itb->second == va;
        }
        case TermKind::Application: {
            const auto* aa = a->as_app();
            const auto* ab = b->as_app();
            if (aa->function() != ab->function() || aa->num_params() != ab->num_params()) return false;
            for (size_t i = 0; i < aa->num_params(); ++i) {
                if (!terms_alpha_eq(aa->param(i), ab->param(i), a2b, b2a)) return false;
            }
            return true;
        }
        case TermKind::Let: {
            const auto* la = a->as_let();
            const auto* lb = b->as_let();
            if (la->variables().size() != lb->variables().size()) return false;
            for (size_t i = 0; i < la->values().size(); ++i) {
                if (!terms_alpha_eq(la->values()[i], lb->values()[i], a2b, b2a)) return false;
            }
            std::vector<std::pair<const TermVariable*, const TermVariable*>> prev_a, prev_b;
            for (size_t i = 0; i < la->variables().size(); ++i) {
                const auto* va = la->variables()[i];
                const auto* vb = lb->variables()[i];
                if (va->sort()->real_sort() != vb->sort()->real_sort()) {
                    for (auto& [k, v] : prev_a) { if (v) a2b[k] = v; else a2b.erase(k); }
                    for (auto& [k, v] : prev_b) { if (v) b2a[k] = v; else b2a.erase(k); }
                    return false;
                }
                auto ita = a2b.find(va);
                auto itb = b2a.find(vb);
                prev_a.emplace_back(va, ita != a2b.end() ? ita->second : nullptr);
                prev_b.emplace_back(vb, itb != b2a.end() ? itb->second : nullptr);
                a2b[va] = vb;
                b2a[vb] = va;
            }
            bool eq = terms_alpha_eq(la->subterm(), lb->subterm(), a2b, b2a);
            for (size_t i = prev_a.size(); i-- > 0;) {
                if (prev_a[i].second) a2b[prev_a[i].first] = prev_a[i].second; else a2b.erase(prev_a[i].first);
                if (prev_b[i].second) b2a[prev_b[i].first] = prev_b[i].second; else b2a.erase(prev_b[i].first);
            }
            return eq;
        }
        case TermKind::Quantified: {
            const auto* qa = a->as_quant();
            const auto* qb = b->as_quant();
            if (qa->quantifier() != qb->quantifier() || qa->variables().size() != qb->variables().size()) return false;
            std::vector<std::pair<const TermVariable*, const TermVariable*>> prev_a, prev_b;
            for (size_t i = 0; i < qa->variables().size(); ++i) {
                const auto* va = qa->variables()[i];
                const auto* vb = qb->variables()[i];
                if (va->sort()->real_sort() != vb->sort()->real_sort()) {
                    for (auto& [k, v] : prev_a) { if (v) a2b[k] = v; else a2b.erase(k); }
                    for (auto& [k, v] : prev_b) { if (v) b2a[k] = v; else b2a.erase(k); }
                    return false;
                }
                auto ita = a2b.find(va);
                auto itb = b2a.find(vb);
                prev_a.emplace_back(va, ita != a2b.end() ? ita->second : nullptr);
                prev_b.emplace_back(vb, itb != b2a.end() ? itb->second : nullptr);
                a2b[va] = vb;
                b2a[vb] = va;
            }
            bool eq = terms_alpha_eq(qa->subformula(), qb->subformula(), a2b, b2a);
            for (size_t i = prev_a.size(); i-- > 0;) {
                if (prev_a[i].second) a2b[prev_a[i].first] = prev_a[i].second; else a2b.erase(prev_a[i].first);
                if (prev_b[i].second) b2a[prev_b[i].first] = prev_b[i].second; else b2a.erase(prev_b[i].first);
            }
            return eq;
        }
        case TermKind::Lambda: {
            const auto* la = a->as_lambda();
            const auto* lb = b->as_lambda();
            if (la->variables().size() != lb->variables().size()) return false;
            std::vector<std::pair<const TermVariable*, const TermVariable*>> prev_a, prev_b;
            for (size_t i = 0; i < la->variables().size(); ++i) {
                const auto* va = la->variables()[i];
                const auto* vb = lb->variables()[i];
                if (va->sort()->real_sort() != vb->sort()->real_sort()) {
                    for (auto& [k, v] : prev_a) { if (v) a2b[k] = v; else a2b.erase(k); }
                    for (auto& [k, v] : prev_b) { if (v) b2a[k] = v; else b2a.erase(k); }
                    return false;
                }
                auto ita = a2b.find(va);
                auto itb = b2a.find(vb);
                prev_a.emplace_back(va, ita != a2b.end() ? ita->second : nullptr);
                prev_b.emplace_back(vb, itb != b2a.end() ? itb->second : nullptr);
                a2b[va] = vb;
                b2a[vb] = va;
            }
            bool eq = terms_alpha_eq(la->subterm(), lb->subterm(), a2b, b2a);
            for (size_t i = prev_a.size(); i-- > 0;) {
                if (prev_a[i].second) a2b[prev_a[i].first] = prev_a[i].second; else a2b.erase(prev_a[i].first);
                if (prev_b[i].second) b2a[prev_b[i].first] = prev_b[i].second; else b2a.erase(prev_b[i].first);
            }
            return eq;
        }
        case TermKind::Match: {
            const auto* ma = a->as_match();
            const auto* mb = b->as_match();
            if (!terms_alpha_eq(ma->data_term(), mb->data_term(), a2b, b2a)) return false;
            if (ma->cases().size() != mb->cases().size()) return false;
            for (size_t ci = 0; ci < ma->cases().size(); ++ci) {
                const auto& ca = ma->cases()[ci];
                const auto& cb = mb->cases()[ci];
                if (ca.constructor != cb.constructor || ca.vars.size() != cb.vars.size()) return false;
                std::vector<std::pair<const TermVariable*, const TermVariable*>> prev_a, prev_b;
                bool ok_vars = true;
                for (size_t i = 0; i < ca.vars.size(); ++i) {
                    if (ca.vars[i]->sort()->real_sort() != cb.vars[i]->sort()->real_sort()) {
                        ok_vars = false;
                        break;
                    }
                    auto ita = a2b.find(ca.vars[i]);
                    auto itb = b2a.find(cb.vars[i]);
                    prev_a.emplace_back(ca.vars[i], ita != a2b.end() ? ita->second : nullptr);
                    prev_b.emplace_back(cb.vars[i], itb != b2a.end() ? itb->second : nullptr);
                    a2b[ca.vars[i]] = cb.vars[i];
                    b2a[cb.vars[i]] = ca.vars[i];
                }
                bool eq = ok_vars && terms_alpha_eq(ca.body, cb.body, a2b, b2a);
                for (size_t i = prev_a.size(); i-- > 0;) {
                    if (prev_a[i].second) a2b[prev_a[i].first] = prev_a[i].second; else a2b.erase(prev_a[i].first);
                    if (prev_b[i].second) b2a[prev_b[i].first] = prev_b[i].second; else b2a.erase(prev_b[i].first);
                }
                if (!eq) return false;
            }
            return true;
        }
        case TermKind::Annotated: {
            const auto* aa = a->as_annot();
            const auto* ab = b->as_annot();
            if (aa->annotations().size() != ab->annotations().size()) return false;
            for (size_t i = 0; i < aa->annotations().size(); ++i) {
                const auto& x = aa->annotations()[i];
                const auto& y = ab->annotations()[i];
                if (x.key != y.key || x.value.index() != y.value.index()) return false;
                if (std::holds_alternative<std::string_view>(x.value)) {
                    if (std::get<std::string_view>(x.value) != std::get<std::string_view>(y.value)) return false;
                } else if (std::holds_alternative<bool>(x.value)) {
                    if (std::get<bool>(x.value) != std::get<bool>(y.value)) return false;
                } else if (std::holds_alternative<std::vector<std::string_view>>(x.value)) {
                    if (std::get<std::vector<std::string_view>>(x.value) !=
                        std::get<std::vector<std::string_view>>(y.value)) return false;
                } else if (std::holds_alternative<Term*>(x.value)) {
                    if (!terms_alpha_eq(std::get<Term*>(x.value), std::get<Term*>(y.value), a2b, b2a)) return false;
                } else if (std::holds_alternative<std::vector<Term*>>(x.value)) {
                    const auto& vx = std::get<std::vector<Term*>>(x.value);
                    const auto& vy = std::get<std::vector<Term*>>(y.value);
                    if (vx.size() != vy.size()) return false;
                    for (size_t j = 0; j < vx.size(); ++j) {
                        if (!terms_alpha_eq(vx[j], vy[j], a2b, b2a)) return false;
                    }
                }
            }
            return terms_alpha_eq(aa->subterm(), ab->subterm(), a2b, b2a);
        }
    }
    return false;
}

bool define_fun_matches(const FunctionSymbol* existing,
                        std::span<TermVariable* const> params,
                        Sort* result_sort,
                        const Term* definition) {
    if (!existing || !existing->is_defined()) return false;
    auto ep = existing->definition_vars();
    if (ep.size() != params.size()) return false;
    if (existing->return_sort()->real_sort() != result_sort->real_sort()) return false;
    std::unordered_map<const TermVariable*, const TermVariable*> a2b, b2a;
    for (size_t i = 0; i < ep.size(); ++i) {
        if (ep[i]->sort()->real_sort() != params[i]->sort()->real_sort()) return false;
        a2b[ep[i]] = params[i];
        b2a[params[i]] = ep[i];
    }
    return terms_alpha_eq(existing->definition(), definition, a2b, b2a);
}

class OptImportScript final : public Script {
public:
    explicit OptImportScript(HelixSolver& inner) : inner_(inner) {}

    Theory& theory() override { return inner_.theory(); }
    void set_logic(const std::string& logic) override { inner_.set_logic(logic); }
    void set_option(std::string_view opt, const OptionValue& value) override { inner_.set_option(opt, value); }
    OptionValue get_option(std::string_view opt) const override { return inner_.get_option(opt); }
    void set_info(std::string_view info, const std::string& value) override { inner_.set_info(info, value); }
    std::string get_info(std::string_view info) const override { return inner_.get_info(info); }

    void declare_sort(std::string_view sort, uint32_t arity) override {
        if (SortSymbol* existing = inner_.theory().lookup_sort_symbol(sort);
            existing && !existing->is_internal() && !existing->is_datatype() &&
            !script_sorts_.count(std::string(sort)) && existing->num_params() == arity) {
            script_sorts_.emplace(sort);
            return;
        }
        inner_.declare_sort(sort, arity);
        script_sorts_.emplace(sort);
    }

    void define_sort(std::string_view sort, std::span<Sort* const> params, Sort* def) override {
        inner_.define_sort(sort, params, def);
        script_sorts_.emplace(sort);
    }

    void declare_datatypes(const std::vector<Theory::RawDatatypeDecl>& decls) override {
        inner_.declare_datatypes(decls);
        for (const auto& d : decls) script_sorts_.insert(d.name);
    }

    void declare_fun(std::string_view fun, std::span<Sort* const> param_sorts, Sort* result_sort) override {
        if (FunctionSymbol* existing = inner_.theory().lookup_declared_fun(fun);
            existing && !existing->is_defined() && !script_funs_.count(std::string(fun)) &&
            existing->num_params() == param_sorts.size() &&
            existing->return_sort()->real_sort() == result_sort->real_sort()) {
            bool same_params = true;
            for (size_t i = 0; i < param_sorts.size(); ++i) {
                if (existing->param_sorts()[i]->real_sort() != param_sorts[i]->real_sort()) {
                    same_params = false;
                    break;
                }
            }
            if (same_params) {
                script_funs_.emplace(fun);
                return;
            }
        }
        inner_.declare_fun(fun, param_sorts, result_sort);
        script_funs_.emplace(fun);
    }

    void define_fun(std::string_view fun, std::span<TermVariable* const> params,
                    Sort* result_sort, Term* definition) override {
        if (FunctionSymbol* existing = inner_.theory().lookup_declared_fun(fun);
            existing && existing->is_defined() && !script_funs_.count(std::string(fun)) &&
            define_fun_matches(existing, params, result_sort, definition)) {
            script_funs_.emplace(fun);
            return;
        }
        inner_.define_fun(fun, params, result_sort, definition);
        script_funs_.emplace(fun);
    }

    void push(uint32_t levels = 1) override { inner_.push(levels); }
    void pop(uint32_t levels = 1) override { inner_.pop(levels); }
    LBool assert_term(Term* term) override { return inner_.assert_term(term); }
    void assert_soft(Term* f, const Rational& w, std::string_view id) override { inner_.assert_soft(f, w, id); }
    unsigned maximize(Term* t) override { return inner_.maximize(t); }
    unsigned minimize(Term* t) override { return inner_.minimize(t); }
    std::string get_objectives() const override { return inner_.get_objectives(); }
    bool has_objectives() const noexcept override { return inner_.has_objectives(); }
    LBool check_sat() override { return inner_.check_sat(); }
    LBool check_sat_assuming(std::span<Term* const> assumptions) override { return inner_.check_sat_assuming(assumptions); }
    std::vector<Term*> get_assertions() const override { return inner_.get_assertions(); }
    Term* get_proof() override { return inner_.get_proof(); }
    std::string get_proof_string() override { return inner_.get_proof_string(); }
    std::vector<Term*> get_unsat_core() override { return inner_.get_unsat_core(); }
    std::vector<Term*> get_unsat_assumptions() override { return inner_.get_unsat_assumptions(); }
    std::vector<GetValueResult> get_value(std::span<Term* const> terms) override { return inner_.get_value(terms); }
    std::vector<std::pair<std::string, bool>> get_assignment() override { return inner_.get_assignment(); }
    std::string get_model_string() override { return inner_.get_model_string(); }
    std::vector<Term*> get_interpolants(std::span<Term* const> partition,
                                        std::span<const int> start_of_subtree) override {
        return inner_.get_interpolants(partition, start_of_subtree);
    }
    Term* simplify(Term* term) override { return inner_.simplify(term); }
    std::vector<std::vector<Term*>> check_all_sat(std::span<Term* const> predicates) override {
        return inner_.check_all_sat(predicates);
    }
    std::vector<std::vector<Term*>> find_implied_equality(std::span<Term* const> x,
                                                          std::span<Term* const> y) override {
        return inner_.find_implied_equality(x, y);
    }
    std::string echo(const std::string& msg) override { return inner_.echo(msg); }
    void reset() override {
        inner_.reset();
        script_sorts_.clear();
        script_funs_.clear();
    }
    void reset_assertions() override { inner_.reset_assertions(); }
    void exit() override { inner_.exit(); }
    void register_named_term(std::string_view name, Term* term) override { inner_.register_named_term(name, term); }
    Term* lookup_named_term(std::string_view name) const override { return inner_.lookup_named_term(name); }
    void register_pattern(Term* quant, const std::vector<std::vector<Term*>>& patterns) override {
        inner_.register_pattern(quant, patterns);
    }
    ReasonUnknown reason_unknown() const override { return inner_.reason_unknown(); }
    std::string all_statistics() const override { return inner_.all_statistics(); }
    uint32_t stack_level() const override { return inner_.stack_level(); }

private:
    HelixSolver& inner_;
    std::unordered_set<std::string> script_sorts_;
    std::unordered_set<std::string> script_funs_;
};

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
        auto next = op;
        for (const auto& [k, v] : to_params(p)->entries) {
            if (k == "priority") {
                std::string l = to_lower_ascii(param_val_as_string(ctx, v));
                if (l != "lex" && l != "box" && l != "pareto") {
                    ctx->set_error(HELIX_INVALID_ARG,
                                   "Invalid priority: " + l + " (expected lex, box, or pareto)");
                    return;
                }
                next.priority = std::move(l);
            } else if (k == "maxsat_engine") {
                std::string l = to_lower_ascii(param_val_as_string(ctx, v));
                if (l != "maxres" && l != "rc2" && l != "linear") {
                    ctx->set_error(HELIX_INVALID_ARG,
                                   "Invalid maxsat_engine: " + l + " (expected maxres, rc2, or linear)");
                    return;
                }
                next.maxsat_engine = std::move(l);
            } else if (k == "optsmt_engine") {
                std::string l = to_lower_ascii(param_val_as_string(ctx, v));
                if (l != "basic" && l != "symba") {
                    ctx->set_error(HELIX_INVALID_ARG,
                                   "Invalid optsmt_engine: " + l + " (expected basic or symba)");
                    return;
                }
                next.optsmt_engine = std::move(l);
            } else if (k == "optsmt_bisect_rounds") {
                if (std::holds_alternative<uint32_t>(v)) next.bisect_rounds = std::get<uint32_t>(v);
            } else if (k == "elim_quantifiers") {
                if (std::holds_alternative<bool>(v)) next.elim_quantifiers = std::get<bool>(v);
            } else if (k == "maxlex_enable") {
                if (std::holds_alternative<bool>(v)) next.maxlex_enable = std::get<bool>(v);
            } else if (k == "enable_core_rotate") {
                if (std::holds_alternative<bool>(v)) next.enable_core_rotate = std::get<bool>(v);
            } else if (k == "maxres_lp_relaxation") {
                if (std::holds_alternative<bool>(v)) next.maxres_lp_relaxation = std::get<bool>(v);
            } else if (k == "elim_01") {
                if (std::holds_alternative<bool>(v)) next.elim_01 = std::get<bool>(v);
            } else if (k == "pareto_cone_step") {
                if (std::holds_alternative<bool>(v)) next.pareto_cone_step = std::get<bool>(v);
            } else if (k == "timeout") {
                if (std::holds_alternative<uint32_t>(v)) next.timeout_ms = static_cast<int64_t>(std::get<uint32_t>(v));
            } else if (k == "rlimit") {
                if (std::holds_alternative<uint32_t>(v)) next.rlimit = static_cast<int64_t>(std::get<uint32_t>(v));
            } else if (k == "random_seed") {
                if (std::holds_alternative<uint32_t>(v)) next.random_seed = static_cast<int64_t>(std::get<uint32_t>(v));
            } else if (k == "logic") {
                next.logic = param_val_as_string(ctx, v);
            }
        }
        op = std::move(next);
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
        std::unordered_set<std::string> preseeded_dts;
        for (const auto& e : tmp.theory().declared_sorts()) {
            SortSymbol* ss = e.value;
            if (ss && !ss->is_internal() && ss->is_datatype()) {
                preseeded_dts.emplace(ss->name());
            }
        }

        std::ostringstream out;
        OptImportScript import_script(tmp);
        SMTLIB2Parser parser(import_script, tmp.options(), out);
        parser.set_ignore_check(true);
        parser.set_preseeded_datatypes(&preseeded_dts);
        int rc = parser.parse_string(s, "<api-optimize-string>");
        if (rc != 0) {
            std::string err = out.str();
            while (!err.empty() && (err.back() == '\n' || err.back() == '\r')) err.pop_back();
            ctx->set_error(HELIX_PARSER_ERROR,
                           err.empty() ? "failed to parse SMT-LIB2 string into optimize"
                                       : "failed to parse SMT-LIB2 string into optimize: " + err);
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

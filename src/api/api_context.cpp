#include "api/api_context.hpp"
#include "smtlib2/side_engine_hooks.hpp"

#include <algorithm>
#include <cctype>
#include <cstdlib>
#include <mutex>
#include <sstream>

namespace helix::api {

namespace {
std::mutex& global_params_mutex() {
    static std::mutex m;
    return m;
}
std::vector<std::pair<std::string, std::string>>& global_params_store() {
    static std::vector<std::pair<std::string, std::string>> store;
    return store;
}
} // namespace

object::object(context& c) : ctx_(c) {
    ctx_.register_object(this);
}

void object::dec_ref() noexcept {
    if (ctx_.is_destroying()) return;
    if (ctx_.concurrent_dec_ref()) {
        ctx_.enqueue_dec_ref(this);
        return;
    }
    dec_ref_immediate();
}

void object::dec_ref_immediate() noexcept {
    if (ctx_.is_destroying()) return;
    uint32_t prev = ref_count_.fetch_sub(1, std::memory_order_acq_rel);
    if (prev == 0) {
        ref_count_.store(0, std::memory_order_relaxed);
        ctx_.set_error(HELIX_DEC_REF_ERROR, "decrementing reference count of unreferenced object");
        return;
    }
    if (prev == 1 && ctx_.user_ref_count()) {
        ctx_.unregister_and_delete(this);
    }
}

void params_ref::set(const std::string& key, param_val val) {
    for (auto& [k, v] : entries) {
        if (k == key) {
            v = std::move(val);
            return;
        }
    }
    entries.emplace_back(key, std::move(val));
}

ast_vector_ref::~ast_vector_ref() {
    for (ast_ref* a : items) ctx().release(a);
}

ast_map_ref::~ast_map_ref() {
    for (auto& [k, v] : map) {
        ctx().release(k);
        ctx().release(v);
    }
}

solver_ref::solver_ref(context& c, HelixSolver* borrowed)
    : object(c), owns_solver(false), solver(borrowed) {
    c.register_solver(this);
}

solver_ref::solver_ref(context& c, std::unique_ptr<HelixSolver> owned)
    : object(c), owns_solver(true), solver(owned.get()), owned_solver(std::move(owned)) {
    c.register_solver(this);
}

solver_ref::~solver_ref() {
    if (solver) solver->set_on_clause_callback(nullptr);
    ctx().unregister_solver(this);
    if (pp_model) ctx().release(pp_model);
}

func_interp_ref::~func_interp_ref() {
    for (func_entry_ref* e : entries) ctx().release(e);
}

model_ref::~model_ref() {
    for (auto& [_, fi] : func_interps) ctx().release(fi);
    ctx().release(src_solver);
}

optimize_ref::~optimize_ref() {
    if (opt) opt->set_on_model(nullptr);
    if (on_model_target) ctx().release(on_model_target);
}

fixedpoint_ref::~fixedpoint_ref() = default;

// =========================================================================
// Memoized Translator between two Theory arenas
// =========================================================================

void translator::ensure_datatype_cloned(SortSymbol* ss) {
    if (!ss || !ss->is_datatype() || sort_sym_map_.count(ss)) return;
    if (SortSymbol* existing = dst_.lookup_sort_symbol(ss->name())) {
        sort_sym_map_[ss] = existing;
        return;
    }
    SortSymbol* dst_sym = dst_.declare_datatype_symbol(ss->name(), ss->num_params());
    sort_sym_map_[ss] = dst_sym;

    std::vector<Sort*> new_params;
    std::vector<std::pair<SortSymbol*, Sort*>> prev_sort_vars;
    for (uint32_t pi = 0; pi < ss->dt_params().size(); ++pi) {
        Sort* op = ss->dt_params()[pi];
        auto pit = sort_var_map_.find(op->symbol());
        prev_sort_vars.emplace_back(op->symbol(), pit != sort_var_map_.end() ? pit->second : nullptr);
        Sort* np = dst_.create_sort_variable(op->name(), pi);
        sort_var_map_[op->symbol()] = np;
        new_params.push_back(np);
    }
    std::vector<DataTypeConstructor> new_ctors;
    for (const auto& oc : ss->dt_constructors()) {
        DataTypeConstructor nc;
        nc.name = dst_.intern_string(oc.name);
        for (size_t si = 0; si < oc.selectors.size(); ++si) {
            nc.selectors.push_back(dst_.intern_string(oc.selectors[si]));
            nc.selector_sorts.push_back(translate_sort(oc.selector_sorts[si]));
        }
        new_ctors.push_back(std::move(nc));
    }
    for (const auto& [sym, old_s] : prev_sort_vars) {
        if (old_s) sort_var_map_[sym] = old_s;
        else sort_var_map_.erase(sym);
    }
    dst_.register_datatype_constructors(dst_sym, new_params, new_ctors);
}

Sort* translator::translate_sort(Sort* s) {
    if (!s) return nullptr;
    if (auto it = sort_map_.find(s); it != sort_map_.end()) return it->second;
    Sort* rs = s->real_sort();
    if (rs->symbol()->is_sort_variable()) {
        if (auto vit = sort_var_map_.find(rs->symbol()); vit != sort_var_map_.end()) {
            sort_map_[s] = vit->second;
            return vit->second;
        }
        Sort* np = dst_.create_sort_variable(rs->name(), rs->symbol()->sort_var_pos());
        sort_var_map_[rs->symbol()] = np;
        sort_map_[s] = np;
        return np;
    }
    if (rs->is_bool_sort()) return sort_map_[s] = dst_.bool_sort();
    if (rs->is_int_sort()) return sort_map_[s] = dst_.int_sort();
    if (rs->is_real_sort()) return sort_map_[s] = dst_.real_sort();
    if (rs->is_bitvec_sort()) return sort_map_[s] = dst_.get_bitvec_sort(rs->bitvec_width());
    if (rs->is_fp_sort()) return sort_map_[s] = dst_.get_fp_sort(rs->fp_exp_width(), rs->fp_sig_width());
    if (rs->is_rm_sort()) return sort_map_[s] = dst_.get_rm_sort();
    if (rs->is_finite_field_sort()) return sort_map_[s] = dst_.get_finite_field_sort(rs->ff_order());
    if (rs->is_array_sort()) {
        Sort* ds = dst_.get_array_sort(translate_sort(rs->args()[0]), translate_sort(rs->args()[1]));
        return sort_map_[s] = ds;
    }
    if (rs->symbol()->is_datatype()) {
        ensure_datatype_cloned(rs->symbol());
    } else if (!rs->symbol()->is_internal() && !dst_.lookup_sort_symbol(rs->name())) {
        dst_.declare_sort(rs->name(), rs->num_args());
    }
    std::vector<Sort*> args;
    args.reserve(rs->num_args());
    for (Sort* a : rs->args()) args.push_back(translate_sort(a));
    Sort* res = dst_.get_sort(rs->name(), rs->indices(), args);
    sort_map_[s] = res;
    return res;
}

FunctionSymbol* translator::translate_fun(FunctionSymbol* f) {
    if (!f) return nullptr;
    if (auto it = fun_map_.find(f); it != fun_map_.end()) return it->second;
    std::vector<Sort*> ps;
    ps.reserve(f->num_params());
    for (Sort* s : f->param_sorts()) ps.push_back(translate_sort(s));
    Sort* ret = translate_sort(f->return_sort());

    FunctionSymbol* res = nullptr;
    if (f->is_model_value()) {
        res = dst_.get_or_create_model_value(f->name(), ret);
    } else if (f->is_special_relation()) {
        if (Theory::special_relation_kind(f) == Theory::SpecialRelationKind::TransitiveClosure) {
            FunctionSymbol* src_base = src_.get_tc_base_relation(f);
            FunctionSymbol* dst_base = translate_fun(src_base);
            res = dst_.mk_transitive_closure(dst_base);
        } else {
            res = dst_.get_function_with_result(f->name(), f->indices(), ret, ps);
        }
    } else if (f->is_constructor() || f->is_selector() || f->is_tester()) {
        // Ensure owner datatype exists in dst_
        for (Sort* s : f->param_sorts()) (void)translate_sort(s);
        (void)translate_sort(f->return_sort());
        res = dst_.get_function_with_result(f->name(), f->indices(), ret, ps);
    } else if (!f->is_intern()) {
        res = dst_.lookup_declared_fun(f->name());
        if (!res || !res->matches_signature(f->name(), f->indices(), ps, ret)) {
            if (f->is_defined()) {
                std::vector<TermVariable*> dvars;
                dvars.reserve(f->definition_vars().size());
                for (TermVariable* v : f->definition_vars()) {
                    TermVariable* nv = dst_.create_term_variable(v->name(), translate_sort(v->sort()));
                    var_map_[v] = nv;
                    dvars.push_back(nv);
                }
                Term* body = translate_term(f->definition());
                res = dst_.define_fun(f->name(), dvars, ret, body);
            } else if (!res) {
                res = dst_.declare_fun(f->name(), ps, ret);
            } else {
                res = dst_.get_or_create_instantiated_fun(f->name(), f->indices(), ps, ret, f->flags());
            }
        }
    } else if (f->is_uninterpreted_internal()) {
        res = dst_.get_or_create_instantiated_fun(f->name(), f->indices(), ps, ret, f->flags());
    } else {
        try {
            res = dst_.get_function_with_result(f->name(), f->indices(), ret, ps);
        } catch (const SMTLIBException&) {
            // Proof/internal helper symbols (e.g. @asserted, @res, assume, res) are marked
            // FunctionSymbol::INTERNAL without UNINTERPRETED_INTERNAL.
            res = dst_.get_or_create_instantiated_fun(f->name(), f->indices(), ps, ret, f->flags());
        }
    }
    fun_map_[f] = res;
    return res;
}

Term* translator::translate_term(Term* t) {
    if (!t) return nullptr;
    if (auto it = term_map_.find(t); it != term_map_.end()) return it->second;
    Term* res = nullptr;
    switch (t->kind()) {
        case TermKind::Variable: {
            auto* tv = t->as_var();
            if (auto vit = var_map_.find(tv); vit != var_map_.end()) {
                res = vit->second;
            } else {
                TermVariable* nv = dst_.create_term_variable(tv->name(), translate_sort(tv->sort()));
                var_map_[tv] = nv;
                res = nv;
            }
            break;
        }
        case TermKind::Constant: {
            auto* ct = t->as_const();
            Sort* ds = translate_sort(ct->sort());
            if (ct->is_bitvec()) {
                res = dst_.bitvec_const(ct->as_bigint(), ds->bitvec_width());
            } else if (ct->is_fp()) {
                res = dst_.fp_const(ct->as_bigint(), ds->fp_exp_width(), ds->fp_sig_width());
            } else if (ct->is_finite_field()) {
                res = dst_.ff_const(ct->as_bigint(), ds->ff_order());
            } else if (ct->is_string()) {
                res = dst_.string_lit(ct->raw_string());
            } else if (ct->is_numeral()) {
                res = dst_.numeral(ct->as_bigint(), ds);
            } else if (ct->is_decimal()) {
                res = dst_.decimal(ct->raw_string());
            } else {
                res = dst_.constant(ct->rational(), ds);
            }
            break;
        }
        case TermKind::Application: {
            auto* app = t->as_app();
            FunctionSymbol* df = translate_fun(app->function());
            std::vector<Term*> args;
            args.reserve(app->num_params());
            for (Term* p : app->parameters()) args.push_back(translate_term(p));
            res = dst_.term(df, args);
            break;
        }
        case TermKind::Let: {
            auto* lt = t->as_let();
            std::vector<Term*> vals;
            vals.reserve(lt->values().size());
            for (Term* v : lt->values()) vals.push_back(translate_term(v));
            std::vector<TermVariable*> nvars;
            std::vector<TermVariable*> prev;
            nvars.reserve(lt->variables().size());
            prev.reserve(lt->variables().size());
            for (TermVariable* v : lt->variables()) {
                auto pit = var_map_.find(v);
                prev.push_back(pit != var_map_.end() ? pit->second : nullptr);
                TermVariable* nv = dst_.create_term_variable(v->name(), translate_sort(v->sort()));
                var_map_[v] = nv;
                nvars.push_back(nv);
            }
            Term* sub = translate_term(lt->subterm());
            for (size_t i = 0; i < lt->variables().size(); ++i) {
                if (prev[i]) var_map_[lt->variables()[i]] = prev[i];
                else var_map_.erase(lt->variables()[i]);
            }
            res = dst_.let(nvars, vals, sub);
            break;
        }
        case TermKind::Quantified: {
            auto* q = t->as_quant();
            std::vector<TermVariable*> nvars;
            std::vector<TermVariable*> prev;
            nvars.reserve(q->variables().size());
            prev.reserve(q->variables().size());
            for (TermVariable* v : q->variables()) {
                auto pit = var_map_.find(v);
                prev.push_back(pit != var_map_.end() ? pit->second : nullptr);
                TermVariable* nv = dst_.create_term_variable(v->name(), translate_sort(v->sort()));
                var_map_[v] = nv;
                nvars.push_back(nv);
            }
            Term* body = translate_term(q->subformula());
            for (size_t i = 0; i < q->variables().size(); ++i) {
                if (prev[i]) var_map_[q->variables()[i]] = prev[i];
                else var_map_.erase(q->variables()[i]);
            }
            res = dst_.quantified_formula(q->quantifier(), nvars, body);
            break;
        }
        case TermKind::Annotated: {
            auto* at = t->as_annot();
            std::vector<Annotation> nann;
            nann.reserve(at->annotations().size());
            for (const auto& a : at->annotations()) {
                Annotation na;
                na.key = dst_.intern_string(a.key);
                if (std::holds_alternative<std::string_view>(a.value)) {
                    na.value = dst_.intern_string(std::get<std::string_view>(a.value));
                } else if (std::holds_alternative<Term*>(a.value)) {
                    na.value = translate_term(std::get<Term*>(a.value));
                } else if (std::holds_alternative<std::vector<std::string_view>>(a.value)) {
                    std::vector<std::string_view> vs;
                    for (auto sv : std::get<std::vector<std::string_view>>(a.value)) vs.push_back(dst_.intern_string(sv));
                    na.value = std::move(vs);
                } else if (std::holds_alternative<std::vector<Term*>>(a.value)) {
                    std::vector<Term*> vt;
                    for (Term* x : std::get<std::vector<Term*>>(a.value)) vt.push_back(translate_term(x));
                    na.value = std::move(vt);
                } else if (std::holds_alternative<bool>(a.value)) {
                    na.value = std::get<bool>(a.value);
                }
                nann.push_back(std::move(na));
            }
            res = dst_.annotated_term(nann, translate_term(at->subterm()));
            break;
        }
        case TermKind::Lambda: {
            auto* lm = t->as_lambda();
            std::vector<TermVariable*> nvars;
            std::vector<TermVariable*> prev;
            nvars.reserve(lm->variables().size());
            prev.reserve(lm->variables().size());
            for (TermVariable* v : lm->variables()) {
                auto pit = var_map_.find(v);
                prev.push_back(pit != var_map_.end() ? pit->second : nullptr);
                TermVariable* nv = dst_.create_term_variable(v->name(), translate_sort(v->sort()));
                var_map_[v] = nv;
                nvars.push_back(nv);
            }
            Term* body = translate_term(lm->subterm());
            for (size_t i = 0; i < lm->variables().size(); ++i) {
                if (prev[i]) var_map_[lm->variables()[i]] = prev[i];
                else var_map_.erase(lm->variables()[i]);
            }
            res = dst_.lambda(nvars, body);
            break;
        }
        case TermKind::Match: {
            auto* mt = t->as_match();
            Term* data = translate_term(mt->data_term());
            std::vector<MatchTerm::Case> cases;
            cases.reserve(mt->cases().size());
            for (const auto& c : mt->cases()) {
                MatchTerm::Case nc;
                nc.constructor = c.constructor ? translate_fun(c.constructor) : nullptr;
                std::vector<TermVariable*> prev;
                prev.reserve(c.vars.size());
                for (TermVariable* v : c.vars) {
                    auto pit = var_map_.find(v);
                    prev.push_back(pit != var_map_.end() ? pit->second : nullptr);
                    TermVariable* nv = dst_.create_term_variable(v->name(), translate_sort(v->sort()));
                    var_map_[v] = nv;
                    nc.vars.push_back(nv);
                }
                nc.body = translate_term(c.body);
                for (size_t i = 0; i < c.vars.size(); ++i) {
                    if (prev[i]) var_map_[c.vars[i]] = prev[i];
                    else var_map_.erase(c.vars[i]);
                }
                cases.push_back(std::move(nc));
            }
            res = dst_.match(data, cases);
            break;
        }
    }
    term_map_[t] = res;
    return res;
}

void translator::clone_declarations() {
    for (const auto& e : src_.declared_sorts()) {
        SortSymbol* ss = e.value;
        if (ss->is_internal()) continue;
        if (ss->is_datatype()) ensure_datatype_cloned(ss);
        else if (!dst_.lookup_sort_symbol(ss->name())) dst_.declare_sort(ss->name(), ss->num_params());
    }
    for (FunctionSymbol* f : src_.all_declared_funs_order()) {
        if (f->is_constructor() || f->is_selector() || f->is_tester()) continue;
        if (f->is_uninterpreted() || f->is_defined()) (void)translate_fun(f);
    }
}

// =========================================================================
// api::context
// =========================================================================

context::context(config_ref* cfg, bool user_rc)
    : user_rc_(user_rc),
      primary_solver_([] {
          helix::register_all_side_engines();
          return std::make_unique<HelixSolver>();
      }()) {
    primary_solver_->set_option(":print-success", false);
    primary_solver_->set_option(":produce-models", true);
    primary_solver_->set_option(":produce-assertions", true);
    primary_solver_->set_option(":produce-unsat-assumptions", true);
    if (cfg) {
        cfg_params_ = cfg->params;
        apply_config_to(*primary_solver_);
    } else {
        std::lock_guard<std::mutex> lk(global_params_mutex());
        cfg_params_ = global_params_store();
        apply_config_to(*primary_solver_);
    }
    // Use ALL logic on the context Theory so users can build sorts/terms freely
    // across UF/LIA/LRA/BV/Array/DT without pre-declaring a logic (just like Z3).
    primary_solver_->theory().set_logic(Logics::all_logic());
}

context::~context() {
    destroying_.store(true, std::memory_order_release);
    {
        std::lock_guard<std::mutex> lk(dec_ref_mutex_);
        pending_dec_refs_.clear();
    }
    std::vector<object*> objs(live_objects_.begin(), live_objects_.end());
    live_objects_.clear();
    term_cache_.clear();
    sort_cache_.clear();
    fun_cache_.clear();
    for (object* o : objs) {
        delete o;
    }
}

void context::enqueue_dec_ref(object* o) noexcept {
    if (!o || is_destroying()) return;
    std::lock_guard<std::mutex> lk(dec_ref_mutex_);
    if (!is_destroying()) pending_dec_refs_.push_back(o);
}

void context::flush_dec_refs() noexcept {
    if (!concurrent_dec_ref() || flushing_dec_refs_ || is_destroying()) return;
    flushing_dec_refs_ = true;
    std::vector<object*> batch;
    {
        std::lock_guard<std::mutex> lk(dec_ref_mutex_);
        if (pending_dec_refs_.empty()) {
            flushing_dec_refs_ = false;
            return;
        }
        batch.swap(pending_dec_refs_);
    }
    for (object* o : batch) {
        if (o) o->dec_ref_immediate();
    }
    flushing_dec_refs_ = false;
}

void context::register_object(object* o) {
    flush_dec_refs();
    live_objects_.insert(o);
}

void context::unregister_and_delete(object* o) noexcept {
    if (is_destroying()) return;
    live_objects_.erase(o);
    if (auto* ar = dynamic_cast<ast_ref*>(o)) {
        detach_ast(ar);
    }
    delete o;
}

void context::detach_ast(ast_ref* a) noexcept {
    if (!a) return;
    if (a->kind == ast_kind_tag::Term && a->term) {
        auto it = term_cache_.find(a->term);
        if (it != term_cache_.end() && it->second == a) term_cache_.erase(it);
    } else if (a->kind == ast_kind_tag::Sort && a->sort) {
        auto it = sort_cache_.find(a->sort);
        if (it != sort_cache_.end() && it->second == a) sort_cache_.erase(it);
    } else if (a->kind == ast_kind_tag::FuncDecl && a->fun) {
        auto it = fun_cache_.find(a->fun);
        if (it != fun_cache_.end() && it->second == a) fun_cache_.erase(it);
    }
}

ast_ref* context::wrap_term(Term* t) {
    if (!t) return nullptr;
    flush_dec_refs();
    if (auto it = term_cache_.find(t); it != term_cache_.end()) return it->second;
    auto* r = new ast_ref(*this, t);
    term_cache_.emplace(t, r);
    return r;
}

ast_ref* context::wrap_sort(Sort* s) {
    if (!s) return nullptr;
    flush_dec_refs();
    if (auto it = sort_cache_.find(s); it != sort_cache_.end()) return it->second;
    auto* r = new ast_ref(*this, s);
    sort_cache_.emplace(s, r);
    return r;
}

ast_ref* context::wrap_fun(FunctionSymbol* f) {
    if (!f) return nullptr;
    flush_dec_refs();
    if (auto it = fun_cache_.find(f); it != fun_cache_.end()) return it->second;
    auto* r = new ast_ref(*this, f);
    fun_cache_.emplace(f, r);
    return r;
}

ast_ref* context::wrap_pattern(std::vector<Term*> pts) {
    return new ast_ref(*this, std::move(pts));
}

symbol_ref* context::mk_int_symbol(int i) {
    if (auto it = int_syms_.find(i); it != int_syms_.end()) return it->second;
    sym_pool_.push_back(symbol_ref{true, i, {}});
    symbol_ref* ptr = &sym_pool_.back();
    int_syms_.emplace(i, ptr);
    return ptr;
}

symbol_ref* context::mk_string_symbol(std::string_view s) {
    std::string key(s);
    if (auto it = str_syms_.find(key); it != str_syms_.end()) return it->second;
    sym_pool_.push_back(symbol_ref{false, 0, key});
    symbol_ref* ptr = &sym_pool_.back();
    str_syms_.emplace(std::move(key), ptr);
    return ptr;
}

std::string context::symbol_name_str(symbol_ref* s) const {
    if (!s) return "";
    return s->is_int ? ("k!" + std::to_string(s->int_val)) : s->str_val;
}

void context::set_error(Helix_error_code code, std::string msg) {
    error_code_ = code;
    error_msg_ = std::move(msg);
    if (code != HELIX_OK && error_handler_) {
        error_handler_(of_ctx(this), code);
    }
}

const char* context::get_error_msg(Helix_error_code code) const {
    if (code == error_code_ && !error_msg_.empty()) return error_msg_.c_str();
    switch (code) {
        case HELIX_OK: return "ok";
        case HELIX_SORT_ERROR: return "sort error";
        case HELIX_IOB: return "index out of bounds";
        case HELIX_INVALID_ARG: return "invalid argument";
        case HELIX_PARSER_ERROR: return "parser error";
        case HELIX_NO_PARSER: return "no parser";
        case HELIX_INVALID_PATTERN: return "invalid pattern";
        case HELIX_MEMOUT_FAIL: return "out of memory";
        case HELIX_FILE_ACCESS_ERROR: return "file access error";
        case HELIX_INTERNAL_FATAL: return "internal fatal error";
        case HELIX_INVALID_USAGE: return "invalid usage";
        case HELIX_DEC_REF_ERROR: return "decrement refcount error";
        case HELIX_EXCEPTION: return "exception";
    }
    return "unknown error";
}

void context::handle_exception(const std::exception& e) {
    if (dynamic_cast<const std::bad_alloc*>(&e)) {
        set_error(HELIX_MEMOUT_FAIL, "out of memory");
    } else if (dynamic_cast<const SMTLIBException*>(&e)) {
        set_error(HELIX_EXCEPTION, e.what());
    } else if (dynamic_cast<const std::invalid_argument*>(&e)) {
        set_error(HELIX_INVALID_ARG, e.what());
    } else {
        set_error(HELIX_INTERNAL_FATAL, e.what());
    }
}

void context::handle_unknown_exception() {
    set_error(HELIX_INTERNAL_FATAL, "unknown internal error");
}

const char* context::mk_external_string(std::string s) {
    string_buffer_ = std::move(s);
    return string_buffer_.c_str();
}

std::string context::format_term(Term* t) const {
    if (!t) return "";
    bool cse = (print_mode_ == HELIX_PRINT_SMTLIB2_CSE);
    return print_term::format_term(t, cse);
}

static std::string normalize_option_key(const std::string& raw) {
    std::string k = raw;
    std::replace(k.begin(), k.end(), '_', '-');
    if (k == "model") return smtlib::PRODUCE_MODELS;
    if (k == "proof") return smtlib::PRODUCE_PROOFS;
    if (k == "unsat-core") return smtlib::PRODUCE_UNSAT_CORES;
    if (k == "unsat-assumptions") return smtlib::PRODUCE_UNSAT_ASSUMPTIONS;
    if (k == "rlimit") return smtlib::REPRODUCIBLE_RESOURCE_LIMIT;
    if (k == "timeout") return smtlib::TIMEOUT;
    if (k == "random-seed") return smtlib::RANDOM_SEED;
    if (k == "interpolants" || k == "produce-interpolants") return smtlib::PRODUCE_INTERPOLANTS;
    if (k == "model-validate" || k == "model-check-mode") return smtlib::MODEL_CHECK_MODE;
    if (k == "proof-check-mode") return smtlib::PROOF_CHECK_MODE;
    if (!k.empty() && k[0] != ':') return ":" + k;
    return k;
}

void context::apply_param(HelixSolver& solver, const std::string& key, const std::string& val) {
    OptionMap& opts = solver.options();
    std::string nk = normalize_option_key(key);
    if (opts.has_option(nk)) {
        opts.set_from_string(nk, val);
        solver.set_option(nk, opts.get(nk));
    }
}

void context::apply_param_val(HelixSolver& solver, const std::string& key, const param_val& val) {
    OptionMap& opts = solver.options();
    std::string nk = normalize_option_key(key);
    if (!opts.has_option(nk)) return;
    if (std::holds_alternative<bool>(val)) {
        solver.set_option(nk, std::get<bool>(val));
    } else if (std::holds_alternative<uint32_t>(val)) {
        solver.set_option(nk, static_cast<int64_t>(std::get<uint32_t>(val)));
    } else if (std::holds_alternative<double>(val)) {
        solver.set_option(nk, std::get<double>(val));
    } else if (std::holds_alternative<symbol_ref*>(val)) {
        opts.set_from_string(nk, symbol_name_str(std::get<symbol_ref*>(val)));
        solver.set_option(nk, opts.get(nk));
    } else if (std::holds_alternative<std::string>(val)) {
        opts.set_from_string(nk, std::get<std::string>(val));
        solver.set_option(nk, opts.get(nk));
    }
}

void context::apply_params(HelixSolver& solver, const params_ref& p) {
    for (const auto& [k, v] : p.entries) {
        apply_param_val(solver, k, v);
    }
}

void context::apply_config_to(HelixSolver& solver) const {
    for (const auto& [k, v] : cfg_params_) {
        std::string nk = normalize_option_key(k);
        if (solver.options().has_option(nk)) {
            solver.options().set_from_string(nk, v);
            solver.set_option(nk, solver.options().get(nk));
        }
    }
}

void context::update_config_param(const std::string& key, const std::string& val) {
    for (auto& [k, v] : cfg_params_) {
        if (k == key) { v = val; return; }
    }
    cfg_params_.emplace_back(key, val);
}

solver_ref* context::mk_solver(std::string_view logic_name) {
    // Always give each solver its own HelixSolver/Theory arena so solver::reset(),
    // set_logic(), from_string(), and pop() can never mutate or invalidate ASTs
    // owned by the parent context.
    auto s = std::make_unique<HelixSolver>();
    s->set_option(":print-success", false);
    s->set_option(":produce-models", true);
    s->set_option(":produce-assertions", true);
    s->set_option(":produce-unsat-assumptions", true);
    apply_config_to(*s);
    s->theory().set_logic(Logics::all_logic());
    auto* sr = new solver_ref(*this, std::move(s));
    if (!logic_name.empty()) {
        sr->logic_name = std::string(logic_name);
        sr->solver->set_logic(sr->logic_name);
    }
    return sr;
}

void context::register_solver(solver_ref* s) {
    if (!s) return;
    std::lock_guard<std::mutex> lk(solvers_mutex_);
    active_solvers_.push_back(s);
}

void context::unregister_solver(solver_ref* s) noexcept {
    if (!s) return;
    std::lock_guard<std::mutex> lk(solvers_mutex_);
    active_solvers_.erase(std::remove(active_solvers_.begin(), active_solvers_.end(), s),
                          active_solvers_.end());
}

std::unique_ptr<HelixSolver> context::detach_solver(solver_ref* s) noexcept {
    if (!s) return nullptr;
    std::lock_guard<std::mutex> lk(solvers_mutex_);
    active_solvers_.erase(std::remove(active_solvers_.begin(), active_solvers_.end(), s),
                          active_solvers_.end());
    s->solver = nullptr;
    return std::move(s->owned_solver);
}

void context::interrupt() {
    primary_solver_->request_cancel();
    std::lock_guard<std::mutex> lk(solvers_mutex_);
    for (solver_ref* sr : active_solvers_) {
        if (sr && sr->solver) sr->solver->request_cancel();
    }
}

TermVariable* context::mk_bound_var(unsigned index, Sort* s) {
    uint64_t key = (static_cast<uint64_t>(index) << 32) | static_cast<uint64_t>(s->id());
    if (auto it = bound_var_cache_.find(key); it != bound_var_cache_.end()) return it->second;
    std::string nm = "__helix_bound_" + std::to_string(index) + "_" + std::to_string(s->id());
    TermVariable* tv = theory().create_term_variable(nm, s);
    bound_var_cache_.emplace(key, tv);
    bound_var_index_.emplace(tv, index);
    return tv;
}

bool context::is_bound_var(Term* t, unsigned& out_index) const noexcept {
    if (!t || !t->is_variable()) return false;
    auto it = bound_var_index_.find(t->as_var());
    if (it == bound_var_index_.end()) return false;
    out_index = it->second;
    return true;
}

} // namespace helix::api

// =========================================================================
// C API Implementation: Version, Errors, Config, Context, Symbols, Params
// =========================================================================

extern "C" {

void HELIX_API Helix_get_version(unsigned* major, unsigned* minor,
                                 unsigned* build_number, unsigned* revision_number) {
    if (major) *major = 0;
    if (minor) *minor = 1;
    if (build_number) *build_number = 0;
    if (revision_number) *revision_number = 0;
}

Helix_string HELIX_API Helix_get_full_version(void) {
    return helix_version_string();
}

Helix_error_code HELIX_API Helix_get_error_code(Helix_context c) {
    if (!c) return HELIX_INVALID_ARG;
    return helix::api::to_ctx(c)->error_code();
}

void HELIX_API Helix_set_error(Helix_context c, Helix_error_code e) {
    if (!c) return;
    helix::api::to_ctx(c)->set_error(e);
}

void HELIX_API Helix_set_error_handler(Helix_context c, Helix_error_handler h) {
    if (!c) return;
    helix::api::to_ctx(c)->set_error_handler(h);
}

Helix_string HELIX_API Helix_get_error_msg(Helix_context c, Helix_error_code err) {
    if (!c) return "invalid context";
    return helix::api::to_ctx(c)->get_error_msg(err);
}

void HELIX_API Helix_context_reset_error_code(Helix_context c) {
    if (!c) return;
    helix::api::to_ctx(c)->reset_error();
}

Helix_config HELIX_API Helix_mk_config(void) {
    try {
        auto* cfg = new helix::api::config_ref();
        std::lock_guard<std::mutex> lk(helix::api::global_params_mutex());
        cfg->params = helix::api::global_params_store();
        return helix::api::of_cfg(cfg);
    } catch (...) {
        return nullptr;
    }
}

void HELIX_API Helix_del_config(Helix_config c) {
    delete helix::api::to_cfg(c);
}

void HELIX_API Helix_set_param_value(Helix_config c, Helix_string param_id,
                                     Helix_string param_value) {
    if (!c || !param_id || !param_value) return;
    auto* cfg = helix::api::to_cfg(c);
    for (auto& [k, v] : cfg->params) {
        if (k == param_id) { v = param_value; return; }
    }
    cfg->params.emplace_back(param_id, param_value);
}

void HELIX_API Helix_global_param_set(Helix_string param_id, Helix_string param_value) {
    if (!param_id || !param_value) return;
    std::lock_guard<std::mutex> lk(helix::api::global_params_mutex());
    auto& store = helix::api::global_params_store();
    for (auto& [k, v] : store) {
        if (k == param_id) { v = param_value; return; }
    }
    store.emplace_back(param_id, param_value);
}

void HELIX_API Helix_global_param_reset_all(void) {
    std::lock_guard<std::mutex> lk(helix::api::global_params_mutex());
    helix::api::global_params_store().clear();
}

bool HELIX_API Helix_global_param_get(Helix_string param_id, Helix_string* param_value) {
    if (!param_id || !param_value) return false;
    thread_local std::string buf;
    std::lock_guard<std::mutex> lk(helix::api::global_params_mutex());
    for (const auto& [k, v] : helix::api::global_params_store()) {
        if (k == param_id) {
            buf = v;
            *param_value = buf.c_str();
            return true;
        }
    }
    return false;
}

Helix_context HELIX_API Helix_mk_context(Helix_config c) {
    try {
        return helix::api::of_ctx(new helix::api::context(helix::api::to_cfg(c), false));
    } catch (...) {
        return nullptr;
    }
}

Helix_context HELIX_API Helix_mk_context_rc(Helix_config c) {
    try {
        return helix::api::of_ctx(new helix::api::context(helix::api::to_cfg(c), true));
    } catch (...) {
        return nullptr;
    }
}

void HELIX_API Helix_del_context(Helix_context c) {
    delete helix::api::to_ctx(c);
}

void HELIX_API Helix_enable_concurrent_dec_ref(Helix_context c) {
    if (c) helix::api::to_ctx(c)->enable_concurrent_dec_ref();
}

void HELIX_API Helix_inc_ref(Helix_context, Helix_ast a) {
    if (a) helix::api::to_ast_ref(a)->inc_ref();
}

void HELIX_API Helix_dec_ref(Helix_context, Helix_ast a) {
    if (a) helix::api::to_ast_ref(a)->dec_ref();
}

void HELIX_API Helix_update_param_value(Helix_context c, Helix_string param_id,
                                        Helix_string param_value) {
    HELIX_RESET_ERR(c);
    if (!param_id || !param_value) {
        helix::api::to_ctx(c)->set_error(HELIX_INVALID_ARG, "null parameter name or value");
        return;
    }
    HELIX_API_TRY
        auto* ctx = helix::api::to_ctx(c);
        ctx->update_config_param(param_id, param_value);
        ctx->apply_param(ctx->primary_solver(), param_id, param_value);
    HELIX_API_CATCH_VOID(c)
}

void HELIX_API Helix_interrupt(Helix_context c) {
    if (!c) return;
    helix::api::to_ctx(c)->interrupt();
}

void HELIX_API Helix_set_ast_print_mode(Helix_context c, Helix_ast_print_mode mode) {
    HELIX_RESET_ERR(c);
    helix::api::to_ctx(c)->set_print_mode(mode);
}

Helix_ast_print_mode HELIX_API Helix_get_ast_print_mode(Helix_context c) {
    HELIX_RESET_ERR_RET(c, HELIX_PRINT_SMTLIB2_COMPLIANT);
    return helix::api::to_ctx(c)->print_mode();
}

Helix_symbol HELIX_API Helix_mk_int_symbol(Helix_context c, int i) {
    HELIX_RESET_ERR_RET(c, nullptr);
    HELIX_API_TRY
        return helix::api::of_sym(helix::api::to_ctx(c)->mk_int_symbol(i));
    HELIX_API_CATCH(c, nullptr)
}

Helix_symbol HELIX_API Helix_mk_string_symbol(Helix_context c, Helix_string s) {
    HELIX_RESET_ERR_RET(c, nullptr);
    if (!s) {
        helix::api::to_ctx(c)->set_error(HELIX_INVALID_ARG, "null symbol string");
        return nullptr;
    }
    HELIX_API_TRY
        return helix::api::of_sym(helix::api::to_ctx(c)->mk_string_symbol(s));
    HELIX_API_CATCH(c, nullptr)
}

Helix_symbol_kind HELIX_API Helix_get_symbol_kind(Helix_context c, Helix_symbol s) {
    HELIX_RESET_ERR_RET(c, HELIX_INT_SYMBOL);
    if (!s) {
        helix::api::to_ctx(c)->set_error(HELIX_INVALID_ARG, "null symbol");
        return HELIX_INT_SYMBOL;
    }
    return helix::api::to_sym(s)->is_int ? HELIX_INT_SYMBOL : HELIX_STRING_SYMBOL;
}

int HELIX_API Helix_get_symbol_int(Helix_context c, Helix_symbol s) {
    HELIX_RESET_ERR_RET(c, 0);
    if (!s || !helix::api::to_sym(s)->is_int) {
        helix::api::to_ctx(c)->set_error(HELIX_INVALID_ARG, "symbol is not an int symbol");
        return 0;
    }
    return helix::api::to_sym(s)->int_val;
}

Helix_string HELIX_API Helix_get_symbol_string(Helix_context c, Helix_symbol s) {
    HELIX_RESET_ERR_RET(c, "");
    if (!s || helix::api::to_sym(s)->is_int) {
        helix::api::to_ctx(c)->set_error(HELIX_INVALID_ARG, "symbol is not a string symbol");
        return "";
    }
    return helix::api::to_sym(s)->str_val.c_str();
}

Helix_params HELIX_API Helix_mk_params(Helix_context c) {
    HELIX_RESET_ERR_RET(c, nullptr);
    HELIX_API_TRY
        return helix::api::of_params(new helix::api::params_ref(*helix::api::to_ctx(c)));
    HELIX_API_CATCH(c, nullptr)
}

void HELIX_API Helix_params_inc_ref(Helix_context, Helix_params p) {
    if (p) helix::api::to_params(p)->inc_ref();
}

void HELIX_API Helix_params_dec_ref(Helix_context, Helix_params p) {
    if (p) helix::api::to_params(p)->dec_ref();
}

void HELIX_API Helix_params_set_bool(Helix_context c, Helix_params p, Helix_symbol k, bool v) {
    HELIX_RESET_ERR(c);
    if (!p || !k) { helix::api::to_ctx(c)->set_error(HELIX_INVALID_ARG, "null params or key"); return; }
    HELIX_API_TRY
        helix::api::to_params(p)->set(helix::api::to_ctx(c)->symbol_name_str(helix::api::to_sym(k)), v);
    HELIX_API_CATCH_VOID(c)
}

void HELIX_API Helix_params_set_uint(Helix_context c, Helix_params p, Helix_symbol k, unsigned v) {
    HELIX_RESET_ERR(c);
    if (!p || !k) { helix::api::to_ctx(c)->set_error(HELIX_INVALID_ARG, "null params or key"); return; }
    HELIX_API_TRY
        helix::api::to_params(p)->set(helix::api::to_ctx(c)->symbol_name_str(helix::api::to_sym(k)), v);
    HELIX_API_CATCH_VOID(c)
}

void HELIX_API Helix_params_set_double(Helix_context c, Helix_params p, Helix_symbol k, double v) {
    HELIX_RESET_ERR(c);
    if (!p || !k) { helix::api::to_ctx(c)->set_error(HELIX_INVALID_ARG, "null params or key"); return; }
    HELIX_API_TRY
        helix::api::to_params(p)->set(helix::api::to_ctx(c)->symbol_name_str(helix::api::to_sym(k)), v);
    HELIX_API_CATCH_VOID(c)
}

void HELIX_API Helix_params_set_symbol(Helix_context c, Helix_params p, Helix_symbol k, Helix_symbol v) {
    HELIX_RESET_ERR(c);
    if (!p || !k || !v) { helix::api::to_ctx(c)->set_error(HELIX_INVALID_ARG, "null params, key, or symbol"); return; }
    HELIX_API_TRY
        helix::api::to_params(p)->set(helix::api::to_ctx(c)->symbol_name_str(helix::api::to_sym(k)),
                                      helix::api::to_sym(v));
    HELIX_API_CATCH_VOID(c)
}

void HELIX_API Helix_params_set_string(Helix_context c, Helix_params p, Helix_symbol k, Helix_string v) {
    HELIX_RESET_ERR(c);
    if (!p || !k || !v) { helix::api::to_ctx(c)->set_error(HELIX_INVALID_ARG, "null params, key, or string"); return; }
    HELIX_API_TRY
        helix::api::to_params(p)->set(helix::api::to_ctx(c)->symbol_name_str(helix::api::to_sym(k)),
                                      std::string(v));
    HELIX_API_CATCH_VOID(c)
}

Helix_string HELIX_API Helix_params_to_string(Helix_context c, Helix_params p) {
    HELIX_RESET_ERR_RET(c, "");
    if (!p) { helix::api::to_ctx(c)->set_error(HELIX_INVALID_ARG, "null params"); return ""; }
    HELIX_API_TRY
        std::ostringstream os;
        os << "(params";
        for (const auto& [k, v] : helix::api::to_params(p)->entries) {
            os << " :" << k << " ";
            if (std::holds_alternative<bool>(v)) os << (std::get<bool>(v) ? "true" : "false");
            else if (std::holds_alternative<uint32_t>(v)) os << std::get<uint32_t>(v);
            else if (std::holds_alternative<double>(v)) os << std::get<double>(v);
            else if (std::holds_alternative<helix::api::symbol_ref*>(v))
                os << helix::api::to_ctx(c)->symbol_name_str(std::get<helix::api::symbol_ref*>(v));
            else os << std::get<std::string>(v);
        }
        os << ")";
        return helix::api::to_ctx(c)->mk_external_string(os.str());
    HELIX_API_CATCH(c, "")
}

} // extern "C"

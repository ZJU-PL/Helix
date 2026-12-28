#include "exists_forall/ef_solver.hpp"
#include "logic/print_term.hpp"
#include "logic/smtlib_constants.hpp"
#include "logic/term_utils.hpp"
#include "smtlib2/helix_solver.hpp"
#include "smtlib2/smtlib2_parser.hpp"

#include <algorithm>
#include <sstream>
#include <unordered_set>

namespace helix::ef {

namespace {

class SilentLogger : public LogProxy {
public:
    void log(int, const std::string&) override {}
};

Term* strip_ann(Term* t) {
    while (t && t->is_annotated()) t = t->as_annot()->subterm();
    return t;
}

bool has_quantifier(Term* root) {
    std::unordered_set<Term*, TermPtrHash, TermPtrEq> vis;
    std::vector<Term*> stk{root};
    while (!stk.empty()) {
        Term* t = stk.back();
        stk.pop_back();
        if (!t || !vis.insert(t).second) continue;
        if (t->is_quantified()) return true;
        if (t->is_annotated()) stk.push_back(t->as_annot()->subterm());
        else if (t->is_let()) {
            for (Term* v : t->as_let()->values()) stk.push_back(v);
            stk.push_back(t->as_let()->subterm());
        } else if (t->is_application()) {
            for (Term* p : t->as_app()->parameters()) stk.push_back(p);
        }
    }
    return false;
}

bool has_match_or_uf_on_vars(Term* root, const std::unordered_set<TermVariable*>& uvar_set) {
    std::unordered_set<Term*, TermPtrHash, TermPtrEq> vis;
    std::vector<Term*> stk{root};
    while (!stk.empty()) {
        Term* t = stk.back();
        stk.pop_back();
        if (!t || !vis.insert(t).second) continue;
        if (t->is_match() || t->is_quantified()) return true;
        if (t->is_annotated()) stk.push_back(t->as_annot()->subterm());
        else if (t->is_let()) {
            for (Term* v : t->as_let()->values()) stk.push_back(v);
            stk.push_back(t->as_let()->subterm());
        } else if (t->is_application()) {
            auto* app = t->as_app();
            if (app->num_params() > 0 && app->function()->is_uninterpreted()) {
                for (TermVariable* fv : app->free_vars()) {
                    if (uvar_set.count(fv)) return true;
                }
            }
            for (Term* p : app->parameters()) stk.push_back(p);
        }
    }
    return false;
}

void collect_evars(Term* root,
                   std::unordered_set<Term*, TermPtrHash, TermPtrEq>& seen,
                   std::vector<Term*>& out) {
    std::unordered_set<Term*, TermPtrHash, TermPtrEq> vis;
    std::vector<Term*> stk{root};
    while (!stk.empty()) {
        Term* t = stk.back();
        stk.pop_back();
        if (!t || !vis.insert(t).second) continue;
        if (t->is_annotated()) stk.push_back(t->as_annot()->subterm());
        else if (t->is_let()) {
            for (Term* v : t->as_let()->values()) stk.push_back(v);
            stk.push_back(t->as_let()->subterm());
        } else if (t->is_application()) {
            auto* app = t->as_app();
            FunctionSymbol* fn = app->function();
            if (app->num_params() == 0 && fn->is_uninterpreted() &&
                !fn->is_defined() && !fn->is_constructor() &&
                !fn->is_selector() && !fn->is_model_value()) {
                if (seen.insert(t).second) out.push_back(t);
            }
            for (Term* p : app->parameters()) stk.push_back(p);
        }
    }
}

Term* subst_ground_map(Theory& th,
                       Term* root,
                       const std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq>& map) {
    if (map.empty() || !root) return root;
    std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> memo;
    auto rec = [&](auto&& self, Term* t) -> Term* {
        if (!t) return t;
        if (auto it = memo.find(t); it != memo.end()) return it->second;
        if (auto mt = map.find(t); mt != map.end()) { memo[t] = mt->second; return mt->second; }
        if (t->is_constant() || t->is_variable() || t->is_quantified() || t->is_match()) {
            memo[t] = t;
            return t;
        }
        if (t->is_annotated()) {
            Term* n = self(self, t->as_annot()->subterm());
            memo[t] = n;
            return n;
        }
        if (t->is_let()) {
            auto* lt = t->as_let();
            bool ch = false;
            std::vector<Term*> nvs;
            for (Term* v : lt->values()) {
                Term* nv = self(self, v);
                if (nv != v) ch = true;
                nvs.push_back(nv);
            }
            Term* ns = self(self, lt->subterm());
            if (ns != lt->subterm()) ch = true;
            Term* res = ch ? th.let(lt->variables(), nvs, ns) : t;
            memo[t] = res;
            return res;
        }
        if (t->is_application()) {
            auto* app = t->as_app();
            if (app->num_params() == 0) { memo[t] = t; return t; }
            bool ch = false;
            std::vector<Term*> nps;
            nps.reserve(app->num_params());
            for (Term* p : app->parameters()) {
                Term* np = self(self, p);
                if (np != p) ch = true;
                nps.push_back(np);
            }
            Term* res = ch ? th.term(app->function(), nps) : t;
            memo[t] = res;
            return res;
        }
        memo[t] = t;
        return t;
    };
    return rec(rec, root);
}

// Lightweight evaluator over ground terms backed by a constant map (for MBP).
Term* eval_with_map(Theory& th,
                    Term* raw,
                    const std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq>& val_map) {
    Term* t = strip_ann(raw);
    if (!t) return th.false_term();
    if (t == th.true_term() || t == th.false_term()) return t;
    if (t->is_constant()) return t;
    if (auto it = val_map.find(t); it != val_map.end()) return it->second;
    if (t->is_let()) return eval_with_map(th, formula_unlet(t), val_map);
    if (t->is_application()) {
        auto* app = t->as_app();
        std::string_view nm = app->function()->name();
        auto ps = app->parameters();
        if (nm == smtlib::NOT && ps.size() == 1) {
            return eval_with_map(th, ps[0], val_map) == th.true_term() ? th.false_term() : th.true_term();
        }
        if (nm == smtlib::AND) {
            for (Term* p : ps) if (eval_with_map(th, p, val_map) == th.false_term()) return th.false_term();
            return th.true_term();
        }
        if (nm == smtlib::OR) {
            for (Term* p : ps) if (eval_with_map(th, p, val_map) == th.true_term()) return th.true_term();
            return th.false_term();
        }
        if (nm == smtlib::IMPLIES && ps.size() >= 2) {
            for (size_t i = 0; i + 1 < ps.size(); ++i) {
                if (eval_with_map(th, ps[i], val_map) == th.false_term()) return th.true_term();
            }
            return eval_with_map(th, ps.back(), val_map);
        }
        if (nm == smtlib::XOR) {
            bool r = false;
            for (Term* p : ps) if (eval_with_map(th, p, val_map) == th.true_term()) r = !r;
            return r ? th.true_term() : th.false_term();
        }
        if (nm == smtlib::ITE && ps.size() == 3) {
            return eval_with_map(th, ps[0], val_map) == th.true_term()
                ? eval_with_map(th, ps[1], val_map)
                : eval_with_map(th, ps[2], val_map);
        }
        if (t->sort()->is_numeric_sort()) {
            if (nm == smtlib::PLUS) {
                Rational acc = Rational::zero();
                for (Term* p : ps) {
                    Term* v = eval_with_map(th, p, val_map);
                    if (v->is_constant()) acc = acc.add(v->as_const()->rational());
                }
                return th.constant(acc, t->sort());
            }
            if (nm == smtlib::MINUS) {
                if (ps.size() == 1) {
                    Term* v = eval_with_map(th, ps[0], val_map);
                    return th.constant(v->as_const()->rational().negate(), t->sort());
                }
                Rational acc = eval_with_map(th, ps[0], val_map)->as_const()->rational();
                for (size_t i = 1; i < ps.size(); ++i) {
                    acc = acc.sub(eval_with_map(th, ps[i], val_map)->as_const()->rational());
                }
                return th.constant(acc, t->sort());
            }
            if (nm == smtlib::MUL) {
                Rational acc = Rational::one();
                for (Term* p : ps) {
                    Term* v = eval_with_map(th, p, val_map);
                    if (v->is_constant()) acc = acc.mul(v->as_const()->rational());
                }
                return th.constant(acc, t->sort());
            }
            if (nm == smtlib::TO_REAL && ps.size() == 1) {
                return th.constant(eval_with_map(th, ps[0], val_map)->as_const()->rational(), th.real_sort());
            }
        }
        if (nm == smtlib::DIVISIBLE && ps.size() == 1 && !app->function()->indices().empty()) {
            BigInt d(std::string(app->function()->indices()[0]));
            Term* v = eval_with_map(th, ps[0], val_map);
            if (!v->is_constant()) return th.false_term();
            if (d.is_zero()) return v->as_const()->rational().is_zero() ? th.true_term() : th.false_term();
            return BigInt::smt_mod(v->as_const()->rational().numerator(), d.abs()).is_zero()
                ? th.true_term() : th.false_term();
        }
        if ((nm == smtlib::EQUALS || nm == smtlib::DISTINCT) && ps.size() >= 2) {
            std::vector<Term*> vs;
            for (Term* p : ps) vs.push_back(eval_with_map(th, p, val_map));
            auto same = [](Term* a, Term* b) {
                if (a->is_constant() && b->is_constant() &&
                    a->sort()->is_numeric_sort() && b->sort()->is_numeric_sort()) {
                    return a->as_const()->rational() == b->as_const()->rational();
                }
                return a == b;
            };
            if (nm == smtlib::EQUALS) {
                for (size_t i = 1; i < vs.size(); ++i) if (!same(vs[0], vs[i])) return th.false_term();
                return th.true_term();
            }
            for (size_t i = 0; i < vs.size(); ++i) {
                for (size_t j = i + 1; j < vs.size(); ++j) if (same(vs[i], vs[j])) return th.false_term();
            }
            return th.true_term();
        }
        if ((nm == smtlib::LEQ || nm == smtlib::LT || nm == smtlib::GEQ || nm == smtlib::GT) && ps.size() >= 2) {
            for (size_t i = 0; i + 1 < ps.size(); ++i) {
                Rational ra = eval_with_map(th, ps[i], val_map)->as_const()->rational();
                Rational rb = eval_with_map(th, ps[i + 1], val_map)->as_const()->rational();
                bool ok = (nm == smtlib::LEQ) ? (ra <= rb)
                        : (nm == smtlib::LT)  ? (ra < rb)
                        : (nm == smtlib::GEQ) ? (ra >= rb)
                                              : (ra > rb);
                if (!ok) return th.false_term();
            }
            return th.true_term();
        }
    }
    return t->sort()->is_bool_sort() ? static_cast<Term*>(th.false_term()) : static_cast<Term*>(th.constant(Rational::zero(), t->sort()));
}

Sort* map_sort_to(Sort* s, Theory& dst) {
    if (!s) return nullptr;
    Sort* rs = s->real_sort();
    if (rs->is_bitvec_sort()) return dst.get_bitvec_sort(rs->bitvec_width());
    if (rs->is_finite_field_sort()) return dst.get_finite_field_sort(rs->ff_order());
    if (rs->is_array_sort()) {
        Sort* idx = map_sort_to(rs->args()[0], dst);
        Sort* elem = map_sort_to(rs->args()[1], dst);
        return (idx && elem) ? dst.get_array_sort(idx, elem) : nullptr;
    }
    if (!dst.lookup_sort_symbol(rs->name())) return nullptr;
    if (rs->args().empty()) return dst.get_sort(rs->name());
    std::vector<Sort*> mapped;
    mapped.reserve(rs->args().size());
    for (Sort* a : rs->args()) {
        Sort* ma = map_sort_to(a, dst);
        if (!ma) return nullptr;
        mapped.push_back(ma);
    }
    return dst.get_sort(rs->name(), mapped);
}

void copy_declared_sorts(const Theory& src_th, HelixSolver& dst) {
    for (const auto& entry : src_th.declared_sorts()) {
        const auto& sname = entry.key;
        SortSymbol* sym = entry.value;
        if (!sym->is_internal() && !sym->is_datatype() && !sym->is_defined()) {
            if (!dst.theory().lookup_sort_symbol(sname)) {
                dst.declare_sort(sname, sym->num_params());
            }
        }
    }
}

void populate_sub_solver(const Theory& src_th,
                         HelixSolver& dst,
                         const std::vector<std::pair<std::string, Sort*>>& extra_decls,
                         const std::string& logic_name) {
    dst.set_logic(logic_name);
    copy_declared_sorts(src_th, dst);
    for (FunctionSymbol* fn : src_th.all_declared_funs_order()) {
        if (!fn->is_uninterpreted() || fn->is_defined() || fn->is_intern() ||
            fn->is_constructor() || fn->is_selector() || fn->is_model_value()) {
            continue;
        }
        std::vector<Sort*> ps;
        ps.reserve(fn->num_params());
        bool ok = true;
        for (Sort* s : fn->param_sorts()) {
            Sort* ds = map_sort_to(s, dst.theory());
            if (!ds) { ok = false; break; }
            ps.push_back(ds);
        }
        Sort* dst_rs = ok ? map_sort_to(fn->return_sort(), dst.theory()) : nullptr;
        if (ok && dst_rs) {
            // Declarations whose sorts are not admitted by the (narrower) sub-solver logic are
            // irrelevant to the EF sub-problem; if one is referenced later, parsing fails and the
            // EF engine soundly reports UNSUPPORTED.
            try {
                dst.declare_fun(fn->name(), ps, dst_rs);
            } catch (const SMTLIBException&) {
            }
        }
    }
    for (const auto& [name, s] : extra_decls) {
        Sort* dst_s = map_sort_to(s, dst.theory());
        if (dst_s) dst.declare_fun(name, {}, dst_s);
    }
}

Term* parse_term_into(HelixSolver& dst, OptionMap& opts, Term* src_term) {
    SilentLogger log;
    std::string txt = print_term::format_term(src_term, false);
    SMTLIB2Parser parser(dst, opts, std::cerr);
    return parser.parse_term_from_string(txt);
}

Term* eval_parsed_const_into(Term* parsed, Theory& src_th, Theory& dst_th) {
    if (!parsed) return nullptr;
    if (parsed == src_th.true_term()) return dst_th.true_term();
    if (parsed == src_th.false_term()) return dst_th.false_term();
    if (parsed->is_constant()) {
        if (parsed->sort()->is_int_sort()) {
            return dst_th.numeral(parsed->as_const()->rational().numerator(), dst_th.int_sort());
        }
        if (parsed->sort()->is_real_sort()) {
            return dst_th.constant(parsed->as_const()->rational(), dst_th.real_sort());
        }
        if (parsed->sort()->is_bitvec_sort()) {
            return dst_th.bitvec_const(parsed->as_const()->as_bigint(), parsed->sort()->bitvec_width());
        }
        return nullptr;
    }
    if (parsed->is_application()) {
        auto* app = parsed->as_app();
        std::string_view nm = app->function()->name();
        auto ps = app->parameters();
        if (nm == smtlib::MINUS && ps.size() == 1) {
            Term* sub = eval_parsed_const_into(ps[0], src_th, dst_th);
            if (!sub || !sub->is_constant()) return nullptr;
            if (parsed->sort()->is_int_sort()) {
                return dst_th.numeral(-sub->as_const()->rational().numerator(), dst_th.int_sort());
            }
            if (parsed->sort()->is_real_sort()) {
                return dst_th.constant(sub->as_const()->rational().negate(), dst_th.real_sort());
            }
        } else if (nm == smtlib::DIVIDE && ps.size() == 2) {
            Term* a = eval_parsed_const_into(ps[0], src_th, dst_th);
            Term* b = eval_parsed_const_into(ps[1], src_th, dst_th);
            if (!a || !b || !a->is_constant() || !b->is_constant()) return nullptr;
            Rational br = b->as_const()->rational();
            if (br.is_zero()) return nullptr;
            return dst_th.constant(a->as_const()->rational().div(br), dst_th.real_sort());
        } else if (nm == smtlib::TO_REAL && ps.size() == 1) {
            Term* a = eval_parsed_const_into(ps[0], src_th, dst_th);
            if (!a || !a->is_constant()) return nullptr;
            return dst_th.constant(a->as_const()->rational(), dst_th.real_sort());
        }
    }
    return nullptr;
}

Term* parse_str_into(Theory& th, OptionMap& opts, const std::string& txt) {
    HelixSolver tmp(opts);
    // Use existing logic, declared sorts, and nullary declarations from th
    if (th.has_logic()) tmp.set_logic(th.logic().name());
    copy_declared_sorts(th, tmp);
    for (FunctionSymbol* fn : th.all_declared_funs_order()) {
        if (fn->is_uninterpreted() && !fn->is_defined() && fn->num_params() == 0 && !fn->is_model_value()) {
            Sort* ds = map_sort_to(fn->return_sort(), tmp.theory());
            if (ds) tmp.declare_fun(fn->name(), {}, ds);
        }
    }
    SMTLIB2Parser parser(tmp, opts, std::cerr);
    Term* parsed = parser.parse_term_from_string(txt);
    return eval_parsed_const_into(parsed, tmp.theory(), th);
}

std::string strip_quant_logic(const std::string& logic) {
    if (logic.rfind("QF_", 0) == 0) return logic;
    return "QF_" + logic;
}

mbp::GenMode resolve_gen_mode(std::string_view s) {
    if (s == "subst") return mbp::GenMode::SUBST;
    if (s == "proj") return mbp::GenMode::PROJ_LOCAL;
    if (s == "proj-wide") return mbp::GenMode::PROJ_WIDE;
    return mbp::GenMode::DEFAULT;
}

} // namespace

bool ef_analyze(Theory& th, std::span<Term* const> assertions, EfProblem& out_prob) {
    out_prob = EfProblem{};
    if (assertions.empty()) return false;

    std::unordered_set<Term*, TermPtrHash, TermPtrEq> evar_seen;
    uint32_t sk_ctr = 0;

    auto classify = [&](auto&& self, Term* raw, bool polarity) -> bool {
        Term* t = strip_ann(raw);
        if (!t) return false;
        if (t->is_application()) {
            auto* app = t->as_app();
            std::string_view nm = app->function()->name();
            if (nm == smtlib::NOT && app->num_params() == 1) {
                return self(self, app->param(0), !polarity);
            }
            if (nm == smtlib::AND && polarity) {
                for (Term* p : app->parameters()) {
                    if (!self(self, p, true)) return false;
                }
                return true;
            }
            if (nm == smtlib::OR && !polarity) {
                for (Term* p : app->parameters()) {
                    if (!self(self, p, false)) return false;
                }
                return true;
            }
        }
        if (t->is_quantified()) {
            auto* q = t->as_quant();
            bool is_universal = (q->is_forall() && polarity) || (q->is_exists() && !polarity);
            if (is_universal) {
                Term* body = strip_ann(q->subformula());
                if (!polarity) body = th.mk_not(body);
                std::unordered_set<TermVariable*> uv_set(q->variables().begin(), q->variables().end());
                if (has_match_or_uf_on_vars(body, uv_set)) return false;
                EfClause cl;
                cl.uvars.assign(q->variables().begin(), q->variables().end());
                cl.body = body;
                collect_evars(body, evar_seen, out_prob.evars);
                out_prob.uclauses.push_back(std::move(cl));
                return true;
            }
            // Outer existential (exists+ or forall-) -> skolemize into fresh existential constants.
            std::unordered_map<TermVariable*, Term*> sub;
            for (TermVariable* tv : q->variables()) {
                Sort* s = tv->sort();
                if (!s->is_bool_sort() && !s->is_numeric_sort() && !s->is_bitvec_sort()) return false;
                std::string name = "@ef_sk_" + std::to_string(sk_ctr++);
                FunctionSymbol* fn = th.get_or_create_fresh_aux_fun(name, {}, s);
                Term* st = th.term(fn);
                sub[tv] = st;
                out_prob.skolem_decls.emplace_back(std::string(fn->name()), s);
                if (evar_seen.insert(st).second) out_prob.evars.push_back(st);
            }
            Term* inst = substitute_term(th, q->subformula(), sub);
            if (!polarity) inst = th.mk_not(inst);
            return self(self, inst, true);
        }
        if (has_quantifier(t)) return false;
        Term* cond = polarity ? t : th.mk_not(t);
        collect_evars(cond, evar_seen, out_prob.evars);
        out_prob.conditions.push_back(cond);
        return true;
    };

    for (Term* raw : assertions) {
        Term* p = expand_definitions(th, formula_unlet(raw));
        if (!p) return false;
        if (!classify(classify, p, true)) return false;
    }
    return !out_prob.uclauses.empty();
}

EfSolver::EfSolver(Theory& th, LogProxy& logger, TerminationRequest* term_req)
    : th_(th), logger_(logger), term_req_(term_req) {}

bool EfSolver::can_handle(const Theory& th) {
    if (!th.has_logic()) return false;
    const std::string& nm = th.logic().name();
    return nm == "LRA" || nm == "LIA" || nm == "LIRA" || nm == "BV" ||
           nm == "UFLRA" || nm == "UFLIA" || nm == "ALL";
}

void EfSolver::reset() {
    model_vals_.clear();
    model_val_strings_.clear();
    decl_order_.clear();
    checked_logic_.clear();
    checked_conditions_.clear();
    checked_uclauses_.clear();
}

bool EfSolver::check_assertions(std::span<Term* const> assertions, std::string& out_error) const {
    if (!assertions.empty() && checked_conditions_.empty() && checked_uclauses_.empty()) {
        out_error = "EF model check failed: no verified problem snapshot available";
        return false;
    }
    for (Term* cond : checked_conditions_) {
        Term* v = eval_with_map(th_, cond, model_vals_);
        if (v != th_.true_term()) {
            out_error = "EF model check failed for condition: " + print_term::format_term(cond, true) +
                        " (evaluated to " + print_term::format_term(v, false) + ")";
            return false;
        }
    }
    if (checked_uclauses_.empty()) return true;
    SilentLogger slog;
    for (const auto& cc : checked_uclauses_) {
        OptionMap fopts(slog, false);
        fopts.set(":print-success", false);
        fopts.set(":ef-solver", std::string("off"));
        HelixSolver forall_ctx(fopts);
        populate_sub_solver(th_, forall_ctx, cc.udecls, checked_logic_);
        Term* inst_neg = subst_ground_map(th_, cc.neg_body_with_u, model_vals_);
        Term* parsed_neg = parse_term_into(forall_ctx, fopts, inst_neg);
        if (!parsed_neg) {
            out_error = "EF model check failed: could not parse instantiated universal clause";
            return false;
        }
        forall_ctx.assert_term(parsed_neg);
        LBool fr = forall_ctx.check_sat();
        if (fr != LBool::UNSAT) {
            out_error = "EF model check failed for universal clause negation: " +
                        print_term::format_term(inst_neg, true) +
                        (fr == LBool::SAT ? " (counterexample exists)" : " (check returned unknown)");
            return false;
        }
    }
    return true;
}

Term* EfSolver::evaluate(Term* t) const {
    if (!t) return th_.false_term();
    if (auto it = model_vals_.find(t); it != model_vals_.end()) return it->second;
    return eval_with_map(th_, t, model_vals_);
}

std::string EfSolver::format_model() const {
    std::ostringstream os;
    os << "(\n";
    for (const auto& [nm, s] : decl_order_) {
        auto it = model_val_strings_.find(nm);
        if (it == model_val_strings_.end()) continue;
        os << "  (define-fun " << nm << " () " << s->to_string() << " " << it->second << ")\n";
    }
    os << ")";
    return os.str();
}

EfResult EfSolver::solve(std::span<Term* const> assertions,
                         std::string_view gen_mode_str,
                         uint32_t max_iters) {
    reset();
    EfProblem prob;
    if (!ef_analyze(th_, assertions, prob)) {
        return EfResult::UNSUPPORTED;
    }
    // Only handle scalar atomic existential variables (Bool/Int/Real/BitVec) cleanly.
    for (Term* ev : prob.evars) {
        const Sort* rs = ev->sort()->real_sort();
        if (!rs->is_bool_sort() && !rs->is_numeric_sort() && !rs->is_bitvec_sort()) {
            return EfResult::UNSUPPORTED;
        }
        decl_order_.emplace_back(std::string(ev->as_app()->function()->name()), ev->sort());
    }

    const std::string qf_logic = strip_quant_logic(th_.logic().name() == "ALL" ? "QF_LIRA" : th_.logic().name());
    mbp::GenMode gen_mode = resolve_gen_mode(gen_mode_str);

    // Build exists_ctx
    SilentLogger slog;
    OptionMap eopts(slog, false);
    eopts.set(":print-success", false);
    eopts.set(":produce-models", true);
    eopts.set(":ef-solver", std::string("off"));
    HelixSolver exists_ctx(eopts);
    populate_sub_solver(th_, exists_ctx, prob.skolem_decls, qf_logic);

    for (Term* cond : prob.conditions) {
        Term* parsed = parse_term_into(exists_ctx, eopts, cond);
        if (!parsed) return EfResult::UNSUPPORTED;
        exists_ctx.assert_term(parsed);
    }

    // Prepare universal clause symbols (fresh @ef_u_<ci>_<vi> constants inside th_ for MBP).
    struct PreparedClause {
        std::vector<Term*> uconsts;
        std::vector<std::pair<std::string, Sort*>> udecls;
        Term* body_with_u = nullptr;
        Term* neg_body_with_u = nullptr;
    };
    std::vector<PreparedClause> pclauses;
    pclauses.reserve(prob.uclauses.size());
    for (size_t ci = 0; ci < prob.uclauses.size(); ++ci) {
        const auto& uc = prob.uclauses[ci];
        PreparedClause pc;
        std::unordered_map<TermVariable*, Term*> vsub;
        for (size_t vi = 0; vi < uc.uvars.size(); ++vi) {
            TermVariable* tv = uc.uvars[vi];
            Sort* rs = tv->sort()->real_sort();
            if (!rs->is_bool_sort() && !rs->is_numeric_sort() && !rs->is_bitvec_sort()) {
                return EfResult::UNSUPPORTED;
            }
            std::string uname = "@ef_u_" + std::to_string(ci) + "_" + std::to_string(vi);
            FunctionSymbol* ufn = th_.get_or_create_fresh_aux_fun(uname, {}, tv->sort());
            Term* ut = th_.term(ufn);
            pc.uconsts.push_back(ut);
            pc.udecls.emplace_back(std::string(ufn->name()), tv->sort());
            vsub[tv] = ut;
        }
        pc.body_with_u = substitute_term(th_, uc.body, vsub);
        pc.neg_body_with_u = th_.mk_not(pc.body_with_u);
        pclauses.push_back(std::move(pc));
    }

    for (uint32_t iter = 0; iter < max_iters; ++iter) {
        if (term_req_ && term_req_->is_termination_requested()) return EfResult::UNKNOWN;

        LBool er = exists_ctx.check_sat();
        if (er == LBool::UNSAT) return EfResult::UNSAT;
        if (er != LBool::SAT) return EfResult::UNKNOWN;

        // Extract candidate existential model `x`
        std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> x_map;
        std::unordered_map<std::string, std::string> x_strs;
        if (!prob.evars.empty()) {
            std::vector<Term*> e_terms;
            e_terms.reserve(prob.evars.size());
            for (Term* ev : prob.evars) {
                Term* et = parse_term_into(exists_ctx, eopts, ev);
                if (!et) return EfResult::UNSUPPORTED;
                e_terms.push_back(et);
            }
            auto vals = exists_ctx.get_value(e_terms);
            for (size_t i = 0; i < prob.evars.size(); ++i) {
                std::string vstr = print_term::format_term(vals[i].value, false);
                x_strs[std::string(prob.evars[i]->as_app()->function()->name())] = vstr;
                Term* th_val = parse_str_into(th_, eopts, vstr);
                if (!th_val) return EfResult::UNSUPPORTED;
                x_map[prob.evars[i]] = th_val;
            }
        }

        // Check every universal clause against candidate x
        bool found_cex = false;
        for (const auto& pc : pclauses) {
            if (term_req_ && term_req_->is_termination_requested()) return EfResult::UNKNOWN;

            OptionMap fopts(slog, false);
            fopts.set(":print-success", false);
            fopts.set(":produce-models", true);
            fopts.set(":ef-solver", std::string("off"));
            HelixSolver forall_ctx(fopts);
            populate_sub_solver(th_, forall_ctx, pc.udecls, qf_logic);

            Term* inst_neg = subst_ground_map(th_, pc.neg_body_with_u, x_map);
            Term* parsed_neg = parse_term_into(forall_ctx, fopts, inst_neg);
            if (!parsed_neg) return EfResult::UNSUPPORTED;
            forall_ctx.assert_term(parsed_neg);

            LBool fr = forall_ctx.check_sat();
            if (fr == LBool::UNSAT) continue;
            if (fr != LBool::SAT) return EfResult::UNKNOWN;

            // Counterexample witness y found!
            found_cex = true;
            std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> xy_map = x_map;
            std::vector<Term*> u_terms;
            u_terms.reserve(pc.uconsts.size());
            for (Term* ut : pc.uconsts) {
                Term* ft = parse_term_into(forall_ctx, fopts, ut);
                if (!ft) return EfResult::UNSUPPORTED;
                u_terms.push_back(ft);
            }
            auto yvals = forall_ctx.get_value(u_terms);
            for (size_t i = 0; i < pc.uconsts.size(); ++i) {
                std::string vstr = print_term::format_term(yvals[i].value, false);
                Term* th_val = parse_str_into(th_, fopts, vstr);
                if (!th_val) return EfResult::UNSUPPORTED;
                xy_map[pc.uconsts[i]] = th_val;
            }

            // Generalize `~body(X, Y)` over Y so Z(X) => exists Y. ~body(X, Y) and (X=x) |= Z(X).
            // Then assert `~Z(X)` into exists_ctx to block x and all equivalent bad candidates!
            mbp::EvalFn eval_fn = [&](Term* t) { return eval_with_map(th_, t, xy_map); };
            Term* neg_arr[1] = {pc.neg_body_with_u};
            Term* z = mbp::generalize_model(th_, eval_fn, neg_arr, pc.uconsts, gen_mode, 16);
            Term* block = th_.mk_not(z);
            Term* parsed_block = parse_term_into(exists_ctx, eopts, block);
            if (!parsed_block) return EfResult::UNSUPPORTED;
            exists_ctx.assert_term(parsed_block);
            break;
        }

        if (!found_cex) {
            // Verified solution!
            model_vals_ = std::move(x_map);
            model_val_strings_ = std::move(x_strs);
            checked_logic_ = qf_logic;
            checked_conditions_ = std::move(prob.conditions);
            checked_uclauses_.clear();
            checked_uclauses_.reserve(pclauses.size());
            for (auto& pc : pclauses) {
                checked_uclauses_.push_back({std::move(pc.udecls), pc.neg_body_with_u});
            }
            return EfResult::SAT;
        }
    }
    return EfResult::UNKNOWN;
}

} // namespace helix::ef

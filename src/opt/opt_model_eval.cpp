#include "opt/opt_context.hpp"
#include "logic/exceptions.hpp"
#include "logic/pb_utils.hpp"
#include "logic/print_term.hpp"
#include "logic/smtlib_constants.hpp"
#include "logic/term_utils.hpp"

#include <algorithm>
#include <sstream>
#include <unordered_map>
#include <unordered_set>

namespace helix::opt {

void OptContext::display_assignment(std::ostream& out) const {
    out << "(objectives\n";
    for (const auto& o : objectives_) {
        std::string label;
        if (o.kind == ObjKind::MaxSmt) {
            label = o.soft_id.empty() ? "soft" : o.soft_id;
        } else {
            label = print_term::format_term(o.term, false);
        }
        if (o.lower == o.upper) {
            out << " (" << label << " " << o.lower.format_smt2() << ")\n";
        } else {
            out << " (" << label << " (interval " << o.lower.format_smt2()
                << " " << o.upper.format_smt2() << "))\n";
        }
    }
    out << ")\n";
}

std::string OptContext::to_string() const {
    std::ostringstream os;
    if (!params_.logic.empty()) {
        os << "(set-logic " << params_.logic << ")\n";
    }
    std::vector<SortSymbol*> dt_sorts;
    for (const auto& e : th_.declared_sorts()) {
        if (e.value->is_internal()) continue;
        if (e.value->is_datatype()) {
            dt_sorts.push_back(e.value);
        } else {
            os << "(declare-sort " << print_term::quote_identifier(e.key) << " " << e.value->num_params() << ")\n";
        }
    }
    if (!dt_sorts.empty()) {
        os << "(declare-datatypes (";
        for (size_t i = 0; i < dt_sorts.size(); ++i) {
            if (i > 0) os << " ";
            os << "(" << print_term::quote_identifier(dt_sorts[i]->name()) << " "
               << dt_sorts[i]->num_params() << ")";
        }
        os << ") (";
        for (size_t i = 0; i < dt_sorts.size(); ++i) {
            if (i > 0) os << " ";
            SortSymbol* ds = dt_sorts[i];
            const bool has_par = !ds->dt_params().empty();
            if (has_par) {
                os << "(par (";
                for (size_t pi = 0; pi < ds->dt_params().size(); ++pi) {
                    if (pi > 0) os << " ";
                    os << print_term::quote_identifier(ds->dt_params()[pi]->name());
                }
                os << ") ";
            }
            os << "(";
            for (size_t ci = 0; ci < ds->dt_constructors().size(); ++ci) {
                if (ci > 0) os << " ";
                const auto& dc = ds->dt_constructors()[ci];
                os << "(" << print_term::quote_identifier(dc.name);
                for (size_t si = 0; si < dc.selectors.size(); ++si) {
                    os << " (" << print_term::quote_identifier(dc.selectors[si]) << " "
                       << dc.selector_sorts[si]->to_string() << ")";
                }
                os << ")";
            }
            os << ")";
            if (has_par) os << ")";
        }
        os << "))\n";
    }
    for (FunctionSymbol* f : th_.all_declared_funs_order()) {
        if (f->is_intern() || f->is_constructor() || f->is_selector() || f->is_tester()) continue;
        if (f->is_defined() && f->definition()) {
            os << "(define-fun " << print_term::quote_identifier(f->name()) << " (";
            auto dvars = f->definition_vars();
            for (size_t i = 0; i < dvars.size(); ++i) {
                if (i > 0) os << " ";
                os << "(" << print_term::quote_identifier(dvars[i]->name()) << " "
                   << dvars[i]->sort()->to_string() << ")";
            }
            os << ") " << f->return_sort()->to_string() << " "
               << print_term::format_term(f->definition(), false) << ")\n";
            continue;
        }
        if (!f->is_uninterpreted()) continue;
        os << "(declare-fun " << print_term::quote_identifier(f->name()) << " (";
        for (size_t i = 0; i < f->num_params(); ++i) {
            if (i > 0) os << " ";
            os << f->param_sorts()[i]->to_string();
        }
        os << ") " << f->return_sort()->to_string() << ")\n";
    }
    for (size_t i = 0; i < hard_.size(); ++i) {
        if (i < hard_is_tracked_.size() && hard_is_tracked_[i]) continue;
        os << "(assert " << print_term::format_term(hard_[i], false) << ")\n";
    }
    for (const auto& [tf, tl] : tracked_) {
        const bool synthetic_named =
            tl && tl->is_application() && tl->as_app()->num_params() == 0 &&
            !th_.lookup_declared_fun(tl->as_app()->function()->name());
        if (synthetic_named) {
            bool has_named = false;
            if (tf && tf->is_annotated()) {
                for (const auto& ann : tf->as_annot()->annotations()) {
                    if (ann.key == smtlib::NAMED) { has_named = true; break; }
                }
            }
            if (has_named) {
                os << "(assert " << print_term::format_term(tf, false) << ")\n";
            } else {
                os << "(assert (! " << print_term::format_term(tf, false) << " :named "
                   << print_term::quote_identifier(tl->as_app()->function()->name()) << "))\n";
            }
        } else {
            os << "(assert (=> " << print_term::format_term(tl, false) << " "
               << print_term::format_term(tf, false) << "))\n";
        }
    }
    for (const auto& o : objectives_) {
        if (o.kind == ObjKind::MaxSmt) {
            if (o.softs.empty()) {
                os << "(assert-soft true :weight 0";
                if (!o.soft_id.empty()) os << " :id " << print_term::quote_identifier(o.soft_id);
                os << ")\n";
            }
            for (const auto& sc : o.softs) {
                os << "(assert-soft " << print_term::format_term(sc.formula, false) << " :weight ";
                if (sc.weight.is_integral()) {
                    os << sc.weight.numerator().to_string();
                } else {
                    os << "(/ " << sc.weight.numerator().to_string() << " "
                       << sc.weight.denominator().to_string() << ")";
                }
                if (!o.soft_id.empty()) os << " :id " << print_term::quote_identifier(o.soft_id);
                os << ")\n";
            }
        } else {
            os << "(" << (o.kind == ObjKind::Maximize ? "maximize" : "minimize")
               << " " << print_term::format_term(o.term, false) << ")\n";
        }
    }
    os << "(check-sat)\n";
    return os.str();
}

Term* OptContext::evaluate_in_model(Term* root) const {
    return evaluate_in_snapshot(model_, root);
}

Term* OptContext::evaluate_in_snapshot(const OptModelSnapshot& snap, Term* root) const {
    if (!root || !snap.available) return root;
    std::unordered_map<FunctionSymbol*, Term*> cmap;
    cmap.reserve(snap.const_interps.size() * 2 + 1);
    for (const auto& [fn, val] : snap.const_interps) cmap[fn] = val;
    std::unordered_map<FunctionSymbol*, const ModelBuilder::FuncInterpData*> fmap;
    fmap.reserve(snap.func_interps.size() * 2 + 1);
    for (const auto& fi : snap.func_interps) fmap[fi.fun] = &fi;

    std::unordered_map<TermVariable*, Term*> env;
    std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> closed_memo;
    std::function<Term*(Term*)> eval_impl;
    std::function<Term*(Term*)> eval = [&](Term* t) -> Term* {
        if (!t) return t;
        while (t->is_annotated()) t = t->as_annot()->subterm();
        if (t->is_constant()) return t;
        if (t->is_variable()) {
            auto it = env.find(t->as_var());
            return it != env.end() ? it->second : t;
        }
        const bool can_memo = env.empty();
        if (can_memo) {
            auto mit = closed_memo.find(t);
            if (mit != closed_memo.end()) return mit->second;
        }
        Term* res = eval_impl(t);
        if (can_memo) closed_memo.emplace(t, res);
        return res;
    };
    eval_impl = [&](Term* t) -> Term* {
        if (t->is_let()) {
            auto* lt = t->as_let();
            std::vector<Term*> vals;
            vals.reserve(lt->values().size());
            for (Term* v : lt->values()) vals.push_back(eval(v));
            std::vector<Term*> prev;
            prev.reserve(lt->variables().size());
            for (size_t i = 0; i < lt->variables().size(); ++i) {
                auto pit = env.find(lt->variables()[i]);
                prev.push_back(pit != env.end() ? pit->second : nullptr);
                env[lt->variables()[i]] = vals[i];
            }
            Term* r = eval(lt->subterm());
            for (size_t i = 0; i < lt->variables().size(); ++i) {
                if (prev[i]) env[lt->variables()[i]] = prev[i];
                else env.erase(lt->variables()[i]);
            }
            return r;
        }
        if (!t->is_application()) return t;
        auto* app = t->as_app();
        FunctionSymbol* fn = app->function();
        if (fn->is_defined() && fn->definition()) {
            auto dvars = fn->definition_vars();
            std::vector<Term*> arg_vals;
            arg_vals.reserve(app->num_params());
            for (Term* p : app->parameters()) arg_vals.push_back(eval(p));
            std::vector<Term*> prev;
            prev.reserve(dvars.size());
            for (size_t i = 0; i < dvars.size() && i < arg_vals.size(); ++i) {
                auto pit = env.find(dvars[i]);
                prev.push_back(pit != env.end() ? pit->second : nullptr);
                env[dvars[i]] = arg_vals[i];
            }
            Term* r = eval(fn->definition());
            for (size_t i = 0; i < prev.size(); ++i) {
                if (prev[i]) env[dvars[i]] = prev[i];
                else env.erase(dvars[i]);
            }
            return r;
        }
        if (app->num_params() == 0) {
            if (fn == th_.true_term()->as_app()->function()) return th_.true_term();
            if (fn == th_.false_term()->as_app()->function()) return th_.false_term();
            fp::RoundingMode rm_val;
            if (Theory::is_rm_const(app, &rm_val)) return th_.rm_const(rm_val);
            auto it = cmap.find(fn);
            if (it != cmap.end()) return it->second;
            return t;
        }
        std::string_view nm = fn->name();
        if (nm == smtlib::NOT && app->num_params() == 1) {
            Term* a = eval(app->param(0));
            if (a == th_.true_term()) return th_.false_term();
            if (a == th_.false_term()) return th_.true_term();
            return t;
        }
        if (nm == smtlib::AND) {
            bool any_unknown = false;
            for (Term* p : app->parameters()) {
                Term* v = eval(p);
                if (v == th_.false_term()) return th_.false_term();
                if (v != th_.true_term()) any_unknown = true;
            }
            return any_unknown ? t : th_.true_term();
        }
        if (nm == smtlib::OR) {
            bool any_unknown = false;
            for (Term* p : app->parameters()) {
                Term* v = eval(p);
                if (v == th_.true_term()) return th_.true_term();
                if (v != th_.false_term()) any_unknown = true;
            }
            return any_unknown ? t : th_.false_term();
        }
        if (nm == smtlib::IMPLIES) {
            bool any_unknown = false;
            for (size_t i = 0; i + 1 < app->num_params(); ++i) {
                Term* v = eval(app->param(i));
                if (v == th_.false_term()) return th_.true_term();
                if (v != th_.true_term()) any_unknown = true;
            }
            Term* cons = eval(app->param(app->num_params() - 1));
            if (cons == th_.true_term()) return th_.true_term();
            if (any_unknown) return t;
            return cons;
        }
        if (nm == smtlib::XOR && app->num_params() >= 2) {
            bool acc = false;
            for (Term* p : app->parameters()) {
                Term* v = eval(p);
                if (v == th_.true_term()) acc = !acc;
                else if (v != th_.false_term()) return t;
            }
            return acc ? th_.true_term() : th_.false_term();
        }
        if (nm == smtlib::ITE && app->num_params() == 3) {
            Term* c = eval(app->param(0));
            if (c == th_.true_term()) return eval(app->param(1));
            if (c == th_.false_term()) return eval(app->param(2));
            return t;
        }
        if (pb::is_pb_op(nm)) {
            std::vector<uint8_t> bvals;
            bvals.reserve(app->num_params());
            bool all_bool = true;
            for (Term* p : app->parameters()) {
                Term* v = eval(p);
                if (v == th_.true_term()) bvals.push_back(1);
                else if (v == th_.false_term()) bvals.push_back(0);
                else { all_bool = false; break; }
            }
            if (all_bool) {
                return pb::eval_pb(nm, fn->indices(), bvals) ? th_.true_term() : th_.false_term();
            }
            return t;
        }
        if (nm == smtlib::CONST_SYM && app->sort()->is_array_sort() && app->num_params() == 1) {
            return th_.term(fn, eval(app->param(0)));
        }
        if (nm == smtlib::STORE && app->num_params() == 3) {
            return th_.term(fn, eval(app->param(0)), eval(app->param(1)), eval(app->param(2)));
        }
        if (nm == smtlib::SELECT && app->num_params() == 2) {
            Term* arr = eval(app->param(0));
            Term* idx = eval(app->param(1));
            auto vals_eq = [](Term* a, Term* b) {
                if (a == b) return true;
                if (a && b && a->is_constant() && b->is_constant()) {
                    if (a->sort()->is_numeric_sort() && b->sort()->is_numeric_sort()) {
                        return a->as_const()->rational() == b->as_const()->rational();
                    }
                    if (a->as_const()->const_kind() == b->as_const()->const_kind()) {
                        if (a->as_const()->is_string()) {
                            return a->as_const()->raw_string() == b->as_const()->raw_string();
                        }
                        if (a->as_const()->is_fp() || a->as_const()->is_bitvec() || a->as_const()->is_finite_field()) {
                            return a->sort()->real_sort()->equals_sort(b->sort()->real_sort()) &&
                                   a->as_const()->as_bigint() == b->as_const()->as_bigint();
                        }
                    }
                }
                fp::RoundingMode rma, rmb;
                if (Theory::is_rm_const(a, &rma) && Theory::is_rm_const(b, &rmb)) {
                    return rma == rmb;
                }
                return false;
            };
            while (arr && arr->is_application()) {
                auto* aa = arr->as_app();
                if (aa->function()->name() == smtlib::STORE && aa->num_params() == 3) {
                    if (vals_eq(aa->param(1), idx)) return aa->param(2);
                    arr = aa->param(0);
                    continue;
                }
                if (aa->function()->name() == smtlib::CONST_SYM && aa->num_params() == 1) {
                    return aa->param(0);
                }
                break;
            }
            return th_.term(fn, arr, idx);
        }
        if (Term* bvr = ModelBuilder::eval_bv_app(th_, app, eval)) return bvr;
        if (Term* fpr = ModelBuilder::eval_fp_app(th_, app, eval, true, &snap.fp_partial_interps)) return fpr;
        if (Term* ffr = ModelBuilder::eval_ff_app(th_, app, eval)) return ffr;
        if (Term* strr = ModelBuilder::eval_string_app(th_, app, eval)) return strr;

        if (fn->is_constructor()) {
            std::vector<Term*> cav;
            cav.reserve(app->num_params());
            for (Term* p : app->parameters()) cav.push_back(eval(p));
            return th_.term(fn, cav);
        }
        if (fn->is_selector() && app->num_params() == 1) {
            Term* dv = eval(app->param(0));
            if (dv && dv->is_application() && dv->as_app()->function()->is_constructor()) {
                SortSymbol* dsym = dv->sort()->real_sort()->symbol();
                for (const auto& dc : dsym->dt_constructors()) {
                    if (dc.name != dv->as_app()->function()->name()) continue;
                    for (size_t k = 0; k < dc.selectors.size(); ++k) {
                        if (dc.selectors[k] == nm) return dv->as_app()->param(k);
                    }
                }
            }
            auto fit = fmap.find(fn);
            if (fit != fmap.end()) {
                for (const auto& e : fit->second->entries) {
                    if (e.args.size() == 1 && e.args[0] == dv) return e.ret;
                }
                if (fit->second->else_val) return fit->second->else_val;
            }
            return th_.term(fn, dv);
        }
        if (fn->is_tester() && !fn->indices().empty() && app->num_params() == 1) {
            Term* dv = eval(app->param(0));
            if (dv && dv->is_application() && dv->as_app()->function()->is_constructor()) {
                return dv->as_app()->function()->name() == fn->indices()[0]
                    ? th_.true_term() : th_.false_term();
            }
            return th_.false_term();
        }

        std::vector<Term*> args;
        args.reserve(app->num_params());
        bool all_const = true;
        for (Term* p : app->parameters()) {
            Term* v = eval(p);
            args.push_back(v);
            if (!v || !v->is_constant()) all_const = false;
        }
        std::function<std::optional<bool>(Term*, Term*)> vals_eq_opt = [&](Term* a, Term* b) -> std::optional<bool> {
            if (!a || !b) return std::nullopt;
            if (a == b) return true;
            bool ab = (a == th_.true_term() || a == th_.false_term());
            bool bb = (b == th_.true_term() || b == th_.false_term());
            if (ab && bb) return a == b;
            fp::RoundingMode rma, rmb;
            if (Theory::is_rm_const(a, &rma) && Theory::is_rm_const(b, &rmb)) {
                return rma == rmb;
            }
            if (a->is_constant() && b->is_constant()) {
                if (a->sort()->is_numeric_sort() && b->sort()->is_numeric_sort()) {
                    return a->as_const()->rational() == b->as_const()->rational();
                }
                if (a->as_const()->const_kind() == b->as_const()->const_kind()) {
                    if (a->as_const()->is_string()) {
                        return a->as_const()->raw_string() == b->as_const()->raw_string();
                    }
                    if (a->as_const()->is_fp() || a->as_const()->is_bitvec() || a->as_const()->is_finite_field()) {
                        return a->sort()->real_sort()->equals_sort(b->sort()->real_sort()) &&
                               a->as_const()->as_bigint() == b->as_const()->as_bigint();
                    }
                    if (a->sort()->real_sort()->equals_sort(b->sort()->real_sort())) {
                        return a->as_const()->rational() == b->as_const()->rational();
                    }
                }
            }
            if (a->is_application() && b->is_application()) {
                auto* aa = a->as_app();
                auto* ba = b->as_app();
                if (aa->num_params() == 0 && ba->num_params() == 0 &&
                    aa->function()->is_model_value() && ba->function()->is_model_value() &&
                    a->sort()->real_sort()->equals_sort(b->sort()->real_sort())) {
                    return a == b;
                }
                if (aa->function()->is_constructor() && ba->function()->is_constructor()) {
                    if (aa->function() != ba->function() || aa->num_params() != ba->num_params()) {
                        return false;
                    }
                    bool any_unk = false;
                    for (size_t k = 0; k < aa->num_params(); ++k) {
                        auto eq = vals_eq_opt(aa->param(k), ba->param(k));
                        if (eq.has_value() && !*eq) return false;
                        if (!eq.has_value()) any_unk = true;
                    }
                    if (!any_unk) return true;
                }
            }
            return std::nullopt;
        };
        if (nm == smtlib::EQUALS && args.size() >= 2) {
            bool any_unknown = false;
            for (size_t i = 1; i < args.size(); ++i) {
                auto eq = vals_eq_opt(args[0], args[i]);
                if (eq.has_value() && !*eq) return th_.false_term();
                if (!eq.has_value()) any_unknown = true;
            }
            if (!any_unknown) return th_.true_term();
        }
        if (nm == smtlib::DISTINCT && args.size() >= 2) {
            bool any_unknown = false;
            for (size_t i = 0; i < args.size(); ++i) {
                for (size_t j = i + 1; j < args.size(); ++j) {
                    auto eq = vals_eq_opt(args[i], args[j]);
                    if (eq.has_value() && *eq) return th_.false_term();
                    if (!eq.has_value()) any_unknown = true;
                }
            }
            if (!any_unknown) return th_.true_term();
        }
        if (!args.empty() && all_const && args[0]->sort()->is_numeric_sort()) {
            Sort* rs = app->sort()->real_sort();
            auto get_r = [](Term* v) { return v->as_const()->rational(); };
            auto mk_b = [&](bool b) { return b ? th_.true_term() : th_.false_term(); };
            if (nm == smtlib::PLUS) {
                Rational acc = Rational::zero();
                for (Term* a : args) acc = acc.add(get_r(a));
                return th_.constant(acc, rs);
            }
            if (nm == smtlib::MINUS) {
                if (args.size() == 1) return th_.constant(get_r(args[0]).negate(), rs);
                Rational acc = get_r(args[0]);
                for (size_t i = 1; i < args.size(); ++i) acc = acc.sub(get_r(args[i]));
                return th_.constant(acc, rs);
            }
            if (nm == smtlib::MUL) {
                Rational acc = Rational::one();
                for (Term* a : args) acc = acc.mul(get_r(a));
                return th_.constant(acc, rs);
            }
            auto lookup_div0 = [&](std::string_view op_name, const Rational& dividend) -> Term* {
                for (const auto& e : snap.div_zero_interps) {
                    if (e.op == op_name && e.dividend == dividend && e.value) return e.value;
                }
                return nullptr;
            };
            if (nm == smtlib::DIVIDE && args.size() >= 2) {
                bool zero_div = false;
                Rational acc = get_r(args[0]);
                for (size_t i = 1; i < args.size(); ++i) {
                    Rational d = get_r(args[i]);
                    if (d.is_zero()) {
                        if (Term* dz = lookup_div0(smtlib::DIVIDE, acc)) {
                            acc = dz->is_constant() ? dz->as_const()->rational() : acc;
                            if (!dz->is_constant()) { zero_div = true; break; }
                        } else {
                            zero_div = true;
                            break;
                        }
                    } else {
                        acc = acc.div(d);
                    }
                }
                if (!zero_div) return th_.constant(acc, rs);
            }
            if (nm == smtlib::DIV && args.size() == 2 &&
                get_r(args[0]).is_integral() && get_r(args[1]).is_integral()) {
                Rational d = get_r(args[1]);
                if (d.is_zero()) {
                    if (Term* dz = lookup_div0(smtlib::DIV, get_r(args[0]))) return dz;
                } else {
                    Rational q = get_r(args[0]).div(d);
                    return th_.constant(d.signum() > 0 ? q.floor() : q.ceil(), th_.int_sort());
                }
            }
            if (nm == smtlib::MOD && args.size() == 2 &&
                get_r(args[0]).is_integral() && get_r(args[1]).is_integral()) {
                Rational a = get_r(args[0]);
                Rational d = get_r(args[1]);
                if (d.is_zero()) {
                    if (Term* dz = lookup_div0(smtlib::MOD, a)) return dz;
                } else {
                    Rational q = a.div(d);
                    Rational qi = d.signum() > 0 ? q.floor() : q.ceil();
                    return th_.constant(a.sub(d.mul(qi)), th_.int_sort());
                }
            }
            if (nm == smtlib::ABS && args.size() == 1) {
                return th_.constant(get_r(args[0]).abs(), rs);
            }
            if (nm == smtlib::TO_REAL && args.size() == 1) {
                return th_.constant(get_r(args[0]), th_.real_sort());
            }
            if (nm == smtlib::TO_INT && args.size() == 1) {
                return th_.constant(get_r(args[0]).floor(), th_.int_sort());
            }
            if (nm == smtlib::IS_INT && args.size() == 1) {
                return mk_b(get_r(args[0]).is_integral());
            }
            if (nm == smtlib::DIVISIBLE && args.size() == 1 && !fn->indices().empty() &&
                get_r(args[0]).is_integral()) {
                BigInt d(std::string(fn->indices()[0]));
                if (!d.is_zero()) {
                    Rational r = get_r(args[0]).div(Rational::value_of(d));
                    return mk_b(r.is_integral());
                }
            }
            if (nm == smtlib::LT && args.size() >= 2) {
                bool ok = true;
                for (size_t i = 0; i + 1 < args.size(); ++i) {
                    if (!(get_r(args[i]) < get_r(args[i + 1]))) { ok = false; break; }
                }
                return mk_b(ok);
            }
            if (nm == smtlib::LEQ && args.size() >= 2) {
                bool ok = true;
                for (size_t i = 0; i + 1 < args.size(); ++i) {
                    if (!(get_r(args[i]) <= get_r(args[i + 1]))) { ok = false; break; }
                }
                return mk_b(ok);
            }
            if (nm == smtlib::GT && args.size() >= 2) {
                bool ok = true;
                for (size_t i = 0; i + 1 < args.size(); ++i) {
                    if (!(get_r(args[i]) > get_r(args[i + 1]))) { ok = false; break; }
                }
                return mk_b(ok);
            }
            if (nm == smtlib::GEQ && args.size() >= 2) {
                bool ok = true;
                for (size_t i = 0; i + 1 < args.size(); ++i) {
                    if (!(get_r(args[i]) >= get_r(args[i + 1]))) { ok = false; break; }
                }
                return mk_b(ok);
            }
        }
        auto fit = fmap.find(fn);
        if (fit != fmap.end()) {
            for (const auto& e : fit->second->entries) {
                if (e.args.size() != args.size()) continue;
                bool match = true;
                for (size_t i = 0; i < args.size(); ++i) {
                    auto eq = vals_eq_opt(e.args[i], args[i]);
                    if (!eq.has_value() || !*eq) { match = false; break; }
                }
                if (match) return e.ret;
            }
            if (fit->second->else_val) return fit->second->else_val;
        }
        return t;
    };
    return eval(root);
}

void OptContext::validate_result(LBool status, const std::vector<Term*>& assumptions) const {
    auto fail_val = [](const std::string& msg) {
        throw SMTLIBException("Opt validation failed: " + msg);
    };

    // 1. Every objective interval must be well-formed (lower <= upper) for all statuses.
    for (size_t i = 0; i < objectives_.size(); ++i) {
        if (objectives_[i].upper < objectives_[i].lower) {
            fail_val("objective " + std::to_string(i) + " has inverted bounds [" +
                     objectives_[i].lower.format_smt2() + ", " +
                     objectives_[i].upper.format_smt2() + "]");
        }
    }

    auto has_unverifiable_syntax = [](const Term* root) -> bool {
        if (!root) return false;
        std::unordered_set<const Term*> vis;
        std::vector<const Term*> stk{root};
        while (!stk.empty()) {
            const Term* t = stk.back();
            stk.pop_back();
            if (!t || !vis.insert(t).second) continue;
            if (t->is_quantified() || t->is_lambda() || t->is_match()) return true;
            if (t->sort()) {
                const Sort* rs = t->sort()->real_sort();
                if (rs->is_array_sort() || rs->is_reglan_sort()) return true;
            }
            if (t->is_annotated()) stk.push_back(t->as_annot()->subterm());
            else if (t->is_let()) {
                for (Term* v : t->as_let()->values()) stk.push_back(v);
                stk.push_back(t->as_let()->subterm());
            } else if (t->is_application()) {
                const auto* app = t->as_app();
                if (app->function()->is_defined() && app->function()->definition()) {
                    stk.push_back(app->function()->definition());
                }
                for (Term* p : app->parameters()) stk.push_back(p);
            }
        }
        return false;
    };

    auto term_has_algebraic_val = [](const Term* root) -> bool {
        if (!root) return false;
        std::unordered_set<const Term*> vis;
        std::vector<const Term*> stk{root};
        while (!stk.empty()) {
            const Term* t = stk.back();
            stk.pop_back();
            if (!t || !vis.insert(t).second) continue;
            if (t->is_annotated()) {
                stk.push_back(t->as_annot()->subterm());
            } else if (t->is_application()) {
                const auto* app = t->as_app();
                const auto* fn = app->function();
                if (fn->is_uninterpreted_internal() && fn->name() == "root-obj") return true;
                for (Term* p : app->parameters()) stk.push_back(p);
            }
        }
        return false;
    };

    // Real algebraic model values `(root-obj ...)` from LibPoly/MCSAT cannot be folded by
    // rational constant arithmetic in `evaluate_in_snapshot`; still catch explicit `false`.
    auto snap_has_algebraic_val = [&](const OptModelSnapshot& snap) -> bool {
        for (const auto& [fn, val] : snap.const_interps) {
            (void)fn;
            if (term_has_algebraic_val(val)) return true;
        }
        for (const auto& fi : snap.func_interps) {
            if (term_has_algebraic_val(fi.else_val)) return true;
            for (const auto& e : fi.entries) {
                if (term_has_algebraic_val(e.ret)) return true;
            }
        }
        for (const auto& dz : snap.div_zero_interps) {
            if (term_has_algebraic_val(dz.value)) return true;
        }
        return false;
    };

    auto check_constraints = [&](const OptModelSnapshot& snap, std::string_view label) {
        if (!snap.available) fail_val(std::string(label) + " is not available");
        const bool has_alg = snap_has_algebraic_val(snap);
        std::unordered_set<const FunctionSymbol*> unmat_set(
            snap.unmaterialized_strings.begin(), snap.unmaterialized_strings.end());
        auto term_uses_unmat_string = [&](const Term* root) -> bool {
            if (unmat_set.empty() || !root) return false;
            std::unordered_set<const Term*> vis;
            std::vector<const Term*> stk{root};
            while (!stk.empty()) {
                const Term* t = stk.back();
                stk.pop_back();
                if (!t || !vis.insert(t).second) continue;
                if (t->is_annotated()) {
                    stk.push_back(t->as_annot()->subterm());
                } else if (t->is_let()) {
                    for (Term* v : t->as_let()->values()) stk.push_back(v);
                    stk.push_back(t->as_let()->subterm());
                } else if (t->is_application()) {
                    const auto* app = t->as_app();
                    if (unmat_set.count(app->function())) return true;
                    if (app->function()->is_defined() && app->function()->definition()) {
                        stk.push_back(app->function()->definition());
                    }
                    for (Term* p : app->parameters()) stk.push_back(p);
                }
            }
            return false;
        };
        for (size_t i = 0; i < hard_.size(); ++i) {
            Term* hf = hard_[i];
            if (!hf || term_uses_unmat_string(hf)) continue;
            Term* ev = evaluate_in_snapshot(snap, hf);
            if (ev == th_.false_term()) {
                fail_val(std::string(label) + " violates hard constraint #" + std::to_string(i) +
                         ": " + print_term::format_term(hf, false));
            }
            if (ev != th_.true_term() && !has_alg && !has_unverifiable_syntax(hf)) {
                fail_val(std::string(label) + " did not verify hard constraint #" + std::to_string(i) +
                         ": " + print_term::format_term(hf, false) + " -> " +
                         print_term::format_term(ev, false));
            }
        }
        for (size_t i = 0; i < tracked_.size(); ++i) {
            Term* tl = tracked_[i].second;
            if (!tl || term_uses_unmat_string(tl)) continue;
            // Synthetic SMT-LIB2 `:named` labels are created via `get_or_create_instantiated_fun`
            // rather than `declare-fun` so they do not pollute user models; their underlying
            // formula `tracked_[i].first` is already validated via `hard_`.
            const bool synthetic_label =
                tl->is_application() && tl->as_app()->num_params() == 0 &&
                !th_.lookup_declared_fun(tl->as_app()->function()->name());
            Term* ev = evaluate_in_snapshot(snap, tl);
            if (ev == th_.false_term()) {
                fail_val(std::string(label) + " violates tracked label #" + std::to_string(i) +
                         ": " + print_term::format_term(tl, false));
            }
            if (!synthetic_label && ev != th_.true_term() && !has_alg && !has_unverifiable_syntax(tl)) {
                fail_val(std::string(label) + " did not verify tracked label #" + std::to_string(i) +
                         ": " + print_term::format_term(tl, false) + " -> " +
                         print_term::format_term(ev, false));
            }
        }
        for (size_t i = 0; i < assumptions.size(); ++i) {
            Term* af = assumptions[i];
            if (!af || term_uses_unmat_string(af)) continue;
            Term* ev = evaluate_in_snapshot(snap, af);
            if (ev == th_.false_term()) {
                fail_val(std::string(label) + " violates assumption #" + std::to_string(i) +
                         ": " + print_term::format_term(af, false));
            }
            if (ev != th_.true_term() && !has_alg && !has_unverifiable_syntax(af)) {
                fail_val(std::string(label) + " did not verify assumption #" + std::to_string(i) +
                         ": " + print_term::format_term(af, false));
            }
        }
    };

    auto eval_obj_rat = [&](const OptModelSnapshot& snap, const Objective& obj, Rational& out_v) -> bool {
        if (obj.kind == ObjKind::MaxSmt) {
            const bool has_alg = snap_has_algebraic_val(snap);
            std::unordered_set<const FunctionSymbol*> unmat_set(
                snap.unmaterialized_strings.begin(), snap.unmaterialized_strings.end());
            auto soft_uses_unmat = [&](const Term* root) -> bool {
                if (unmat_set.empty() || !root) return false;
                std::unordered_set<const Term*> vis;
                std::vector<const Term*> stk{root};
                while (!stk.empty()) {
                    const Term* t = stk.back();
                    stk.pop_back();
                    if (!t || !vis.insert(t).second) continue;
                    if (t->is_annotated()) stk.push_back(t->as_annot()->subterm());
                    else if (t->is_let()) {
                        for (Term* v : t->as_let()->values()) stk.push_back(v);
                        stk.push_back(t->as_let()->subterm());
                    } else if (t->is_application()) {
                        const auto* app = t->as_app();
                        if (unmat_set.count(app->function())) return true;
                        if (app->function()->is_defined() && app->function()->definition()) {
                            stk.push_back(app->function()->definition());
                        }
                        for (Term* p : app->parameters()) stk.push_back(p);
                    }
                }
                return false;
            };
            Rational cost = Rational::zero();
            for (const auto& sc : obj.softs) {
                if (soft_uses_unmat(sc.formula)) return false;
                Term* ev = evaluate_in_snapshot(snap, sc.formula);
                if (ev == th_.true_term()) continue;
                if (ev == th_.false_term()) {
                    cost = cost.add(sc.weight);
                    continue;
                }
                if (has_alg || has_unverifiable_syntax(sc.formula)) return false;
                cost = cost.add(sc.weight);
            }
            out_v = cost;
            return true;
        }
        if (!obj.term || has_unverifiable_syntax(obj.term)) return false;
        Term* vt = evaluate_in_snapshot(snap, obj.term);
        if (!vt || !vt->is_constant()) return false;
        if (vt->sort()->is_numeric_sort()) {
            out_v = vt->as_const()->rational();
            return true;
        }
        if (vt->sort()->is_bitvec_sort()) {
            out_v = Rational::value_of(vt->as_const()->as_bigint());
            return true;
        }
        return false;
    };

    auto check_obj_in_snap = [&](const OptModelSnapshot& snap, size_t idx, std::string_view label) {
        const auto& obj = objectives_[idx];
        Rational val;
        if (!eval_obj_rat(snap, obj, val)) return;
        const OptValue v_opt = OptValue::from_rational(val);
        if (obj.lower == obj.upper) {
            if (obj.lower.is_finite() && !obj.lower.has_eps()) {
                if (val != obj.lower.finite) {
                    fail_val(std::string(label) + " objective #" + std::to_string(idx) +
                             " model value " + val.to_string() + " != reported exact optimum " +
                             obj.lower.format_smt2());
                }
            } else if (obj.lower.is_finite() && obj.lower.has_eps()) {
                if (obj.lower.eps_coeff < 0 && !(val < obj.lower.finite)) {
                    fail_val(std::string(label) + " objective #" + std::to_string(idx) +
                             " model value " + val.to_string() + " not strictly below open supremum " +
                             obj.lower.format_smt2());
                }
                if (obj.lower.eps_coeff > 0 && !(val > obj.lower.finite)) {
                    fail_val(std::string(label) + " objective #" + std::to_string(idx) +
                             " model value " + val.to_string() + " not strictly above open infimum " +
                             obj.lower.format_smt2());
                }
            }
        } else {
            if (obj.lower.is_finite() && v_opt < obj.lower) {
                fail_val(std::string(label) + " objective #" + std::to_string(idx) +
                         " model value " + val.to_string() + " < lower bound " +
                         obj.lower.format_smt2());
            }
            if (obj.upper.is_finite() && obj.upper < v_opt) {
                fail_val(std::string(label) + " objective #" + std::to_string(idx) +
                         " model value " + val.to_string() + " > upper bound " +
                         obj.upper.format_smt2());
            }
        }
    };

    if (status == LBool::UNKNOWN) {
        if (model_.available) {
            check_constraints(model_, "unknown incumbent model");
            if (params_.priority != "box" && objectives_.size() == 1 &&
                !objectives_[0].lower.has_eps() && !objectives_[0].upper.has_eps()) {
                check_obj_in_snap(model_, 0, "unknown incumbent model");
            }
        }
        if (params_.priority == "box") {
            for (size_t i = 0; i < objectives_.size() && i < box_models_.size(); ++i) {
                if (!box_models_[i].available) continue;
                std::string lbl = "unknown box model[" + std::to_string(i) + "]";
                check_constraints(box_models_[i], lbl);
                if (!objectives_[i].lower.has_eps() && !objectives_[i].upper.has_eps()) {
                    check_obj_in_snap(box_models_[i], i, lbl);
                }
            }
        }
        return;
    }
    if (status != LBool::SAT) return;

    check_constraints(model_, "primary model");

    if (params_.priority == "box") {
        for (size_t i = 0; i < objectives_.size(); ++i) {
            if (i < box_models_.size() && box_models_[i].available) {
                std::string lbl = "box model[" + std::to_string(i) + "]";
                check_constraints(box_models_[i], lbl);
                check_obj_in_snap(box_models_[i], i, lbl);
            } else if (objectives_.size() == 1) {
                check_obj_in_snap(model_, 0, "box-1 model");
            }
        }
    } else if (params_.priority == "pareto") {
        for (size_t i = 0; i < objectives_.size(); ++i) {
            check_obj_in_snap(model_, i, "pareto model");
        }
        if (pareto_points_.size() >= 2) {
            const auto& cur = pareto_points_.back();
            auto dominates = [&](const std::vector<OptValue>& a, const std::vector<OptValue>& b) -> bool {
                bool strict = false;
                for (size_t k = 0; k < objectives_.size() && k < a.size() && k < b.size(); ++k) {
                    const bool is_max = (objectives_[k].kind == ObjKind::Maximize);
                    if (is_max) {
                        if (a[k] < b[k]) return false;
                        if (b[k] < a[k]) strict = true;
                    } else {
                        if (b[k] < a[k]) return false;
                        if (a[k] < b[k]) strict = true;
                    }
                }
                return strict;
            };
            for (size_t pi = 0; pi + 1 < pareto_points_.size(); ++pi) {
                if (dominates(pareto_points_[pi], cur)) {
                    fail_val("pareto point #" + std::to_string(pareto_points_.size() - 1) +
                             " is dominated by earlier point #" + std::to_string(pi));
                }
                if (dominates(cur, pareto_points_[pi])) {
                    fail_val("pareto point #" + std::to_string(pareto_points_.size() - 1) +
                             " dominates earlier point #" + std::to_string(pi));
                }
            }
        }
    } else {
        // Lexicographic priority: all finite objectives up to the first unbounded (and all
        // finite objectives solved after unbounded when lex_after_unbounded is enabled) must
        // agree with model_.
        bool saw_unbounded = false;
        for (size_t i = 0; i < objectives_.size(); ++i) {
            const auto& obj = objectives_[i];
            if (!saw_unbounded || params_.lex_after_unbounded) {
                check_obj_in_snap(model_, i, "lex model");
            }
            if (!obj.lower.is_finite() || !obj.upper.is_finite()) {
                saw_unbounded = true;
            }
        }
    }
}

void OptContext::apply_results_from(const OptContext& src) {
    stats_ = src.stats_;
    last_result_ = src.last_result_;
    reason_unknown_ = src.reason_unknown_;
    unsat_core_ = src.unsat_core_;
    model_ = src.model_;
    box_active_ = src.box_active_;
    box_index_ = src.box_index_;
    box_models_ = src.box_models_;
    box_statuses_ = src.box_statuses_;
    box_assumps_ = src.box_assumps_;
    pareto_active_ = src.pareto_active_;
    pareto1_done_ = src.pareto1_done_;
    pareto_points_ = src.pareto_points_;
    pareto_assumps_ = src.pareto_assumps_;
    pareto_epoch_ = src.pareto_epoch_;
    const size_t n = std::min(objectives_.size(), src.objectives_.size());
    for (size_t i = 0; i < n; ++i) {
        objectives_[i].lower = src.objectives_[i].lower;
        objectives_[i].upper = src.objectives_[i].upper;
    }
}

void OptContext::clone_state_from(const OptContext& src,
                                  const std::function<Term*(Term*)>& tr_term,
                                  const std::function<FunctionSymbol*(FunctionSymbol*)>& tr_fun,
                                  const std::function<Sort*(Sort*)>& tr_sort) {
    reset_worker();
    params_ = src.params_;
    stats_ = src.stats_;
    last_result_ = src.last_result_;
    reason_unknown_ = src.reason_unknown_;
    hard_.clear();
    for (Term* t : src.hard_) hard_.push_back(tr_term(t));
    hard_is_tracked_ = src.hard_is_tracked_;
    tracked_.clear();
    for (const auto& [a, l] : src.tracked_) tracked_.emplace_back(tr_term(a), tr_term(l));
    init_vals_.clear();
    for (const auto& [v, val] : src.init_vals_) init_vals_.emplace_back(tr_term(v), tr_term(val));
    objectives_.clear();
    soft_id_to_idx_.clear();
    for (size_t i = 0; i < src.objectives_.size(); ++i) {
        const auto& so = src.objectives_[i];
        Objective d;
        d.kind = so.kind;
        d.term = so.term ? tr_term(so.term) : nullptr;
        d.soft_id = so.soft_id;
        for (const auto& sc : so.softs) d.softs.push_back({tr_term(sc.formula), sc.weight});
        d.lower = so.lower;
        d.upper = so.upper;
        objectives_.push_back(std::move(d));
        if (so.kind == ObjKind::MaxSmt) {
            soft_id_to_idx_[so.soft_id] = static_cast<unsigned>(i);
        }
    }
    soft_term_trail_ = src.soft_term_trail_;
    hard_marks_ = src.hard_marks_;
    tracked_marks_ = src.tracked_marks_;
    init_marks_ = src.init_marks_;
    obj_marks_ = src.obj_marks_;
    soft_trail_marks_ = src.soft_trail_marks_;
    unsat_core_.clear();
    for (Term* c : src.unsat_core_) unsat_core_.push_back(tr_term(c));
    pareto_active_ = src.pareto_active_;
    pareto1_done_ = src.pareto1_done_;
    pareto_points_ = src.pareto_points_;
    pareto_assumps_.clear();
    for (Term* a : src.pareto_assumps_) pareto_assumps_.push_back(tr_term(a));
    pareto_epoch_ = src.pareto_epoch_;
    hard_cache_ = {};
    hard_cache_marks_.clear();

    auto tr_snapshot = [&](const OptModelSnapshot& s) {
        OptModelSnapshot dst;
        dst.available = s.available;
        dst.model_string = s.model_string;
        for (const auto& [f, v] : s.const_interps) {
            dst.const_interps.emplace_back(tr_fun(f), tr_term(v));
        }
        for (const auto& fi : s.func_interps) {
            ModelBuilder::FuncInterpData nfi;
            nfi.fun = tr_fun(fi.fun);
            nfi.else_val = tr_term(fi.else_val);
            for (const auto& e : fi.entries) {
                ModelBuilder::FunEntry ne;
                for (Term* a : e.args) ne.args.push_back(tr_term(a));
                ne.ret = tr_term(e.ret);
                nfi.entries.push_back(std::move(ne));
            }
            dst.func_interps.push_back(std::move(nfi));
        }
        for (const auto& [so, u] : s.sort_universes) {
            std::vector<Term*> nu;
            for (Term* t : u) nu.push_back(tr_term(t));
            dst.sort_universes.emplace_back(tr_sort(so), std::move(nu));
        }
        for (const auto& e : s.div_zero_interps) {
            dst.div_zero_interps.push_back({e.op, e.dividend, e.value ? tr_term(e.value) : nullptr});
        }
        dst.fp_partial_interps = s.fp_partial_interps;
        dst.unmaterialized_strings.reserve(s.unmaterialized_strings.size());
        for (FunctionSymbol* fn : s.unmaterialized_strings) {
            if (fn) dst.unmaterialized_strings.push_back(tr_fun(fn));
        }
        return dst;
    };

    model_ = tr_snapshot(src.model_);
    box_active_ = src.box_active_;
    box_index_ = src.box_index_;
    box_statuses_ = src.box_statuses_;
    box_models_.clear();
    box_models_.reserve(src.box_models_.size());
    for (const auto& bm : src.box_models_) {
        box_models_.push_back(tr_snapshot(bm));
    }
    box_assumps_.clear();
    for (Term* a : src.box_assumps_) box_assumps_.push_back(tr_term(a));
}


} // namespace helix::opt

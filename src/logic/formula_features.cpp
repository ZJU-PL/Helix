#include "logic/formula_features.hpp"
#include "logic/smtlib_constants.hpp"
#include "theory/fp/fp_rewriter.hpp"
#include "theory/strings/string_state.hpp"

#include <unordered_set>
#include <vector>

namespace helix {

namespace {

void scan_sort_features(const Sort* s, FormulaFeatures& out,
                        std::unordered_set<const Sort*>& seen_sorts) {
    if (!s) return;
    std::vector<const Sort*> stk{s};
    while (!stk.empty()) {
        const Sort* cur = stk.back();
        stk.pop_back();
        if (!cur) continue;
        const Sort* rs = cur->real_sort();
        if (!rs || !seen_sorts.insert(rs).second) continue;
        if (rs->is_bool_sort()) continue;
        if (rs->is_int_sort()) out.has_int = true;
        else if (rs->is_real_sort()) out.has_real = true;
        else if (rs->is_bitvec_sort()) out.has_bv = true;
        else if (rs->is_fp_sort() || rs->is_rm_sort()) out.has_fp = true;
        else if (rs->is_datatype_sort()) out.has_dt = true;
        else if (rs->is_string_sort() || rs->is_reglan_sort()) out.has_strings = true;
        else if (rs->is_finite_field_sort()) out.has_ff = true;
        else if (rs->is_array_sort()) out.has_arrays = true;
        else if (!rs->is_internal()) out.has_uninterp_sort = true;
        for (const Sort* arg : rs->args()) {
            stk.push_back(arg);
        }
    }
}

bool is_trivial_const_arith(const Term* t) noexcept {
    while (t && t->is_annotated()) t = t->as_annot()->subterm();
    if (!t) return false;
    if (t->is_constant()) return true;
    if (t->is_application()) {
        const auto* app = t->as_app();
        if (app->function()->name() == smtlib::MINUS && app->num_params() == 1) {
            return is_trivial_const_arith(app->param(0));
        }
    }
    return false;
}

} // namespace

FormulaFeatures scan_formula_features(std::span<Term* const> assertions,
                                      std::span<Term* const> assumptions,
                                      size_t max_nodes) {
    FormulaFeatures feat;
    std::unordered_set<const Term*> vis;
    std::unordered_set<const Sort*> seen_sorts;
    std::vector<const Term*> stk;
    stk.reserve(assertions.size() + assumptions.size());
    for (Term* t : assertions) stk.push_back(t);
    for (Term* t : assumptions) stk.push_back(t);

    size_t visited = 0;
    while (!stk.empty()) {
        if (visited >= max_nodes) {
            feat.truncated = true;
            break;
        }
        const Term* t = stk.back();
        stk.pop_back();
        if (!t || !vis.insert(t).second) continue;
        ++visited;

        scan_sort_features(t->sort(), feat, seen_sorts);

        if (t->is_constant()) {
            if (t->as_const()->is_string()) feat.has_strings = true;
            continue;
        }
        if (t->is_quantified()) {
            feat.has_quant = true;
            for (TermVariable* tv : t->as_quant()->variables()) {
                scan_sort_features(tv->sort(), feat, seen_sorts);
            }
            stk.push_back(t->as_quant()->subformula());
        } else if (t->is_annotated()) {
            for (const auto& ann : t->as_annot()->annotations()) {
                if (ann.key == ":pattern") feat.has_patterns = true;
            }
            stk.push_back(t->as_annot()->subterm());
        } else if (t->is_let()) {
            for (Term* v : t->as_let()->values()) stk.push_back(v);
            stk.push_back(t->as_let()->subterm());
        } else if (t->is_lambda()) {
            feat.has_lambda = true;
            for (TermVariable* tv : t->as_lambda()->variables()) {
                scan_sort_features(tv->sort(), feat, seen_sorts);
            }
            stk.push_back(t->as_lambda()->subterm());
        } else if (t->is_match()) {
            feat.has_match = true;
            feat.has_dt = true;
            stk.push_back(t->as_match()->data_term());
            for (const auto& mc : t->as_match()->cases()) stk.push_back(mc.body);
        } else if (t->is_application()) {
            const auto* app = t->as_app();
            const FunctionSymbol* fn = app->function();
            const std::string_view nm = fn->name();

            if (fn->is_special_relation()) {
                feat.has_special_relations = true;
                feat.has_uf = true;
            }
            if (fn->is_constructor() || fn->is_selector() || fn->is_tester()) {
                feat.has_dt = true;
            }
            if (fn->is_uninterpreted() && !fn->is_defined() &&
                !fn->is_constructor() && !fn->is_selector() &&
                !fn->is_tester() && !fn->is_model_value() &&
                app->num_params() > 0) {
                feat.has_uf = true;
            }
            if (fn->is_intern()) {
                if (nm == smtlib::SELECT || nm == smtlib::STORE || nm == smtlib::CONST_SYM ||
                    nm == smtlib::DIFF) {
                    feat.has_arrays = true;
                } else if (nm == smtlib::MUL && app->num_params() >= 2) {
                    size_t non_const = 0;
                    for (Term* p : app->parameters()) {
                        if (!is_trivial_const_arith(p)) {
                            if (++non_const >= 2) break;
                        }
                    }
                    if (non_const >= 2) {
                        const Sort* rs = app->sort()->real_sort();
                        if (rs->is_int_sort()) feat.has_nonlinear_int = true;
                        else if (rs->is_real_sort()) feat.has_nonlinear_real = true;
                    }
                } else if (nm == smtlib::DIV || nm == smtlib::MOD || nm == smtlib::DIVISIBLE) {
                    feat.has_int = true;
                    feat.has_div_mod = true;
                    feat.has_nonlinear_int = true;
                } else if (nm == smtlib::DIVIDE) {
                    feat.has_real = true;
                    if (app->num_params() >= 2) {
                        for (size_t i = 1; i < app->num_params(); ++i) {
                            if (!is_trivial_const_arith(app->param(i))) {
                                feat.has_nonlinear_real = true;
                                break;
                            }
                        }
                    }
                } else if (nm == smtlib::TO_INT || nm == smtlib::IS_INT || nm == smtlib::TO_REAL) {
                    feat.has_int = true;
                    feat.has_real = true;
                    feat.has_int_real_mix = true;
                } else if (fp::is_fp_operator_name(nm)) {
                    feat.has_fp = true;
                } else if (strings::StringState::is_string_or_regex_op_name(nm)) {
                    feat.has_strings = true;
                } else if (nm == smtlib::FF_ADD || nm == smtlib::FF_SUB ||
                           nm == smtlib::FF_NEG || nm == smtlib::FF_MUL ||
                           nm == smtlib::FF_BITSUM) {
                    feat.has_ff = true;
                }
            }
            if (fn->is_defined() && fn->definition()) {
                stk.push_back(fn->definition());
            }
            for (Term* p : app->parameters()) stk.push_back(p);
        }
    }

    if (feat.has_int && feat.has_real) {
        feat.has_int_real_mix = true;
    }
    return feat;
}

Logics FormulaFeatures::infer_logic() const {
    if (truncated) return Logics::all_logic();

    uint32_t f = 0;
    if (has_quant) f |= Logics::QU;
    if (has_arrays) f |= Logics::AX;
    if (has_uf || has_uninterp_sort) f |= Logics::UF;
    if (has_bv) f |= Logics::BV;
    if (has_fp) f |= Logics::FP;
    if (has_dt) f |= Logics::DT;
    if (has_strings) f |= Logics::S;
    if (has_ff) f |= Logics::FF;
    if (has_int) f |= Logics::IA;
    if (has_real) f |= Logics::RA;
    if (has_nonlinear_arith()) f |= Logics::NA;
    else if (has_arith()) f |= Logics::LA;

    if (f == 0) {
        return Logics::value_of("QF_SAT");
    }

    std::string name;
    if (!has_quant) name += "QF_";
    if (has_arrays && !has_uf && !has_uninterp_sort && !has_bv && !has_fp &&
        !has_dt && !has_strings && !has_ff && !has_arith()) {
        name += "AX";
        return Logics(std::move(name), f);
    }
    if (has_ff && !has_arrays && !has_uf && !has_uninterp_sort && !has_bv &&
        !has_fp && !has_dt && !has_strings && !has_arith()) {
        name += "FF";
        return Logics(std::move(name), f);
    }
    if (has_arrays) name += 'A';
    if (has_uf || has_uninterp_sort) name += "UF";
    if (has_bv) name += "BV";
    if (has_fp) name += "FP";
    if (has_dt) name += "DT";
    if (has_strings) name += 'S';
    if (has_ff) name += "FF";
    if (has_arith()) {
        const bool nl = has_nonlinear_arith();
        if (has_int && has_real) name += (nl ? "NIRA" : "LIRA");
        else if (has_int) name += (nl ? "NIA" : "LIA");
        else name += (nl ? "NRA" : "LRA");
    }
    return Logics(std::move(name), f);
}

Logics FormulaFeatures::resolve_effective_logic(const Logics* declared_logic) const {
    if (!declared_logic) return infer_logic();
    const std::string& nm = declared_logic->name();
    if (nm == "ALL" || nm == "QF_ALL") {
        return infer_logic();
    }
    return *declared_logic;
}

} // namespace helix

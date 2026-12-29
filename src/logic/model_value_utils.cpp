#include "logic/model_value_utils.hpp"
#include "logic/smtlib_constants.hpp"
#include "theory/fp/rounding_mode.hpp"

#include <algorithm>
#include <span>
#include <string_view>

namespace helix {

namespace {

Sort* subst_dt_sort(Theory& th, Sort* s, const std::vector<Sort*>& params,
                    const std::span<Sort* const>& args) {
    if (!s) return s;
    Sort* rs = s->real_sort();
    if (rs->symbol()->is_sort_variable()) {
        for (size_t i = 0; i < params.size() && i < args.size(); ++i) {
            if (rs == params[i]) return args[i];
        }
        return rs;
    }
    if (rs->num_args() == 0) return rs;
    std::vector<Sort*> new_args;
    new_args.reserve(rs->num_args());
    bool changed = false;
    for (Sort* a : rs->args()) {
        Sort* na = subst_dt_sort(th, a, params, args);
        if (na != a) changed = true;
        new_args.push_back(na);
    }
    return changed ? th.get_sort(rs->symbol(), rs->indices(), new_args) : rs;
}

bool enumerate_finite_domain_rec(Theory& th, Sort* s, size_t max_card,
                                 std::vector<Sort*>& active_stack,
                                 std::vector<Term*>& out) {
    if (!s || max_card == 0) return false;
    Sort* rs = s->real_sort();
    if (rs->is_bool_sort()) {
        if (max_card < 2) return false;
        out.push_back(th.false_term());
        out.push_back(th.true_term());
        return true;
    }
    if (rs->is_rm_sort()) {
        constexpr size_t kNumRm = static_cast<size_t>(fp::RoundingMode::NUM_RM);
        if (max_card < kNumRm) return false;
        for (size_t r = 0; r < kNumRm; ++r) {
            out.push_back(th.rm_const(static_cast<fp::RoundingMode>(r)));
        }
        return true;
    }
    if (rs->is_bitvec_sort()) {
        uint32_t w = rs->bitvec_width();
        if (w >= 63 || (1ULL << w) > max_card) return false;
        const uint64_t card = 1ULL << w;
        out.reserve(out.size() + static_cast<size_t>(card));
        for (uint64_t i = 0; i < card; ++i) {
            out.push_back(th.bitvec_const(BigInt(i), w));
        }
        return true;
    }
    if (rs->is_fp_sort()) {
        uint32_t eb = rs->fp_exp_width();
        uint32_t sb = rs->fp_sig_width();
        if (eb + sb >= 63) return false;
        uint64_t card = (1ULL << (eb + sb)) - (1ULL << sb) + 3ULL;
        if (card > max_card) return false;
        uint64_t total_pats = 1ULL << (eb + sb);
        bool emitted_nan = false;
        out.reserve(out.size() + static_cast<size_t>(card));
        for (uint64_t p = 0; p < total_pats; ++p) {
            BigInt raw(p);
            BigInt can = Theory::canonicalize_fp_ieee_bv(raw, eb, sb);
            if (can != raw) {
                if (emitted_nan) continue;
                emitted_nan = true;
            }
            out.push_back(th.fp_const(can, eb, sb));
        }
        return true;
    }
    if (rs->is_finite_field_sort()) {
        BigInt ord = rs->ff_order();
        if (!ord.fits_u64()) return false;
        uint64_t card = ord.to_u64();
        if (card == 0 || card > max_card) return false;
        out.reserve(out.size() + static_cast<size_t>(card));
        for (uint64_t i = 0; i < card; ++i) {
            out.push_back(th.ff_const(BigInt(i), ord));
        }
        return true;
    }
    if (!rs->is_datatype_sort()) return false;
    for (Sort* a : active_stack) {
        if (a == rs) return false; // recursive datatype -> infinite
    }
    active_stack.push_back(rs);
    const auto& params = rs->symbol()->dt_params();
    const auto& ctors = rs->symbol()->dt_constructors();
    const auto args = rs->args();
    for (size_t ci = 0; ci < ctors.size(); ++ci) {
        const auto& c = ctors[ci];
        FunctionSymbol* csym = args.empty() ? c.ctor_sym
                                            : th.instantiate_dt_constructor(rs->symbol(), ci, args);
        if (!csym) {
            active_stack.pop_back();
            return false;
        }
        std::vector<std::vector<Term*>> field_doms;
        field_doms.reserve(c.selector_sorts.size());
        for (Sort* fs : c.selector_sorts) {
            Sort* inst_fs = subst_dt_sort(th, fs, params, args);
            std::vector<Term*> fd;
            if (!enumerate_finite_domain_rec(th, inst_fs, max_card, active_stack, fd) || fd.empty()) {
                active_stack.pop_back();
                return false;
            }
            field_doms.push_back(std::move(fd));
        }
        std::vector<Term*> chosen(field_doms.size(), nullptr);
        auto build_ctor = [&](auto&& rec, size_t fi) -> bool {
            if (fi == field_doms.size()) {
                if (out.size() >= max_card) return false;
                out.push_back(th.term(csym, chosen));
                return true;
            }
            for (Term* fv : field_doms[fi]) {
                chosen[fi] = fv;
                if (!rec(rec, fi + 1)) return false;
            }
            return true;
        };
        if (!build_ctor(build_ctor, 0)) {
            active_stack.pop_back();
            return false;
        }
    }
    active_stack.pop_back();
    return !out.empty();
}

} // namespace

bool enumerate_finite_domain(Theory& th, Sort* sort, size_t max_card, std::vector<Term*>& out) {
    std::vector<Sort*> active_stack;
    return enumerate_finite_domain_rec(th, sort, max_card, active_stack, out);
}

bool is_const_array_term(Term* t, Term*& def_out) {
    if (t && t->is_application() && t->as_app()->function()->name() == smtlib::CONST_SYM &&
        t->as_app()->num_params() == 1) {
        def_out = t->as_app()->param(0);
        return true;
    }
    return false;
}

void unwrap_array_model_val(Theory& th, Term* t, Term*& base_out,
                            std::vector<std::pair<Term*, Term*>>& entries,
                            const ValueEqCallbacks& cb, bool& verifiable) {
    entries.clear();
    Term* cur = t;
    while (cur && cur->is_application()) {
        auto* app = cur->as_app();
        if (app->function()->name() != smtlib::STORE || app->num_params() != 3) break;
        Term* k = app->param(1);
        Term* v = app->param(2);
        bool seen = false;
        for (const auto& [ek, _] : entries) {
            bool ok = true;
            if (model_values_equal_ext(th, ek, k, cb, ok)) {
                seen = true;
                break;
            }
            if (!ok) verifiable = false;
        }
        if (!seen) entries.emplace_back(k, v);
        cur = app->param(0);
    }
    base_out = cur;
}

bool model_values_equal_ext(Theory& th, Term* a, Term* b,
                            const ValueEqCallbacks& cb, bool& verifiable) {
    if (a == b) return true;
    if (!a || !b) return false;
    Sort* sa = a->sort()->real_sort();
    Sort* sb = b->sort()->real_sort();
    if (sa->is_reglan_sort() && sb->is_reglan_sort()) {
        if (cb.regex_equiv) {
            if (auto eq = cb.regex_equiv(a, b); eq.has_value()) {
                return *eq;
            }
        }
        verifiable = false;
        return false;
    }
    if (a->is_constant() && b->is_constant()) {
        if (sa->is_numeric_sort() && sb->is_numeric_sort()) {
            return a->as_const()->rational() == b->as_const()->rational();
        }
        if (a->as_const()->is_fp() && b->as_const()->is_fp()) {
            return sa->equals_sort(sb) &&
                   a->as_const()->as_bigint() == b->as_const()->as_bigint();
        }
        if (a->as_const()->is_finite_field() && b->as_const()->is_finite_field()) {
            return sa->equals_sort(sb) &&
                   a->as_const()->as_bigint() == b->as_const()->as_bigint();
        }
        if (a->as_const()->is_string() && b->as_const()->is_string()) {
            return a->as_const()->raw_string() == b->as_const()->raw_string();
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
                if (!model_values_equal_ext(th, aa->param(i), ab->param(i), cb, verifiable)) return false;
            }
            return true;
        }
    }
    if (!sa->is_array_sort() || !sb->is_array_sort() || !sa->equals_sort(sb)) return false;

    Term* ba = nullptr;
    Term* bb = nullptr;
    std::vector<std::pair<Term*, Term*>> ea, eb;
    unwrap_array_model_val(th, a, ba, ea, cb, verifiable);
    unwrap_array_model_val(th, b, bb, eb, cb, verifiable);

    Term* da = nullptr;
    Term* db = nullptr;
    bool ca = is_const_array_term(ba, da);
    bool cb_const = is_const_array_term(bb, db);

    auto find_entry = [&](const std::vector<std::pair<Term*, Term*>>& es, Term* idx) -> Term* {
        for (const auto& [k, v] : es) {
            bool ok = true;
            if (model_values_equal_ext(th, k, idx, cb, ok)) return v;
            if (!ok) verifiable = false;
        }
        return nullptr;
    };

    auto check_domain = [&](const std::vector<Term*>& dom) -> bool {
        for (Term* dval : dom) {
            Term* va = find_entry(ea, dval);
            if (!va) va = da;
            Term* vb = find_entry(eb, dval);
            if (!vb) vb = db;
            if (!model_values_equal_ext(th, va, vb, cb, verifiable)) return false;
        }
        return true;
    };

    Sort* idx_s = sa->args()[0]->real_sort();
    if (ca && cb_const) {
        if (idx_s->is_bool_sort() || idx_s->is_rm_sort()) {
            std::vector<Term*> dom;
            if (enumerate_finite_domain(th, idx_s, 16, dom)) {
                return check_domain(dom);
            }
        } else if (idx_s->is_bitvec_sort()) {
            const uint32_t w = idx_s->bitvec_width();
            if (w <= 8) {
                const uint64_t card = 1ULL << w;
                if (ea.size() + eb.size() >= card) {
                    std::vector<Term*> dom;
                    if (enumerate_finite_domain(th, idx_s, static_cast<size_t>(card), dom)) {
                        return check_domain(dom);
                    }
                }
            }
        } else if (idx_s->is_fp_sort()) {
            const uint32_t eb_w = idx_s->fp_exp_width();
            const uint32_t sb_w = idx_s->fp_sig_width();
            if (eb_w + sb_w <= 8) {
                const uint64_t card = (1ULL << (eb_w + sb_w)) - (1ULL << sb_w) + 3ULL;
                if (ea.size() + eb.size() >= card) {
                    std::vector<Term*> dom;
                    if (enumerate_finite_domain(th, idx_s, static_cast<size_t>(card), dom)) {
                        return check_domain(dom);
                    }
                }
            }
        } else if (idx_s->is_finite_field_sort()) {
            BigInt ord = idx_s->ff_order();
            if (ord.fits_u64()) {
                const uint64_t card = ord.to_u64();
                if (card > 0 && card <= 256 && ea.size() + eb.size() >= card) {
                    std::vector<Term*> dom;
                    if (enumerate_finite_domain(th, idx_s, static_cast<size_t>(card), dom)) {
                        return check_domain(dom);
                    }
                }
            }
        } else if (idx_s->is_datatype_sort()) {
            std::vector<Term*> dom;
            if (enumerate_finite_domain(th, idx_s, 32, dom) && ea.size() + eb.size() >= dom.size()) {
                return check_domain(dom);
            }
        } else if (!idx_s->is_internal() && cb.uninterp_universe) {
            // For arrays over an uninterpreted sort U, SMT-LIB permits a finite universe
            // consisting of the U-values present in the model; verify pointwise agreement.
            std::vector<Term*> u_vals = cb.uninterp_universe(idx_s);
            auto add_u = [&](Term* v) {
                if (!v || !v->sort() || !v->sort()->real_sort()->equals_sort(idx_s)) return;
                for (Term* prev : u_vals) {
                    if (prev == v) return;
                }
                u_vals.push_back(v);
            };
            for (const auto& [k, _] : ea) add_u(k);
            for (const auto& [k, _] : eb) add_u(k);
            if (!u_vals.empty() && check_domain(u_vals)) {
                return true;
            }
        }
    }

    if (ca && cb_const) {
        if (!model_values_equal_ext(th, da, db, cb, verifiable)) return false;
    } else if (ba != bb) {
        if (ba == a && bb == b) return false;
        if (!model_values_equal_ext(th, ba, bb, cb, verifiable)) return false;
    }
    for (const auto& [k, va] : ea) {
        Term* vb = find_entry(eb, k);
        if (vb) {
            if (!model_values_equal_ext(th, va, vb, cb, verifiable)) return false;
        } else if (cb_const) {
            if (!model_values_equal_ext(th, va, db, cb, verifiable)) return false;
        } else {
            return false;
        }
    }
    for (const auto& [k, vb] : eb) {
        if (find_entry(ea, k)) continue;
        if (ca) {
            if (!model_values_equal_ext(th, vb, da, cb, verifiable)) return false;
        } else {
            return false;
        }
    }
    return true;
}

} // namespace helix

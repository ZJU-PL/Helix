#include "fmb/fmb_problem.hpp"

#include "logic/function_symbol.hpp"
#include "logic/smtlib_constants.hpp"
#include "logic/term_utils.hpp"

#include <algorithm>
#include <array>
#include <unordered_map>
#include <unordered_set>

namespace helix::fmb {

namespace {

inline bool parse_u32_sv(std::string_view sv, uint32_t& out) noexcept {
    if (sv.empty() || sv.size() > 9) return false;
    uint32_t v = 0;
    for (char ch : sv) {
        if (ch < '0' || ch > '9') return false;
        v = v * 10u + static_cast<uint32_t>(ch - '0');
    }
    out = v;
    return true;
}

inline int32_t bv_to_signed(uint32_t val, uint32_t w) noexcept {
    const uint32_t half = 1u << (w - 1u);
    const uint32_t mod = 1u << w;
    return (val >= half) ? (static_cast<int32_t>(val) - static_cast<int32_t>(mod))
                         : static_cast<int32_t>(val);
}

inline Term* unwrap_annot(Term* t) noexcept {
    while (t && t->is_annotated()) t = t->as_annot()->subterm();
    return t;
}

bool is_fmb_sort_supported(const Sort* s) noexcept {
    if (!s) return false;
    const Sort* rs = s->real_sort();
    if (rs->is_bool_sort()) return true;
    if (is_enum_dt_sort(rs)) return true;
    if (is_small_bv_sort(rs)) return true;
    if (rs->is_numeric_sort() || rs->is_array_sort() || rs->is_bitvec_sort() ||
        rs->is_fp_sort() || rs->is_rm_sort() || rs->is_finite_field_sort() ||
        rs->is_string_sort() || rs->is_reglan_sort() || rs->is_datatype_sort()) {
        return false;
    }
    return !rs->is_internal();
}

} // namespace

bool is_enum_dt_sort(const Sort* s) noexcept {
    if (!s) return false;
    const Sort* rs = s->real_sort();
    if (!rs->is_datatype_sort() || rs->is_parametric()) return false;
    const SortSymbol* ss = rs->symbol();
    if (!ss || ss->num_params() != 0) return false;
    const auto& ctors = ss->dt_constructors();
    if (ctors.empty() || ctors.size() > kMaxEnumDtConstructors) return false;
    for (const auto& c : ctors) {
        if (!c.selectors.empty() || !c.selector_sorts.empty()) return false;
    }
    return true;
}

bool is_small_bv_sort(const Sort* s) noexcept {
    if (!s) return false;
    const Sort* rs = s->real_sort();
    if (!rs->is_bitvec_sort()) return false;
    const uint32_t w = rs->bitvec_width();
    return w >= 1u && w <= kMaxSmallBvWidth;
}

bool is_supported_small_bv_fun(const FunctionSymbol* fn, uint32_t num_params) noexcept {
    if (!fn || !fn->is_intern() || fn->is_uninterpreted_internal() || num_params == 0) return false;
    if (!is_small_bv_sort(fn->return_sort())) return false;
    for (Sort* ps : fn->param_sorts()) {
        if (!is_small_bv_sort(ps)) return false;
    }
    const std::string_view nm = fn->name();
    if (nm == smtlib::BVNOT || nm == smtlib::BVNEG) {
        return num_params == 1 && fn->indices().empty();
    }
    if (nm == smtlib::BVAND || nm == smtlib::BVOR || nm == smtlib::BVXOR ||
        nm == smtlib::BVADD || nm == smtlib::BVMUL || nm == smtlib::CONCAT) {
        return num_params >= 2 && fn->indices().empty();
    }
    if (nm == smtlib::BVNAND || nm == smtlib::BVNOR || nm == smtlib::BVXNOR ||
        nm == smtlib::BVCOMP || nm == smtlib::BVSUB ||
        nm == smtlib::BVUDIV || nm == smtlib::BVUREM ||
        nm == smtlib::BVSDIV || nm == smtlib::BVSREM || nm == smtlib::BVSMOD ||
        nm == smtlib::BVSHL || nm == smtlib::BVLSHR || nm == smtlib::BVASHR) {
        return num_params == 2 && fn->indices().empty();
    }
    if (nm == smtlib::EXTRACT) {
        uint32_t hi = 0, lo = 0;
        return num_params == 1 && fn->indices().size() == 2 &&
               parse_u32_sv(fn->indices()[0], hi) && parse_u32_sv(fn->indices()[1], lo) &&
               hi >= lo && hi < fn->param_sorts()[0]->real_sort()->bitvec_width();
    }
    if (nm == smtlib::ZERO_EXTEND || nm == smtlib::SIGN_EXTEND ||
        nm == smtlib::ROTATE_LEFT || nm == smtlib::ROTATE_RIGHT) {
        uint32_t k = 0;
        return num_params == 1 && fn->indices().size() == 1 && parse_u32_sv(fn->indices()[0], k);
    }
    if (nm == smtlib::REPEAT) {
        uint32_t k = 0;
        return num_params == 1 && fn->indices().size() == 1 &&
               parse_u32_sv(fn->indices()[0], k) && k >= 1u;
    }
    return false;
}

bool is_supported_small_bv_pred(const FunctionSymbol* fn, uint32_t num_params) noexcept {
    if (!fn || !fn->is_intern() || fn->is_uninterpreted_internal() || !fn->indices().empty()) return false;
    if (!fn->return_sort()->real_sort()->is_bool_sort()) return false;
    for (Sort* ps : fn->param_sorts()) {
        if (!is_small_bv_sort(ps)) return false;
    }
    const std::string_view nm = fn->name();
    if (nm == smtlib::BVNEGO) {
        return num_params == 1;
    }
    if (nm == smtlib::BVULT || nm == smtlib::BVULE || nm == smtlib::BVUGT || nm == smtlib::BVUGE ||
        nm == smtlib::BVSLT || nm == smtlib::BVSLE || nm == smtlib::BVSGT || nm == smtlib::BVSGE ||
        nm == smtlib::BVUADDO || nm == smtlib::BVSADDO || nm == smtlib::BVUSUBO || nm == smtlib::BVSSUBO ||
        nm == smtlib::BVUMULO || nm == smtlib::BVSMULO || nm == smtlib::BVSDIVO) {
        return num_params == 2 &&
               fn->param_sorts()[0]->real_sort()->bitvec_width() ==
                   fn->param_sorts()[1]->real_sort()->bitvec_width();
    }
    return false;
}

bool eval_small_bv_fun(const FunctionSymbol* fn,
                       std::span<const uint32_t> arg_vals,
                       std::span<const uint32_t> arg_widths,
                       uint32_t ret_width,
                       uint32_t& out_val) noexcept {
    if (!fn || ret_width < 1u || ret_width > kMaxSmallBvWidth ||
        arg_vals.size() != arg_widths.size() || arg_vals.empty()) {
        return false;
    }
    const uint32_t mod = 1u << ret_width;
    const uint32_t mask = mod - 1u;
    const std::string_view nm = fn->name();

    if (nm == smtlib::BVNOT && arg_vals.size() == 1) {
        out_val = (~arg_vals[0]) & mask;
        return true;
    }
    if (nm == smtlib::BVNEG && arg_vals.size() == 1) {
        out_val = (mod - (arg_vals[0] & mask)) & mask;
        return true;
    }
    if (nm == smtlib::BVAND && arg_vals.size() >= 2) {
        uint32_t acc = arg_vals[0] & mask;
        for (size_t i = 1; i < arg_vals.size(); ++i) acc &= (arg_vals[i] & mask);
        out_val = acc & mask;
        return true;
    }
    if (nm == smtlib::BVOR && arg_vals.size() >= 2) {
        uint32_t acc = arg_vals[0] & mask;
        for (size_t i = 1; i < arg_vals.size(); ++i) acc |= (arg_vals[i] & mask);
        out_val = acc & mask;
        return true;
    }
    if (nm == smtlib::BVXOR && arg_vals.size() >= 2) {
        uint32_t acc = arg_vals[0] & mask;
        for (size_t i = 1; i < arg_vals.size(); ++i) acc ^= (arg_vals[i] & mask);
        out_val = acc & mask;
        return true;
    }
    if (nm == smtlib::BVADD && arg_vals.size() >= 2) {
        uint32_t acc = arg_vals[0] & mask;
        for (size_t i = 1; i < arg_vals.size(); ++i) acc = (acc + (arg_vals[i] & mask)) & mask;
        out_val = acc;
        return true;
    }
    if (nm == smtlib::BVMUL && arg_vals.size() >= 2) {
        uint32_t acc = arg_vals[0] & mask;
        for (size_t i = 1; i < arg_vals.size(); ++i) acc = (acc * (arg_vals[i] & mask)) & mask;
        out_val = acc;
        return true;
    }
    if (nm == smtlib::CONCAT && arg_vals.size() >= 2) {
        uint32_t acc = arg_vals[0] & ((1u << arg_widths[0]) - 1u);
        for (size_t i = 1; i < arg_vals.size(); ++i) {
            const uint32_t wi = arg_widths[i];
            acc = (acc << wi) | (arg_vals[i] & ((1u << wi) - 1u));
        }
        out_val = acc & mask;
        return true;
    }
    if (arg_vals.size() == 2) {
        const uint32_t w = arg_widths[0];
        const uint32_t amod = 1u << w;
        const uint32_t amask = amod - 1u;
        const uint32_t a = arg_vals[0] & amask;
        const uint32_t b = arg_vals[1] & amask;
        if (nm == smtlib::BVNAND) { out_val = (~(a & b)) & mask; return true; }
        if (nm == smtlib::BVNOR) { out_val = (~(a | b)) & mask; return true; }
        if (nm == smtlib::BVXNOR) { out_val = (~(a ^ b)) & mask; return true; }
        if (nm == smtlib::BVCOMP) { out_val = (a == b) ? 1u : 0u; return true; }
        if (nm == smtlib::BVSUB) { out_val = (a + amod - b) & mask; return true; }
        if (nm == smtlib::BVUDIV) { out_val = (b == 0u) ? mask : ((a / b) & mask); return true; }
        if (nm == smtlib::BVUREM) { out_val = (b == 0u) ? a : ((a % b) & mask); return true; }
        if (nm == smtlib::BVSDIV) {
            const uint32_t half = 1u << (w - 1u);
            const bool sa = (a >= half), sb = (b >= half);
            const uint32_t aa = sa ? (amod - a) : a;
            const uint32_t ab = sb ? (amod - b) : b;
            const uint32_t u = (ab == 0u) ? amask : (aa / ab);
            out_val = (sa == sb) ? (u & mask) : ((amod - (u & amask)) & mask);
            return true;
        }
        if (nm == smtlib::BVSREM) {
            const uint32_t half = 1u << (w - 1u);
            const bool sa = (a >= half), sb = (b >= half);
            const uint32_t aa = sa ? (amod - a) : a;
            const uint32_t ab = sb ? (amod - b) : b;
            const uint32_t u = (ab == 0u) ? aa : (aa % ab);
            out_val = sa ? ((amod - (u & amask)) & mask) : (u & mask);
            return true;
        }
        if (nm == smtlib::BVSMOD) {
            const uint32_t half = 1u << (w - 1u);
            const bool sa = (a >= half), sb = (b >= half);
            const uint32_t aa = sa ? (amod - a) : a;
            const uint32_t ab = sb ? (amod - b) : b;
            const uint32_t u = (ab == 0u) ? aa : (aa % ab);
            if (u == 0u) { out_val = 0u; return true; }
            if (!sa && !sb) { out_val = u & mask; return true; }
            if (sa && !sb) { out_val = ((amod - (u & amask)) + b) & mask; return true; }
            if (!sa && sb) { out_val = (u + b) & mask; return true; }
            out_val = (amod - (u & amask)) & mask;
            return true;
        }
        if (nm == smtlib::BVSHL) {
            out_val = (b >= w) ? 0u : ((a << b) & mask);
            return true;
        }
        if (nm == smtlib::BVLSHR) {
            out_val = (b >= w) ? 0u : ((a >> b) & mask);
            return true;
        }
        if (nm == smtlib::BVASHR) {
            const bool neg = (a >= (1u << (w - 1u)));
            if (b >= w) { out_val = neg ? mask : 0u; return true; }
            if (b == 0u) { out_val = a & mask; return true; }
            const uint32_t q = a >> b;
            out_val = neg ? ((amod - (1u << (w - b)) + q) & mask) : (q & mask);
            return true;
        }
    }
    if (arg_vals.size() == 1) {
        const uint32_t pw = arg_widths[0];
        const uint32_t pmask = (1u << pw) - 1u;
        const uint32_t a = arg_vals[0] & pmask;
        uint32_t idx0 = 0, idx1 = 0;
        if (nm == smtlib::EXTRACT && fn->indices().size() == 2 &&
            parse_u32_sv(fn->indices()[0], idx0) && parse_u32_sv(fn->indices()[1], idx1) &&
            idx0 >= idx1 && idx0 < pw && (idx0 - idx1 + 1u) == ret_width) {
            out_val = (a >> idx1) & mask;
            return true;
        }
        if (nm == smtlib::ZERO_EXTEND && fn->indices().size() == 1 &&
            parse_u32_sv(fn->indices()[0], idx0) && pw + idx0 == ret_width) {
            out_val = a & mask;
            return true;
        }
        if (nm == smtlib::SIGN_EXTEND && fn->indices().size() == 1 &&
            parse_u32_sv(fn->indices()[0], idx0) && pw + idx0 == ret_width) {
            const bool neg = (a >= (1u << (pw - 1u)));
            if (!neg || idx0 == 0u) {
                out_val = a & mask;
            } else {
                const uint32_t ext_bits = ((1u << idx0) - 1u) << pw;
                out_val = (a | ext_bits) & mask;
            }
            return true;
        }
        if (nm == smtlib::REPEAT && fn->indices().size() == 1 &&
            parse_u32_sv(fn->indices()[0], idx0) && idx0 >= 1u && pw * idx0 == ret_width) {
            uint32_t r = a;
            for (uint32_t i = 1; i < idx0; ++i) r = (r << pw) | a;
            out_val = r & mask;
            return true;
        }
        if ((nm == smtlib::ROTATE_LEFT || nm == smtlib::ROTATE_RIGHT) &&
            fn->indices().size() == 1 && parse_u32_sv(fn->indices()[0], idx0) && pw == ret_width) {
            uint32_t k = idx0 % ret_width;
            if (nm == smtlib::ROTATE_RIGHT) k = (ret_width - k) % ret_width;
            if (k == 0u) {
                out_val = a;
            } else {
                out_val = ((a << k) | (a >> (ret_width - k))) & mask;
            }
            return true;
        }
    }
    return false;
}

bool eval_small_bv_pred(const FunctionSymbol* fn,
                        std::span<const uint32_t> arg_vals,
                        std::span<const uint32_t> arg_widths,
                        bool& out_val) noexcept {
    if (!fn || arg_vals.size() != arg_widths.size() || arg_vals.empty()) return false;
    const uint32_t w = arg_widths[0];
    if (w < 1u || w > kMaxSmallBvWidth) return false;
    const uint32_t mod = 1u << w;
    const uint32_t mask = mod - 1u;
    const uint32_t half = 1u << (w - 1u);
    const std::string_view nm = fn->name();

    if (nm == smtlib::BVNEGO && arg_vals.size() == 1) {
        out_val = ((arg_vals[0] & mask) == half);
        return true;
    }
    if (arg_vals.size() != 2 || arg_widths[1] != w) return false;
    const uint32_t a = arg_vals[0] & mask;
    const uint32_t b = arg_vals[1] & mask;
    const int32_t sa = bv_to_signed(a, w);
    const int32_t sb = bv_to_signed(b, w);
    const int32_t max_s = static_cast<int32_t>(half) - 1;
    const int32_t min_s = -static_cast<int32_t>(half);

    if (nm == smtlib::BVULT) { out_val = (a < b); return true; }
    if (nm == smtlib::BVULE) { out_val = (a <= b); return true; }
    if (nm == smtlib::BVUGT) { out_val = (a > b); return true; }
    if (nm == smtlib::BVUGE) { out_val = (a >= b); return true; }
    if (nm == smtlib::BVSLT) { out_val = (sa < sb); return true; }
    if (nm == smtlib::BVSLE) { out_val = (sa <= sb); return true; }
    if (nm == smtlib::BVSGT) { out_val = (sa > sb); return true; }
    if (nm == smtlib::BVSGE) { out_val = (sa >= sb); return true; }
    if (nm == smtlib::BVUADDO) { out_val = (a + b >= mod); return true; }
    if (nm == smtlib::BVSADDO) { const int32_t s = sa + sb; out_val = (s > max_s || s < min_s); return true; }
    if (nm == smtlib::BVUSUBO) { out_val = (a < b); return true; }
    if (nm == smtlib::BVSSUBO) { const int32_t s = sa - sb; out_val = (s > max_s || s < min_s); return true; }
    if (nm == smtlib::BVUMULO) { out_val = (a * b >= mod); return true; }
    if (nm == smtlib::BVSMULO) { const int32_t p = sa * sb; out_val = (p > max_s || p < min_s); return true; }
    if (nm == smtlib::BVSDIVO) { out_val = (a == half && b == mask); return true; }
    return false;
}

namespace {

struct RawTerm {
    bool is_var = false;
    VarId var_id = 0;
    FunId fun_id = 0;
    SortId sort = 0;
    std::vector<RawTerm> args;
};

struct RawLit {
    enum class Kind : uint8_t { Eq, Pred };
    Kind kind = Kind::Eq;
    bool positive = true;
    PredId pred_id = 0;
    SortId eq_sort = 0;
    RawTerm lhs;
    RawTerm rhs;
    std::vector<RawTerm> args;
};

struct RawClause {
    std::vector<SortId> var_sorts;
    std::vector<RawLit> lits;
};

bool raw_term_eq(const RawTerm& a, const RawTerm& b) noexcept {
    if (a.is_var != b.is_var || a.sort != b.sort) return false;
    if (a.is_var) return a.var_id == b.var_id;
    if (a.fun_id != b.fun_id || a.args.size() != b.args.size()) return false;
    for (size_t i = 0; i < a.args.size(); ++i) {
        if (!raw_term_eq(a.args[i], b.args[i])) return false;
    }
    return true;
}

uint32_t raw_term_size(const RawTerm& rt) noexcept {
    if (rt.is_var) return 1u;
    uint32_t sz = 1u;
    for (const RawTerm& a : rt.args) sz += raw_term_size(a);
    return sz;
}

void collect_raw_term_vars(const RawTerm& rt, std::vector<VarId>& out) {
    if (rt.is_var) {
        if (std::find(out.begin(), out.end(), rt.var_id) == out.end()) out.push_back(rt.var_id);
        return;
    }
    for (const RawTerm& a : rt.args) collect_raw_term_vars(a, out);
}

bool raw_term_occurs_var(const RawTerm& rt, VarId v) noexcept {
    if (rt.is_var) return rt.var_id == v;
    for (const RawTerm& a : rt.args) {
        if (raw_term_occurs_var(a, v)) return true;
    }
    return false;
}

bool raw_term_occurs_fun(const RawTerm& rt, FunId f) noexcept {
    if (rt.is_var) return false;
    if (rt.fun_id == f) return true;
    for (const RawTerm& a : rt.args) {
        if (raw_term_occurs_fun(a, f)) return true;
    }
    return false;
}

void raw_term_subst(RawTerm& rt, VarId v, const RawTerm& repl) {
    if (rt.is_var) {
        if (rt.var_id == v) rt = repl;
        return;
    }
    for (RawTerm& a : rt.args) {
        raw_term_subst(a, v, repl);
    }
}

RawTerm raw_term_instantiate_def(const RawTerm& body,
                                 const std::unordered_map<VarId, size_t>& var_to_param,
                                 const std::vector<RawTerm>& actual_args) {
    if (body.is_var) {
        auto it = var_to_param.find(body.var_id);
        return actual_args[it->second];
    }
    RawTerm out;
    out.is_var = false;
    out.fun_id = body.fun_id;
    out.sort = body.sort;
    out.args.reserve(body.args.size());
    for (const RawTerm& a : body.args) {
        out.args.push_back(raw_term_instantiate_def(a, var_to_param, actual_args));
    }
    return out;
}

bool raw_term_rewrite_fun(RawTerm& rt,
                          FunId target_f,
                          const RawTerm& def_body,
                          const std::unordered_map<VarId, size_t>& var_to_param) {
    if (rt.is_var) return false;
    bool changed = false;
    for (RawTerm& a : rt.args) {
        if (raw_term_rewrite_fun(a, target_f, def_body, var_to_param)) changed = true;
    }
    if (rt.fun_id == target_f) {
        rt = raw_term_instantiate_def(def_body, var_to_param, rt.args);
        return true;
    }
    return changed;
}

FmbElimFunExpr build_elim_expr(const RawTerm& body,
                               const std::unordered_map<VarId, size_t>& var_to_param) {
    FmbElimFunExpr e;
    if (body.is_var) {
        e.is_param = true;
        e.idx = static_cast<uint32_t>(var_to_param.at(body.var_id));
        return e;
    }
    e.is_param = false;
    e.idx = body.fun_id;
    e.args.reserve(body.args.size());
    for (const RawTerm& a : body.args) {
        e.args.push_back(build_elim_expr(a, var_to_param));
    }
    return e;
}

void apply_der_raw_clause(RawClause& rc, TimeoutHandler* timeout = nullptr) {
    bool changed = true;
    uint32_t iters = 0;
    uint64_t ticks = 0;
    while (changed && iters < 32) {
        if (timeout && timeout->is_termination_requested()) return;
        changed = false;
        ++iters;
        for (size_t i = 0; i < rc.lits.size(); ++i) {
            if (timeout && ((++ticks & 255u) == 0u) && timeout->is_termination_requested()) return;
            const RawLit& l = rc.lits[i];
            if (l.kind != RawLit::Kind::Eq || l.positive) continue;
            if (raw_term_eq(l.lhs, l.rhs)) {
                rc.lits.erase(rc.lits.begin() + static_cast<std::ptrdiff_t>(i));
                changed = true;
                break;
            }
            VarId elim_v = 0;
            RawTerm repl;
            bool can_elim = false;
            if (l.lhs.is_var && !raw_term_occurs_var(l.rhs, l.lhs.var_id)) {
                elim_v = l.lhs.var_id;
                repl = l.rhs;
                can_elim = true;
            } else if (l.rhs.is_var && !raw_term_occurs_var(l.lhs, l.rhs.var_id)) {
                elim_v = l.rhs.var_id;
                repl = l.lhs;
                can_elim = true;
            }
            if (can_elim) {
                rc.lits.erase(rc.lits.begin() + static_cast<std::ptrdiff_t>(i));
                for (RawLit& ol : rc.lits) {
                    if (ol.kind == RawLit::Kind::Eq) {
                        raw_term_subst(ol.lhs, elim_v, repl);
                        raw_term_subst(ol.rhs, elim_v, repl);
                    } else {
                        for (RawTerm& a : ol.args) raw_term_subst(a, elim_v, repl);
                    }
                }
                changed = true;
                break;
            }
        }
    }
}

class FmbBuilder {
public:
    FmbBuilder(Theory& th, FmbProblem& prob, TimeoutHandler* timeout)
        : th_(th), prob_(prob), timeout_(timeout) {}

    bool run(std::span<Term* const> assertions) {
        if (check_timeout()) return false;

        // 1. Expand user `define-fun` & `let`, strip annotations, check eligibility, and desugar
        //    Enum DT testers `((_ is C) x)` / `is-C` and `match` into equality/ite form.
        std::vector<Term*> clean;
        clean.reserve(assertions.size());
        std::unordered_map<Term*, Term*> desugar_memo;
        for (Term* a : assertions) {
            if (check_timeout()) return false;
            if (!a) continue;
            Term* t = expand_definitions(th_, formula_unlet(strip_annotations(a)));
            if (check_timeout()) return false;
            if (!t || !check_eligible(t)) return false;
            Term* d = desugar_enum_dt(t, desugar_memo);
            if (!d || prob_.timed_out) return false;
            clean.push_back(d);
        }

        // Register all declared uninterpreted sorts, monomorphic Enum DT sorts, & supported UF symbols
        // so exported models are total.
        for (const auto& entry : th_.declared_sorts()) {
            if (check_timeout_periodic()) return false;
            SortSymbol* ss = entry.value;
            if (!ss || ss->is_internal() || ss->is_defined() || ss->num_params() != 0) {
                continue;
            }
            Sort* s = th_.get_sort(ss->name());
            if (is_fmb_sort_supported(s) && !s->real_sort()->is_bool_sort()) {
                get_or_add_sort(s, /*as_arg_sort=*/false);
            }
        }
        for (FunctionSymbol* fn : th_.all_declared_funs_order()) {
            if (check_timeout_periodic()) return false;
            if (!fn || !fn->is_uninterpreted() || fn->is_defined() ||
                fn->is_constructor() || fn->is_selector() || fn->is_tester() ||
                fn->is_model_value()) {
                continue;
            }
            bool ok = is_fmb_sort_supported(fn->return_sort());
            for (Sort* ps : fn->param_sorts()) {
                if (!is_fmb_sort_supported(ps)) ok = false;
            }
            if (!ok) continue;
            if (fn->return_sort()->real_sort()->is_bool_sort()) {
                get_or_add_pred(fn);
            } else {
                get_or_add_fun(fn);
            }
        }

        // Register every non-Bool sort referenced anywhere in `clean` (including quantified vars and
        // parameterized sorts) BEFORE top-level simplification so tautological assertions still have
        // universes available during exhaustive original-assertion verification!
        {
            std::unordered_set<const Term*> vis;
            std::vector<const Term*> stk(clean.begin(), clean.end());
            while (!stk.empty()) {
                if (check_timeout_periodic()) return false;
                const Term* t = stk.back();
                stk.pop_back();
                if (!t || !vis.insert(t).second) continue;
                if (!t->sort()->real_sort()->is_bool_sort()) {
                    get_or_add_sort(t->sort(), /*as_arg_sort=*/false);
                }
                if (t->is_quantified()) {
                    for (TermVariable* v : t->as_quant()->variables()) {
                        if (!v->sort()->real_sort()->is_bool_sort()) {
                            get_or_add_sort(v->sort(), /*as_arg_sort=*/false);
                        }
                    }
                    stk.push_back(t->as_quant()->subformula());
                } else if (t->is_application()) {
                    for (Term* p : t->as_app()->parameters()) stk.push_back(p);
                } else if (t->is_annotated()) {
                    stk.push_back(t->as_annot()->subterm());
                }
            }
        }

        // 1b. Term-level top-level ground constant-equality elimination (`(= c1 c2)` / `(= c Red)`):
        // Simplifies nested `(= (= c1 c2) ...)` and `(=> (= c1 c2) ...)` BEFORE Tseitin/clausification!
        propagate_top_const_eqs(clean);
        if (check_timeout()) return false;
        if (prob_.trivially_unsat) return true;

        // 2. Clausify each assertion into raw FO clauses (NNF + minimal-arity Skolemization + CNF).
        for (Term* a : clean) {
            if (check_timeout()) return false;
            std::vector<VarId> univ_vars;
            std::vector<SortId> univ_sorts;
            std::unordered_map<TermVariable*, RawTerm> env;
            if (!clausify_top(a, /*pol=*/true, univ_vars, univ_sorts, env, /*split_depth=*/0)) {
                return false;
            }
            if (prob_.timed_out) return false;
            if (prob_.trivially_unsat) return true;
        }

        if (prob_.sorts.empty()) {
            return false;
        }

        // 2b. Apply Destructive Equality Resolution (DER) on every raw clause before flattening!
        for (RawClause& rc : raw_clauses_) {
            if (check_timeout_periodic()) return false;
            apply_der_raw_clause(rc, timeout_);
            if (check_timeout_periodic()) return false;
            if (rc.lits.empty()) {
                prob_.trivially_unsat = true;
                return true;
            }
        }
        if (check_timeout()) return false;

        // 2b2. Unit ground constant-equality propagation (`c1 = c2`):
        // Substitute redundant constant `c2 -> rep(c2)` in all OTHER clauses while retaining the
        // unit equality `c2 = rep(c2)` (or eliminating `c2` into `elim_fun_defs`).
        propagate_ground_const_equalities();
        if (check_timeout()) return false;
        if (prob_.trivially_unsat) return true;

        // 2b3. Sound non-recursive function definition elimination (`f(x1..xk) = body(x1..xk)`):
        // Eliminates directly defined functions before flattening, shrinking SAT function tables!
        eliminate_function_definitions();
        if (check_timeout()) return false;
        if (prob_.trivially_unsat) return true;

        // 2c. Global Ground Subterm Naming (CSE) + ground small-BV constant folding:
        // collapses shared/nested compound ground terms into 0-ary Skolem constants + unit flat equations.
        name_ground_subterms();
        if (check_timeout()) return false;

        // If Bool proxy sort was used, record `false != true` disequality (pinned 0 and 1 in solver).
        if (prob_.bool_proxy_sort != kInvalidSort) {
            prob_.const_diseqs.emplace_back(prob_.bool_false_fun, prob_.bool_true_fun);
        }

        // 3. Extract constant disequality pairs before flattening (for clique lower bounds on uninterpreted sorts).
        for (const RawClause& rc : raw_clauses_) {
            if (check_timeout_periodic()) return false;
            if (rc.lits.size() == 1 && rc.lits[0].kind == RawLit::Kind::Eq && !rc.lits[0].positive) {
                const RawTerm& l = rc.lits[0].lhs;
                const RawTerm& r = rc.lits[0].rhs;
                if (!l.is_var && l.args.empty() && !r.is_var && r.args.empty() && l.fun_id != r.fun_id) {
                    prob_.const_diseqs.emplace_back(l.fun_id, r.fun_id);
                }
            }
        }

        // 4. Flatten every raw clause into Vampire FMB normal form + DefinitionIntroduction splitting.
        prob_.clauses.reserve(raw_clauses_.size());
        for (const RawClause& rc : raw_clauses_) {
            if (check_timeout_periodic()) return false;
            flatten_clause(rc);
            if (prob_.timed_out) return false;
            if (prob_.trivially_unsat) return true;
        }
        if (check_timeout()) return false;

        // 5. Mark sorts actually referenced by clauses (unused declared uninterpreted sorts stay trivially size 1!).
        for (const FmbFlatClause& fc : prob_.clauses) {
            if (check_timeout_periodic()) return false;
            for (SortId s : fc.var_sorts) prob_.sorts[s].used_in_clauses = true;
            for (const FmbFlatLit& l : fc.lits) {
                if (l.kind == FmbFlatLit::Kind::EqFun) {
                    prob_.sorts[prob_.funs[l.sym].ret_sort].used_in_clauses = true;
                    for (SortId s : prob_.funs[l.sym].arg_sorts) prob_.sorts[s].used_in_clauses = true;
                } else if (l.kind == FmbFlatLit::Kind::Pred) {
                    for (SortId s : prob_.preds[l.sym].arg_sorts) prob_.sorts[s].used_in_clauses = true;
                }
            }
        }
        if (check_timeout()) return false;

        prob_.eligible = true;
        return true;
    }

private:
    inline bool check_timeout() noexcept {
        if (prob_.timed_out) return true;
        if (timeout_ && timeout_->is_termination_requested()) {
            prob_.timed_out = true;
            return true;
        }
        return false;
    }

    inline bool check_timeout_periodic() noexcept {
        if (prob_.timed_out) return true;
        if (!timeout_) return false;
        if ((++timeout_ticks_ & 255u) != 0u) return false;
        if (timeout_->is_termination_requested()) {
            prob_.timed_out = true;
            return true;
        }
        return false;
    }
    SortId get_bool_proxy_sort() {
        if (prob_.bool_proxy_sort != kInvalidSort) return prob_.bool_proxy_sort;
        SortId id = static_cast<SortId>(prob_.sorts.size());
        FmbSortInfo info;
        info.orig_sort = th_.bool_sort();
        info.name = "Bool";
        info.kind = FmbSortKind::BoolProxy;
        info.fixed_card = 2;
        info.is_bool_proxy = true;
        info.used_in_clauses = true;
        prob_.sorts.push_back(std::move(info));
        prob_.bool_proxy_sort = id;
        prob_.sort_map[th_.bool_sort()->real_sort()] = id;

        // Allocate pinned 0-ary constants: false = 0, true = 1
        prob_.bool_false_fun = static_cast<FunId>(prob_.funs.size());
        {
            FmbFunInfo fi;
            fi.orig_sym = nullptr;
            fi.name = "@fmb_bool_false";
            fi.ret_sort = id;
            fi.is_skolem = true;
            fi.is_theory_const = true;
            fi.pinned_val = 0;
            fi.pinned_table = {0u};
            prob_.funs.push_back(std::move(fi));
        }
        prob_.bool_true_fun = static_cast<FunId>(prob_.funs.size());
        {
            FmbFunInfo fi;
            fi.orig_sym = nullptr;
            fi.name = "@fmb_bool_true";
            fi.ret_sort = id;
            fi.is_skolem = true;
            fi.is_theory_const = true;
            fi.pinned_val = 1;
            fi.pinned_table = {1u};
            prob_.funs.push_back(std::move(fi));
        }
        prob_.sorts[id].pinned_const_funs = {prob_.bool_false_fun, prob_.bool_true_fun};
        return id;
    }

    SortId get_or_add_sort(Sort* s, bool as_arg_sort = true) {
        Sort* rs = s->real_sort();
        if (rs->is_bool_sort()) {
            return as_arg_sort ? get_bool_proxy_sort() : kInvalidSort;
        }
        if (auto it = prob_.sort_map.find(rs); it != prob_.sort_map.end()) return it->second;
        SortId id = static_cast<SortId>(prob_.sorts.size());
        FmbSortInfo info;
        info.orig_sort = rs;
        info.name = std::string(rs->name());
        if (is_enum_dt_sort(rs)) {
            SortSymbol* ss = rs->symbol();
            const uint32_t nc = static_cast<uint32_t>(ss->dt_constructors().size());
            info.kind = FmbSortKind::EnumDt;
            info.fixed_card = nc;
            info.used_in_clauses = true;
            prob_.sorts.push_back(std::move(info));
            prob_.sort_map[rs] = id;
            std::vector<FunId> ctor_fids;
            ctor_fids.reserve(nc);
            for (uint32_t ci = 0; ci < nc; ++ci) {
                FunctionSymbol* csym = th_.instantiate_dt_constructor(ss, ci, rs->args());
                FunId fid = static_cast<FunId>(prob_.funs.size());
                FmbFunInfo fi;
                fi.orig_sym = csym;
                fi.name = std::string(csym->name());
                fi.ret_sort = id;
                fi.is_theory_const = true;
                fi.pinned_val = static_cast<int32_t>(ci);
                fi.pinned_table = {ci};
                prob_.funs.push_back(std::move(fi));
                prob_.fun_map[csym] = fid;
                ctor_fids.push_back(fid);
            }
            prob_.sorts[id].pinned_const_funs = std::move(ctor_fids);
            return id;
        }
        if (is_small_bv_sort(rs)) {
            const uint32_t w = rs->bitvec_width();
            const uint32_t card = 1u << w;
            info.kind = FmbSortKind::BitVec;
            info.fixed_card = card;
            info.bv_width = w;
            info.name = "BitVec_" + std::to_string(w);
            info.used_in_clauses = true;
            info.pinned_const_funs.assign(card, kInvalidFun);
            prob_.sorts.push_back(std::move(info));
            prob_.sort_map[rs] = id;
            return id;
        }
        info.kind = FmbSortKind::Uninterpreted;
        prob_.sorts.push_back(std::move(info));
        prob_.sort_map[rs] = id;
        return id;
    }

    FunId get_or_add_bv_const(SortId sid, uint32_t val) {
        auto& pf = prob_.sorts[sid].pinned_const_funs;
        if (pf[val] != kInvalidFun) return pf[val];
        FunId fid = static_cast<FunId>(prob_.funs.size());
        FmbFunInfo fi;
        fi.orig_sym = nullptr;
        fi.name = "@fmb_bv" + std::to_string(prob_.sorts[sid].bv_width) + "_" + std::to_string(val);
        fi.ret_sort = sid;
        fi.is_skolem = true;
        fi.is_theory_const = true;
        fi.pinned_val = static_cast<int32_t>(val);
        fi.pinned_table = {val};
        prob_.funs.push_back(std::move(fi));
        pf[val] = fid;
        return fid;
    }

    FunId get_or_add_enum_ctor_fun(Sort* dt_sort, std::string_view ctor_name) {
        Sort* rs = dt_sort->real_sort();
        SortId sid = get_or_add_sort(rs, true);
        const auto& ctors = rs->symbol()->dt_constructors();
        for (size_t ci = 0; ci < ctors.size(); ++ci) {
            if (ctors[ci].name == ctor_name) {
                return prob_.sorts[sid].pinned_const_funs[ci];
            }
        }
        return kInvalidFun;
    }

    FunId get_or_add_fun(FunctionSymbol* fn) {
        if (auto it = prob_.fun_map.find(fn); it != prob_.fun_map.end()) return it->second;
        if (fn->is_constructor() && fn->num_params() == 0 && is_enum_dt_sort(fn->return_sort())) {
            FunId fid = get_or_add_enum_ctor_fun(fn->return_sort(), fn->name());
            if (fid != kInvalidFun) prob_.fun_map[fn] = fid;
            return fid;
        }
        FmbFunInfo info;
        info.orig_sym = fn;
        info.name = std::string(fn->name());
        info.ret_sort = get_or_add_sort(fn->return_sort(), true);
        for (Sort* ps : fn->param_sorts()) {
            info.arg_sorts.push_back(get_or_add_sort(ps, true));
        }
        // Compute `id` AFTER `get_or_add_sort` because `get_or_add_sort` may push into `prob_.funs`!
        FunId id = static_cast<FunId>(prob_.funs.size());
        prob_.funs.push_back(std::move(info));
        prob_.fun_map[fn] = id;
        return id;
    }

    FunId get_or_add_bv_fun(FunctionSymbol* fn) {
        if (auto it = prob_.fun_map.find(fn); it != prob_.fun_map.end()) return it->second;
        FmbFunInfo info;
        info.orig_sym = fn;
        info.name = fn->indexed_name();
        info.is_theory_op = true;
        info.ret_sort = get_or_add_sort(fn->return_sort(), true);
        const uint32_t ret_w = fn->return_sort()->real_sort()->bitvec_width();
        std::vector<uint32_t> arg_w;
        std::vector<uint32_t> arg_cards;
        uint32_t total = 1u;
        for (Sort* ps : fn->param_sorts()) {
            info.arg_sorts.push_back(get_or_add_sort(ps, true));
            const uint32_t w = ps->real_sort()->bitvec_width();
            arg_w.push_back(w);
            arg_cards.push_back(1u << w);
            total *= (1u << w);
        }
        info.pinned_table.resize(total, 0u);
        std::vector<uint32_t> coords(arg_w.size(), 0u);
        for (uint32_t idx = 0; idx < total; ++idx) {
            uint32_t rv = 0;
            if (!eval_small_bv_fun(fn, coords, arg_w, ret_w, rv)) {
                return kInvalidFun;
            }
            info.pinned_table[idx] = rv;
            size_t pos = arg_w.size();
            while (pos > 0) {
                --pos;
                if (++coords[pos] < arg_cards[pos]) break;
                coords[pos] = 0;
            }
        }
        FunId id = static_cast<FunId>(prob_.funs.size());
        prob_.funs.push_back(std::move(info));
        prob_.fun_map[fn] = id;
        return id;
    }

    PredId get_or_add_bv_pred(FunctionSymbol* fn) {
        if (auto it = prob_.pred_map.find(fn); it != prob_.pred_map.end()) return it->second;
        FmbPredInfo info;
        info.orig_sym = fn;
        info.name = fn->indexed_name();
        info.is_theory_op = true;
        std::vector<uint32_t> arg_w;
        std::vector<uint32_t> arg_cards;
        uint32_t total = 1u;
        for (Sort* ps : fn->param_sorts()) {
            info.arg_sorts.push_back(get_or_add_sort(ps, true));
            const uint32_t w = ps->real_sort()->bitvec_width();
            arg_w.push_back(w);
            arg_cards.push_back(1u << w);
            total *= (1u << w);
        }
        info.pinned_table.resize(total, 0u);
        std::vector<uint32_t> coords(arg_w.size(), 0u);
        for (uint32_t idx = 0; idx < total; ++idx) {
            bool bv = false;
            if (!eval_small_bv_pred(fn, coords, arg_w, bv)) {
                return 0xFFFFFFFFu;
            }
            info.pinned_table[idx] = bv ? 1u : 0u;
            size_t pos = arg_w.size();
            while (pos > 0) {
                --pos;
                if (++coords[pos] < arg_cards[pos]) break;
                coords[pos] = 0;
            }
        }
        PredId id = static_cast<PredId>(prob_.preds.size());
        prob_.preds.push_back(std::move(info));
        prob_.pred_map[fn] = id;
        return id;
    }

    FunId make_skolem_fun(const std::vector<SortId>& arg_sorts, SortId ret_sort, bool is_ground_cse = false) {
        FunId id = static_cast<FunId>(prob_.funs.size());
        FmbFunInfo info;
        info.orig_sym = nullptr;
        info.name = "@fmb_sk_" + std::to_string(skolem_ctr_++);
        info.arg_sorts = arg_sorts;
        info.ret_sort = ret_sort;
        info.is_skolem = true;
        info.is_ground_cse = is_ground_cse;
        prob_.funs.push_back(std::move(info));
        return id;
    }

    PredId get_or_add_pred(FunctionSymbol* fn) {
        if (auto it = prob_.pred_map.find(fn); it != prob_.pred_map.end()) return it->second;
        FmbPredInfo info;
        info.orig_sym = fn;
        info.name = std::string(fn->name());
        for (Sort* ps : fn->param_sorts()) {
            info.arg_sorts.push_back(get_or_add_sort(ps, true));
        }
        PredId id = static_cast<PredId>(prob_.preds.size());
        prob_.preds.push_back(std::move(info));
        prob_.pred_map[fn] = id;
        return id;
    }

    PredId make_aux_pred(const std::vector<SortId>& arg_sorts) {
        PredId id = static_cast<PredId>(prob_.preds.size());
        FmbPredInfo info;
        info.orig_sym = nullptr;
        info.name = "@fmb_def_" + std::to_string(aux_pred_ctr_++);
        info.arg_sorts = arg_sorts;
        info.is_aux = true;
        prob_.preds.push_back(std::move(info));
        return id;
    }

    Term* desugar_enum_dt(Term* t, std::unordered_map<Term*, Term*>& memo) {
        if (check_timeout_periodic()) return nullptr;
        t = unwrap_annot(t);
        if (!t) return nullptr;
        if (auto it = memo.find(t); it != memo.end()) return it->second;
        Term* res = nullptr;
        switch (t->kind()) {
            case TermKind::Constant:
            case TermKind::Variable:
                res = t;
                break;
            case TermKind::Quantified: {
                auto* q = t->as_quant();
                Term* sub = desugar_enum_dt(q->subformula(), memo);
                if (!sub) return nullptr;
                res = (sub == q->subformula())
                          ? t
                          : static_cast<Term*>(th_.quantified_formula(q->quantifier(), q->variables(), sub));
                break;
            }
            case TermKind::Application: {
                auto* app = t->as_app();
                FunctionSymbol* fn = app->function();
                std::vector<Term*> nparams;
                nparams.reserve(app->num_params());
                bool changed = false;
                for (Term* p : app->parameters()) {
                    Term* np = desugar_enum_dt(p, memo);
                    if (!np) return nullptr;
                    if (np != p) changed = true;
                    nparams.push_back(np);
                }
                if (fn->is_tester() && nparams.size() == 1 && fn->indices().size() == 1 &&
                    is_enum_dt_sort(nparams[0]->sort())) {
                    Sort* ds = nparams[0]->sort()->real_sort();
                    SortSymbol* ss = ds->symbol();
                    const auto& ctors = ss->dt_constructors();
                    Term* ctor_t = nullptr;
                    for (size_t ci = 0; ci < ctors.size(); ++ci) {
                        if (ctors[ci].name == fn->indices()[0]) {
                            ctor_t = th_.term(th_.instantiate_dt_constructor(ss, ci, ds->args()));
                            break;
                        }
                    }
                    if (!ctor_t) return nullptr;
                    res = th_.mk_eq(nparams[0], ctor_t);
                } else {
                    res = changed ? static_cast<Term*>(th_.term(fn, nparams)) : t;
                }
                break;
            }
            case TermKind::Match: {
                auto* mt = t->as_match();
                Term* scrut = desugar_enum_dt(mt->data_term(), memo);
                if (!scrut || !is_enum_dt_sort(scrut->sort())) return nullptr;
                Sort* ds = scrut->sort()->real_sort();
                SortSymbol* ss = ds->symbol();
                const auto& ctors = ss->dt_constructors();
                const uint32_t nc = static_cast<uint32_t>(ctors.size());
                uint32_t seen_mask = 0u;
                std::vector<std::pair<Term*, Term*>> eff_cases;
                for (const auto& mc : mt->cases()) {
                    if (!mc.constructor) {
                        if (mc.vars.size() > 1) return nullptr;
                        Term* body = desugar_enum_dt(mc.body, memo);
                        if (!body) return nullptr;
                        if (!mc.vars.empty()) {
                            std::unordered_map<TermVariable*, Term*> sm{{mc.vars[0], scrut}};
                            body = substitute_term(th_, body, sm);
                        }
                        eff_cases.emplace_back(nullptr, body);
                        break;
                    }
                    if (!mc.vars.empty()) return nullptr;
                    size_t ci_found = ctors.size();
                    for (size_t ci = 0; ci < ctors.size(); ++ci) {
                        if (ctors[ci].name == mc.constructor->name()) {
                            ci_found = ci;
                            break;
                        }
                    }
                    if (ci_found == ctors.size()) return nullptr;
                    const uint32_t bit = 1u << static_cast<uint32_t>(ci_found);
                    if (seen_mask & bit) continue;
                    seen_mask |= bit;
                    Term* body = desugar_enum_dt(mc.body, memo);
                    if (!body) return nullptr;
                    Term* ct = th_.term(th_.instantiate_dt_constructor(ss, ci_found, ds->args()));
                    eff_cases.emplace_back(ct, body);
                }
                if (eff_cases.empty()) return nullptr;
                const uint32_t full_mask = (nc == 32u) ? 0xFFFFFFFFu : ((1u << nc) - 1u);
                if (eff_cases.back().first != nullptr && seen_mask != full_mask) {
                    return nullptr; // Non-exhaustive match -> reject soundly
                }
                res = eff_cases.back().second;
                for (size_t i = eff_cases.size() - 1; i > 0; --i) {
                    res = th_.mk_ite(th_.mk_eq(scrut, eff_cases[i - 1].first),
                                     eff_cases[i - 1].second,
                                     res);
                }
                break;
            }
            default:
                return nullptr;
        }
        memo[t] = res;
        return res;
    }

    static bool is_zero_ary_const_term(const Term* t, bool& out_is_pinned, uint32_t& out_pin_val) noexcept {
        out_is_pinned = false;
        out_pin_val = 0;
        if (!t || t->sort()->real_sort()->is_bool_sort()) return false;
        if (t->is_constant() && t->as_const()->is_bitvec() && is_small_bv_sort(t->sort())) {
            const uint32_t w = t->sort()->real_sort()->bitvec_width();
            out_is_pinned = true;
            out_pin_val = static_cast<uint32_t>(t->as_const()->as_bigint().to_u64()) & ((1u << w) - 1u);
            return true;
        }
        if (t->is_application()) {
            const auto* app = t->as_app();
            if (app->num_params() != 0) return false;
            const FunctionSymbol* fn = app->function();
            if (fn->is_constructor() && is_enum_dt_sort(app->sort())) {
                const auto& ctors = app->sort()->real_sort()->symbol()->dt_constructors();
                for (size_t ci = 0; ci < ctors.size(); ++ci) {
                    if (ctors[ci].name == fn->name()) {
                        out_is_pinned = true;
                        out_pin_val = static_cast<uint32_t>(ci);
                        return true;
                    }
                }
                return false;
            }
            if (!fn->is_intern() && !fn->is_selector() && !fn->is_tester() && !fn->is_model_value()) {
                return true;
            }
        }
        return false;
    }

    FunId get_or_add_const_term_fun(Term* t) {
        if (t->is_constant() && t->as_const()->is_bitvec()) {
            SortId sid = get_or_add_sort(t->sort(), true);
            const uint32_t w = prob_.sorts[sid].bv_width;
            const uint32_t val = static_cast<uint32_t>(t->as_const()->as_bigint().to_u64()) & ((1u << w) - 1u);
            return get_or_add_bv_const(sid, val);
        }
        return get_or_add_fun(t->as_app()->function());
    }

    Term* rewrite_and_simplify_term(Term* t,
                                    const std::unordered_map<Term*, Term*>& const_repl,
                                    std::unordered_map<Term*, Term*>& memo) {
        if (check_timeout_periodic()) return t;
        t = unwrap_annot(t);
        if (!t) return t;
        if (auto rit = const_repl.find(t); rit != const_repl.end()) return rit->second;
        if (auto mit = memo.find(t); mit != memo.end()) return mit->second;

        Term* res = t;
        if (t->is_quantified()) {
            auto* q = t->as_quant();
            Term* nsub = rewrite_and_simplify_term(q->subformula(), const_repl, memo);
            if (nsub == th_.true_term() || nsub == th_.false_term()) {
                res = nsub;
            } else if (nsub != q->subformula()) {
                res = th_.quantified_formula(q->quantifier(), q->variables(), nsub);
            }
        } else if (t->is_application()) {
            auto* app = t->as_app();
            FunctionSymbol* fn = app->function();
            std::vector<Term*> np;
            np.reserve(app->num_params());
            bool changed = false;
            for (Term* p : app->parameters()) {
                Term* q = rewrite_and_simplify_term(p, const_repl, memo);
                if (q != p) changed = true;
                np.push_back(q);
            }
            const std::string_view nm = fn->name();
            if (fn->is_intern()) {
                if (nm == smtlib::NOT && np.size() == 1) {
                    if (np[0] == th_.true_term()) res = th_.false_term();
                    else if (np[0] == th_.false_term()) res = th_.true_term();
                    else res = changed ? th_.mk_not(np[0]) : t;
                } else if (nm == smtlib::EQUALS && np.size() == 2) {
                    if (np[0] == np[1]) {
                        res = th_.true_term();
                    } else if (np[0] == th_.true_term()) {
                        res = np[1];
                    } else if (np[1] == th_.true_term()) {
                        res = np[0];
                    } else if (np[0] == th_.false_term()) {
                        res = th_.mk_not(np[1]);
                    } else if (np[1] == th_.false_term()) {
                        res = th_.mk_not(np[0]);
                    } else {
                        bool p0 = false, p1 = false;
                        uint32_t v0 = 0, v1 = 0;
                        if (is_zero_ary_const_term(np[0], p0, v0) &&
                            is_zero_ary_const_term(np[1], p1, v1) && p0 && p1) {
                            res = (v0 == v1) ? static_cast<Term*>(th_.true_term())
                                             : static_cast<Term*>(th_.false_term());
                        } else {
                            res = changed ? th_.mk_eq(np[0], np[1]) : t;
                        }
                    }
                } else if (nm == smtlib::IMPLIES && np.size() == 2) {
                    if (np[0] == th_.false_term() || np[1] == th_.true_term()) res = th_.true_term();
                    else if (np[0] == th_.true_term()) res = np[1];
                    else if (np[1] == th_.false_term()) res = th_.mk_not(np[0]);
                    else res = changed ? th_.mk_implies(np[0], np[1]) : t;
                } else if (nm == smtlib::AND) {
                    std::vector<Term*> kept;
                    bool has_false = false;
                    for (Term* p : np) {
                        if (p == th_.false_term()) { has_false = true; break; }
                        if (p != th_.true_term()) kept.push_back(p);
                    }
                    if (has_false) res = th_.false_term();
                    else if (kept.empty()) res = th_.true_term();
                    else if (kept.size() == 1) res = kept[0];
                    else if (changed || kept.size() != np.size()) res = th_.mk_and(kept);
                } else if (nm == smtlib::OR) {
                    std::vector<Term*> kept;
                    bool has_true = false;
                    for (Term* p : np) {
                        if (p == th_.true_term()) { has_true = true; break; }
                        if (p != th_.false_term()) kept.push_back(p);
                    }
                    if (has_true) res = th_.true_term();
                    else if (kept.empty()) res = th_.false_term();
                    else if (kept.size() == 1) res = kept[0];
                    else if (changed || kept.size() != np.size()) res = th_.mk_or(kept);
                } else if (nm == smtlib::ITE && np.size() == 3) {
                    if (np[0] == th_.true_term()) res = np[1];
                    else if (np[0] == th_.false_term()) res = np[2];
                    else if (np[1] == np[2]) res = np[1];
                    else res = changed ? th_.mk_ite(np[0], np[1], np[2]) : t;
                } else if (changed) {
                    res = th_.term(fn, np);
                }
            } else if (changed) {
                res = th_.term(fn, np);
            }
        }
        memo[t] = res;
        return res;
    }

    void propagate_top_const_eqs(std::vector<Term*>& clean) {
        if (check_timeout()) return;
        // Flatten top-level conjunctions first.
        std::vector<Term*> flat;
        std::vector<Term*> stk;
        for (size_t i = clean.size(); i > 0; --i) stk.push_back(clean[i - 1]);
        while (!stk.empty()) {
            if (check_timeout_periodic()) return;
            Term* t = unwrap_annot(stk.back());
            stk.pop_back();
            if (t->is_application() && t->as_app()->function()->is_intern() &&
                t->as_app()->function()->name() == smtlib::AND) {
                const auto params = t->as_app()->parameters();
                for (size_t i = params.size(); i > 0; --i) stk.push_back(params[i - 1]);
            } else {
                flat.push_back(t);
            }
        }

        std::unordered_map<Term*, Term*> uf;
        auto find_rep = [&](Term* x) {
            Term* r = x;
            while (true) {
                auto it = uf.find(r);
                if (it == uf.end() || it->second == r) break;
                r = it->second;
            }
            Term* cur = x;
            while (cur != r) {
                Term* nxt = uf[cur];
                uf[cur] = r;
                cur = nxt;
            }
            return r;
        };

        for (Term* t : flat) {
            if (check_timeout_periodic()) return;
            if (!t->is_application()) continue;
            auto* app = t->as_app();
            if (!app->function()->is_intern() || app->function()->name() != smtlib::EQUALS ||
                app->num_params() != 2) {
                continue;
            }
            Term* a = unwrap_annot(app->parameters()[0]);
            Term* b = unwrap_annot(app->parameters()[1]);
            if (a == b) continue;
            bool pa = false, pb = false;
            uint32_t va = 0, vb = 0;
            if (!is_zero_ary_const_term(a, pa, va) || !is_zero_ary_const_term(b, pb, vb)) continue;
            if (!uf.count(a)) uf[a] = a;
            if (!uf.count(b)) uf[b] = b;
            Term* ra = find_rep(a);
            Term* rb = find_rep(b);
            if (ra == rb) continue;
            bool pra = false, prb = false;
            uint32_t vra = 0, vrb = 0;
            is_zero_ary_const_term(ra, pra, vra);
            is_zero_ary_const_term(rb, prb, vrb);
            if (pra && prb) {
                if (vra != vrb) {
                    prob_.trivially_unsat = true;
                    return;
                }
                continue;
            }
            if (pra) uf[rb] = ra;
            else if (prb) uf[ra] = rb;
            else if (ra->id() < rb->id()) uf[rb] = ra;
            else uf[ra] = rb;
        }

        std::unordered_map<Term*, Term*> const_repl;
        for (const auto& [k, _] : uf) {
            if (check_timeout_periodic()) return;
            Term* r = find_rep(k);
            if (r == k) continue;
            bool pk = false;
            uint32_t vk = 0;
            is_zero_ary_const_term(k, pk, vk);
            if (pk) continue;
            FunId cf = get_or_add_const_term_fun(k);
            FunId rf = get_or_add_const_term_fun(r);
            if (cf == kInvalidFun || rf == kInvalidFun || cf == rf) continue;
            prob_.funs[cf].is_eliminated = true;
            prob_.elim_fun_defs.push_back(FmbElimFunDef{cf, FmbElimFunExpr{false, rf, {}}});
            const_repl[k] = r;
        }
        if (const_repl.empty()) return;

        std::vector<Term*> next_clean;
        next_clean.reserve(flat.size());
        std::unordered_map<Term*, Term*> memo;
        for (Term* t : flat) {
            if (check_timeout_periodic()) return;
            Term* nt = rewrite_and_simplify_term(t, const_repl, memo);
            if (prob_.timed_out) return;
            if (nt == th_.false_term()) {
                prob_.trivially_unsat = true;
                return;
            }
            if (nt != th_.true_term()) {
                next_clean.push_back(nt);
            }
        }
        clean = std::move(next_clean);
    }

    // Collect minimal subset of `univ_vars` that `root` actually depends on under `env`.
    void collect_dep_vars(const Term* root,
                          const std::vector<VarId>& univ_vars,
                          const std::vector<SortId>& univ_sorts,
                          const std::unordered_map<TermVariable*, RawTerm>& env,
                          std::vector<VarId>& out_vars,
                          std::vector<SortId>& out_sorts) {
        out_vars.clear();
        out_sorts.clear();
        if (univ_vars.empty() || !root) return;

        std::vector<VarId> found;
        std::unordered_set<const Term*> vis;
        std::vector<const Term*> stk{root};
        while (!stk.empty()) {
            if (check_timeout_periodic()) return;
            const Term* t = stk.back();
            stk.pop_back();
            if (!t || !vis.insert(t).second) continue;
            switch (t->kind()) {
                case TermKind::Variable: {
                    auto it = env.find(const_cast<TermVariable*>(t->as_var()));
                    if (it != env.end()) {
                        collect_raw_term_vars(it->second, found);
                    }
                    break;
                }
                case TermKind::Application:
                    for (Term* p : t->as_app()->parameters()) stk.push_back(p);
                    break;
                case TermKind::Annotated:
                    stk.push_back(t->as_annot()->subterm());
                    break;
                case TermKind::Let:
                    for (Term* v : t->as_let()->values()) stk.push_back(v);
                    stk.push_back(t->as_let()->subterm());
                    break;
                case TermKind::Quantified:
                    stk.push_back(t->as_quant()->subformula());
                    break;
                case TermKind::Match:
                    stk.push_back(t->as_match()->data_term());
                    for (const auto& mc : t->as_match()->cases()) stk.push_back(mc.body);
                    break;
                default:
                    break;
            }
        }
        for (size_t i = 0; i < univ_vars.size(); ++i) {
            if (std::find(found.begin(), found.end(), univ_vars[i]) != found.end()) {
                out_vars.push_back(univ_vars[i]);
                out_sorts.push_back(univ_sorts[i]);
            }
        }
    }

    Term* binarize_implies(const ApplicationTerm* app) {
        const size_t n = app->num_params();
        Term* cur = app->parameters()[n - 1];
        for (size_t i = n - 1; i > 0; --i) {
            cur = th_.mk_implies(app->parameters()[i - 1], cur);
        }
        return cur;
    }

    Term* binarize_eq_chain(const ApplicationTerm* app) {
        std::vector<Term*> conj;
        conj.reserve(app->num_params() - 1);
        for (size_t i = 0; i + 1 < app->num_params(); ++i) {
            conj.push_back(th_.mk_eq(app->parameters()[i], app->parameters()[i + 1]));
        }
        return th_.mk_and(conj);
    }

    Term* binarize_xor(const ApplicationTerm* app) {
        Term* cur = app->parameters()[0];
        for (size_t i = 1; i < app->num_params(); ++i) {
            cur = th_.term(smtlib::XOR, std::array<Term*, 2>{cur, app->parameters()[i]});
        }
        return cur;
    }

    bool check_eligible(const Term* root) {
        std::unordered_set<const Term*> vis;
        std::vector<const Term*> stk{root};
        while (!stk.empty()) {
            if (check_timeout_periodic()) return false;
            const Term* t = stk.back();
            stk.pop_back();
            if (!t || !vis.insert(t).second) continue;
            if (!is_fmb_sort_supported(t->sort())) return false;
            switch (t->kind()) {
                case TermKind::Lambda:
                    return false;
                case TermKind::Constant:
                    if (!t->as_const()->is_bitvec() || !is_small_bv_sort(t->sort())) return false;
                    break;
                case TermKind::Variable:
                    break;
                case TermKind::Annotated:
                    stk.push_back(t->as_annot()->subterm());
                    break;
                case TermKind::Let:
                    for (Term* v : t->as_let()->values()) stk.push_back(v);
                    stk.push_back(t->as_let()->subterm());
                    break;
                case TermKind::Quantified: {
                    const auto* q = t->as_quant();
                    for (TermVariable* v : q->variables()) {
                        if (!is_fmb_sort_supported(v->sort())) return false;
                    }
                    stk.push_back(q->subformula());
                    break;
                }
                case TermKind::Match: {
                    const auto* mt = t->as_match();
                    if (!is_enum_dt_sort(mt->data_term()->sort())) return false;
                    stk.push_back(mt->data_term());
                    for (const auto& mc : mt->cases()) {
                        if (mc.constructor) {
                            if (!mc.vars.empty()) return false;
                        } else {
                            if (mc.vars.size() > 1) return false;
                        }
                        if (!mc.body || !is_fmb_sort_supported(mc.body->sort())) return false;
                        stk.push_back(mc.body);
                    }
                    break;
                }
                case TermKind::Application: {
                    const auto* app = t->as_app();
                    const FunctionSymbol* fn = app->function();
                    const std::string_view nm = fn->name();
                    if (fn->is_selector()) return false;
                    if (fn->is_constructor()) {
                        if (app->num_params() != 0 || !is_enum_dt_sort(app->sort())) return false;
                    } else if (fn->is_tester()) {
                        if (app->num_params() != 1 || fn->indices().size() != 1 ||
                            !is_enum_dt_sort(app->parameters()[0]->sort())) {
                            return false;
                        }
                    } else if (fn->is_intern()) {
                        if (nm == "true" || nm == "false" || nm == smtlib::NOT ||
                            nm == smtlib::AND || nm == smtlib::OR || nm == smtlib::IMPLIES ||
                            nm == smtlib::XOR || nm == smtlib::EQUALS || nm == smtlib::DISTINCT ||
                            nm == smtlib::ITE) {
                            // Supported (including term-level ITE!)
                        } else if (is_supported_small_bv_fun(fn, app->num_params()) ||
                                   is_supported_small_bv_pred(fn, app->num_params())) {
                            // Supported exact small-width BV operation!
                        } else {
                            return false;
                        }
                    }
                    for (Term* p : app->parameters()) stk.push_back(p);
                    break;
                }
            }
        }
        return true;
    }

    bool translate_term(Term* t,
                        std::vector<VarId>& univ_vars,
                        std::vector<SortId>& univ_sorts,
                        std::unordered_map<TermVariable*, RawTerm>& env,
                        RawTerm& out) {
        if (check_timeout_periodic()) return false;
        t = unwrap_annot(t);
        if (!t) return false;

        // Bool-sorted expression in term position (argument to Bool-arg UF): lift to 2-elem Bool proxy!
        if (t->sort()->real_sort()->is_bool_sort()) {
            SortId bs = get_bool_proxy_sort();
            if (t == th_.true_term()) {
                out = RawTerm{false, 0, prob_.bool_true_fun, bs, {}};
                return true;
            }
            if (t == th_.false_term()) {
                out = RawTerm{false, 0, prob_.bool_false_fun, bs, {}};
                return true;
            }
            if (t->is_variable()) {
                auto it = env.find(t->as_var());
                if (it != env.end()) {
                    out = it->second;
                    return true;
                }
                return false;
            }
            std::vector<VarId> dep_v;
            std::vector<SortId> dep_s;
            collect_dep_vars(t, univ_vars, univ_sorts, env, dep_v, dep_s);
            FunId bsk = make_skolem_fun(dep_s, bs);
            RawTerm bterm;
            bterm.is_var = false;
            bterm.fun_id = bsk;
            bterm.sort = bs;
            for (size_t i = 0; i < dep_v.size(); ++i) {
                bterm.args.push_back(RawTerm{true, dep_v[i], 0, dep_s[i], {}});
            }
            RawLit eq_true;
            eq_true.kind = RawLit::Kind::Eq;
            eq_true.positive = true;
            eq_true.eq_sort = bs;
            eq_true.lhs = bterm;
            eq_true.rhs = RawTerm{false, 0, prob_.bool_true_fun, bs, {}};

            RawLit eq_false = eq_true;
            eq_false.rhs = RawTerm{false, 0, prob_.bool_false_fun, bs, {}};

            if (!clausify_guarded(eq_true, t, false, univ_vars, univ_sorts, env, 0)) return false;
            if (!clausify_guarded(eq_false, t, true, univ_vars, univ_sorts, env, 0)) return false;
            out = std::move(bterm);
            return true;
        }

        if (t->is_constant() && t->as_const()->is_bitvec() && is_small_bv_sort(t->sort())) {
            SortId sid = get_or_add_sort(t->sort(), true);
            const uint32_t w = prob_.sorts[sid].bv_width;
            const uint32_t val = static_cast<uint32_t>(t->as_const()->as_bigint().to_u64()) & ((1u << w) - 1u);
            FunId fid = get_or_add_bv_const(sid, val);
            out = RawTerm{false, 0, fid, sid, {}};
            return true;
        }

        if (t->is_variable()) {
            auto it = env.find(t->as_var());
            if (it == env.end()) return false;
            out = it->second;
            return true;
        }
        if (t->is_application()) {
            auto* app = t->as_app();
            FunctionSymbol* fn = app->function();
            // Lift term-level `(ite cond then_t else_t)` via minimal-arity Skolem + 2 guarded clauses!
            if (fn->is_intern() && fn->name() == smtlib::ITE && app->num_params() == 3) {
                SortId ret_s = get_or_add_sort(app->sort(), true);
                std::vector<VarId> dep_v;
                std::vector<SortId> dep_s;
                collect_dep_vars(app, univ_vars, univ_sorts, env, dep_v, dep_s);
                FunId ite_sk = make_skolem_fun(dep_s, ret_s);
                RawTerm ite_term;
                ite_term.is_var = false;
                ite_term.fun_id = ite_sk;
                ite_term.sort = ret_s;
                for (size_t i = 0; i < dep_v.size(); ++i) {
                    ite_term.args.push_back(RawTerm{true, dep_v[i], 0, dep_s[i], {}});
                }
                RawTerm t_then, t_else;
                if (!translate_term(app->parameters()[1], univ_vars, univ_sorts, env, t_then)) return false;
                if (!translate_term(app->parameters()[2], univ_vars, univ_sorts, env, t_else)) return false;

                RawLit eq_then;
                eq_then.kind = RawLit::Kind::Eq;
                eq_then.positive = true;
                eq_then.eq_sort = ret_s;
                eq_then.lhs = ite_term;
                eq_then.rhs = std::move(t_then);

                RawLit eq_else;
                eq_else.kind = RawLit::Kind::Eq;
                eq_else.positive = true;
                eq_else.eq_sort = ret_s;
                eq_else.lhs = ite_term;
                eq_else.rhs = std::move(t_else);

                if (!clausify_guarded(eq_then, app->parameters()[0], false, univ_vars, univ_sorts, env, 0))
                    return false;
                if (!clausify_guarded(eq_else, app->parameters()[0], true, univ_vars, univ_sorts, env, 0))
                    return false;
                out = std::move(ite_term);
                return true;
            }
            if (fn->is_constructor() && app->num_params() == 0 && is_enum_dt_sort(app->sort())) {
                SortId sid = get_or_add_sort(app->sort(), true);
                FunId fid = get_or_add_enum_ctor_fun(app->sort(), fn->name());
                if (fid == kInvalidFun) return false;
                out = RawTerm{false, 0, fid, sid, {}};
                return true;
            }
            if (fn->is_intern() && is_supported_small_bv_fun(fn, app->num_params())) {
                // Left-fold variadic (> 2 arg) associative BV ops so every BV table has <= 256 entries.
                if (app->num_params() > 2) {
                    Term* cur = app->parameters()[0];
                    for (size_t i = 1; i < app->num_params(); ++i) {
                        cur = th_.term(fn->name(), std::array<Term*, 2>{cur, app->parameters()[i]});
                    }
                    return translate_term(cur, univ_vars, univ_sorts, env, out);
                }
                FunId fid = get_or_add_bv_fun(fn);
                if (fid == kInvalidFun) return false;
                out.is_var = false;
                out.fun_id = fid;
                out.sort = get_or_add_sort(app->sort(), true);
                out.args.clear();
                out.args.reserve(app->num_params());
                for (Term* p : app->parameters()) {
                    RawTerm arg;
                    if (!translate_term(p, univ_vars, univ_sorts, env, arg)) return false;
                    out.args.push_back(std::move(arg));
                }
                return true;
            }
            if (fn->is_intern()) return false;
            out.is_var = false;
            out.fun_id = get_or_add_fun(fn);
            out.sort = get_or_add_sort(app->sort(), true);
            out.args.clear();
            out.args.reserve(app->num_params());
            for (Term* p : app->parameters()) {
                RawTerm arg;
                if (!translate_term(p, univ_vars, univ_sorts, env, arg)) return false;
                out.args.push_back(std::move(arg));
            }
            return true;
        }
        return false;
    }

    bool clausify_top(Term* f, bool pol,
                      std::vector<VarId>& univ_vars,
                      std::vector<SortId>& univ_sorts,
                      std::unordered_map<TermVariable*, RawTerm>& env,
                      uint32_t split_depth) {
        if (check_timeout_periodic()) return false;
        f = unwrap_annot(f);
        if (!f) return false;

        if (f == th_.true_term()) {
            if (!pol) prob_.trivially_unsat = true;
            return true;
        }
        if (f == th_.false_term()) {
            if (pol) prob_.trivially_unsat = true;
            return true;
        }

        if (f->is_application()) {
            auto* app = f->as_app();
            const std::string_view nm = app->function()->name();
            if (nm == smtlib::NOT && app->num_params() == 1) {
                return clausify_top(app->parameters()[0], !pol, univ_vars, univ_sorts, env, split_depth);
            }
            if (pol && nm == smtlib::AND) {
                for (Term* p : app->parameters()) {
                    if (!clausify_top(p, true, univ_vars, univ_sorts, env, split_depth)) return false;
                    if (prob_.trivially_unsat) return true;
                }
                return true;
            }
            if (!pol && nm == smtlib::OR) {
                for (Term* p : app->parameters()) {
                    if (!clausify_top(p, false, univ_vars, univ_sorts, env, split_depth)) return false;
                    if (prob_.trivially_unsat) return true;
                }
                return true;
            }
            if (nm == smtlib::IMPLIES && app->num_params() > 2) {
                return clausify_top(binarize_implies(app), pol, univ_vars, univ_sorts, env, split_depth);
            }
            if (nm == smtlib::IMPLIES && app->num_params() == 2) {
                Term* a = unwrap_annot(app->parameters()[0]);
                Term* b = unwrap_annot(app->parameters()[1]);
                if (b == th_.false_term()) return clausify_top(a, !pol, univ_vars, univ_sorts, env, split_depth);
                if (a == th_.true_term()) return clausify_top(b, pol, univ_vars, univ_sorts, env, split_depth);
                if (a == th_.false_term() || b == th_.true_term()) {
                    if (!pol) prob_.trivially_unsat = true;
                    return true;
                }
                if (!pol) {
                    if (!clausify_top(a, true, univ_vars, univ_sorts, env, split_depth)) return false;
                    if (prob_.trivially_unsat) return true;
                    return clausify_top(b, false, univ_vars, univ_sorts, env, split_depth);
                }
                if (split_depth < 4) {
                    std::vector<Term*> hyps{a};
                    Term* cons = b;
                    while (cons && cons->is_application() &&
                           cons->as_app()->function()->name() == smtlib::IMPLIES &&
                           cons->as_app()->num_params() == 2) {
                        hyps.push_back(unwrap_annot(cons->as_app()->parameters()[0]));
                        cons = unwrap_annot(cons->as_app()->parameters()[1]);
                    }
                    if (cons == th_.true_term()) return true;
                    if (cons == th_.false_term() && hyps.size() == 1) {
                        return clausify_top(hyps[0], false, univ_vars, univ_sorts, env, split_depth);
                    }
                    if (cons && cons->is_application() &&
                        cons->as_app()->function()->name() == smtlib::AND) {
                        Term* h_all = hyps.size() == 1 ? hyps[0] : static_cast<Term*>(th_.mk_and(hyps));
                        for (Term* cp : cons->as_app()->parameters()) {
                            if (!clausify_top(th_.mk_implies(h_all, cp), true, univ_vars, univ_sorts, env, split_depth + 1))
                                return false;
                            if (prob_.trivially_unsat) return true;
                        }
                        return true;
                    }
                    if (hyps.size() == 1 && a->is_application() &&
                        a->as_app()->function()->name() == smtlib::OR &&
                        a->as_app()->num_params() <= 4) {
                        for (Term* ap : a->as_app()->parameters()) {
                            if (!clausify_top(th_.mk_implies(ap, b), true, univ_vars, univ_sorts, env, split_depth + 1))
                                return false;
                            if (prob_.trivially_unsat) return true;
                        }
                        return true;
                    }
                }
            }
            if (nm == smtlib::EQUALS && app->num_params() > 2) {
                return clausify_top(binarize_eq_chain(app), pol, univ_vars, univ_sorts, env, split_depth);
            }
            if (nm == smtlib::XOR && app->num_params() > 2) {
                return clausify_top(binarize_xor(app), pol, univ_vars, univ_sorts, env, split_depth);
            }
            // Simplify `(= A true)` / `(= A false)` and split top-level Bool iff directly!
            if ((nm == smtlib::EQUALS || nm == smtlib::DISTINCT) && app->num_params() == 2 &&
                app->parameters()[0]->sort()->real_sort()->is_bool_sort()) {
                Term* a = unwrap_annot(app->parameters()[0]);
                Term* b = unwrap_annot(app->parameters()[1]);
                const bool want_eq = (nm == smtlib::EQUALS) ? pol : !pol;
                if (a == th_.true_term()) return clausify_top(b, want_eq, univ_vars, univ_sorts, env, split_depth);
                if (b == th_.true_term()) return clausify_top(a, want_eq, univ_vars, univ_sorts, env, split_depth);
                if (a == th_.false_term()) return clausify_top(b, !want_eq, univ_vars, univ_sorts, env, split_depth);
                if (b == th_.false_term()) return clausify_top(a, !want_eq, univ_vars, univ_sorts, env, split_depth);
                if (split_depth < 3) {
                    if (want_eq) {
                        if (!clausify_top(th_.mk_implies(a, b), true, univ_vars, univ_sorts, env, split_depth + 1)) return false;
                        if (prob_.trivially_unsat) return true;
                        return clausify_top(th_.mk_implies(b, a), true, univ_vars, univ_sorts, env, split_depth + 1);
                    } else {
                        if (!clausify_top(th_.mk_or(a, b), true, univ_vars, univ_sorts, env, split_depth + 1)) return false;
                        if (prob_.trivially_unsat) return true;
                        return clausify_top(th_.mk_or(th_.mk_not(a), th_.mk_not(b)), true, univ_vars, univ_sorts, env, split_depth + 1);
                    }
                }
            }
            if (nm == smtlib::XOR && app->num_params() == 2 && split_depth < 3) {
                Term* a = app->parameters()[0];
                Term* b = app->parameters()[1];
                if (pol) {
                    if (!clausify_top(th_.mk_or(a, b), true, univ_vars, univ_sorts, env, split_depth + 1)) return false;
                    if (prob_.trivially_unsat) return true;
                    return clausify_top(th_.mk_or(th_.mk_not(a), th_.mk_not(b)), true, univ_vars, univ_sorts, env, split_depth + 1);
                } else {
                    if (!clausify_top(th_.mk_implies(a, b), true, univ_vars, univ_sorts, env, split_depth + 1)) return false;
                    if (prob_.trivially_unsat) return true;
                    return clausify_top(th_.mk_implies(b, a), true, univ_vars, univ_sorts, env, split_depth + 1);
                }
            }
            if (nm == smtlib::ITE && app->num_params() == 3 && split_depth < 3) {
                Term* c = app->parameters()[0];
                Term* t1 = app->parameters()[1];
                Term* t2 = app->parameters()[2];
                if (pol) {
                    if (!clausify_top(th_.mk_implies(c, t1), true, univ_vars, univ_sorts, env, split_depth + 1)) return false;
                    if (prob_.trivially_unsat) return true;
                    return clausify_top(th_.mk_implies(th_.mk_not(c), t2), true, univ_vars, univ_sorts, env, split_depth + 1);
                } else {
                    if (!clausify_top(th_.mk_implies(c, th_.mk_not(t1)), true, univ_vars, univ_sorts, env, split_depth + 1)) return false;
                    if (prob_.trivially_unsat) return true;
                    return clausify_top(th_.mk_implies(th_.mk_not(c), th_.mk_not(t2)), true, univ_vars, univ_sorts, env, split_depth + 1);
                }
            }
            if (pol && nm == smtlib::DISTINCT && app->num_params() >= 2 &&
                !app->parameters()[0]->sort()->real_sort()->is_bool_sort()) {
                for (size_t i = 0; i < app->num_params(); ++i) {
                    for (size_t j = i + 1; j < app->num_params(); ++j) {
                        if (check_timeout_periodic()) return false;
                        Term* eq = th_.mk_eq(app->parameters()[i], app->parameters()[j]);
                        if (!clausify_top(eq, false, univ_vars, univ_sorts, env, split_depth)) return false;
                    }
                }
                return true;
            }
        }

        if (f->is_quantified()) {
            auto* q = f->as_quant();
            const bool is_univ = (q->is_forall() == pol);
            for (size_t vi = 0; vi < q->variables().size(); ++vi) {
                if (q->variables()[vi]->sort()->real_sort()->is_bool_sort()) {
                    TermVariable* bv = q->variables()[vi];
                    std::vector<TermVariable*> rest;
                    for (size_t j = 0; j < q->variables().size(); ++j) {
                        if (j != vi) rest.push_back(q->variables()[j]);
                    }
                    auto make_sub = [&](Term* val) -> Term* {
                        std::unordered_map<TermVariable*, Term*> sm{{bv, val}};
                        Term* sub = substitute_term(th_, q->subformula(), sm);
                        return rest.empty() ? sub : static_cast<Term*>(th_.quantified_formula(q->quantifier(), rest, sub));
                    };
                    Term* expanded = q->is_forall() ? th_.mk_and(make_sub(th_.true_term()), make_sub(th_.false_term()))
                                                    : th_.mk_or(make_sub(th_.true_term()), make_sub(th_.false_term()));
                    return clausify_top(expanded, pol, univ_vars, univ_sorts, env, split_depth);
                }
            }

            if (is_univ) {
                size_t saved_n = univ_vars.size();
                std::vector<std::pair<TermVariable*, std::pair<bool, RawTerm>>> saved_env;
                for (TermVariable* v : q->variables()) {
                    SortId sid = get_or_add_sort(v->sort(), true);
                    VarId vid = static_cast<VarId>(univ_vars.size());
                    univ_vars.push_back(vid);
                    univ_sorts.push_back(sid);
                    RawTerm vt{true, vid, 0, sid, {}};
                    auto it = env.find(v);
                    saved_env.emplace_back(v, it == env.end() ? std::make_pair(false, RawTerm{})
                                                              : std::make_pair(true, it->second));
                    env[v] = vt;
                }
                bool ok = clausify_top(q->subformula(), pol, univ_vars, univ_sorts, env, split_depth);
                univ_vars.resize(saved_n);
                univ_sorts.resize(saved_n);
                for (const auto& [k, prev] : saved_env) {
                    if (prev.first) env[k] = prev.second;
                    else env.erase(k);
                }
                return ok;
            } else {
                // Minimal-arity Skolemization: depend ONLY on free universal variables in `q`!
                std::vector<VarId> dep_v;
                std::vector<SortId> dep_s;
                collect_dep_vars(q, univ_vars, univ_sorts, env, dep_v, dep_s);
                std::vector<std::pair<TermVariable*, std::pair<bool, RawTerm>>> saved_env;
                for (TermVariable* v : q->variables()) {
                    SortId ret_sid = get_or_add_sort(v->sort(), true);
                    FunId sk_id = make_skolem_fun(dep_s, ret_sid);
                    RawTerm sk_term;
                    sk_term.is_var = false;
                    sk_term.fun_id = sk_id;
                    sk_term.sort = ret_sid;
                    for (size_t i = 0; i < dep_v.size(); ++i) {
                        sk_term.args.push_back(RawTerm{true, dep_v[i], 0, dep_s[i], {}});
                    }
                    auto it = env.find(v);
                    saved_env.emplace_back(v, it == env.end() ? std::make_pair(false, RawTerm{})
                                                              : std::make_pair(true, it->second));
                    env[v] = std::move(sk_term);
                }
                bool ok = clausify_top(q->subformula(), pol, univ_vars, univ_sorts, env, split_depth);
                for (const auto& [k, prev] : saved_env) {
                    if (prev.first) env[k] = prev.second;
                    else env.erase(k);
                }
                return ok;
            }
        }

        RawClause cl;
        cl.var_sorts = univ_sorts;
        bool taut = false;
        if (!collect_disj(f, pol, cl, univ_vars, univ_sorts, env, taut)) return false;
        if (!taut) {
            if (cl.lits.empty()) {
                prob_.trivially_unsat = true;
                return true;
            }
            raw_clauses_.push_back(std::move(cl));
        }
        return true;
    }

    bool introduce_tseitin_lit(Term* f, bool pol,
                               RawClause& out_cl,
                               std::vector<VarId>& univ_vars,
                               std::vector<SortId>& univ_sorts,
                               std::unordered_map<TermVariable*, RawTerm>& env) {
        if (check_timeout_periodic()) return false;
        std::vector<VarId> dep_v;
        std::vector<SortId> dep_s;
        collect_dep_vars(f, univ_vars, univ_sorts, env, dep_v, dep_s);
        PredId pid = make_aux_pred(dep_s);
        RawLit pos_lit;
        pos_lit.kind = RawLit::Kind::Pred;
        pos_lit.positive = true;
        pos_lit.pred_id = pid;
        for (size_t i = 0; i < dep_v.size(); ++i) {
            pos_lit.args.push_back(RawTerm{true, dep_v[i], 0, dep_s[i], {}});
        }
        out_cl.lits.push_back(pos_lit);

        RawLit neg_lit = pos_lit;
        neg_lit.positive = false;
        return clausify_guarded(neg_lit, f, pol, univ_vars, univ_sorts, env, /*split_depth=*/0);
    }

    bool clausify_guarded(const RawLit& guard_lit,
                          Term* f, bool pol,
                          std::vector<VarId>& univ_vars,
                          std::vector<SortId>& univ_sorts,
                          std::unordered_map<TermVariable*, RawTerm>& env,
                          uint32_t split_depth) {
        if (check_timeout_periodic()) return false;
        f = unwrap_annot(f);
        if (!f) return false;
        if (f == th_.true_term()) {
            if (!pol) {
                RawClause cl;
                cl.var_sorts = univ_sorts;
                cl.lits.push_back(guard_lit);
                raw_clauses_.push_back(std::move(cl));
            }
            return true;
        }
        if (f == th_.false_term()) {
            if (pol) {
                RawClause cl;
                cl.var_sorts = univ_sorts;
                cl.lits.push_back(guard_lit);
                raw_clauses_.push_back(std::move(cl));
            }
            return true;
        }
        if (f->is_application()) {
            auto* app = f->as_app();
            const std::string_view nm = app->function()->name();
            if (nm == smtlib::NOT && app->num_params() == 1) {
                return clausify_guarded(guard_lit, app->parameters()[0], !pol, univ_vars, univ_sorts, env, split_depth);
            }
            if (pol && nm == smtlib::AND) {
                for (Term* p : app->parameters()) {
                    if (!clausify_guarded(guard_lit, p, true, univ_vars, univ_sorts, env, split_depth)) return false;
                }
                return true;
            }
            if (!pol && nm == smtlib::OR) {
                for (Term* p : app->parameters()) {
                    if (!clausify_guarded(guard_lit, p, false, univ_vars, univ_sorts, env, split_depth)) return false;
                }
                return true;
            }
            if (nm == smtlib::IMPLIES && app->num_params() > 2) {
                return clausify_guarded(guard_lit, binarize_implies(app), pol, univ_vars, univ_sorts, env, split_depth);
            }
            if (nm == smtlib::IMPLIES && app->num_params() == 2) {
                Term* a = unwrap_annot(app->parameters()[0]);
                Term* b = unwrap_annot(app->parameters()[1]);
                if (b == th_.false_term()) return clausify_guarded(guard_lit, a, !pol, univ_vars, univ_sorts, env, split_depth);
                if (a == th_.true_term()) return clausify_guarded(guard_lit, b, pol, univ_vars, univ_sorts, env, split_depth);
                if (a == th_.false_term() || b == th_.true_term()) {
                    if (!pol) {
                        RawClause cl;
                        cl.var_sorts = univ_sorts;
                        cl.lits.push_back(guard_lit);
                        raw_clauses_.push_back(std::move(cl));
                    }
                    return true;
                }
                if (!pol) {
                    if (!clausify_guarded(guard_lit, a, true, univ_vars, univ_sorts, env, split_depth)) return false;
                    return clausify_guarded(guard_lit, b, false, univ_vars, univ_sorts, env, split_depth);
                }
                if (split_depth < 2 && b->is_application() && b->as_app()->function()->name() == smtlib::AND) {
                    for (Term* bp : b->as_app()->parameters()) {
                        if (!clausify_guarded(guard_lit, th_.mk_implies(a, bp), true, univ_vars, univ_sorts, env, split_depth + 1))
                            return false;
                    }
                    return true;
                }
            }
            if (nm == smtlib::EQUALS && app->num_params() > 2) {
                return clausify_guarded(guard_lit, binarize_eq_chain(app), pol, univ_vars, univ_sorts, env, split_depth);
            }
            if (nm == smtlib::XOR && app->num_params() > 2) {
                return clausify_guarded(guard_lit, binarize_xor(app), pol, univ_vars, univ_sorts, env, split_depth);
            }
            if ((nm == smtlib::EQUALS || nm == smtlib::DISTINCT) && app->num_params() == 2 &&
                app->parameters()[0]->sort()->real_sort()->is_bool_sort()) {
                Term* a = unwrap_annot(app->parameters()[0]);
                Term* b = unwrap_annot(app->parameters()[1]);
                const bool want_eq = (nm == smtlib::EQUALS) ? pol : !pol;
                if (a == th_.true_term()) return clausify_guarded(guard_lit, b, want_eq, univ_vars, univ_sorts, env, split_depth);
                if (b == th_.true_term()) return clausify_guarded(guard_lit, a, want_eq, univ_vars, univ_sorts, env, split_depth);
                if (a == th_.false_term()) return clausify_guarded(guard_lit, b, !want_eq, univ_vars, univ_sorts, env, split_depth);
                if (b == th_.false_term()) return clausify_guarded(guard_lit, a, !want_eq, univ_vars, univ_sorts, env, split_depth);
                if (split_depth < 2) {
                    if (want_eq) {
                        if (!clausify_guarded(guard_lit, th_.mk_implies(a, b), true, univ_vars, univ_sorts, env, split_depth + 1)) return false;
                        return clausify_guarded(guard_lit, th_.mk_implies(b, a), true, univ_vars, univ_sorts, env, split_depth + 1);
                    } else {
                        if (!clausify_guarded(guard_lit, th_.mk_or(a, b), true, univ_vars, univ_sorts, env, split_depth + 1)) return false;
                        return clausify_guarded(guard_lit, th_.mk_or(th_.mk_not(a), th_.mk_not(b)), true, univ_vars, univ_sorts, env, split_depth + 1);
                    }
                }
            }
            if (nm == smtlib::ITE && app->num_params() == 3 && split_depth < 2) {
                Term* c = app->parameters()[0];
                Term* t1 = app->parameters()[1];
                Term* t2 = app->parameters()[2];
                if (pol) {
                    if (!clausify_guarded(guard_lit, th_.mk_implies(c, t1), true, univ_vars, univ_sorts, env, split_depth + 1)) return false;
                    return clausify_guarded(guard_lit, th_.mk_implies(th_.mk_not(c), t2), true, univ_vars, univ_sorts, env, split_depth + 1);
                } else {
                    if (!clausify_guarded(guard_lit, th_.mk_implies(c, th_.mk_not(t1)), true, univ_vars, univ_sorts, env, split_depth + 1)) return false;
                    return clausify_guarded(guard_lit, th_.mk_implies(th_.mk_not(c), th_.mk_not(t2)), true, univ_vars, univ_sorts, env, split_depth + 1);
                }
            }
        }
        if (f->is_quantified()) {
            auto* q = f->as_quant();
            const bool is_univ = (q->is_forall() == pol);
            for (size_t vi = 0; vi < q->variables().size(); ++vi) {
                if (q->variables()[vi]->sort()->real_sort()->is_bool_sort()) {
                    TermVariable* bv = q->variables()[vi];
                    std::vector<TermVariable*> rest;
                    for (size_t j = 0; j < q->variables().size(); ++j) {
                        if (j != vi) rest.push_back(q->variables()[j]);
                    }
                    auto make_sub = [&](Term* val) -> Term* {
                        std::unordered_map<TermVariable*, Term*> sm{{bv, val}};
                        Term* sub = substitute_term(th_, q->subformula(), sm);
                        return rest.empty() ? sub : static_cast<Term*>(th_.quantified_formula(q->quantifier(), rest, sub));
                    };
                    Term* expanded = q->is_forall() ? th_.mk_and(make_sub(th_.true_term()), make_sub(th_.false_term()))
                                                    : th_.mk_or(make_sub(th_.true_term()), make_sub(th_.false_term()));
                    return clausify_guarded(guard_lit, expanded, pol, univ_vars, univ_sorts, env, split_depth);
                }
            }
            if (is_univ) {
                size_t saved_n = univ_vars.size();
                std::vector<std::pair<TermVariable*, std::pair<bool, RawTerm>>> saved_env;
                for (TermVariable* v : q->variables()) {
                    SortId sid = get_or_add_sort(v->sort(), true);
                    VarId vid = static_cast<VarId>(univ_vars.size());
                    univ_vars.push_back(vid);
                    univ_sorts.push_back(sid);
                    RawTerm vt{true, vid, 0, sid, {}};
                    auto it = env.find(v);
                    saved_env.emplace_back(v, it == env.end() ? std::make_pair(false, RawTerm{})
                                                              : std::make_pair(true, it->second));
                    env[v] = vt;
                }
                bool ok = clausify_guarded(guard_lit, q->subformula(), pol, univ_vars, univ_sorts, env, split_depth);
                univ_vars.resize(saved_n);
                univ_sorts.resize(saved_n);
                for (const auto& [k, prev] : saved_env) {
                    if (prev.first) env[k] = prev.second;
                    else env.erase(k);
                }
                return ok;
            } else {
                std::vector<VarId> dep_v;
                std::vector<SortId> dep_s;
                collect_dep_vars(q, univ_vars, univ_sorts, env, dep_v, dep_s);
                std::vector<std::pair<TermVariable*, std::pair<bool, RawTerm>>> saved_env;
                for (TermVariable* v : q->variables()) {
                    SortId ret_sid = get_or_add_sort(v->sort(), true);
                    FunId sk_id = make_skolem_fun(dep_s, ret_sid);
                    RawTerm sk_term;
                    sk_term.is_var = false;
                    sk_term.fun_id = sk_id;
                    sk_term.sort = ret_sid;
                    for (size_t i = 0; i < dep_v.size(); ++i) {
                        sk_term.args.push_back(RawTerm{true, dep_v[i], 0, dep_s[i], {}});
                    }
                    auto it = env.find(v);
                    saved_env.emplace_back(v, it == env.end() ? std::make_pair(false, RawTerm{})
                                                              : std::make_pair(true, it->second));
                    env[v] = std::move(sk_term);
                }
                bool ok = clausify_guarded(guard_lit, q->subformula(), pol, univ_vars, univ_sorts, env, split_depth);
                for (const auto& [k, prev] : saved_env) {
                    if (prev.first) env[k] = prev.second;
                    else env.erase(k);
                }
                return ok;
            }
        }

        RawClause cl;
        cl.var_sorts = univ_sorts;
        cl.lits.push_back(guard_lit);
        bool taut = false;
        if (!collect_disj(f, pol, cl, univ_vars, univ_sorts, env, taut)) return false;
        if (!taut) raw_clauses_.push_back(std::move(cl));
        return true;
    }

    bool collect_disj(Term* f, bool pol,
                      RawClause& cl,
                      std::vector<VarId>& univ_vars,
                      std::vector<SortId>& univ_sorts,
                      std::unordered_map<TermVariable*, RawTerm>& env,
                      bool& taut) {
        if (check_timeout_periodic()) return false;
        f = unwrap_annot(f);
        if (!f) return false;
        if (f == th_.true_term()) {
            if (pol) taut = true;
            return true;
        }
        if (f == th_.false_term()) {
            if (!pol) taut = true;
            return true;
        }
        if (f->is_application()) {
            auto* app = f->as_app();
            FunctionSymbol* fn = app->function();
            const std::string_view nm = fn->name();
            if (nm == smtlib::NOT && app->num_params() == 1) {
                return collect_disj(app->parameters()[0], !pol, cl, univ_vars, univ_sorts, env, taut);
            }
            if (pol && nm == smtlib::OR) {
                for (Term* p : app->parameters()) {
                    if (!collect_disj(p, true, cl, univ_vars, univ_sorts, env, taut)) return false;
                    if (taut) return true;
                }
                return true;
            }
            if (!pol && nm == smtlib::AND) {
                for (Term* p : app->parameters()) {
                    if (!collect_disj(p, false, cl, univ_vars, univ_sorts, env, taut)) return false;
                    if (taut) return true;
                }
                return true;
            }
            if (nm == smtlib::IMPLIES && app->num_params() > 2) {
                return collect_disj(binarize_implies(app), pol, cl, univ_vars, univ_sorts, env, taut);
            }
            if (nm == smtlib::IMPLIES && app->num_params() == 2) {
                Term* a = unwrap_annot(app->parameters()[0]);
                Term* b = unwrap_annot(app->parameters()[1]);
                if (b == th_.false_term()) {
                    return collect_disj(a, !pol, cl, univ_vars, univ_sorts, env, taut);
                }
                if (a == th_.true_term()) {
                    return collect_disj(b, pol, cl, univ_vars, univ_sorts, env, taut);
                }
                if (a == th_.false_term() || b == th_.true_term()) {
                    if (pol) taut = true;
                    return true;
                }
                if (pol) {
                    if (!collect_disj(a, false, cl, univ_vars, univ_sorts, env, taut)) return false;
                    if (taut) return true;
                    return collect_disj(b, true, cl, univ_vars, univ_sorts, env, taut);
                }
                return introduce_tseitin_lit(f, pol, cl, univ_vars, univ_sorts, env);
            }
            if (nm == smtlib::EQUALS && app->num_params() > 2) {
                return collect_disj(binarize_eq_chain(app), pol, cl, univ_vars, univ_sorts, env, taut);
            }
            if (nm == smtlib::XOR && app->num_params() > 2) {
                return collect_disj(binarize_xor(app), pol, cl, univ_vars, univ_sorts, env, taut);
            }
            if ((nm == smtlib::EQUALS || nm == smtlib::DISTINCT) && app->num_params() == 2) {
                if (app->parameters()[0]->sort()->real_sort()->is_bool_sort()) {
                    Term* a = unwrap_annot(app->parameters()[0]);
                    Term* b = unwrap_annot(app->parameters()[1]);
                    const bool want_eq = (nm == smtlib::EQUALS) ? pol : !pol;
                    if (a == th_.true_term()) return collect_disj(b, want_eq, cl, univ_vars, univ_sorts, env, taut);
                    if (b == th_.true_term()) return collect_disj(a, want_eq, cl, univ_vars, univ_sorts, env, taut);
                    if (a == th_.false_term()) return collect_disj(b, !want_eq, cl, univ_vars, univ_sorts, env, taut);
                    if (b == th_.false_term()) return collect_disj(a, !want_eq, cl, univ_vars, univ_sorts, env, taut);
                    Term* expanded = want_eq
                                         ? th_.mk_and(th_.mk_implies(a, b), th_.mk_implies(b, a))
                                         : th_.mk_and(th_.mk_or(a, b), th_.mk_or(th_.mk_not(a), th_.mk_not(b)));
                    return introduce_tseitin_lit(expanded, true, cl, univ_vars, univ_sorts, env);
                }
                RawLit lit;
                lit.kind = RawLit::Kind::Eq;
                lit.positive = (nm == smtlib::EQUALS) ? pol : !pol;
                lit.eq_sort = get_or_add_sort(app->parameters()[0]->sort(), true);
                if (!translate_term(app->parameters()[0], univ_vars, univ_sorts, env, lit.lhs)) return false;
                if (!translate_term(app->parameters()[1], univ_vars, univ_sorts, env, lit.rhs)) return false;
                cl.lits.push_back(std::move(lit));
                return true;
            }
            if (nm == smtlib::DISTINCT && app->num_params() > 2) {
                if (app->parameters()[0]->sort()->real_sort()->is_bool_sort()) {
                    if (!pol) taut = true;
                    return true;
                }
                if (!pol) {
                    for (size_t i = 0; i < app->num_params(); ++i) {
                        for (size_t j = i + 1; j < app->num_params(); ++j) {
                            if (check_timeout_periodic()) return false;
                            RawLit lit;
                            lit.kind = RawLit::Kind::Eq;
                            lit.positive = true;
                            lit.eq_sort = get_or_add_sort(app->parameters()[i]->sort(), true);
                            if (!translate_term(app->parameters()[i], univ_vars, univ_sorts, env, lit.lhs)) return false;
                            if (!translate_term(app->parameters()[j], univ_vars, univ_sorts, env, lit.rhs)) return false;
                            cl.lits.push_back(std::move(lit));
                        }
                    }
                    return true;
                }
                std::vector<Term*> pairs;
                for (size_t i = 0; i < app->num_params(); ++i) {
                    for (size_t j = i + 1; j < app->num_params(); ++j) {
                        if (check_timeout_periodic()) return false;
                        pairs.push_back(th_.mk_not(th_.mk_eq(app->parameters()[i], app->parameters()[j])));
                    }
                }
                return introduce_tseitin_lit(th_.mk_and(pairs), true, cl, univ_vars, univ_sorts, env);
            }
            if (nm == smtlib::XOR && app->num_params() == 2) {
                Term* a = app->parameters()[0];
                Term* b = app->parameters()[1];
                Term* expanded = pol ? th_.mk_and(th_.mk_or(a, b), th_.mk_or(th_.mk_not(a), th_.mk_not(b)))
                                     : th_.mk_and(th_.mk_implies(a, b), th_.mk_implies(b, a));
                return introduce_tseitin_lit(expanded, true, cl, univ_vars, univ_sorts, env);
            }
            if (nm == smtlib::ITE && app->num_params() == 3) {
                Term* c = app->parameters()[0];
                Term* t1 = app->parameters()[1];
                Term* t2 = app->parameters()[2];
                Term* expanded = th_.mk_and(th_.mk_implies(c, t1), th_.mk_implies(th_.mk_not(c), t2));
                return introduce_tseitin_lit(expanded, pol, cl, univ_vars, univ_sorts, env);
            }
            if (nm == smtlib::AND || nm == smtlib::OR || nm == smtlib::IMPLIES) {
                return introduce_tseitin_lit(f, pol, cl, univ_vars, univ_sorts, env);
            }
            if (fn->is_intern() && is_supported_small_bv_pred(fn, app->num_params())) {
                PredId pid = get_or_add_bv_pred(fn);
                if (pid == 0xFFFFFFFFu) return false;
                RawLit lit;
                lit.kind = RawLit::Kind::Pred;
                lit.positive = pol;
                lit.pred_id = pid;
                lit.args.reserve(app->num_params());
                for (Term* p : app->parameters()) {
                    RawTerm arg;
                    if (!translate_term(p, univ_vars, univ_sorts, env, arg)) return false;
                    lit.args.push_back(std::move(arg));
                }
                cl.lits.push_back(std::move(lit));
                return true;
            }
            if (!fn->is_intern()) {
                RawLit lit;
                lit.kind = RawLit::Kind::Pred;
                lit.positive = pol;
                lit.pred_id = get_or_add_pred(fn);
                lit.args.reserve(app->num_params());
                for (Term* p : app->parameters()) {
                    RawTerm arg;
                    if (!translate_term(p, univ_vars, univ_sorts, env, arg)) return false;
                    lit.args.push_back(std::move(arg));
                }
                cl.lits.push_back(std::move(lit));
                return true;
            }
            return false;
        }
        if (f->is_quantified()) {
            return introduce_tseitin_lit(f, pol, cl, univ_vars, univ_sorts, env);
        }
        return false;
    }

    void propagate_ground_const_equalities() {
        if (check_timeout()) return;
        std::unordered_map<FunId, FunId> uf;
        auto find_rep = [&](FunId x) {
            FunId r = x;
            while (true) {
                auto it = uf.find(r);
                if (it == uf.end() || it->second == r) break;
                r = it->second;
            }
            FunId cur = x;
            while (cur != r) {
                FunId nxt = uf[cur];
                uf[cur] = r;
                cur = nxt;
            }
            return r;
        };
        auto prefer_a = [&](FunId a, FunId b) {
            const auto& fa = prob_.funs[a];
            const auto& fb = prob_.funs[b];
            if (fa.pinned_val >= 0 && fb.pinned_val < 0) return true;
            if (fb.pinned_val >= 0 && fa.pinned_val < 0) return false;
            if (fa.is_skolem != fb.is_skolem) return !fa.is_skolem && fb.is_skolem;
            return a < b;
        };

        std::vector<uint8_t> is_unit_const_eq(raw_clauses_.size(), 0);
        for (size_t ci = 0; ci < raw_clauses_.size(); ++ci) {
            if (check_timeout_periodic()) return;
            const RawClause& rc = raw_clauses_[ci];
            if (rc.lits.size() != 1 || rc.lits[0].kind != RawLit::Kind::Eq || !rc.lits[0].positive) {
                continue;
            }
            const RawTerm& l = rc.lits[0].lhs;
            const RawTerm& r = rc.lits[0].rhs;
            if (l.is_var || !l.args.empty() || r.is_var || !r.args.empty() || l.fun_id == r.fun_id) {
                continue;
            }
            FunId a = l.fun_id;
            FunId b = r.fun_id;
            is_unit_const_eq[ci] = 1;
            if (!uf.count(a)) uf[a] = a;
            if (!uf.count(b)) uf[b] = b;
            FunId ra = find_rep(a);
            FunId rb = find_rep(b);
            if (ra != rb) {
                if (prob_.funs[ra].pinned_val >= 0 && prob_.funs[rb].pinned_val >= 0 &&
                    prob_.funs[ra].pinned_val != prob_.funs[rb].pinned_val) {
                    prob_.trivially_unsat = true;
                    return;
                }
                if (prefer_a(ra, rb)) uf[rb] = ra;
                else uf[ra] = rb;
            }
        }

        std::unordered_map<FunId, FunId> rep_map;
        for (const auto& [k, _] : uf) {
            FunId r = find_rep(k);
            if (r != k) rep_map[k] = r;
        }
        if (rep_map.empty()) return;

        auto rewrite_term = [&](auto& self, RawTerm& t) -> void {
            if (t.is_var) return;
            if (t.args.empty()) {
                if (auto it = rep_map.find(t.fun_id); it != rep_map.end()) {
                    t.fun_id = it->second;
                }
                return;
            }
            for (RawTerm& a : t.args) self(self, a);
        };

        for (size_t ci = 0; ci < raw_clauses_.size(); ++ci) {
            if (check_timeout_periodic()) return;
            if (is_unit_const_eq[ci]) continue; // Keep unit `c1 = c2` intact for model extraction!
            for (RawLit& l : raw_clauses_[ci].lits) {
                if (l.kind == RawLit::Kind::Eq) {
                    rewrite_term(rewrite_term, l.lhs);
                    rewrite_term(rewrite_term, l.rhs);
                } else {
                    for (RawTerm& a : l.args) rewrite_term(rewrite_term, a);
                }
            }
        }
    }

    // Sound non-recursive function definition elimination before flattening:
    // Eliminates directly defined `f(v_1, ..., v_k) = body(v_1, ..., v_k)` (k >= 1) by substituting
    // `f` across all other clauses and recording `FmbElimFunDef` for exact model reconstruction.
    void eliminate_function_definitions() {
        if (check_timeout()) return;
        constexpr uint32_t kMaxElims = 64u;
        uint32_t elims_done = 0u;
        bool progress = true;

        auto has_non_theory_skolem = [&](auto& self, const RawTerm& rt) -> bool {
            if (rt.is_var) return false;
            const auto& fi = prob_.funs[rt.fun_id];
            if (fi.is_skolem && !fi.is_theory_const && !fi.is_theory_op) return true;
            for (const RawTerm& a : rt.args) {
                if (self(self, a)) return true;
            }
            return false;
        };

        auto count_var_occ = [&](auto& self, const RawTerm& rt,
                                 std::unordered_map<VarId, uint32_t>& occ,
                                 const std::unordered_map<VarId, size_t>& allowed) -> bool {
            if (rt.is_var) {
                if (!allowed.count(rt.var_id)) return false;
                ++occ[rt.var_id];
                return true;
            }
            for (const RawTerm& a : rt.args) {
                if (!self(self, a, occ, allowed)) return false;
            }
            return true;
        };

        auto count_fun_stats = [&](auto& self, const RawTerm& rt, FunId f,
                                   uint32_t depth, uint32_t& total_occ, uint32_t& max_nest) -> void {
            if (rt.is_var) return;
            uint32_t next_depth = depth;
            if (rt.fun_id == f) {
                ++total_occ;
                ++next_depth;
                if (next_depth > max_nest) max_nest = next_depth;
            }
            for (const RawTerm& a : rt.args) {
                self(self, a, f, next_depth, total_occ, max_nest);
            }
        };

        while (progress && elims_done < kMaxElims) {
            if (check_timeout()) return;
            progress = false;
            for (size_t ci = 0; ci < raw_clauses_.size(); ++ci) {
                if (check_timeout_periodic()) return;
                const RawClause& rc = raw_clauses_[ci];
                if (rc.lits.size() != 1 || rc.lits[0].kind != RawLit::Kind::Eq || !rc.lits[0].positive) {
                    continue;
                }
                const RawTerm* sides[2] = {&rc.lits[0].lhs, &rc.lits[0].rhs};
                bool did_elim = false;
                for (int dir = 0; dir < 2; ++dir) {
                    const RawTerm& dlhs = *sides[dir];
                    const RawTerm& body = *sides[1 - dir];
                    if (dlhs.is_var || dlhs.args.empty()) continue;
                    const FunId f = dlhs.fun_id;
                    const FmbFunInfo& finfo = prob_.funs[f];
                    if (finfo.is_eliminated || finfo.is_theory_const || finfo.is_theory_op ||
                        finfo.pinned_val >= 0) {
                        continue;
                    }
                    // All arguments of `f(...)` must be distinct variables.
                    std::unordered_map<VarId, size_t> var_to_param;
                    bool all_distinct_vars = true;
                    for (size_t ai = 0; ai < dlhs.args.size(); ++ai) {
                        if (!dlhs.args[ai].is_var) { all_distinct_vars = false; break; }
                        if (!var_to_param.emplace(dlhs.args[ai].var_id, ai).second) {
                            all_distinct_vars = false;
                            break;
                        }
                    }
                    if (!all_distinct_vars) continue;
                    // Non-recursive: `f` must not appear in `body`.
                    if (raw_term_occurs_fun(body, f)) continue;
                    // User function defs must not depend on non-theory Skolems (for clean total model export).
                    if (!finfo.is_skolem && has_non_theory_skolem(has_non_theory_skolem, body)) continue;
                    // Every variable in `body` must be one of `f`'s formal parameters.
                    std::unordered_map<VarId, uint32_t> param_occ;
                    if (!count_var_occ(count_var_occ, body, param_occ, var_to_param)) continue;
                    const uint32_t bsz = raw_term_size(body);
                    if (bsz > 8u) continue;
                    uint32_t max_p_occ = 0u;
                    for (const auto& [_, c] : param_occ) max_p_occ = std::max(max_p_occ, c);
                    if (max_p_occ > 1u && bsz > 4u) continue;

                    // Bound expansion size across remaining clauses (only scan when a limit applies,
                    // and abort early as soon as the limit is exceeded or timeout fires).
                    const bool need_occ_scan = (max_p_occ > 1u) || (bsz > 4u);
                    if (need_occ_scan) {
                        uint32_t total_occ = 0u, max_nest = 0u;
                        bool over_limit = false;
                        for (size_t oj = 0; oj < raw_clauses_.size(); ++oj) {
                            if (check_timeout_periodic()) return;
                            if (oj == ci) continue;
                            for (const RawLit& ol : raw_clauses_[oj].lits) {
                                if (ol.kind == RawLit::Kind::Eq) {
                                    count_fun_stats(count_fun_stats, ol.lhs, f, 0u, total_occ, max_nest);
                                    count_fun_stats(count_fun_stats, ol.rhs, f, 0u, total_occ, max_nest);
                                } else {
                                    for (const RawTerm& a : ol.args) {
                                        count_fun_stats(count_fun_stats, a, f, 0u, total_occ, max_nest);
                                    }
                                }
                            }
                            if ((max_p_occ > 1u && (total_occ > 16u || max_nest > 1u)) ||
                                (bsz > 4u && total_occ > 48u)) {
                                over_limit = true;
                                break;
                            }
                        }
                        if (over_limit) continue;
                    }

                    // Record elimination & substitute across all other clauses!
                    RawTerm body_copy = body;
                    prob_.funs[f].is_eliminated = true;
                    if (!finfo.is_skolem) {
                        prob_.elim_fun_defs.push_back(FmbElimFunDef{f, build_elim_expr(body_copy, var_to_param)});
                    }
                    raw_clauses_.erase(raw_clauses_.begin() + static_cast<std::ptrdiff_t>(ci));

                    std::vector<RawClause> cleaned;
                    cleaned.reserve(raw_clauses_.size());
                    for (RawClause& oc : raw_clauses_) {
                        if (check_timeout_periodic()) return;
                        bool cl_changed = false;
                        for (RawLit& ol : oc.lits) {
                            if (ol.kind == RawLit::Kind::Eq) {
                                if (raw_term_rewrite_fun(ol.lhs, f, body_copy, var_to_param)) cl_changed = true;
                                if (raw_term_rewrite_fun(ol.rhs, f, body_copy, var_to_param)) cl_changed = true;
                            } else {
                                for (RawTerm& a : ol.args) {
                                    if (raw_term_rewrite_fun(a, f, body_copy, var_to_param)) cl_changed = true;
                                }
                            }
                        }
                        if (cl_changed) {
                            apply_der_raw_clause(oc, timeout_);
                            if (check_timeout_periodic()) return;
                            bool taut = false;
                            for (const RawLit& ol : oc.lits) {
                                if (ol.kind == RawLit::Kind::Eq && ol.positive && raw_term_eq(ol.lhs, ol.rhs)) {
                                    taut = true;
                                    break;
                                }
                            }
                            if (taut) continue;
                            if (oc.lits.empty()) {
                                prob_.trivially_unsat = true;
                                return;
                            }
                        }
                        cleaned.push_back(std::move(oc));
                    }
                    raw_clauses_ = std::move(cleaned);
                    ++elims_done;
                    did_elim = true;
                    progress = true;
                    break;
                }
                if (did_elim) break;
            }
        }
    }

    struct GroundCseKey {
        FunId fun_id = 0;
        std::vector<FunId> args;
        bool operator==(const GroundCseKey& o) const noexcept {
            return fun_id == o.fun_id && args == o.args;
        }
    };
    struct GroundCseKeyHash {
        size_t operator()(const GroundCseKey& k) const noexcept {
            size_t h = std::hash<uint32_t>{}(k.fun_id);
            for (FunId a : k.args) h ^= std::hash<uint32_t>{}(a) + 0x9e3779b9u + (h << 6) + (h >> 2);
            return h;
        }
    };

    void name_ground_subterms() {
        if (check_timeout()) return;
        std::unordered_map<GroundCseKey, FunId, GroundCseKeyHash> cse_map;
        std::vector<RawClause> cse_defs;

        auto rewrite = [&](auto& self, RawTerm& t, bool keep_top) -> void {
            if (check_timeout_periodic()) return;
            if (t.is_var || t.args.empty()) return;
            for (RawTerm& a : t.args) {
                self(self, a, false);
                if (prob_.timed_out) return;
            }
            // Constant-fold ground small-BV theory ops directly into pinned BV constants!
            if (prob_.funs[t.fun_id].is_theory_op && !prob_.funs[t.fun_id].pinned_table.empty()) {
                bool all_pinned = true;
                uint64_t in_idx = 0;
                for (size_t i = 0; i < t.args.size(); ++i) {
                    const RawTerm& a = t.args[i];
                    if (a.is_var || !a.args.empty() || prob_.funs[a.fun_id].pinned_val < 0) {
                        all_pinned = false;
                        break;
                    }
                    const uint32_t card = prob_.sorts[prob_.funs[t.fun_id].arg_sorts[i]].fixed_card;
                    in_idx = in_idx * card + static_cast<uint32_t>(prob_.funs[a.fun_id].pinned_val);
                }
                if (all_pinned && in_idx < prob_.funs[t.fun_id].pinned_table.size()) {
                    const uint32_t rv = prob_.funs[t.fun_id].pinned_table[static_cast<size_t>(in_idx)];
                    const FunId bv_c = get_or_add_bv_const(t.sort, rv);
                    t = RawTerm{false, 0, bv_c, t.sort, {}};
                    return;
                }
            }
            if (keep_top) return;
            // Check if every child is now a 0-ary constant (i.e. `t` is ground!)
            std::vector<FunId> cargs;
            cargs.reserve(t.args.size());
            for (const RawTerm& a : t.args) {
                if (a.is_var || !a.args.empty()) return;
                cargs.push_back(a.fun_id);
            }
            GroundCseKey key{t.fun_id, cargs};
            auto it = cse_map.find(key);
            FunId gid = kInvalidFun;
            if (it != cse_map.end()) {
                gid = it->second;
            } else {
                gid = make_skolem_fun({}, t.sort, /*is_ground_cse=*/true);
                cse_map.emplace(std::move(key), gid);
                RawClause def_cl;
                RawLit eq;
                eq.kind = RawLit::Kind::Eq;
                eq.positive = true;
                eq.eq_sort = t.sort;
                eq.lhs = t;
                eq.rhs = RawTerm{false, 0, gid, t.sort, {}};
                def_cl.lits.push_back(std::move(eq));
                cse_defs.push_back(std::move(def_cl));
            }
            t = RawTerm{false, 0, gid, t.sort, {}};
        };

        for (RawClause& rc : raw_clauses_) {
            if (check_timeout_periodic()) return;
            const bool is_unit_pos_eq =
                (rc.lits.size() == 1 && rc.lits[0].kind == RawLit::Kind::Eq && rc.lits[0].positive);
            for (RawLit& l : rc.lits) {
                if (l.kind == RawLit::Kind::Eq) {
                    const bool lhs_const = !l.lhs.is_var && l.lhs.args.empty();
                    const bool rhs_const = !l.rhs.is_var && l.rhs.args.empty();
                    rewrite(rewrite, l.lhs, is_unit_pos_eq && rhs_const);
                    rewrite(rewrite, l.rhs, is_unit_pos_eq && lhs_const);
                } else {
                    for (RawTerm& a : l.args) rewrite(rewrite, a, false);
                }
                if (prob_.timed_out) return;
            }
        }
        for (RawClause& def_cl : cse_defs) {
            if (check_timeout_periodic()) return;
            raw_clauses_.push_back(std::move(def_cl));
        }
    }

    struct RawTermKey {
        FunId fun_id = 0;
        std::vector<VarId> args;
        bool operator==(const RawTermKey& o) const noexcept {
            return fun_id == o.fun_id && args == o.args;
        }
    };
    struct RawTermKeyHash {
        size_t operator()(const RawTermKey& k) const noexcept {
            size_t h = std::hash<uint32_t>{}(k.fun_id);
            for (VarId a : k.args) h ^= std::hash<uint32_t>{}(a) + 0x9e3779b9u + (h << 6) + (h >> 2);
            return h;
        }
    };

    VarId flatten_subterm(const RawTerm& t,
                          FmbFlatClause& fc,
                          std::unordered_map<RawTermKey, VarId, RawTermKeyHash>& memo) {
        if (t.is_var) return t.var_id;
        std::vector<VarId> flat_args;
        flat_args.reserve(t.args.size());
        for (const RawTerm& a : t.args) {
            flat_args.push_back(flatten_subterm(a, fc, memo));
        }
        RawTermKey key{t.fun_id, flat_args};
        if (auto it = memo.find(key); it != memo.end()) {
            return it->second;
        }
        VarId fresh = static_cast<VarId>(fc.var_sorts.size());
        fc.var_sorts.push_back(t.sort);
        FmbFlatLit def;
        def.kind = FmbFlatLit::Kind::EqFun;
        def.positive = false;
        def.sym = t.fun_id;
        def.lhs = fresh;
        def.args = std::move(flat_args);
        fc.lits.push_back(std::move(def));
        memo[std::move(key)] = fresh;
        return fresh;
    }

    static void lit_vars(const FmbFlatLit& l, std::vector<VarId>& out) {
        out.clear();
        auto add = [&](VarId v) {
            if (std::find(out.begin(), out.end(), v) == out.end()) out.push_back(v);
        };
        if (l.kind == FmbFlatLit::Kind::EqVar) {
            add(l.lhs);
            add(l.rhs);
        } else if (l.kind == FmbFlatLit::Kind::EqFun) {
            add(l.lhs);
            for (VarId a : l.args) add(a);
        } else {
            for (VarId a : l.args) add(a);
        }
    }

    static FmbFlatClause compact_flat_clause(const std::vector<SortId>& orig_var_sorts,
                                             std::vector<FmbFlatLit> lits) {
        FmbFlatClause out;
        std::unordered_map<VarId, VarId> remap;
        auto map_v = [&](VarId v) -> VarId {
            auto it = remap.find(v);
            if (it != remap.end()) return it->second;
            VarId nv = static_cast<VarId>(out.var_sorts.size());
            out.var_sorts.push_back(orig_var_sorts[v]);
            remap[v] = nv;
            return nv;
        };
        for (FmbFlatLit& l : lits) {
            if (l.kind == FmbFlatLit::Kind::EqVar) {
                l.lhs = map_v(l.lhs);
                l.rhs = map_v(l.rhs);
            } else if (l.kind == FmbFlatLit::Kind::EqFun) {
                l.lhs = map_v(l.lhs);
                for (VarId& a : l.args) a = map_v(a);
            } else {
                for (VarId& a : l.args) a = map_v(a);
            }
        }
        out.lits = std::move(lits);
        return out;
    }

    // Improved Vampire-style DefinitionIntroduction:
    //   1. Peel single literal with unique variable(s) and minimal shared vars.
    //   2. Fallback: eliminate variable `v_elim` whose incident literals cover the fewest
    //      total variables (strictly < nv), guaranteeing progress even on dense clauses!
    void split_and_emit_clause(FmbFlatClause fc) {
        constexpr size_t kSplitVarThreshold = 3;
        std::vector<FmbFlatClause> work;
        work.push_back(std::move(fc));

        size_t splits_done = 0;
        constexpr size_t kMaxSplitsPerClause = 96;

        while (!work.empty()) {
            if (check_timeout_periodic()) return;
            FmbFlatClause cur = std::move(work.back());
            work.pop_back();

            if (cur.var_sorts.size() <= kSplitVarThreshold ||
                cur.lits.size() <= 2 ||
                splits_done >= kMaxSplitsPerClause) {
                prob_.clauses.push_back(std::move(cur));
                continue;
            }

            const size_t nv = cur.var_sorts.size();
            const size_t nl = cur.lits.size();
            std::vector<std::vector<VarId>> lvars(nl);
            std::vector<uint32_t> var_occ(nv, 0u);
            for (size_t i = 0; i < nl; ++i) {
                lit_vars(cur.lits[i], lvars[i]);
                for (VarId v : lvars[i]) ++var_occ[v];
            }

            int best_idx = -1;
            size_t best_shared = nv + 1;
            size_t best_unique = 0;
            for (size_t i = 0; i < nl; ++i) {
                size_t uniq = 0;
                size_t shared = 0;
                for (VarId v : lvars[i]) {
                    if (var_occ[v] == 1) ++uniq;
                    else ++shared;
                }
                if (uniq > 0 && shared <= 5) {
                    if (shared < best_shared || (shared == best_shared && uniq > best_unique)) {
                        best_shared = shared;
                        best_unique = uniq;
                        best_idx = static_cast<int>(i);
                    }
                }
            }

            std::vector<uint8_t> in_a(nl, 0);
            if (best_idx >= 0) {
                in_a[best_idx] = 1;
            } else {
                int best_var = -1;
                size_t best_shared_cnt = nv + 1;
                size_t best_a_vars = nv + 1;
                for (VarId v = 0; v < nv; ++v) {
                    if (check_timeout_periodic()) return;
                    if (var_occ[v] == 0 || var_occ[v] == nl) continue;
                    std::vector<uint8_t> va(nv, 0), vb(nv, 0);
                    for (size_t i = 0; i < nl; ++i) {
                        bool has_v = std::find(lvars[i].begin(), lvars[i].end(), v) != lvars[i].end();
                        auto& dst = has_v ? va : vb;
                        for (VarId u : lvars[i]) dst[u] = 1;
                    }
                    size_t ca = 0, cb = 0, sh = 0;
                    for (VarId u = 0; u < nv; ++u) {
                        if (va[u]) ++ca;
                        if (vb[u]) ++cb;
                        if (va[u] && vb[u]) ++sh;
                    }
                    if (ca < nv && cb < nv && sh <= 5) {
                        if (sh < best_shared_cnt || (sh == best_shared_cnt && ca < best_a_vars)) {
                            best_shared_cnt = sh;
                            best_a_vars = ca;
                            best_var = static_cast<int>(v);
                        }
                    }
                }
                if (best_var >= 0) {
                    VarId bv = static_cast<VarId>(best_var);
                    for (size_t i = 0; i < nl; ++i) {
                        if (std::find(lvars[i].begin(), lvars[i].end(), bv) != lvars[i].end()) {
                            in_a[i] = 1;
                        }
                    }
                } else {
                    prob_.clauses.push_back(std::move(cur));
                    continue;
                }
            }

            std::vector<uint8_t> var_in_a(nv, 0), var_in_b(nv, 0);
            for (size_t i = 0; i < nl; ++i) {
                auto& dst = in_a[i] ? var_in_a : var_in_b;
                for (VarId v : lvars[i]) dst[v] = 1;
            }
            std::vector<VarId> shared_vars;
            size_t count_a_vars = 0, count_b_vars = 0;
            for (VarId v = 0; v < nv; ++v) {
                if (var_in_a[v]) ++count_a_vars;
                if (var_in_b[v]) ++count_b_vars;
                if (var_in_a[v] && var_in_b[v]) shared_vars.push_back(v);
            }

            if (shared_vars.size() > 5 || count_a_vars >= nv || count_b_vars >= nv) {
                prob_.clauses.push_back(std::move(cur));
                continue;
            }

            std::vector<SortId> pred_sorts;
            pred_sorts.reserve(shared_vars.size());
            for (VarId v : shared_vars) pred_sorts.push_back(cur.var_sorts[v]);
            PredId def_pred = make_aux_pred(pred_sorts);

            FmbFlatLit pos_def;
            pos_def.kind = FmbFlatLit::Kind::Pred;
            pos_def.positive = true;
            pos_def.sym = def_pred;
            pos_def.args = shared_vars;

            FmbFlatLit neg_def = pos_def;
            neg_def.positive = false;

            std::vector<FmbFlatLit> lits_a, lits_b;
            for (size_t i = 0; i < nl; ++i) {
                if (in_a[i]) lits_a.push_back(std::move(cur.lits[i]));
                else lits_b.push_back(std::move(cur.lits[i]));
            }
            lits_a.push_back(std::move(pos_def));
            lits_b.push_back(std::move(neg_def));

            work.push_back(compact_flat_clause(cur.var_sorts, std::move(lits_b)));
            work.push_back(compact_flat_clause(cur.var_sorts, std::move(lits_a)));
            ++splits_done;
        }
    }

    void flatten_clause(const RawClause& rc) {
        FmbFlatClause fc;
        fc.var_sorts = rc.var_sorts;
        fc.lits.reserve(rc.lits.size() * 2);
        std::unordered_map<RawTermKey, VarId, RawTermKeyHash> memo;

        for (const RawLit& rl : rc.lits) {
            if (check_timeout_periodic()) return;
            if (rl.kind == RawLit::Kind::Pred) {
                // Constant-fold ground small-BV predicates when all args are pinned constants!
                if (prob_.preds[rl.pred_id].is_theory_op && !prob_.preds[rl.pred_id].pinned_table.empty()) {
                    bool all_pinned = true;
                    uint64_t in_idx = 0;
                    for (size_t i = 0; i < rl.args.size(); ++i) {
                        const RawTerm& a = rl.args[i];
                        if (a.is_var || !a.args.empty() || prob_.funs[a.fun_id].pinned_val < 0) {
                            all_pinned = false;
                            break;
                        }
                        const uint32_t card = prob_.sorts[prob_.preds[rl.pred_id].arg_sorts[i]].fixed_card;
                        in_idx = in_idx * card + static_cast<uint32_t>(prob_.funs[a.fun_id].pinned_val);
                    }
                    if (all_pinned && in_idx < prob_.preds[rl.pred_id].pinned_table.size()) {
                        const bool pv = (prob_.preds[rl.pred_id].pinned_table[static_cast<size_t>(in_idx)] != 0);
                        const bool lit_val = rl.positive ? pv : !pv;
                        if (lit_val) return; // Tautology!
                        continue;            // False literal!
                    }
                }
                FmbFlatLit fl;
                fl.kind = FmbFlatLit::Kind::Pred;
                fl.positive = rl.positive;
                fl.sym = rl.pred_id;
                fl.args.reserve(rl.args.size());
                for (const RawTerm& a : rl.args) {
                    fl.args.push_back(flatten_subterm(a, fc, memo));
                }
                fc.lits.push_back(std::move(fl));
            } else {
                if (raw_term_eq(rl.lhs, rl.rhs)) {
                    if (rl.positive) return; // Tautology
                    continue;                // False literal
                }
                // Evaluate direct equalities between two pinned 0-ary theory constants statically.
                if (!rl.lhs.is_var && rl.lhs.args.empty() && !rl.rhs.is_var && rl.rhs.args.empty() &&
                    prob_.funs[rl.lhs.fun_id].pinned_val >= 0 &&
                    prob_.funs[rl.rhs.fun_id].pinned_val >= 0) {
                    const bool eq = (prob_.funs[rl.lhs.fun_id].pinned_val == prob_.funs[rl.rhs.fun_id].pinned_val);
                    const bool lit_val = rl.positive ? eq : !eq;
                    if (lit_val) return;
                    continue;
                }
                if (rl.lhs.is_var && rl.rhs.is_var) {
                    FmbFlatLit fl;
                    fl.kind = FmbFlatLit::Kind::EqVar;
                    fl.positive = rl.positive;
                    fl.sym = rl.eq_sort;
                    fl.lhs = std::min(rl.lhs.var_id, rl.rhs.var_id);
                    fl.rhs = std::max(rl.lhs.var_id, rl.rhs.var_id);
                    fc.lits.push_back(std::move(fl));
                } else if (!rl.lhs.is_var && rl.rhs.is_var) {
                    FmbFlatLit fl;
                    fl.kind = FmbFlatLit::Kind::EqFun;
                    fl.positive = rl.positive;
                    fl.sym = rl.lhs.fun_id;
                    fl.lhs = rl.rhs.var_id;
                    fl.args.reserve(rl.lhs.args.size());
                    for (const RawTerm& a : rl.lhs.args) {
                        fl.args.push_back(flatten_subterm(a, fc, memo));
                    }
                    fc.lits.push_back(std::move(fl));
                } else if (rl.lhs.is_var && !rl.rhs.is_var) {
                    FmbFlatLit fl;
                    fl.kind = FmbFlatLit::Kind::EqFun;
                    fl.positive = rl.positive;
                    fl.sym = rl.rhs.fun_id;
                    fl.lhs = rl.lhs.var_id;
                    fl.args.reserve(rl.rhs.args.size());
                    for (const RawTerm& a : rl.rhs.args) {
                        fl.args.push_back(flatten_subterm(a, fc, memo));
                    }
                    fc.lits.push_back(std::move(fl));
                } else {
                    // Place pinned 0-ary constant on the RHS so it flattens to `c_pin() != v`
                    // (narrowing `v` to a single value during grounding!).
                    const RawTerm* lhs_p = &rl.lhs;
                    const RawTerm* rhs_p = &rl.rhs;
                    const bool lhs_pin = lhs_p->args.empty() && prob_.funs[lhs_p->fun_id].pinned_val >= 0;
                    const bool rhs_pin = rhs_p->args.empty() && prob_.funs[rhs_p->fun_id].pinned_val >= 0;
                    if (lhs_pin && !rhs_pin) std::swap(lhs_p, rhs_p);
                    VarId rhs_v = flatten_subterm(*rhs_p, fc, memo);
                    FmbFlatLit fl;
                    fl.kind = FmbFlatLit::Kind::EqFun;
                    fl.positive = rl.positive;
                    fl.sym = lhs_p->fun_id;
                    fl.lhs = rhs_v;
                    fl.args.reserve(lhs_p->args.size());
                    for (const RawTerm& a : lhs_p->args) {
                        fl.args.push_back(flatten_subterm(a, fc, memo));
                    }
                    fc.lits.push_back(std::move(fl));
                }
            }
        }
        // Deduplicate flat literals and drop tautological clauses (e.g. `L ∨ ¬L` from `(= (= c x) (= x c))`)!
        std::vector<FmbFlatLit> dedup_lits;
        dedup_lits.reserve(fc.lits.size());
        for (const FmbFlatLit& lit : fc.lits) {
            if (check_timeout_periodic()) return;
            bool dup = false;
            for (const FmbFlatLit& ex : dedup_lits) {
                if (ex.kind == lit.kind && ex.sym == lit.sym &&
                    ex.lhs == lit.lhs && ex.rhs == lit.rhs && ex.args == lit.args) {
                    if (ex.positive != lit.positive) return; // Tautology!
                    dup = true;
                    break;
                }
            }
            if (!dup) dedup_lits.push_back(lit);
        }
        fc.lits = std::move(dedup_lits);
        if (fc.lits.empty()) {
            prob_.trivially_unsat = true;
            return;
        }
        split_and_emit_clause(compact_flat_clause(fc.var_sorts, std::move(fc.lits)));
    }

    Theory& th_;
    FmbProblem& prob_;
    TimeoutHandler* timeout_ = nullptr;
    uint64_t timeout_ticks_ = 0;
    std::vector<RawClause> raw_clauses_;
    uint64_t skolem_ctr_ = 0;
    uint64_t aux_pred_ctr_ = 0;
};

} // namespace

FmbProblem build_fmb_problem(Theory& th, std::span<Term* const> assertions,
                             TimeoutHandler* timeout) {
    FmbProblem prob;
    FmbBuilder builder(th, prob, timeout);
    if (!builder.run(assertions) || prob.timed_out) {
        prob.eligible = false;
        if (prob.timed_out) {
            prob.trivially_unsat = false;
        }
    }
    return prob;
}

} // namespace helix::fmb

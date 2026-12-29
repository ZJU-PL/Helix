#include "fo/fo_arith.hpp"

#include "logic/function_symbol.hpp"
#include "logic/smtlib_constants.hpp"
#include "logic/sort.hpp"
#include "logic/term.hpp"
#include "logic/theory.hpp"

#include <algorithm>
#include <array>

namespace helix::fo {

namespace {

constexpr size_t kMaxAffineTerms = 24;
constexpr uint32_t kMaxArithDepth = 24;

inline std::pair<uint8_t, FoTermId> monomial_sort_key(const FoTermArena& arena, FoTermId t) noexcept {
    if (is_var(t)) return {3u, t};
    if (arena.is_ground(t)) return {arena.arity_of(t) == 0 ? 0u : 1u, t};
    return {2u, t};
}

} // namespace

void FoArithContext::AffineExpr::add_term(FoTermId t, const Rational& coeff) {
    if (coeff.is_zero()) return;
    for (auto& kv : terms) {
        if (kv.first == t) {
            kv.second = kv.second.add(coeff);
            return;
        }
    }
    terms.emplace_back(t, coeff);
}

void FoArithContext::AffineExpr::scale(const Rational& factor) {
    if (factor.is_one()) return;
    constant = constant.mul(factor);
    if (factor.is_zero()) {
        terms.clear();
        return;
    }
    for (auto& kv : terms) {
        kv.second = kv.second.mul(factor);
    }
}

void FoArithContext::AffineExpr::add_affine(const AffineExpr& o, const Rational& mult) {
    if (mult.is_zero()) return;
    constant = constant.add(o.constant.mul(mult));
    for (const auto& [m, c] : o.terms) {
        add_term(m, c.mul(mult));
    }
}

bool FoArithContext::is_uf_sym(const FoTermArena& arena, FoSymId sym) noexcept {
    const FoSymInfo& si = arena.sym_info(sym);
    return !si.is_theory && !si.is_dt_builtin && !si.is_aux_def && !si.is_ctor && !si.is_skolem;
}

void FoArithContext::init(Theory& th, FoTermArena& arena, FoTheoryContext& tctx) {
    th_ = &th;
    tctx_ = &tctx;
    int_ops_ = SortOps{};
    real_ops_ = SortOps{};
    real_ops_.is_real = true;
    has_uf_ = false;
    const_to_sym_.clear();
    sym_to_const_.clear();
    refresh(arena, tctx);
}

void FoArithContext::refresh(FoTermArena& arena, FoTheoryContext& tctx) {
    tctx_ = &tctx;
    for (size_t s = 0; s < tctx.sort_to_helix.size(); ++s) {
        Sort* hs = tctx.sort_to_helix[s];
        if (!hs) continue;
        Sort* rs = hs->real_sort();
        if (rs->is_int_sort() && int_ops_.sort_id == kNoSort) {
            int_ops_.sort_id = static_cast<FoSortId>(s);
            int_ops_.helix_sort = rs;
            int_ops_.is_real = false;
        } else if (rs->is_real_sort() && real_ops_.sort_id == kNoSort) {
            real_ops_.sort_id = static_cast<FoSortId>(s);
            real_ops_.helix_sort = rs;
            real_ops_.is_real = true;
        }
    }

    const uint32_t nsyms = arena.num_syms();
    for (FoSymId sid = 0; sid < nsyms; ++sid) {
        const FoSymInfo& si = arena.sym_info(sid);
        if (is_uf_sym(arena, sid) && !si.arg_sorts.empty()) {
            has_uf_ = true;
        }
        if (sid < tctx.sym_to_helix_const.size() && tctx.sym_to_helix_const[sid]) {
            Term* ct = tctx.sym_to_helix_const[sid];
            if (ct->is_constant()) {
                const auto* c = ct->as_const();
                const auto ck = c->const_kind();
                if ((ck == ConstantKind::Numeral || ck == ConstantKind::Decimal ||
                     ck == ConstantKind::RationalVal) &&
                    is_arith_sort(si.ret_sort) && c->rational().is_rational()) {
                    const_to_sym_.emplace(ConstKey{si.ret_sort, c->rational()}, sid);
                    sym_to_const_[sid] = c->rational();
                }
            }
        }
        if (sid < tctx.sym_to_helix_fn.size() && tctx.sym_to_helix_fn[sid]) {
            FunctionSymbol* fn = tctx.sym_to_helix_fn[sid];
            if (!fn->is_intern()) continue;
            const std::string_view nm = fn->name();
            if (!si.is_pred && is_arith_sort(si.ret_sort)) {
                SortOps* ops = ops_for_sort(si.ret_sort);
                if (!ops) continue;
                if (nm == smtlib::PLUS && si.arg_sorts.size() == 2 &&
                    si.arg_sorts[0] == ops->sort_id && si.arg_sorts[1] == ops->sort_id) {
                    ops->plus_sym = sid;
                } else if (nm == smtlib::MINUS && si.arg_sorts.size() == 2 &&
                           si.arg_sorts[0] == ops->sort_id && si.arg_sorts[1] == ops->sort_id) {
                    ops->minus_bin_sym = sid;
                } else if (nm == smtlib::MINUS && si.arg_sorts.size() == 1 &&
                           si.arg_sorts[0] == ops->sort_id) {
                    ops->minus_un_sym = sid;
                } else if (nm == smtlib::MUL && si.arg_sorts.size() == 2 &&
                           si.arg_sorts[0] == ops->sort_id && si.arg_sorts[1] == ops->sort_id) {
                    ops->mul_sym = sid;
                } else if (ops->is_real && nm == smtlib::DIVIDE && si.arg_sorts.size() == 2 &&
                           si.arg_sorts[0] == ops->sort_id && si.arg_sorts[1] == ops->sort_id) {
                    ops->div_sym = sid;
                }
            } else if (si.is_pred && si.arg_sorts.size() == 2 &&
                       si.arg_sorts[0] == si.arg_sorts[1] && is_arith_sort(si.arg_sorts[0])) {
                SortOps* ops = ops_for_sort(si.arg_sorts[0]);
                if (!ops) continue;
                if (nm == smtlib::LT) ops->lt_sym = sid;
                else if (nm == smtlib::LEQ) ops->leq_sym = sid;
                else if (nm == smtlib::GT) ops->gt_sym = sid;
                else if (nm == smtlib::GEQ) ops->geq_sym = sid;
            }
        }
    }
}

FoArithContext::SortOps* FoArithContext::ops_for_sort(FoSortId s) noexcept {
    if (s == kNoSort) return nullptr;
    if (s == int_ops_.sort_id) return &int_ops_;
    if (s == real_ops_.sort_id) return &real_ops_;
    return nullptr;
}

const FoArithContext::SortOps* FoArithContext::ops_for_sort(FoSortId s) const noexcept {
    if (s == kNoSort) return nullptr;
    if (s == int_ops_.sort_id) return &int_ops_;
    if (s == real_ops_.sort_id) return &real_ops_;
    return nullptr;
}

const FoArithContext::SortOps* FoArithContext::ops_for_cmp_sym(FoSymId sym, int& out_kind) const noexcept {
    // out_kind: 0 = <, 1 = <=, 2 = >, 3 = >=
    auto check = [&](const SortOps& ops) -> bool {
        if (ops.sort_id == kNoSort) return false;
        if (sym == ops.lt_sym) { out_kind = 0; return true; }
        if (sym == ops.leq_sym) { out_kind = 1; return true; }
        if (sym == ops.gt_sym) { out_kind = 2; return true; }
        if (sym == ops.geq_sym) { out_kind = 3; return true; }
        return false;
    };
    if (check(int_ops_)) return &int_ops_;
    if (check(real_ops_)) return &real_ops_;
    return nullptr;
}

bool FoArithContext::is_arith_op_sym(FoSymId sym) const noexcept {
    auto match = [&](const SortOps& ops) noexcept {
        if (ops.sort_id == kNoSort) return false;
        return sym == ops.plus_sym || sym == ops.minus_bin_sym ||
               sym == ops.minus_un_sym || sym == ops.mul_sym ||
               (ops.is_real && sym == ops.div_sym);
    };
    return match(int_ops_) || match(real_ops_);
}

bool FoArithContext::get_const_val(FoSymId sym, Rational& out_val) const noexcept {
    auto it = sym_to_const_.find(sym);
    if (it == sym_to_const_.end()) return false;
    out_val = it->second;
    return true;
}

FoSymId FoArithContext::ensure_const_sym(FoTermArena& arena, SortOps& ops, const Rational& val) {
    ConstKey key{ops.sort_id, val};
    if (auto it = const_to_sym_.find(key); it != const_to_sym_.end()) {
        return it->second;
    }
    if (!th_ || !tctx_ || !ops.helix_sort) return kNoSym;
    if (!ops.is_real && !val.is_integral()) return kNoSym;

    Term* hconst = nullptr;
    if (!ops.is_real && !val.is_negative()) {
        hconst = th_->numeral(val.numerator(), ops.helix_sort);
    } else {
        hconst = th_->constant(val, ops.helix_sort);
    }
    if (!hconst) return kNoSym;

    std::string nm = "@th_a_" + std::to_string(const_to_sym_.size());
    FoSymId sid = arena.add_sym(std::move(nm), {}, ops.sort_id,
                                /*is_pred=*/false, /*is_skolem=*/false, /*is_ctor=*/false,
                                /*is_theory=*/true, /*is_dt_builtin=*/false, /*is_aux_def=*/false);
    arena.sym_info_mut(sid).precedence = 1u;

    if (tctx_->sym_to_helix_fn.size() <= sid) {
        tctx_->sym_to_helix_fn.resize(static_cast<size_t>(sid) + 1, nullptr);
        tctx_->sym_to_helix_const.resize(static_cast<size_t>(sid) + 1, nullptr);
    }
    tctx_->sym_to_helix_fn[sid] = nullptr;
    tctx_->sym_to_helix_const[sid] = hconst;

    const_to_sym_.emplace(std::move(key), sid);
    sym_to_const_[sid] = val;
    return sid;
}

FoTermId FoArithContext::mk_const_term(FoTermArena& arena, SortOps& ops, const Rational& val) {
    FoSymId sid = ensure_const_sym(arena, ops, val);
    if (sid == kNoSym) return kNullTerm;
    return arena.mk_const(sid);
}

FoSymId FoArithContext::ensure_bin_op(FoTermArena& arena, SortOps& ops, FoSymId& slot, const char* name) {
    if (slot != kNoSym) return slot;
    if (!th_ || !tctx_ || !ops.helix_sort) return kNoSym;
    std::array<Sort*, 2> ps{ops.helix_sort, ops.helix_sort};
    FunctionSymbol* fn = th_->get_function(name, ps);
    if (!fn) return kNoSym;
    FoSymId sid = arena.add_sym(fn->indexed_name(), {ops.sort_id, ops.sort_id}, ops.sort_id,
                                /*is_pred=*/false, /*is_skolem=*/false, /*is_ctor=*/false,
                                /*is_theory=*/true, /*is_dt_builtin=*/false, /*is_aux_def=*/false);
    arena.sym_info_mut(sid).precedence = 2u;
    if (tctx_->sym_to_helix_fn.size() <= sid) {
        tctx_->sym_to_helix_fn.resize(static_cast<size_t>(sid) + 1, nullptr);
        tctx_->sym_to_helix_const.resize(static_cast<size_t>(sid) + 1, nullptr);
    }
    tctx_->sym_to_helix_fn[sid] = fn;
    tctx_->sym_to_helix_const[sid] = nullptr;
    slot = sid;
    return sid;
}

FoSymId FoArithContext::ensure_unary_minus(FoTermArena& arena, SortOps& ops) {
    if (ops.minus_un_sym != kNoSym) return ops.minus_un_sym;
    if (!th_ || !tctx_ || !ops.helix_sort) return kNoSym;
    std::array<Sort*, 1> ps{ops.helix_sort};
    FunctionSymbol* fn = th_->get_function(smtlib::MINUS, ps);
    if (!fn) return kNoSym;
    FoSymId sid = arena.add_sym(fn->indexed_name(), {ops.sort_id}, ops.sort_id,
                                /*is_pred=*/false, /*is_skolem=*/false, /*is_ctor=*/false,
                                /*is_theory=*/true, /*is_dt_builtin=*/false, /*is_aux_def=*/false);
    arena.sym_info_mut(sid).precedence = 2u;
    if (tctx_->sym_to_helix_fn.size() <= sid) {
        tctx_->sym_to_helix_fn.resize(static_cast<size_t>(sid) + 1, nullptr);
        tctx_->sym_to_helix_const.resize(static_cast<size_t>(sid) + 1, nullptr);
    }
    tctx_->sym_to_helix_fn[sid] = fn;
    tctx_->sym_to_helix_const[sid] = nullptr;
    ops.minus_un_sym = sid;
    return sid;
}

FoSymId FoArithContext::ensure_lt_pred(FoTermArena& arena, SortOps& ops) {
    if (ops.lt_sym != kNoSym) return ops.lt_sym;
    if (!th_ || !tctx_ || !ops.helix_sort) return kNoSym;
    std::array<Sort*, 2> ps{ops.helix_sort, ops.helix_sort};
    FunctionSymbol* fn = th_->get_function(smtlib::LT, ps);
    if (!fn) return kNoSym;
    FoSymId sid = arena.add_sym(fn->indexed_name(), {ops.sort_id, ops.sort_id}, kBoolSortId,
                                /*is_pred=*/true, /*is_skolem=*/false, /*is_ctor=*/false,
                                /*is_theory=*/true, /*is_dt_builtin=*/false, /*is_aux_def=*/false);
    arena.sym_info_mut(sid).precedence = 3u;
    if (tctx_->sym_to_helix_fn.size() <= sid) {
        tctx_->sym_to_helix_fn.resize(static_cast<size_t>(sid) + 1, nullptr);
        tctx_->sym_to_helix_const.resize(static_cast<size_t>(sid) + 1, nullptr);
    }
    tctx_->sym_to_helix_fn[sid] = fn;
    tctx_->sym_to_helix_const[sid] = nullptr;
    ops.lt_sym = sid;
    return sid;
}

bool FoArithContext::extract_affine(FoTermArena& arena, FoTermId t, const SortOps& ops,
                                    const Rational& scale, AffineExpr& out, uint32_t depth) {
    if (depth > kMaxArithDepth || out.terms.size() > kMaxAffineTerms) return false;
    if (scale.is_zero()) return true;
    if (arena.sort_of(t) != ops.sort_id) return false;

    if (is_var(t)) {
        out.add_term(t, scale);
        return out.terms.size() <= kMaxAffineTerms;
    }

    const FoSymId sym = arena.sym_of(t);
    const uint16_t ar = arena.arity_of(t);
    if (ar == 0) {
        Rational cv;
        if (get_const_val(sym, cv)) {
            out.constant = out.constant.add(cv.mul(scale));
            return true;
        }
        out.add_term(t, scale);
        return out.terms.size() <= kMaxAffineTerms;
    }

    const uint32_t off = arena.node(t).args_offset;
    if (sym == ops.plus_sym && ar == 2) {
        FoTermId a = arena.arg_at(off, 0);
        FoTermId b = arena.arg_at(off, 1);
        return extract_affine(arena, a, ops, scale, out, depth + 1) &&
               extract_affine(arena, b, ops, scale, out, depth + 1);
    }
    if (sym == ops.minus_bin_sym && ar == 2) {
        FoTermId a = arena.arg_at(off, 0);
        FoTermId b = arena.arg_at(off, 1);
        return extract_affine(arena, a, ops, scale, out, depth + 1) &&
               extract_affine(arena, b, ops, scale.negate(), out, depth + 1);
    }
    if (sym == ops.minus_un_sym && ar == 1) {
        FoTermId a = arena.arg_at(off, 0);
        return extract_affine(arena, a, ops, scale.negate(), out, depth + 1);
    }
    if (sym == ops.mul_sym && ar == 2) {
        FoTermId a = arena.arg_at(off, 0);
        FoTermId b = arena.arg_at(off, 1);
        Rational ca, cb;
        const bool a_const = !is_var(a) && arena.arity_of(a) == 0 && get_const_val(arena.sym_of(a), ca);
        const bool b_const = !is_var(b) && arena.arity_of(b) == 0 && get_const_val(arena.sym_of(b), cb);
        if (a_const && b_const) {
            out.constant = out.constant.add(ca.mul(cb).mul(scale));
            return true;
        }
        if (a_const) {
            return extract_affine(arena, b, ops, scale.mul(ca), out, depth + 1);
        }
        if (b_const) {
            return extract_affine(arena, a, ops, scale.mul(cb), out, depth + 1);
        }
        // Non-linear multiplication: treat as atomic monomial.
        out.add_term(t, scale);
        return out.terms.size() <= kMaxAffineTerms;
    }
    if (ops.is_real && sym == ops.div_sym && ar == 2) {
        FoTermId a = arena.arg_at(off, 0);
        FoTermId b = arena.arg_at(off, 1);
        Rational cb;
        if (!is_var(b) && arena.arity_of(b) == 0 && get_const_val(arena.sym_of(b), cb) && !cb.is_zero()) {
            return extract_affine(arena, a, ops, scale.div(cb), out, depth + 1);
        }
        // Division by 0 or non-constant: keep opaque!
        out.add_term(t, scale);
        return out.terms.size() <= kMaxAffineTerms;
    }

    // Any other compound term (UF, DT, Int div/mod, etc.) is an atomic monomial.
    out.add_term(t, scale);
    return out.terms.size() <= kMaxAffineTerms;
}

bool FoArithContext::rebuild_affine(FoTermArena& arena, SortOps& ops,
                                    const AffineExpr& aff, FoTermId& out) {
    // Filter zero-coefficient terms and sort deterministically.
    std::vector<std::pair<FoTermId, Rational>> nonzeros;
    nonzeros.reserve(aff.terms.size());
    for (const auto& [m, c] : aff.terms) {
        if (!c.is_zero()) {
            if (!ops.is_real && !c.is_integral()) return false;
            nonzeros.emplace_back(m, c);
        }
    }
    if (!ops.is_real && !aff.constant.is_integral()) return false;

    if (nonzeros.empty()) {
        FoTermId ct = mk_const_term(arena, ops, aff.constant);
        if (ct == kNullTerm) return false;
        out = ct;
        return true;
    }

    std::sort(nonzeros.begin(), nonzeros.end(), [&](const auto& a, const auto& b) {
        auto ka = monomial_sort_key(arena, a.first);
        auto kb = monomial_sort_key(arena, b.first);
        if (ka != kb) return ka < kb;
        return a.second < b.second;
    });

    auto build_scaled = [&](FoTermId m, const Rational& c) -> FoTermId {
        if (c.is_one()) return m;
        if (c.is_mone()) {
            FoSymId um = ensure_unary_minus(arena, ops);
            if (um != kNoSym) {
                return arena.mk_app(um, std::array<FoTermId, 1>{m});
            }
        }
        FoSymId ms = ensure_bin_op(arena, ops, ops.mul_sym, smtlib::MUL);
        FoTermId ct = mk_const_term(arena, ops, c);
        if (ms == kNoSym || ct == kNullTerm) return kNullTerm;
        return arena.mk_app(ms, std::array<FoTermId, 2>{ct, m});
    };

    // Build sum of non-constant monomials right-to-left or left-to-right deterministically.
    FoTermId acc = build_scaled(nonzeros[0].first, nonzeros[0].second);
    if (acc == kNullTerm) return false;
    if (nonzeros.size() > 1) {
        FoSymId ps = ensure_bin_op(arena, ops, ops.plus_sym, smtlib::PLUS);
        if (ps == kNoSym) return false;
        for (size_t i = 1; i < nonzeros.size(); ++i) {
            FoTermId nxt = build_scaled(nonzeros[i].first, nonzeros[i].second);
            if (nxt == kNullTerm) return false;
            acc = arena.mk_app(ps, std::array<FoTermId, 2>{acc, nxt});
        }
    }

    if (!aff.constant.is_zero()) {
        FoSymId ps = ensure_bin_op(arena, ops, ops.plus_sym, smtlib::PLUS);
        FoTermId ct = mk_const_term(arena, ops, aff.constant);
        if (ps == kNoSym || ct == kNullTerm) return false;
        // Canonical order: constant ALWAYS first `(+ c_0 rest)` so `(+ 1 x)` unifies with `(+ 1 a)`!
        acc = arena.mk_app(ps, std::array<FoTermId, 2>{ct, acc});
    }

    out = acc;
    return true;
}

FoTermId FoArithContext::normalize_term(FoTermArena& arena, FoTermId t, uint32_t depth, bool& changed) {
    if (depth > kMaxArithDepth || is_var(t) || t == kNullTerm) return t;
    const uint16_t ar = arena.arity_of(t);
    if (ar == 0) return t;

    const FoSymId sym = arena.sym_of(t);
    const uint32_t off = arena.node(t).args_offset;

    // 1. Bottom-up normalize all arguments first (reallocation-safe!).
    std::array<FoTermId, 8> small_args;
    std::vector<FoTermId> big_args;
    FoTermId* dst = nullptr;
    if (ar <= small_args.size()) {
        dst = small_args.data();
    } else {
        big_args.resize(ar);
        dst = big_args.data();
    }
    bool arg_changed = false;
    for (uint16_t i = 0; i < ar; ++i) {
        FoTermId a = arena.arg_at(off, i);
        FoTermId na = normalize_term(arena, a, depth + 1, arg_changed);
        dst[i] = na;
    }
    if (arg_changed) {
        changed = true;
        t = arena.mk_app(sym, std::span<const FoTermId>(dst, ar));
    }

    // 2. If `t` is rooted at a linear arithmetic op, flatten to canonical affine form!
    if (!is_arith_op_sym(sym)) return t;
    SortOps* ops = ops_for_sort(arena.sort_of(t));
    if (!ops) return t;

    AffineExpr aff;
    aff.sort_id = ops->sort_id;
    aff.is_real = ops->is_real;
    if (!extract_affine(arena, t, *ops, Rational::one(), aff, 0)) {
        return t;
    }
    FoTermId rebuilt = kNullTerm;
    if (rebuild_affine(arena, *ops, aff, rebuilt) && rebuilt != t) {
        changed = true;
        return rebuilt;
    }
    return t;
}

int FoArithContext::simplify_lit(FoTermArena& arena, FoLit& lit) {
    bool term_changed = false;
    lit.lhs = normalize_term(arena, lit.lhs, 0, term_changed);
    if (lit.is_eq) {
        lit.rhs = normalize_term(arena, lit.rhs, 0, term_changed);
    }

    // Case 1: Arithmetic Equality / Disequality (`lhs = rhs` or `lhs != rhs`)
    if (lit.is_eq) {
        FoSortId sid = arena.sort_of(lit.lhs);
        SortOps* ops = ops_for_sort(sid);
        if (!ops) return term_changed ? 1 : 0;

        if (lit.lhs == lit.rhs) {
            return lit.positive ? 2 : 3;
        }

        // Fast path: two distinct numeric constants
        Rational cl, cr;
        if (!is_var(lit.lhs) && !is_var(lit.rhs) &&
            arena.arity_of(lit.lhs) == 0 && arena.arity_of(lit.rhs) == 0 &&
            get_const_val(arena.sym_of(lit.lhs), cl) &&
            get_const_val(arena.sym_of(lit.rhs), cr)) {
            const bool eq_val = (cl == cr);
            const bool holds = lit.positive ? eq_val : !eq_val;
            return holds ? 2 : 3;
        }

        // Fast skip if neither side is an arithmetic op or numeric constant
        const bool l_interesting =
            !is_var(lit.lhs) && (is_arith_op_sym(arena.sym_of(lit.lhs)) ||
                                 (arena.arity_of(lit.lhs) == 0 && sym_to_const_.count(arena.sym_of(lit.lhs))));
        const bool r_interesting =
            !is_var(lit.rhs) && (is_arith_op_sym(arena.sym_of(lit.rhs)) ||
                                 (arena.arity_of(lit.rhs) == 0 && sym_to_const_.count(arena.sym_of(lit.rhs))));
        if (!l_interesting && !r_interesting) {
            return term_changed ? 1 : 0;
        }

        // Compute `D = lhs - rhs` (so `lhs = rhs  <=>  D = 0`).
        AffineExpr diff;
        diff.sort_id = ops->sort_id;
        diff.is_real = ops->is_real;
        if (!extract_affine(arena, lit.lhs, *ops, Rational::one(), diff, 0) ||
            !extract_affine(arena, lit.rhs, *ops, Rational::mone(), diff, 0)) {
            return term_changed ? 1 : 0;
        }

        // Drop cancelled (zero-coeff) monomials.
        diff.terms.erase(
            std::remove_if(diff.terms.begin(), diff.terms.end(),
                           [](const auto& kv) { return kv.second.is_zero(); }),
            diff.terms.end());

        // All non-constant monomials cancelled!
        if (diff.terms.empty()) {
            const bool eq_true = diff.constant.is_zero();
            const bool holds = lit.positive ? eq_true : !eq_true;
            return holds ? 2 : 3;
        }

        // GCD normalization / Int divisibility check:
        Rational g = diff.terms[0].second.abs();
        for (size_t i = 1; i < diff.terms.size(); ++i) {
            g = g.gcd(diff.terms[i].second.abs());
        }
        if (!ops->is_real) {
            // Over Int: `g * K + c_0 = 0` has NO integer solution if `g` does not divide `c_0`!
            if (g > Rational::one()) {
                Rational q = diff.constant.div(g);
                if (!q.is_integral()) {
                    // `lhs = rhs` is identically FALSE over Int!
                    return lit.positive ? 3 : 2;
                }
                diff.constant = q;
                for (auto& kv : diff.terms) kv.second = kv.second.div(g);
            }
        } else {
            // Over Real: include constant in rational GCD to clear denominators cleanly.
            Rational gall = diff.constant.is_zero() ? g : g.gcd(diff.constant.abs());
            if (!gall.is_zero() && !gall.is_one()) {
                diff.scale(gall.inverse());
            }
        }

        // Split `D = 0` into `pos_side = neg_side` with positive coefficients on both sides!
        AffineExpr pos_side, neg_side;
        pos_side.sort_id = neg_side.sort_id = ops->sort_id;
        pos_side.is_real = neg_side.is_real = ops->is_real;
        for (const auto& [m, c] : diff.terms) {
            if (!c.is_negative()) {
                pos_side.terms.emplace_back(m, c);
            } else {
                neg_side.terms.emplace_back(m, c.negate());
            }
        }
        if (!pos_side.terms.empty() && !neg_side.terms.empty()) {
            if (diff.constant.is_negative()) {
                neg_side.constant = diff.constant.negate();
            } else {
                pos_side.constant = diff.constant;
            }
        } else if (!pos_side.terms.empty()) {
            neg_side.constant = diff.constant.negate();
        } else {
            // Only negative monomials: flip whole equation so LHS has positive coeffs.
            pos_side.terms = std::move(neg_side.terms);
            neg_side.terms.clear();
            neg_side.constant = diff.constant;
        }

        FoTermId nl = kNullTerm, nr = kNullTerm;
        if (rebuild_affine(arena, *ops, pos_side, nl) &&
            rebuild_affine(arena, *ops, neg_side, nr)) {
            FoLit cand = lit;
            cand.lhs = nl;
            cand.rhs = nr;
            orient_lit(arena, cand);
            FoLit orig_o = lit;
            orient_lit(arena, orig_o);
            if (cand != orig_o) {
                lit = cand;
                return 1;
            }
        }
        return term_changed ? 1 : 0;
    }

    // Case 2: Arithmetic Order Comparison Predicate (`<`, `<=`, `>`, `>=`)
    const FoSymId psym = arena.sym_of(lit.lhs);
    int cmp_kind = -1;
    const SortOps* cops = ops_for_cmp_sym(psym, cmp_kind);
    if (!cops || arena.arity_of(lit.lhs) != 2) {
        return term_changed ? 1 : 0;
    }
    SortOps* ops = ops_for_sort(cops->sort_id);
    if (!ops) return term_changed ? 1 : 0;

    const uint32_t off = arena.node(lit.lhs).args_offset;
    FoTermId a = arena.arg_at(off, 0);
    FoTermId b = arena.arg_at(off, 1);

    // Map all four comparison ops into strict `<` with effective polarity:
    //   a < b   =>  +(a < b)       a > b   =>  +(b < a)
    //   a <= b  =>  -(b < a)       a >= b  =>  -(a < b)
    FoTermId lt_a = a, lt_b = b;
    bool eff_pos = lit.positive;
    if (cmp_kind == 1) { // <=
        std::swap(lt_a, lt_b);
        eff_pos = !eff_pos;
    } else if (cmp_kind == 2) { // >
        std::swap(lt_a, lt_b);
    } else if (cmp_kind == 3) { // >=
        eff_pos = !eff_pos;
    }

    if (lt_a == lt_b) {
        // `t < t` is FALSE, `¬(t < t)` is TRUE!
        return eff_pos ? 3 : 2;
    }

    // Compute `D = lt_a - lt_b` so `(lt_a < lt_b)  <=>  (D < 0)`.
    AffineExpr diff;
    diff.sort_id = ops->sort_id;
    diff.is_real = ops->is_real;
    if (!extract_affine(arena, lt_a, *ops, Rational::one(), diff, 0) ||
        !extract_affine(arena, lt_b, *ops, Rational::mone(), diff, 0)) {
        return term_changed ? 1 : 0;
    }

    diff.terms.erase(
        std::remove_if(diff.terms.begin(), diff.terms.end(),
                       [](const auto& kv) { return kv.second.is_zero(); }),
        diff.terms.end());

    // All non-constant monomials cancelled!
    if (diff.terms.empty()) {
        const bool lt_true = diff.constant.is_negative();
        const bool holds = eff_pos ? lt_true : !lt_true;
        return holds ? 2 : 3;
    }

    // Strictly positive scaling / Int GCD floor reduction:
    //   Over Int: `g * K + c_0 < 0  <=>  K + floor(c_0 / g) < 0` (exact equivalence for both polarities!).
    //   Over Real: divide by strictly positive `g > 0` to clear denominators.
    Rational g = diff.terms[0].second.abs();
    for (size_t i = 1; i < diff.terms.size(); ++i) {
        g = g.gcd(diff.terms[i].second.abs());
    }
    if (!ops->is_real) {
        if (g > Rational::one()) {
            diff.constant = diff.constant.div(g).floor();
            for (auto& kv : diff.terms) kv.second = kv.second.div(g);
        }
    } else {
        Rational gall = diff.constant.is_zero() ? g : g.gcd(diff.constant.abs());
        if (!gall.is_zero() && !gall.is_one()) {
            diff.scale(gall.inverse());
        }
    }

    // Split `D = c_0 + P - N < 0` into `lhs' < rhs'` preserving `<` direction!
    AffineExpr lhs_aff, rhs_aff;
    lhs_aff.sort_id = rhs_aff.sort_id = ops->sort_id;
    lhs_aff.is_real = rhs_aff.is_real = ops->is_real;
    for (const auto& [m, c] : diff.terms) {
        if (!c.is_negative()) {
            lhs_aff.terms.emplace_back(m, c);
        } else {
            rhs_aff.terms.emplace_back(m, c.negate());
        }
    }
    if (!lhs_aff.terms.empty() && !rhs_aff.terms.empty()) {
        if (diff.constant.is_negative()) {
            rhs_aff.constant = diff.constant.negate();
        } else {
            lhs_aff.constant = diff.constant;
        }
    } else if (!lhs_aff.terms.empty()) {
        rhs_aff.constant = diff.constant.negate();
    } else {
        lhs_aff.constant = diff.constant;
    }

    FoSymId lt_sym = ensure_lt_pred(arena, *ops);
    FoTermId nl = kNullTerm, nr = kNullTerm;
    if (lt_sym != kNoSym &&
        rebuild_affine(arena, *ops, lhs_aff, nl) &&
        rebuild_affine(arena, *ops, rhs_aff, nr)) {
        FoTermId new_atom = arena.mk_app(lt_sym, std::array<FoTermId, 2>{nl, nr});
        if (new_atom != lit.lhs || eff_pos != lit.positive) {
            lit.lhs = new_atom;
            lit.positive = eff_pos;
            return 1;
        }
    }
    return term_changed ? 1 : 0;
}

ArithSimpResult FoArithContext::simplify_clause_arith(FoTermArena& arena,
                                                      std::vector<FoLit>& lits,
                                                      uint64_t* out_steps) {
    if (!has_arith() || lits.empty()) return ArithSimpResult::Unchanged;

    bool any_mod = false;
    std::vector<FoLit> kept;
    kept.reserve(lits.size());

    for (FoLit l : lits) {
        int rc = simplify_lit(arena, l);
        if (rc == 2) {
            if (out_steps) ++(*out_steps);
            return ArithSimpResult::Tautology;
        }
        if (rc == 3) {
            any_mod = true;
            if (out_steps) ++(*out_steps);
            continue; // Literal is FALSE -> drop it!
        }
        if (rc == 1) {
            any_mod = true;
            if (out_steps) ++(*out_steps);
        }
        kept.push_back(l);
    }

    if (!any_mod) return ArithSimpResult::Unchanged;
    lits = std::move(kept);
    return ArithSimpResult::Modified;
}

void FoArithContext::check_var_usage_in_term(const FoTermArena& arena, FoTermId v, FoTermId t,
                                             bool inside_uf,
                                             bool& seen_in_uf, bool& seen_outside_uf) noexcept {
    if (t == v) {
        if (inside_uf) seen_in_uf = true;
        else seen_outside_uf = true;
        return;
    }
    if (is_var(t) || arena.is_ground(t)) return;
    const FoSymId sym = arena.sym_of(t);
    const bool child_uf = inside_uf || is_uf_sym(arena, sym);
    const uint32_t off = arena.node(t).args_offset;
    const uint16_t ar = arena.arity_of(t);
    for (uint16_t i = 0; i < ar; ++i) {
        check_var_usage_in_term(arena, v, arena.arg_at(off, i), child_uf, seen_in_uf, seen_outside_uf);
        if (seen_outside_uf) return;
    }
}

bool FoArithContext::is_shielded_abstraction_lit(const FoTermArena& arena,
                                                 const std::vector<FoLit>& lits,
                                                 size_t lit_idx) const noexcept {
    if (!has_uf_and_arith() || lits.size() < 2 || lit_idx >= lits.size()) return false;
    const FoLit& l = lits[lit_idx];
    if (!l.is_eq || l.positive) return false;

    FoTermId v = kNullTerm;
    FoTermId t = kNullTerm;
    if (is_var(l.lhs) && !is_var(l.rhs)) {
        v = l.lhs;
        t = l.rhs;
    } else if (is_var(l.rhs) && !is_var(l.lhs)) {
        v = l.rhs;
        t = l.lhs;
    } else {
        return false;
    }

    if (!is_arith_sort(var_sort(v))) return false;
    if (arena.is_ground(t) || !is_arith_op_sym(arena.sym_of(t))) return false;
    if (arena.occurs_var(v, t)) return false;

    bool seen_in_uf = false;
    bool seen_outside_uf = false;
    for (size_t j = 0; j < lits.size(); ++j) {
        if (j == lit_idx) continue;
        const FoLit& ol = lits[j];
        if (ol.is_eq) {
            check_var_usage_in_term(arena, v, ol.lhs, /*inside_uf=*/false, seen_in_uf, seen_outside_uf);
            if (seen_outside_uf) return false;
            check_var_usage_in_term(arena, v, ol.rhs, /*inside_uf=*/false, seen_in_uf, seen_outside_uf);
            if (seen_outside_uf) return false;
        } else {
            const FoSymId psym = arena.sym_of(ol.lhs);
            const bool pred_uf = is_uf_sym(arena, psym);
            const uint32_t off = arena.node(ol.lhs).args_offset;
            const uint16_t ar = arena.arity_of(ol.lhs);
            for (uint16_t i = 0; i < ar; ++i) {
                check_var_usage_in_term(arena, v, arena.arg_at(off, i), pred_uf, seen_in_uf, seen_outside_uf);
                if (seen_outside_uf) return false;
            }
        }
    }
    return seen_in_uf && !seen_outside_uf;
}

ArithSimpResult FoArithContext::apply_gve(FoTermArena& arena,
                                          std::vector<FoLit>& lits,
                                          bool shield_abstraction,
                                          uint64_t* out_elims) {
    if (!has_arith() || lits.empty()) return ArithSimpResult::Unchanged;

    bool any_eliminated = false;
    for (uint32_t iter = 0; iter < 16 && !lits.empty(); ++iter) {
        bool did_one = false;
        for (size_t li = 0; li < lits.size(); ++li) {
            const FoLit& l = lits[li];
            if (!l.is_eq || l.positive) continue;
            FoSortId sid = arena.sort_of(l.lhs);
            SortOps* ops = ops_for_sort(sid);
            if (!ops) continue;

            // Respect shielded subterm-abstraction constraints `v != t_arith`!
            if (shield_abstraction && is_shielded_abstraction_lit(arena, lits, li)) {
                continue;
            }

            // Skip plain bare `X != t` DER cases (handled by DER without arithmetic overhead)
            // unless `lhs` or `rhs` actually involves arithmetic ops so GVE handles `X + t != s`,
            // `-X + t != s`, `c*X + t != s`, etc.
            const bool has_arith_op =
                (!is_var(l.lhs) && is_arith_op_sym(arena.sym_of(l.lhs))) ||
                (!is_var(l.rhs) && is_arith_op_sym(arena.sym_of(l.rhs)));
            if (!has_arith_op) continue;

            AffineExpr diff;
            diff.sort_id = ops->sort_id;
            diff.is_real = ops->is_real;
            if (!extract_affine(arena, l.lhs, *ops, Rational::one(), diff, 0) ||
                !extract_affine(arena, l.rhs, *ops, Rational::mone(), diff, 0)) {
                continue;
            }
            diff.terms.erase(
                std::remove_if(diff.terms.begin(), diff.terms.end(),
                               [](const auto& kv) { return kv.second.is_zero(); }),
                diff.terms.end());

            if (diff.terms.empty()) {
                // `c_0 != 0`: if `c_0 == 0` drop literal; else tautology!
                if (diff.constant.is_zero()) {
                    lits.erase(lits.begin() + static_cast<std::ptrdiff_t>(li));
                    any_eliminated = true;
                    did_one = true;
                    break;
                }
                return ArithSimpResult::Tautology;
            }

            // Over Int: first reduce by exact GCD across all coefficients if divisible!
            if (!ops->is_real) {
                Rational g = diff.terms[0].second.abs();
                for (size_t i = 1; i < diff.terms.size(); ++i) {
                    g = g.gcd(diff.terms[i].second.abs());
                }
                if (g > Rational::one()) {
                    Rational q = diff.constant.div(g);
                    if (!q.is_integral()) {
                        // `g*K + c_0 != 0` is ALWAYS TRUE over Int -> clause tautology!
                        return ArithSimpResult::Tautology;
                    }
                    diff.constant = q;
                    for (auto& kv : diff.terms) kv.second = kv.second.div(g);
                }
            }

            // Pick the best eliminable FO variable `X` in `diff.terms`:
            //   - Strict sort match (`var_sort(X) == ops->sort_id`)
            //   - Strict Int unit-coefficient rule (`|c_X| == 1` over Int, ANY nonzero over Real!)
            //   - Strict occurs-check (`X` does NOT occur in any other monomial of `diff`!)
            //   - Prefer variable occurring least in the rest of `lits` (minimizes clause weight!).
            size_t best_k = diff.terms.size();
            uint32_t best_occ = UINT32_MAX;
            for (size_t k = 0; k < diff.terms.size(); ++k) {
                FoTermId v = diff.terms[k].first;
                const Rational& cv = diff.terms[k].second;
                if (!is_var(v) || var_sort(v) != ops->sort_id) continue;
                if (cv.is_zero()) continue;
                if (!ops->is_real && !cv.is_one() && !cv.is_mone()) continue;

                // Strict occurs-check against all OTHER monomials in `diff`!
                bool occurs_other = false;
                for (size_t j = 0; j < diff.terms.size(); ++j) {
                    if (j == k) continue;
                    if (arena.occurs_var(v, diff.terms[j].first)) {
                        occurs_other = true;
                        break;
                    }
                }
                if (occurs_other) continue;

                // Count occurrences in the rest of the clause.
                uint32_t occ = 0;
                for (size_t j = 0; j < lits.size(); ++j) {
                    if (j == li) continue;
                    if (arena.occurs_var(v, lits[j].lhs) ||
                        (lits[j].is_eq && arena.occurs_var(v, lits[j].rhs))) {
                        ++occ;
                    }
                }
                if (best_k == diff.terms.size() || occ < best_occ ||
                    (occ == best_occ && v < diff.terms[best_k].first)) {
                    best_k = k;
                    best_occ = occ;
                }
            }
            if (best_k == diff.terms.size()) continue;

            // Solve `c_X * X + R = 0`  ==>  `X := -R / c_X`!
            const FoTermId elim_var = diff.terms[best_k].first;
            const Rational c_x = diff.terms[best_k].second;
            const Rational neg_inv = c_x.negate().inverse();

            AffineExpr repl_aff;
            repl_aff.sort_id = ops->sort_id;
            repl_aff.is_real = ops->is_real;
            repl_aff.constant = diff.constant.mul(neg_inv);
            for (size_t j = 0; j < diff.terms.size(); ++j) {
                if (j == best_k) continue;
                repl_aff.terms.emplace_back(diff.terms[j].first, diff.terms[j].second.mul(neg_inv));
            }
            if (repl_aff.terms.size() > 12) continue;

            FoTermId repl_term = kNullTerm;
            if (!rebuild_affine(arena, *ops, repl_aff, repl_term)) continue;

            // Final defensive occurs-check & sort check on rebuilt term!
            if (arena.sort_of(repl_term) != var_sort(elim_var)) continue;
            if (arena.occurs_var(elim_var, repl_term)) continue;

            // Guard against severe clause weight blowup
            if (best_occ > 6 && arena.weight_of(repl_term) > 12u) continue;

            FoSubst sub;
            sub.bind(elim_var, repl_term);
            lits.erase(lits.begin() + static_cast<std::ptrdiff_t>(li));
            for (FoLit& ol : lits) {
                ol.lhs = fo_apply_match_subst(arena, ol.lhs, sub);
                if (ol.is_eq) {
                    ol.rhs = fo_apply_match_subst(arena, ol.rhs, sub);
                }
            }

            any_eliminated = true;
            did_one = true;
            if (out_elims) ++(*out_elims);

            // Re-simplify arithmetic after substituting `X := repl_term`!
            ArithSimpResult sr = simplify_clause_arith(arena, lits);
            if (sr == ArithSimpResult::Tautology) {
                return ArithSimpResult::Tautology;
            }
            break;
        }
        if (!did_one) break;
    }

    return any_eliminated ? ArithSimpResult::Modified : ArithSimpResult::Unchanged;
}

ArithSimpResult FoArithContext::apply_ine(FoTermArena& arena,
                                          std::vector<FoLit>& lits,
                                          uint32_t max_pairs,
                                          uint64_t* out_elims) {
    if (!has_arith() || lits.empty()) return ArithSimpResult::Unchanged;

    struct BoundRec {
        bool strict = true; // true: `<`, false: `<=`
        AffineExpr expr;    // bound expression `s` (for lower `s < X`/`s <= X`) or `t` (for upper `X < t`/`X <= t`)
    };

    bool any_eliminated = false;
    std::vector<FoTermId> cand_vars;

    for (uint32_t iter = 0; iter < 16 && !lits.empty(); ++iter) {
        // Gather distinct arithmetic-sort FO variables appearing in `lits`.
        cand_vars.clear();
        for (const FoLit& l : lits) {
            arena.collect_vars(l.lhs, cand_vars);
            if (l.is_eq) arena.collect_vars(l.rhs, cand_vars);
        }

        bool found_best = false;
        FoTermId best_var = kNullTerm;
        SortOps* best_ops = nullptr;
        uint32_t best_pairs = UINT32_MAX;
        size_t best_dropped_lits = 0;
        std::vector<uint8_t> best_in_var;
        std::vector<BoundRec> best_lower;
        std::vector<BoundRec> best_upper;

        for (FoTermId v : cand_vars) {
            if (!is_var(v)) continue;
            SortOps* ops = ops_for_sort(var_sort(v));
            if (!ops) continue;

            bool ok = true;
            std::vector<uint8_t> in_var(lits.size(), 0);
            std::vector<BoundRec> lower;
            std::vector<BoundRec> upper;
            size_t dropped_count = 0;

            for (size_t i = 0; i < lits.size(); ++i) {
                const FoLit& l = lits[i];
                const bool occ = arena.occurs_var(v, l.lhs) ||
                                 (l.is_eq && arena.occurs_var(v, l.rhs));
                if (!occ) continue;

                // Variable must occur ONLY in linear order comparison literals `<`/`<=`/`>`/`>=`
                // of matching sort — NEVER in equalities, disequalities, or UF predicates!
                if (l.is_eq) { ok = false; break; }
                int cmp_kind = -1;
                const SortOps* cops = ops_for_cmp_sym(arena.sym_of(l.lhs), cmp_kind);
                if (cops != ops || arena.arity_of(l.lhs) != 2) { ok = false; break; }

                const uint32_t off = arena.node(l.lhs).args_offset;
                FoTermId lt_a = arena.arg_at(off, 0);
                FoTermId lt_b = arena.arg_at(off, 1);
                bool eff_pos = l.positive;
                if (cmp_kind == 1) { std::swap(lt_a, lt_b); eff_pos = !eff_pos; }      // <=
                else if (cmp_kind == 2) { std::swap(lt_a, lt_b); }                     // >
                else if (cmp_kind == 3) { eff_pos = !eff_pos; }                        // >=

                AffineExpr diff;
                diff.sort_id = ops->sort_id;
                diff.is_real = ops->is_real;
                if (!extract_affine(arena, lt_a, *ops, Rational::one(), diff, 0) ||
                    !extract_affine(arena, lt_b, *ops, Rational::mone(), diff, 0)) {
                    ok = false;
                    break;
                }
                diff.terms.erase(
                    std::remove_if(diff.terms.begin(), diff.terms.end(),
                                   [](const auto& kv) { return kv.second.is_zero(); }),
                    diff.terms.end());

                if (diff.terms.empty()) {
                    // Variable cancelled out syntactically; let simplify_clause_arith handle it.
                    ok = false;
                    break;
                }

                // Exact Int GCD floor reduction (`g * K + c_0 < 0  <=>  K + floor(c_0 / g) < 0`)
                // so e.g. `2*X < 2*a` reduces to `X < a` (`|c_X| == 1`).
                if (!ops->is_real) {
                    Rational g = diff.terms[0].second.abs();
                    for (size_t k = 1; k < diff.terms.size(); ++k) {
                        g = g.gcd(diff.terms[k].second.abs());
                    }
                    if (g > Rational::one()) {
                        diff.constant = diff.constant.div(g).floor();
                        for (auto& kv : diff.terms) kv.second = kv.second.div(g);
                    }
                }

                // Find `v` as a top-level linear monomial and verify strict occurs-check
                // against ALL other monomials in `diff`!
                size_t v_pos = diff.terms.size();
                for (size_t k = 0; k < diff.terms.size(); ++k) {
                    if (diff.terms[k].first == v) {
                        v_pos = k;
                    } else if (arena.occurs_var(v, diff.terms[k].first)) {
                        ok = false;
                        break;
                    }
                }
                if (!ok || v_pos == diff.terms.size()) { ok = false; break; }

                const Rational c_v = diff.terms[v_pos].second;
                if (c_v.is_zero()) { ok = false; break; }
                // Strict Int unit-coefficient requirement: `|c_v| == 1` over Int; any nonzero over Real!
                if (!ops->is_real && !c_v.is_one() && !c_v.is_mone()) { ok = false; break; }

                // Isolate `X` relative to `b = -R / c_v`:
                //   eff_pos && c_v > 0:  X <  b   (strict upper bound)
                //   eff_pos && c_v < 0:  b <  X   (strict lower bound)
                //  !eff_pos && c_v > 0:  b <= X   (non-strict lower bound)
                //  !eff_pos && c_v < 0:  X <= b   (non-strict upper bound)
                const Rational neg_inv = c_v.negate().inverse();
                AffineExpr bound;
                bound.sort_id = ops->sort_id;
                bound.is_real = ops->is_real;
                bound.constant = diff.constant.mul(neg_inv);
                bound.terms.reserve(diff.terms.size() - 1);
                for (size_t k = 0; k < diff.terms.size(); ++k) {
                    if (k == v_pos) continue;
                    bound.terms.emplace_back(diff.terms[k].first, diff.terms[k].second.mul(neg_inv));
                }

                const bool is_upper = (eff_pos == !c_v.is_negative());
                const bool is_strict = eff_pos;
                if (is_upper) {
                    upper.push_back(BoundRec{is_strict, std::move(bound)});
                } else {
                    lower.push_back(BoundRec{is_strict, std::move(bound)});
                }
                in_var[i] = 1;
                ++dropped_count;
            }

            if (!ok || dropped_count == 0) continue;

            const uint64_t pairs64 = static_cast<uint64_t>(lower.size()) * static_cast<uint64_t>(upper.size());
            if (pairs64 > max_pairs) continue;
            const uint32_t pairs = static_cast<uint32_t>(pairs64);

            // Prevent clause length blowup.
            const size_t new_len = (lits.size() - dropped_count) + pairs;
            if (new_len > std::max<size_t>(lits.size() + 2, 12)) continue;

            // Prefer single-sided drops (pairs == 0), then smallest pair count, then more dropped lits.
            if (!found_best ||
                pairs < best_pairs ||
                (pairs == best_pairs && dropped_count > best_dropped_lits) ||
                (pairs == best_pairs && dropped_count == best_dropped_lits && v < best_var)) {
                found_best = true;
                best_var = v;
                best_ops = ops;
                best_pairs = pairs;
                best_dropped_lits = dropped_count;
                best_in_var = std::move(in_var);
                best_lower = std::move(lower);
                best_upper = std::move(upper);
            }
        }

        if (!found_best || !best_ops) break;

        // Build replacement clause for eliminating `best_var`!
        std::vector<FoLit> next_lits;
        next_lits.reserve((lits.size() - best_dropped_lits) + best_pairs);
        for (size_t i = 0; i < lits.size(); ++i) {
            if (!best_in_var[i]) next_lits.push_back(lits[i]);
        }

        bool rebuild_ok = true;
        bool became_taut = false;
        FoSymId lt_sym = (best_pairs > 0) ? ensure_lt_pred(arena, *best_ops) : kNoSym;
        if (best_pairs > 0 && lt_sym == kNoSym) rebuild_ok = false;

        // Exact pairwise Fourier-Motzkin elimination over universal clause `∀X. (L(X) ∨ U(X) ∨ C)`:
        //   1. `s < X  ∨ X < t`:   Real & Int -> `s < t`        (eff_pos = true,  D = s - t < 0)
        //   2. `s <= X ∨ X < t`:   Real & Int -> `s <= t`       (eff_pos = false, D = t - s < 0)
        //   3. `s < X  ∨ X <= t`:  Real & Int -> `s <= t`       (eff_pos = false, D = t - s < 0)
        //   4. `s <= X ∨ X <= t`:  Real -> `s <= t`             (eff_pos = false, D = t - s < 0)
        //                          Int  -> `s <= t + 1`         (eff_pos = false, D = (t + 1) - s < 0)
        for (const BoundRec& lb : best_lower) {
            if (!rebuild_ok || became_taut) break;
            for (const BoundRec& ub : best_upper) {
                AffineExpr diff;
                diff.sort_id = best_ops->sort_id;
                diff.is_real = best_ops->is_real;
                bool eff_pos = false;

                if (lb.strict && ub.strict) {
                    // `s < t`  <=>  `+(s - t < 0)` (both Real and Int!)
                    eff_pos = true;
                    diff.add_affine(lb.expr, Rational::one());
                    diff.add_affine(ub.expr, Rational::mone());
                } else {
                    // `s <= t`  <=>  `¬(t - s < 0)` (Real, or Int when at least one bound is strict)
                    // `s <= t + 1` <=> `¬((t + 1) - s < 0)` (Int when BOTH bounds are non-strict!)
                    eff_pos = false;
                    diff.add_affine(ub.expr, Rational::one());
                    diff.add_affine(lb.expr, Rational::mone());
                    if (!best_ops->is_real && !lb.strict && !ub.strict) {
                        diff.constant = diff.constant.add(Rational::one());
                    }
                }

                diff.terms.erase(
                    std::remove_if(diff.terms.begin(), diff.terms.end(),
                                   [](const auto& kv) { return kv.second.is_zero(); }),
                    diff.terms.end());

                if (diff.terms.size() > kMaxAffineTerms) {
                    rebuild_ok = false;
                    break;
                }

                // Pure constant comparison after cancellation!
                if (diff.terms.empty()) {
                    const bool lt_true = diff.constant.is_negative();
                    const bool holds = eff_pos ? lt_true : !lt_true;
                    if (holds) {
                        became_taut = true;
                        break;
                    }
                    // Literal is identically FALSE -> omit from disjunction!
                    continue;
                }

                // Normalize GCD before rebuilding so terms stay compact and canonical.
                Rational g = diff.terms[0].second.abs();
                for (size_t k = 1; k < diff.terms.size(); ++k) {
                    g = g.gcd(diff.terms[k].second.abs());
                }
                if (!best_ops->is_real) {
                    if (g > Rational::one()) {
                        diff.constant = diff.constant.div(g).floor();
                        for (auto& kv : diff.terms) kv.second = kv.second.div(g);
                    }
                } else {
                    Rational gall = diff.constant.is_zero() ? g : g.gcd(diff.constant.abs());
                    if (!gall.is_zero() && !gall.is_one()) {
                        diff.scale(gall.inverse());
                    }
                }

                AffineExpr lhs_aff, rhs_aff;
                lhs_aff.sort_id = rhs_aff.sort_id = best_ops->sort_id;
                lhs_aff.is_real = rhs_aff.is_real = best_ops->is_real;
                for (const auto& [m, c] : diff.terms) {
                    if (!c.is_negative()) lhs_aff.terms.emplace_back(m, c);
                    else rhs_aff.terms.emplace_back(m, c.negate());
                }
                if (!lhs_aff.terms.empty() && !rhs_aff.terms.empty()) {
                    if (diff.constant.is_negative()) rhs_aff.constant = diff.constant.negate();
                    else lhs_aff.constant = diff.constant;
                } else if (!lhs_aff.terms.empty()) {
                    rhs_aff.constant = diff.constant.negate();
                } else {
                    lhs_aff.constant = diff.constant;
                }

                FoTermId nl = kNullTerm, nr = kNullTerm;
                if (!rebuild_affine(arena, *best_ops, lhs_aff, nl) ||
                    !rebuild_affine(arena, *best_ops, rhs_aff, nr)) {
                    rebuild_ok = false;
                    break;
                }
                FoTermId atom = arena.mk_app(lt_sym, std::array<FoTermId, 2>{nl, nr});
                next_lits.push_back(FoLit{eff_pos, false, atom, kNullTerm});
            }
        }

        if (!rebuild_ok) break;
        if (became_taut) {
            if (out_elims) ++(*out_elims);
            return ArithSimpResult::Tautology;
        }

        lits = std::move(next_lits);
        any_eliminated = true;
        if (out_elims) ++(*out_elims);

        // Re-simplify arithmetic after eliminating `best_var`.
        ArithSimpResult sr = simplify_clause_arith(arena, lits);
        if (sr == ArithSimpResult::Tautology) {
            return ArithSimpResult::Tautology;
        }
    }

    return any_eliminated ? ArithSimpResult::Modified : ArithSimpResult::Unchanged;
}

bool FoArithContext::abstract_clause_subterms(FoTermArena& arena,
                                              std::vector<FoLit>& lits,
                                              uint32_t max_abs_per_clause,
                                              uint32_t max_clause_lits,
                                              uint64_t* out_abs) {
    if (!has_uf_and_arith() || lits.empty() || lits.size() > 4 ||
        lits.size() >= max_clause_lits || max_abs_per_clause == 0) {
        return false;
    }

    // Find next fresh variable index strictly above all existing variables in `lits`.
    std::vector<FoTermId> existing_vars;
    for (const FoLit& l : lits) {
        arena.collect_vars(l.lhs, existing_vars);
        if (l.is_eq) arena.collect_vars(l.rhs, existing_vars);
    }
    uint16_t next_var = 0;
    for (FoTermId v : existing_vars) {
        uint16_t idx = static_cast<uint16_t>(var_index(v) & 0x7FFFu);
        if (idx >= next_var) next_var = static_cast<uint16_t>(idx + 1u);
    }
    if (next_var > 30000u) return false;

    const uint32_t budget = std::min<uint32_t>(
        max_abs_per_clause,
        static_cast<uint32_t>(max_clause_lits - lits.size()));
    if (budget == 0) return false;

    std::vector<std::pair<FoTermId, FoTermId>> abs_map; // (t_arith, fresh_var)
    auto get_or_abs = [&](FoTermId sub) -> FoTermId {
        if (is_var(sub) || arena.is_ground(sub)) return sub;
        const FoSortId s = arena.sort_of(sub);
        if (!is_arith_sort(s)) return sub;
        const FoSymId sym = arena.sym_of(sub);
        // Only abstract `+`, `-` (unary/binary), `*` containing a variable!
        const SortOps* ops = ops_for_sort(s);
        if (!ops) return sub;
        if (sym != ops->plus_sym && sym != ops->minus_bin_sym &&
            sym != ops->minus_un_sym && sym != ops->mul_sym) {
            return sub;
        }
        for (const auto& [orig, fv] : abs_map) {
            if (orig == sub) return fv;
        }
        if (abs_map.size() >= budget) return sub;
        FoTermId fv = make_var(s, next_var++);
        abs_map.emplace_back(sub, fv);
        return fv;
    };

    auto rewrite_in_term = [&](auto& self, FoTermId t, bool inside_uf_direct) -> FoTermId {
        if (is_var(t) || arena.is_ground(t)) return t;
        if (inside_uf_direct) {
            FoTermId ab = get_or_abs(t);
            if (ab != t) return ab;
        }
        const FoSymId sym = arena.sym_of(t);
        const uint32_t off = arena.node(t).args_offset;
        const uint16_t ar = arena.arity_of(t);
        if (ar == 0) return t;
        const bool is_uf = is_uf_sym(arena, sym);

        std::array<FoTermId, 8> small_args;
        std::vector<FoTermId> big_args;
        FoTermId* dst = nullptr;
        if (ar <= small_args.size()) {
            dst = small_args.data();
        } else {
            big_args.resize(ar);
            dst = big_args.data();
        }
        bool mod = false;
        for (uint16_t i = 0; i < ar; ++i) {
            FoTermId a = arena.arg_at(off, i);
            FoTermId na = self(self, a, is_uf);
            if (na != a) mod = true;
            dst[i] = na;
        }
        return mod ? arena.mk_app(sym, std::span<const FoTermId>(dst, ar)) : t;
    };

    std::vector<FoLit> rewritten = lits;
    for (FoLit& l : rewritten) {
        if (l.is_eq) {
            l.lhs = rewrite_in_term(rewrite_in_term, l.lhs, false);
            l.rhs = rewrite_in_term(rewrite_in_term, l.rhs, false);
        } else {
            const FoSymId psym = arena.sym_of(l.lhs);
            const bool is_uf_pred = is_uf_sym(arena, psym);
            const uint32_t off = arena.node(l.lhs).args_offset;
            const uint16_t ar = arena.arity_of(l.lhs);
            if (ar > 0) {
                std::array<FoTermId, 8> small_args;
                std::vector<FoTermId> big_args;
                FoTermId* dst = nullptr;
                if (ar <= small_args.size()) {
                    dst = small_args.data();
                } else {
                    big_args.resize(ar);
                    dst = big_args.data();
                }
                bool mod = false;
                for (uint16_t i = 0; i < ar; ++i) {
                    FoTermId a = arena.arg_at(off, i);
                    FoTermId na = rewrite_in_term(rewrite_in_term, a, is_uf_pred);
                    if (na != a) mod = true;
                    dst[i] = na;
                }
                if (mod) {
                    l.lhs = arena.mk_app(psym, std::span<const FoTermId>(dst, ar));
                }
            }
        }
    }

    if (abs_map.empty()) return false;

    for (const auto& [orig_arith, fv] : abs_map) {
        FoLit guard{false, true, fv, orig_arith};
        orient_lit(arena, guard);
        rewritten.push_back(guard);
    }
    lits = std::move(rewritten);
    if (out_abs) (*out_abs) += static_cast<uint64_t>(abs_map.size());
    return true;
}

} // namespace helix::fo

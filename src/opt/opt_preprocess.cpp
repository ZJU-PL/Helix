#include "opt/opt_preprocess.hpp"
#include "logic/print_term.hpp"
#include "logic/smtlib_constants.hpp"
#include "logic/term_utils.hpp"
#include "opt/opt_translator.hpp"
#include "opt/sat_maxsat.hpp"

#include <algorithm>
#include <atomic>
#include <limits>
#include <sstream>
#include <unordered_map>
#include <unordered_set>

namespace helix::opt {

namespace {

bool extract_const_rational(Term* t, Rational& out) {
    if (!t) return false;
    while (t->is_annotated()) t = t->as_annot()->subterm();
    if (t->is_constant() && t->sort()->is_numeric_sort()) {
        out = t->as_const()->rational();
        return true;
    }
    if (!t->is_application()) return false;
    auto* app = t->as_app();
    std::string_view nm = app->function()->name();
    auto ps = app->parameters();
    if (nm == smtlib::MINUS && ps.size() == 1) {
        if (!extract_const_rational(ps[0], out)) return false;
        out = out.negate();
        return true;
    }
    if (nm == smtlib::TO_REAL && ps.size() == 1) {
        return extract_const_rational(ps[0], out);
    }
    if (nm == smtlib::DIVIDE && ps.size() == 2) {
        Rational a, b;
        if (!extract_const_rational(ps[0], a) || !extract_const_rational(ps[1], b) || b.is_zero()) return false;
        out = a.div(b);
        return true;
    }
    return false;
}

bool is_uninterp_nullary_int(Term* t) {
    return t && t->is_application() && t->as_app()->num_params() == 0 &&
           !t->is_constant() && t->as_app()->function()->is_uninterpreted() &&
           !t->as_app()->function()->is_defined() && t->sort()->real_sort()->is_int_sort();
}

// Collect Int variables proven to take values strictly in {0, 1} by top-level hard constraints.
std::unordered_set<Term*, TermPtrHash, TermPtrEq> collect_zero_one_int_vars(
    const std::vector<Term*>& hard_terms) {
    std::unordered_set<Term*, TermPtrHash, TermPtrEq> has_ge0, has_le1, out;
    auto scan = [&](auto&& self, Term* f) -> void {
        if (!f) return;
        while (f->is_annotated()) f = f->as_annot()->subterm();
        if (!f->is_application()) return;
        auto* app = f->as_app();
        std::string_view nm = app->function()->name();
        auto ps = app->parameters();
        if (nm == smtlib::AND) {
            for (Term* p : ps) self(self, p);
            return;
        }
        if (ps.size() == 2) {
            Rational c;
            if (nm == smtlib::GEQ) {
                if (is_uninterp_nullary_int(ps[0]) && extract_const_rational(ps[1], c) && c >= Rational::zero()) {
                    has_ge0.insert(ps[0]);
                } else if (is_uninterp_nullary_int(ps[1]) && extract_const_rational(ps[0], c) && c <= Rational::one()) {
                    has_le1.insert(ps[1]);
                }
            } else if (nm == smtlib::LEQ) {
                if (is_uninterp_nullary_int(ps[0]) && extract_const_rational(ps[1], c) && c <= Rational::one()) {
                    has_le1.insert(ps[0]);
                } else if (is_uninterp_nullary_int(ps[1]) && extract_const_rational(ps[0], c) && c >= Rational::zero()) {
                    has_ge0.insert(ps[1]);
                }
            } else if (nm == smtlib::OR) {
                // (or (= v 0) (= v 1))
                auto eq_val = [&](Term* e, Term*& v, Rational& r) -> bool {
                    while (e->is_annotated()) e = e->as_annot()->subterm();
                    if (!e->is_application() || e->as_app()->function()->name() != smtlib::EQUALS ||
                        e->as_app()->num_params() != 2) return false;
                    Term* a = e->as_app()->param(0);
                    Term* b = e->as_app()->param(1);
                    if (is_uninterp_nullary_int(a) && extract_const_rational(b, r)) { v = a; return true; }
                    if (is_uninterp_nullary_int(b) && extract_const_rational(a, r)) { v = b; return true; }
                    return false;
                };
                Term *v0 = nullptr, *v1 = nullptr;
                Rational r0, r1;
                if (eq_val(ps[0], v0, r0) && eq_val(ps[1], v1, r1) && v0 == v1 &&
                    ((r0.is_zero() && r1.is_one()) || (r0.is_one() && r1.is_zero()))) {
                    out.insert(v0);
                }
            }
        }
    };
    for (Term* hf : hard_terms) scan(scan, hf);
    for (Term* v : has_ge0) {
        if (has_le1.count(v)) out.insert(v);
    }
    return out;
}


bool term_mentions(const Term* root, const Term* target) {
    if (!root || !target) return false;
    std::unordered_set<const Term*> vis;
    std::vector<const Term*> stk{root};
    while (!stk.empty()) {
        const Term* t = stk.back();
        stk.pop_back();
        if (!t || !vis.insert(t).second) continue;
        if (t == target) return true;
        if (t->is_annotated()) stk.push_back(t->as_annot()->subterm());
        else if (t->is_let()) {
            for (Term* v : t->as_let()->values()) stk.push_back(v);
            stk.push_back(t->as_let()->subterm());
        } else if (t->is_quantified()) {
            stk.push_back(t->as_quant()->subformula());
        } else if (t->is_lambda()) {
            stk.push_back(t->as_lambda()->subterm());
        } else if (t->is_match()) {
            stk.push_back(t->as_match()->data_term());
            for (const auto& c : t->as_match()->cases()) stk.push_back(c.body);
        } else if (t->is_application()) {
            const auto* app = t->as_app();
            const FunctionSymbol* fn = app->function();
            if (fn->is_defined() && fn->definition()) {
                stk.push_back(fn->definition());
            }
            for (Term* p : app->parameters()) stk.push_back(p);
        }
    }
    return false;
}

struct ZeroOneCardSum {
    int64_t const_base = 0;
    std::vector<Term*> lits;
    int64_t max_val() const noexcept { return const_base + static_cast<int64_t>(lits.size()); }
};

bool extract_zero_one_card_sum(Theory& th, Term* t, Term* forbidden_var, ZeroOneCardSum& out) {
    out.const_base = 0;
    out.lits.clear();
    if (!t || term_mentions(t, forbidden_var)) return false;

    auto parse_zo = [&](Term* e) -> bool {
        while (e->is_annotated()) e = e->as_annot()->subterm();
        Rational cv;
        if (extract_const_rational(e, cv)) {
            if (cv.is_zero()) return true;
            if (cv.is_one()) { ++out.const_base; return true; }
            return false;
        }
        if (!e->is_application() || e->as_app()->function()->name() != smtlib::ITE ||
            e->as_app()->num_params() != 3) return false;
        Rational vt, ve;
        if (!extract_const_rational(e->as_app()->param(1), vt) ||
            !extract_const_rational(e->as_app()->param(2), ve)) return false;
        if (!(vt.is_zero() || vt.is_one()) || !(ve.is_zero() || ve.is_one())) return false;
        if (vt.is_one() && ve.is_zero()) {
            out.lits.push_back(e->as_app()->param(0));
        } else if (vt.is_zero() && ve.is_one()) {
            out.lits.push_back(th.mk_not(e->as_app()->param(0)));
        } else if (vt.is_one() && ve.is_one()) {
            ++out.const_base;
        }
        return true;
    };

    while (t->is_annotated()) t = t->as_annot()->subterm();
    if (parse_zo(t)) return true;
    if (t->is_application() && t->as_app()->function()->name() == smtlib::PLUS) {
        for (Term* p : t->as_app()->parameters()) {
            if (!parse_zo(p)) return false;
        }
        return true;
    }
    return false;
}

Term* mk_at_least_term(Theory& th, const std::vector<Term*>& lits, int64_t need) {
    if (need <= 0) return th.true_term();
    if (need > static_cast<int64_t>(lits.size())) return th.false_term();
    if (need == 1) {
        return lits.size() == 1 ? lits[0] : th.mk_or(lits);
    }
    if (need == static_cast<int64_t>(lits.size())) {
        return lits.size() == 1 ? lits[0] : th.mk_and(lits);
    }
    std::string kstr = std::to_string(need);
    std::string_view idx[1] = {kstr};
    std::vector<Sort*> sorts(lits.size(), th.bool_sort());
    FunctionSymbol* f = th.get_function_with_result(smtlib::AT_LEAST, idx, th.bool_sort(), sorts);
    return th.term(f, lits);
}

Term* mk_at_most_term(Theory& th, const std::vector<Term*>& lits, int64_t cap) {
    if (cap < 0) return th.false_term();
    if (cap >= static_cast<int64_t>(lits.size())) return th.true_term();
    if (cap == 0) {
        std::vector<Term*> negs;
        negs.reserve(lits.size());
        for (Term* l : lits) negs.push_back(th.mk_not(l));
        return negs.size() == 1 ? negs[0] : th.mk_and(negs);
    }
    std::string kstr = std::to_string(cap);
    std::string_view idx[1] = {kstr};
    std::vector<Sort*> sorts(lits.size(), th.bool_sort());
    FunctionSymbol* f = th.get_function_with_result(smtlib::AT_MOST, idx, th.bool_sort(), sorts);
    return th.term(f, lits);
}

void patch_model_int_var(Theory& th, OptModelSnapshot& snap, FunctionSymbol* fn, const BigInt& val) {
    Term* vterm = th.numeral(val, th.int_sort());
    bool found = false;
    for (auto& [f, v] : snap.const_interps) {
        if (f == fn) { v = vterm; found = true; break; }
    }
    if (!found) snap.const_interps.emplace_back(fn, vterm);
    // Rebuild model_string cleanly, preserving func_interps and hiding internal aux symbols.
    std::ostringstream os;
    os << "(\n";
    for (const auto& [f, v] : snap.const_interps) {
        if (!f || f->is_intern() || f->name().rfind("@opt_", 0) == 0) continue;
        os << "  (define-fun " << print_term::quote_identifier(f->name()) << " () "
           << f->return_sort()->to_string() << " "
           << print_term::format_term(v, false) << ")\n";
    }
    for (const auto& fi : snap.func_interps) {
        if (!fi.fun || fi.fun->is_intern() || fi.fun->name().rfind("@opt_", 0) == 0) continue;
        os << "  (define-fun " << print_term::quote_identifier(fi.fun->name()) << " (";
        auto psorts = fi.fun->param_sorts();
        for (size_t i = 0; i < psorts.size(); ++i) {
            if (i > 0) os << " ";
            os << "(x!" << i << " " << psorts[i]->to_string() << ")";
        }
        os << ") " << fi.fun->return_sort()->to_string() << " ";
        for (size_t ei = 0; ei < fi.entries.size(); ++ei) {
            const auto& e = fi.entries[ei];
            os << "(ite ";
            if (e.args.size() == 1) {
                os << "(= x!0 " << print_term::format_term(e.args[0], false) << ")";
            } else {
                os << "(and";
                for (size_t ai = 0; ai < e.args.size(); ++ai) {
                    os << " (= x!" << ai << " " << print_term::format_term(e.args[ai], false) << ")";
                }
                os << ")";
            }
            os << " " << print_term::format_term(e.ret, false) << " ";
        }
        os << (fi.else_val ? print_term::format_term(fi.else_val, false) : "false");
        for (size_t ei = 0; ei < fi.entries.size(); ++ei) os << ")";
        os << ")\n";
    }
    os << ")";
    snap.model_string = os.str();
}

} // namespace

bool try_extract_pb_sum(Theory& th,
                        Term* obj_term,
                        bool is_max,
                        const std::vector<Term*>& hard_terms,
                        std::vector<SoftConstraint>& out_softs,
                        Rational& out_offset,
                        bool& out_negate) {
    out_softs.clear();
    out_offset = Rational::zero();
    out_negate = false;
    if (!obj_term || !obj_term->sort()->real_sort()->is_numeric_sort()) return false;

    auto zo_vars = collect_zero_one_int_vars(hard_terms);
    std::vector<std::pair<Term*, Rational>> items;
    Rational const_offset = Rational::zero();

    std::function<bool(Term*, const Rational&)> walk = [&](Term* t, const Rational& scale) -> bool {
        if (!t) return false;
        while (t->is_annotated()) t = t->as_annot()->subterm();
        if (t->is_let()) t = formula_unlet(t);
        Rational cv;
        if (extract_const_rational(t, cv)) {
            const_offset = const_offset.add(scale.mul(cv));
            return true;
        }
        if (!t->is_application()) return false;
        auto* app = t->as_app();
        FunctionSymbol* fn = app->function();
        if (fn->is_defined() && fn->definition()) {
            return walk(expand_definitions(th, t), scale);
        }
        if (is_uninterp_nullary_int(t) && zo_vars.count(t)) {
            items.emplace_back(th.mk_eq(t, th.numeral(BigInt(1), th.int_sort())), scale);
            return true;
        }
        std::string_view nm = fn->name();
        auto ps = app->parameters();
        if (nm == smtlib::PLUS) {
            for (Term* p : ps) {
                if (!walk(p, scale)) return false;
            }
            return true;
        }
        if (nm == smtlib::MINUS) {
            if (ps.empty()) return false;
            if (ps.size() == 1) return walk(ps[0], scale.negate());
            if (!walk(ps[0], scale)) return false;
            Rational ns = scale.negate();
            for (size_t i = 1; i < ps.size(); ++i) {
                if (!walk(ps[i], ns)) return false;
            }
            return true;
        }
        if (nm == smtlib::TO_REAL && ps.size() == 1) {
            return walk(ps[0], scale);
        }
        if (nm == smtlib::MUL) {
            Rational coeff = Rational::one();
            Term* non_const = nullptr;
            for (Term* p : ps) {
                Rational pc;
                if (extract_const_rational(p, pc)) {
                    coeff = coeff.mul(pc);
                } else if (non_const != nullptr) {
                    return false;
                } else {
                    non_const = p;
                }
            }
            if (!non_const) {
                const_offset = const_offset.add(scale.mul(coeff));
                return true;
            }
            return walk(non_const, scale.mul(coeff));
        }
        if (nm == smtlib::DIVIDE && ps.size() >= 2) {
            Rational denom = Rational::one();
            for (size_t i = 1; i < ps.size(); ++i) {
                Rational dc;
                if (!extract_const_rational(ps[i], dc) || dc.is_zero()) return false;
                denom = denom.mul(dc);
            }
            return walk(ps[0], scale.div(denom));
        }
        if (nm == smtlib::ITE && ps.size() == 3) {
            Rational vt, ve;
            if (!extract_const_rational(ps[1], vt) || !extract_const_rational(ps[2], ve)) return false;
            const_offset = const_offset.add(scale.mul(ve));
            Rational diff = scale.mul(vt.sub(ve));
            if (!diff.is_zero()) items.emplace_back(ps[0], std::move(diff));
            return true;
        }
        return false;
    };

    if (!walk(obj_term, Rational::one()) || items.empty()) return false;

    out_offset = const_offset;
    out_negate = is_max;
    out_softs.reserve(items.size());
    if (!is_max) {
        // Minimize: offset + sum w_i * [c_i]
        for (const auto& [cond, w] : items) {
            if (w.is_zero()) continue;
            if (w.is_negative()) {
                out_offset = out_offset.add(w);
                out_softs.push_back({cond, w.negate()});
            } else {
                out_softs.push_back({th.mk_not(cond), w});
            }
        }
    } else {
        // Maximize: offset - penalty
        for (const auto& [cond, w] : items) {
            if (w.is_zero()) continue;
            if (w.is_negative()) {
                out_softs.push_back({th.mk_not(cond), w.negate()});
            } else {
                out_offset = out_offset.add(w);
                out_softs.push_back({cond, w});
            }
        }
    }
    return !out_softs.empty();
}


bool try_solve_minmax_of_sums(HelixSolver& w,
                              Term* wobj,
                              bool is_max,
                              std::string_view maxsat_engine,
                              const MaxSmtConfig& ms_cfg,
                              bool commit_optimal,
                              OptSmtResult& out_res) {
    if (!is_uninterp_nullary_int(wobj)) return false;
    Theory& th = w.theory();

    std::vector<Term*> flat;
    std::function<void(Term*)> flatten = [&](Term* f) {
        if (!f) return;
        while (f->is_annotated()) f = f->as_annot()->subterm();
        if (f->is_application() && f->as_app()->function()->name() == smtlib::AND) {
            for (Term* p : f->as_app()->parameters()) flatten(p);
            return;
        }
        flat.push_back(f);
    };
    for (Term* a : w.get_assertions()) flatten(a);

    std::vector<Term*> other_hard;
    std::vector<ZeroOneCardSum> card_bounds;
    bool has_lb = false, has_ub = false;
    int64_t min_lb = 0, max_ub = 0;

    auto extract_int64 = [](Term* t, int64_t& out) -> bool {
        Rational r;
        if (!extract_const_rational(t, r) || !r.is_integral()) return false;
        const BigInt& n = r.numerator();
        if (n < BigInt(std::numeric_limits<int64_t>::min() / 4) ||
            n > BigInt(std::numeric_limits<int64_t>::max() / 4)) return false;
        out = std::stoll(n.to_string());
        return true;
    };

    for (Term* c : flat) {
        if (!term_mentions(c, wobj)) {
            other_hard.push_back(c);
            continue;
        }
        while (c->is_annotated()) c = c->as_annot()->subterm();
        if (!c->is_application() || c->as_app()->num_params() != 2) return false;
        std::string_view nm = c->as_app()->function()->name();
        Term* lhs = c->as_app()->param(0);
        Term* rhs = c->as_app()->param(1);

        // Normalize into `wobj >= expr + delta` (is_ge = true) or `wobj <= expr + delta` (is_ge = false).
        bool is_ge = false;
        Term* other = nullptr;
        int64_t delta = 0;
        if (lhs == wobj) {
            other = rhs;
            if (nm == smtlib::GEQ) { is_ge = true; delta = 0; }
            else if (nm == smtlib::GT) { is_ge = true; delta = 1; }
            else if (nm == smtlib::LEQ) { is_ge = false; delta = 0; }
            else if (nm == smtlib::LT) { is_ge = false; delta = -1; }
            else return false;
        } else if (rhs == wobj) {
            other = lhs;
            if (nm == smtlib::LEQ) { is_ge = true; delta = 0; }
            else if (nm == smtlib::LT) { is_ge = true; delta = 1; }
            else if (nm == smtlib::GEQ) { is_ge = false; delta = 0; }
            else if (nm == smtlib::GT) { is_ge = false; delta = -1; }
            else return false;
        } else {
            return false;
        }

        int64_t kv = 0;
        if (extract_int64(other, kv)) {
            kv += delta;
            if (is_ge) {
                min_lb = has_lb ? std::max(min_lb, kv) : kv;
                has_lb = true;
            } else {
                max_ub = has_ub ? std::min(max_ub, kv) : kv;
                has_ub = true;
            }
            continue;
        }

        if ((!is_max && !is_ge) || (is_max && is_ge)) return false;
        ZeroOneCardSum cs;
        if (!extract_zero_one_card_sum(th, other, wobj, cs)) return false;
        cs.const_base += delta;
        card_bounds.push_back(std::move(cs));
    }

    if (card_bounds.empty()) return false;

    int64_t lo = 0, hi = 0;
    if (!is_max) {
        lo = card_bounds[0].const_base;
        hi = card_bounds[0].max_val();
        for (const auto& cb : card_bounds) {
            lo = std::max(lo, cb.const_base);
            hi = std::max(hi, cb.max_val());
        }
        if (has_lb) {
            lo = std::max(lo, min_lb);
            hi = std::max(hi, lo);
        }
        if (has_ub) {
            if (lo > max_ub) {
                out_res.status = LBool::UNSAT;
                return true;
            }
            hi = std::min(hi, max_ub);
        }
    } else {
        hi = card_bounds[0].max_val();
        lo = card_bounds[0].const_base;
        for (const auto& cb : card_bounds) {
            hi = std::min(hi, cb.max_val());
            lo = std::min(lo, cb.const_base);
        }
        if (has_ub) {
            hi = std::min(hi, max_ub);
            lo = std::min(lo, hi);
        }
        if (has_lb) {
            if (min_lb > hi) {
                out_res.status = LBool::UNSAT;
                return true;
            }
            lo = std::max(lo, min_lb);
        }
    }

    const int64_t T = hi - lo;
    if (T < 0 || T > 256) return false;

    static std::atomic<uint64_t> mm_counter{0};
    const uint64_t tag = mm_counter.fetch_add(1, std::memory_order_relaxed);
    std::vector<Term*> pvars;
    pvars.reserve(static_cast<size_t>(T));
    for (int64_t t = 1; t <= T; ++t) {
        std::string nm = "@opt_mm_" + std::to_string(tag) + "_" + std::to_string(t);
        FunctionSymbol* pf = th.get_or_create_fresh_aux_fun(nm, {}, th.bool_sort());
        pvars.push_back(th.term(pf));
    }

    std::vector<Term*> link_hard;
    if (!is_max && has_ub) {
        for (const auto& cb : card_bounds) {
            link_hard.push_back(mk_at_most_term(th, cb.lits, max_ub - cb.const_base));
        }
    } else if (is_max && has_lb) {
        for (const auto& cb : card_bounds) {
            link_hard.push_back(mk_at_least_term(th, cb.lits, min_lb - cb.const_base));
        }
    }
    for (int64_t t = 1; t < T; ++t) {
        link_hard.push_back(th.mk_or(th.mk_not(pvars[static_cast<size_t>(t)]),
                                     pvars[static_cast<size_t>(t - 1)]));
    }
    for (const auto& cb : card_bounds) {
        for (int64_t t = 1; t <= T; ++t) {
            Term* pt = pvars[static_cast<size_t>(t - 1)];
            int64_t need = (lo + t) - cb.const_base;
            if (!is_max) {
                if (need <= 0) {
                    link_hard.push_back(pt);
                } else if (need <= static_cast<int64_t>(cb.lits.size())) {
                    link_hard.push_back(th.mk_or(pt, mk_at_most_term(th, cb.lits, need - 1)));
                }
            } else {
                if (need > static_cast<int64_t>(cb.lits.size())) {
                    link_hard.push_back(th.mk_not(pt));
                } else if (need > 0) {
                    link_hard.push_back(th.mk_or(th.mk_not(pt), mk_at_least_term(th, cb.lits, need)));
                }
            }
        }
    }

    std::vector<SoftConstraint> softs;
    softs.reserve(static_cast<size_t>(T));
    for (int64_t t = 1; t <= T; ++t) {
        Term* pt = pvars[static_cast<size_t>(t - 1)];
        softs.push_back({is_max ? pt : th.mk_not(pt), Rational::one()});
    }

    std::vector<Term*> rew_hard = other_hard;
    rew_hard.insert(rew_hard.end(), link_hard.begin(), link_hard.end());

    MaxSmtConfig local_cfg = ms_cfg;
    local_cfg.on_model = nullptr;
    local_cfg.drain_extra_hard = nullptr;

    MaxSmtResult mr;
    if (local_cfg.enable_sat && local_cfg.rlimit == 0 && is_pure_propositional_problem(rew_hard, softs)) {
        bool fallback = false;
        std::vector<Term*> extra;
        mr = solve_sat_maxsmt(th, rew_hard, softs, maxsat_engine, local_cfg, fallback, extra);
        if (fallback) return false;
    } else {
        w.push(1);
        for (Term* lf : link_hard) w.assert_term(lf);
        mr = solve_maxsmt(w, softs, maxsat_engine, false, nullptr, local_cfg);
        w.pop(1);
    }

    out_res.status = mr.status;
    out_res.reason_unknown = mr.reason_unknown;
    if (mr.status == LBool::UNSAT) return true;

    if (!is_max) {
        out_res.lower = mr.lower.add_rational(Rational::value_of(BigInt(lo)));
        out_res.upper = mr.upper.add_rational(Rational::value_of(BigInt(lo)));
    } else {
        out_res.lower = mr.upper.negate().add_rational(Rational::value_of(BigInt(hi)));
        out_res.upper = mr.lower.negate().add_rational(Rational::value_of(BigInt(hi)));
    }

    if (mr.status == LBool::SAT || !mr.const_model.empty()) {
        OptModelSnapshot snap = snapshot_from_maxsmt_res(mr);
        if (mr.upper.is_finite()) {
            BigInt xv = !is_max
                ? (BigInt(lo) + mr.upper.finite.numerator())
                : (BigInt(hi) - mr.upper.finite.numerator());
            patch_model_int_var(th, snap, wobj->as_app()->function(), xv);
        }
        out_res.have_model = snap.available;
        out_res.const_model = std::move(snap.const_interps);
        out_res.model_string = std::move(snap.model_string);
        out_res.func_interps = std::move(snap.func_interps);
        out_res.sort_universes = std::move(snap.sort_universes);
        out_res.div_zero_interps = std::move(snap.div_zero_interps);
        out_res.fp_partial_interps = std::move(snap.fp_partial_interps);
        out_res.unmaterialized_strings = std::move(snap.unmaterialized_strings);
    }

    if (commit_optimal && mr.status == LBool::SAT &&
        out_res.lower == out_res.upper && out_res.lower.is_finite()) {
        w.assert_term(th.mk_eq(wobj, th.numeral(out_res.lower.finite.numerator(), th.int_sort())));
    }
    return true;
}

bool try_solve_elim01_objective(HelixSolver& w,
                                Term* wobj,
                                bool is_max,
                                std::string_view maxsat_engine,
                                const MaxSmtConfig& ms_cfg,
                                bool commit_optimal,
                                OptSmtResult& out_res) {
    std::vector<SoftConstraint> pb_softs;
    Rational pb_offset = Rational::zero();
    bool pb_negate = false;
    if (try_extract_pb_sum(w.theory(), wobj, is_max, w.get_assertions(),
                           pb_softs, pb_offset, pb_negate)) {
        const bool pure_prop = is_pure_propositional_problem(w.get_assertions(), pb_softs);
        auto mr = solve_maxsmt(w, pb_softs, maxsat_engine,
                               pure_prop && commit_optimal, nullptr, ms_cfg);
        out_res = OptSmtResult{};
        out_res.status = mr.status;
        out_res.reason_unknown = mr.reason_unknown;
        if (pb_negate) {
            out_res.lower = mr.upper.negate().add_rational(pb_offset);
            out_res.upper = mr.lower.negate().add_rational(pb_offset);
        } else {
            out_res.lower = mr.lower.add_rational(pb_offset);
            out_res.upper = mr.upper.add_rational(pb_offset);
        }
        if (!mr.const_model.empty() || !mr.model_string.empty()) {
            out_res.have_model = true;
            out_res.const_model = std::move(mr.const_model);
            out_res.model_string = std::move(mr.model_string);
            out_res.func_interps = std::move(mr.func_interps);
            out_res.sort_universes = std::move(mr.sort_universes);
            out_res.div_zero_interps = std::move(mr.div_zero_interps);
            out_res.fp_partial_interps = std::move(mr.fp_partial_interps);
            out_res.unmaterialized_strings = std::move(mr.unmaterialized_strings);
        }
        if (!pure_prop && commit_optimal && mr.status == LBool::SAT &&
            out_res.lower == out_res.upper && out_res.lower.is_finite()) {
            Sort* os = wobj->sort()->real_sort();
            w.assert_term(w.theory().mk_eq(wobj, w.theory().constant(out_res.lower.finite, os)));
        }
        return true;
    }
    return try_solve_minmax_of_sums(w, wobj, is_max, maxsat_engine, ms_cfg, commit_optimal, out_res);
}

} // namespace helix::opt

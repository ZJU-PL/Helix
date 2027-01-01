#include "chc/engines/ice/chc_ice_internal.hpp"

#include "chc/analysis/chc_karr.hpp"
#include "chc/analysis/chc_pred_store.hpp"
#include "logic/smtlib_constants.hpp"
#include "logic/term_utils.hpp"
#include "theory/strings/sft_solver.hpp"
#include "theory/strings/symbolic_derive.hpp"
#include "theory/strings/unicode_string.hpp"

#include <algorithm>
#include <cmath>
#include <limits>
#include <set>

namespace helix::chc::ice_detail {

namespace {

constexpr double kPi = 3.14159265358979323846;
constexpr double kEps = 1e-12;

bool is_timed_out(const TimeoutHandler* t) noexcept {
    return t && t->is_termination_requested();
}

// Compute recursive structural size of a canonical ground ADT constructor value:
//   _size(C(a_1, ..., a_k)) = 1 + sum_{a_i of DT sort} _size(a_i)
bool compute_ground_dt_size(const Term* t, BigInt& out_size) {
    if (!t || !t->is_application()) return false;
    const auto* app = t->as_app();
    if (!app->function()->is_constructor()) return false;
    BigInt acc = BigInt::one();
    for (Term* p : app->parameters()) {
        if (p->sort()->real_sort()->is_datatype_sort()) {
            BigInt sub;
            if (!compute_ground_dt_size(p, sub)) return false;
            acc += sub;
        }
    }
    out_size = std::move(acc);
    return true;
}

bool ground_values_equal(const Term* a, const Term* b) {
    if (a == b) return true;
    if (!a || !b) return false;
    Sort* sa = a->sort()->real_sort();
    Sort* sb = b->sort()->real_sort();
    if (!sa->equals_sort(sb)) return false;
    if (sa->is_numeric_sort()) {
        Rational ra, rb;
        if (extract_ground_rational(a, ra) && extract_ground_rational(b, rb)) {
            return ra == rb;
        }
        return false;
    }
    if (sa->is_string_sort()) {
        if (!a->is_constant() || !b->is_constant()) return false;
        const auto* ca = a->as_const();
        const auto* cb = b->as_const();
        if (!ca->is_string() || !cb->is_string()) return false;
        if (ca->raw_string() == cb->raw_string()) return true;
        return strings::from_utf8(ca->raw_string()) == strings::from_utf8(cb->raw_string());
    }
    if (sa->is_datatype_sort() && a->is_application() && b->is_application()) {
        const auto* aa = a->as_app();
        const auto* ba = b->as_app();
        if (aa->function() != ba->function() || aa->num_params() != ba->num_params()) {
            return false;
        }
        for (size_t i = 0; i < aa->num_params(); ++i) {
            if (!ground_values_equal(aa->param(i), ba->param(i))) return false;
        }
        return true;
    }
    return false;
}

struct EvalEnv {
    Theory& th;
    const RelSym& rel;
    const IceSample& sample;
    std::vector<std::pair<TermVariable*, Term*>> let_bindings;
    uint32_t depth = 0;
    strings::SymbolicDerive* derive = nullptr;
};

static bool extract_ground_string(const Term* t, strings::UString& out) {
    if (!t || !t->is_constant() || !t->as_const()->is_string()) return false;
    out = strings::from_utf8(t->as_const()->raw_string());
    return true;
}

static Term* mk_string_const(Theory& th, const strings::UString& u) {
    return th.string_lit(strings::to_utf8(u));
}

static Term* mk_str1(Theory& th, std::string_view op, Term* a) {
    Term* args[1] = {a};
    return th.term(op, args);
}

static Term* mk_str2(Theory& th, std::string_view op, Term* a, Term* b) {
    Term* args[2] = {a, b};
    return th.term(op, args);
}

Term* eval_impl(EvalEnv& env, Term* t) {
    if (!t || env.depth > 128) return nullptr;
    t = strip_annotations(t);
    if (!t) return nullptr;

    if (t == env.th.true_term() || t == env.th.false_term()) return t;

    if (t->is_constant()) {
        return t;
    }

    if (t->is_variable()) {
        TermVariable* v = t->as_var();
        for (size_t i = env.let_bindings.size(); i-- > 0;) {
            if (env.let_bindings[i].first == v) return env.let_bindings[i].second;
        }
        const auto& params = env.rel.canonical_params;
        for (size_t i = 0; i < params.size() && i < env.sample.vals.size(); ++i) {
            if (params[i] == v) return env.sample.vals[i];
        }
        return nullptr;
    }

    if (t->is_let()) {
        auto* lt = t->as_let();
        auto vars = lt->variables();
        auto vals = lt->values();
        const size_t mark = env.let_bindings.size();
        ++env.depth;
        for (size_t i = 0; i < vars.size() && i < vals.size(); ++i) {
            Term* ev = eval_impl(env, vals[i]);
            if (!ev) {
                env.let_bindings.resize(mark);
                --env.depth;
                return nullptr;
            }
            env.let_bindings.emplace_back(vars[i], ev);
        }
        Term* res = eval_impl(env, lt->subterm());
        env.let_bindings.resize(mark);
        --env.depth;
        return res;
    }

    if (!t->is_application()) return nullptr;
    auto* app = t->as_app();
    FunctionSymbol* fn = app->function();
    std::string_view name = fn->name();
    auto ps = app->parameters();

    ++env.depth;
    struct DepthGuard {
        uint32_t& d;
        ~DepthGuard() { --d; }
    } guard{env.depth};

    // Short-circuit Boolean connectives (critical for guarded selectors like `(and (is-cons x) (> (head x) 0))`)
    if (name == smtlib::NOT && ps.size() == 1) {
        Term* a = eval_impl(env, ps[0]);
        if (a == env.th.true_term()) return env.th.false_term();
        if (a == env.th.false_term()) return env.th.true_term();
        return nullptr;
    }
    if (name == smtlib::AND) {
        bool any_unknown = false;
        for (Term* p : ps) {
            Term* ev = eval_impl(env, p);
            if (ev == env.th.false_term()) return env.th.false_term();
            if (ev != env.th.true_term()) any_unknown = true;
        }
        return any_unknown ? nullptr : env.th.true_term();
    }
    if (name == smtlib::OR) {
        bool any_unknown = false;
        for (Term* p : ps) {
            Term* ev = eval_impl(env, p);
            if (ev == env.th.true_term()) return env.th.true_term();
            if (ev != env.th.false_term()) any_unknown = true;
        }
        return any_unknown ? nullptr : env.th.false_term();
    }
    if (name == smtlib::IMPLIES && ps.size() >= 2) {
        // Right-associative: a1 => (a2 => ... => ak)
        bool any_unknown = false;
        for (size_t i = 0; i + 1 < ps.size(); ++i) {
            Term* ev = eval_impl(env, ps[i]);
            if (ev == env.th.false_term()) return env.th.true_term();
            if (ev != env.th.true_term()) any_unknown = true;
        }
        Term* rhs = eval_impl(env, ps.back());
        if (rhs == env.th.true_term()) return env.th.true_term();
        if (any_unknown || rhs != env.th.false_term()) return nullptr;
        return env.th.false_term();
    }
    if (name == smtlib::XOR && ps.size() >= 2) {
        bool acc = false;
        for (Term* p : ps) {
            Term* ev = eval_impl(env, p);
            if (ev == env.th.true_term()) acc = !acc;
            else if (ev != env.th.false_term()) return nullptr;
        }
        return acc ? env.th.true_term() : env.th.false_term();
    }
    if (name == smtlib::ITE && ps.size() == 3) {
        Term* c = eval_impl(env, ps[0]);
        if (c == env.th.true_term()) return eval_impl(env, ps[1]);
        if (c == env.th.false_term()) return eval_impl(env, ps[2]);
        return nullptr;
    }

    // Equality / distinct
    if (name == smtlib::EQUALS && ps.size() >= 2) {
        Term* prev = eval_impl(env, ps[0]);
        if (!prev) return nullptr;
        for (size_t i = 1; i < ps.size(); ++i) {
            Term* cur = eval_impl(env, ps[i]);
            if (!cur) return nullptr;
            if (!ground_values_equal(prev, cur)) return env.th.false_term();
            prev = cur;
        }
        return env.th.true_term();
    }
    if (name == smtlib::DISTINCT && ps.size() >= 2) {
        std::vector<Term*> evs;
        evs.reserve(ps.size());
        for (Term* p : ps) {
            Term* ev = eval_impl(env, p);
            if (!ev) return nullptr;
            for (Term* prev : evs) {
                if (ground_values_equal(prev, ev)) return env.th.false_term();
            }
            evs.push_back(ev);
        }
        return env.th.true_term();
    }

    // Arithmetic comparisons (chainable)
    if ((name == smtlib::LEQ || name == smtlib::LT ||
         name == smtlib::GEQ || name == smtlib::GT) && ps.size() >= 2) {
        Term* t0 = eval_impl(env, ps[0]);
        Rational prev;
        if (!t0 || !extract_ground_rational(t0, prev)) return nullptr;
        for (size_t i = 1; i < ps.size(); ++i) {
            Term* ti = eval_impl(env, ps[i]);
            Rational cur;
            if (!ti || !extract_ground_rational(ti, cur)) return nullptr;
            bool ok = false;
            if (name == smtlib::LEQ) ok = (prev <= cur);
            else if (name == smtlib::LT) ok = (prev < cur);
            else if (name == smtlib::GEQ) ok = (prev >= cur);
            else ok = (prev > cur);
            if (!ok) return env.th.false_term();
            prev = cur;
        }
        return env.th.true_term();
    }

    // Arithmetic operations
    if (name == smtlib::PLUS && !ps.empty()) {
        Rational acc = Rational::zero();
        for (Term* p : ps) {
            Term* ev = eval_impl(env, p);
            Rational v;
            if (!ev || !extract_ground_rational(ev, v)) return nullptr;
            acc = acc + v;
        }
        return mk_numeric_const(env.th, acc, t->sort());
    }
    if (name == smtlib::MINUS && !ps.empty()) {
        Term* t0 = eval_impl(env, ps[0]);
        Rational acc;
        if (!t0 || !extract_ground_rational(t0, acc)) return nullptr;
        if (ps.size() == 1) {
            return mk_numeric_const(env.th, -acc, t->sort());
        }
        for (size_t i = 1; i < ps.size(); ++i) {
            Term* ti = eval_impl(env, ps[i]);
            Rational v;
            if (!ti || !extract_ground_rational(ti, v)) return nullptr;
            acc = acc - v;
        }
        return mk_numeric_const(env.th, acc, t->sort());
    }
    if (name == smtlib::MUL && !ps.empty()) {
        Rational acc = Rational::one();
        for (Term* p : ps) {
            Term* ev = eval_impl(env, p);
            Rational v;
            if (!ev || !extract_ground_rational(ev, v)) return nullptr;
            acc = acc * v;
        }
        return mk_numeric_const(env.th, acc, t->sort());
    }
    if (name == smtlib::DIVIDE && ps.size() == 2) {
        Term* t0 = eval_impl(env, ps[0]);
        Term* t1 = eval_impl(env, ps[1]);
        Rational a, b;
        if (!t0 || !t1 || !extract_ground_rational(t0, a) || !extract_ground_rational(t1, b) || b.is_zero()) {
            return nullptr;
        }
        return mk_numeric_const(env.th, a / b, t->sort());
    }
    if (name == smtlib::DIV && ps.size() == 2) {
        Term* t0 = eval_impl(env, ps[0]);
        Term* t1 = eval_impl(env, ps[1]);
        Rational a, b;
        if (!t0 || !t1 || !extract_ground_rational(t0, a) || !extract_ground_rational(t1, b) ||
            !a.is_integral() || !b.is_integral() || b.is_zero()) {
            return nullptr;
        }
        return mk_numeric_const(env.th, Rational::value_of(BigInt::smt_div(a.numerator(), b.numerator())), t->sort());
    }
    if (name == smtlib::MOD && ps.size() == 2) {
        Term* t0 = eval_impl(env, ps[0]);
        Term* t1 = eval_impl(env, ps[1]);
        Rational a, b;
        if (!t0 || !t1 || !extract_ground_rational(t0, a) || !extract_ground_rational(t1, b) ||
            !a.is_integral() || !b.is_integral() || b.is_zero()) {
            return nullptr;
        }
        return mk_numeric_const(env.th, Rational::value_of(BigInt::smt_mod(a.numerator(), b.numerator())), t->sort());
    }
    if (name == smtlib::ABS && ps.size() == 1) {
        Term* t0 = eval_impl(env, ps[0]);
        Rational a;
        if (!t0 || !extract_ground_rational(t0, a)) return nullptr;
        return mk_numeric_const(env.th, a.abs(), t->sort());
    }
    if (name == smtlib::DIVISIBLE && ps.size() == 1 && !fn->indices().empty()) {
        Term* t0 = eval_impl(env, ps[0]);
        Rational a;
        if (!t0 || !extract_ground_rational(t0, a) || !a.is_integral()) return nullptr;
        BigInt k(fn->indices()[0]);
        if (k.is_zero()) return a.is_zero() ? env.th.true_term() : env.th.false_term();
        return BigInt::smt_mod(a.numerator(), k).is_zero() ? env.th.true_term() : env.th.false_term();
    }
    if (name == smtlib::TO_REAL && ps.size() == 1) {
        Term* t0 = eval_impl(env, ps[0]);
        Rational a;
        if (!t0 || !extract_ground_rational(t0, a)) return nullptr;
        return mk_numeric_const(env.th, a, env.th.real_sort());
    }
    if (name == smtlib::TO_INT && ps.size() == 1) {
        Term* t0 = eval_impl(env, ps[0]);
        Rational a;
        if (!t0 || !extract_ground_rational(t0, a)) return nullptr;
        return mk_numeric_const(env.th, a.floor(), env.th.int_sort());
    }
    if (name == smtlib::IS_INT && ps.size() == 1) {
        Term* t0 = eval_impl(env, ps[0]);
        Rational a;
        if (!t0 || !extract_ground_rational(t0, a)) return nullptr;
        return a.is_integral() ? env.th.true_term() : env.th.false_term();
    }

    // Datatype operations
    if (fn->is_constructor()) {
        std::vector<Term*> cargs;
        cargs.reserve(ps.size());
        for (Term* p : ps) {
            Term* ev = eval_impl(env, p);
            if (!ev) return nullptr;
            cargs.push_back(ev);
        }
        return env.th.term(fn, cargs);
    }
    if (fn->is_tester() && ps.size() == 1) {
        Term* dt = eval_impl(env, ps[0]);
        if (!dt || !dt->is_application() || !dt->as_app()->function()->is_constructor()) {
            return nullptr;
        }
        std::string_view target_ctor;
        if (!fn->indices().empty()) {
            target_ctor = fn->indices()[0];
        } else if (name.starts_with("is-") && name.size() > 3) {
            target_ctor = name.substr(3);
        } else {
            return nullptr;
        }
        return (dt->as_app()->function()->name() == target_ctor)
                   ? env.th.true_term()
                   : env.th.false_term();
    }
    if (fn->is_selector() && ps.size() == 1) {
        Term* dt = eval_impl(env, ps[0]);
        if (!dt || !dt->is_application() || !dt->as_app()->function()->is_constructor()) {
            return nullptr;
        }
        auto* dapp = dt->as_app();
        Sort* ds = dt->sort()->real_sort();
        if (!ds->is_datatype_sort()) return nullptr;
        std::string_view ctor_name = dapp->function()->name();
        for (const auto& c : ds->symbol()->dt_constructors()) {
            if (c.name != ctor_name) continue;
            for (size_t si = 0; si < c.selectors.size() && si < dapp->num_params(); ++si) {
                if (c.selectors[si] == name) {
                    return dapp->param(si);
                }
            }
            return nullptr; // Selector belongs to a different constructor -> indeterminate
        }
        return nullptr;
    }
    if (name == "_size" && ps.size() == 1 && ps[0]->sort()->real_sort()->is_datatype_sort()) {
        Term* dt = eval_impl(env, ps[0]);
        BigInt sz;
        if (!dt || !compute_ground_dt_size(dt, sz)) return nullptr;
        return mk_numeric_const(env.th, Rational::value_of(sz), env.th.int_sort());
    }

    // String & RegExp ground evaluation (for CHC(Strings) ICE-DT)
    if (name == smtlib::STR_LEN && ps.size() == 1) {
        Term* a = eval_impl(env, ps[0]);
        strings::UString u;
        if (!extract_ground_string(a, u)) return nullptr;
        return mk_numeric_const(env.th, Rational::value_of(BigInt(static_cast<uint64_t>(u.size()))),
                                env.th.int_sort());
    }
    if (name == smtlib::STR_CONCAT && !ps.empty()) {
        strings::UString acc;
        for (Term* p : ps) {
            Term* ev = eval_impl(env, p);
            strings::UString u;
            if (!extract_ground_string(ev, u)) return nullptr;
            acc.append(u);
        }
        return mk_string_const(env.th, acc);
    }
    if (name == smtlib::STR_SUBSTR && ps.size() == 3) {
        Term* s_t = eval_impl(env, ps[0]);
        Term* i_t = eval_impl(env, ps[1]);
        Term* n_t = eval_impl(env, ps[2]);
        strings::UString u;
        Rational ri, rn;
        if (!extract_ground_string(s_t, u) || !extract_ground_rational(i_t, ri) ||
            !extract_ground_rational(n_t, rn) || !ri.is_integral() || !rn.is_integral()) {
            return nullptr;
        }
        if (ri.is_negative() || rn.is_negative() || rn.is_zero()) {
            return mk_string_const(env.th, strings::UString{});
        }
        const BigInt sz(static_cast<uint64_t>(u.size()));
        if (ri.numerator() >= sz) return mk_string_const(env.th, strings::UString{});
        const size_t pos = static_cast<size_t>(ri.numerator().to_i64());
        const size_t max_len = u.size() - pos;
        const size_t len = (rn.numerator() >= BigInt(static_cast<uint64_t>(max_len)))
                               ? max_len
                               : static_cast<size_t>(rn.numerator().to_i64());
        return mk_string_const(env.th, u.substr(pos, len));
    }
    if (name == smtlib::STR_AT && ps.size() == 2) {
        Term* s_t = eval_impl(env, ps[0]);
        Term* i_t = eval_impl(env, ps[1]);
        strings::UString u;
        Rational ri;
        if (!extract_ground_string(s_t, u) || !extract_ground_rational(i_t, ri) ||
            !ri.is_integral()) {
            return nullptr;
        }
        if (ri.is_negative() || ri.numerator() >= BigInt(static_cast<uint64_t>(u.size()))) {
            return mk_string_const(env.th, strings::UString{});
        }
        return mk_string_const(env.th, u.substr(static_cast<size_t>(ri.numerator().to_i64()), 1));
    }
    if ((name == smtlib::STR_CONTAINS || name == smtlib::STR_PREFIXOF ||
         name == smtlib::STR_SUFFIXOF) && ps.size() == 2) {
        Term* a = eval_impl(env, ps[0]);
        Term* b = eval_impl(env, ps[1]);
        strings::UString ua, ub;
        if (!extract_ground_string(a, ua) || !extract_ground_string(b, ub)) return nullptr;
        bool ok = false;
        if (name == smtlib::STR_CONTAINS) ok = ua.contains(ub);
        else if (name == smtlib::STR_PREFIXOF) ok = ub.starts_with(ua);
        else ok = ub.ends_with(ua);
        return ok ? env.th.true_term() : env.th.false_term();
    }
    if (name == smtlib::STR_INDEXOF && ps.size() == 3) {
        Term* s_t = eval_impl(env, ps[0]);
        Term* p_t = eval_impl(env, ps[1]);
        Term* i_t = eval_impl(env, ps[2]);
        strings::UString us, up;
        Rational ri;
        if (!extract_ground_string(s_t, us) || !extract_ground_string(p_t, up) ||
            !extract_ground_rational(i_t, ri) || !ri.is_integral()) {
            return nullptr;
        }
        if (ri.is_negative() || ri.numerator() > BigInt(static_cast<uint64_t>(us.size()))) {
            return mk_numeric_const(env.th, Rational::value_of(BigInt(-1)), env.th.int_sort());
        }
        auto pos = us.find(up, static_cast<size_t>(ri.numerator().to_i64()));
        const int64_t ans = pos.has_value() ? static_cast<int64_t>(*pos) : -1;
        return mk_numeric_const(env.th, Rational::value_of(BigInt(ans)), env.th.int_sort());
    }
    if ((name == smtlib::STR_REPLACE || name == smtlib::STR_REPLACE_ALL) && ps.size() == 3) {
        Term* s_t = eval_impl(env, ps[0]);
        Term* f_t = eval_impl(env, ps[1]);
        Term* t_t = eval_impl(env, ps[2]);
        strings::UString us, uf, ut;
        if (!extract_ground_string(s_t, us) || !extract_ground_string(f_t, uf) ||
            !extract_ground_string(t_t, ut)) {
            return nullptr;
        }
        if (uf.empty()) {
            if (name == smtlib::STR_REPLACE) return mk_string_const(env.th, ut.concat(us));
            return mk_string_const(env.th, us);
        }
        strings::KmpSft sft(uf, ut, name == smtlib::STR_REPLACE_ALL);
        return mk_string_const(env.th, sft.run(us));
    }
    if (name == smtlib::STR_TO_CODE && ps.size() == 1) {
        Term* s_t = eval_impl(env, ps[0]);
        strings::UString us;
        if (!extract_ground_string(s_t, us)) return nullptr;
        const int64_t code = (us.size() == 1) ? static_cast<int64_t>(us[0]) : -1;
        return mk_numeric_const(env.th, Rational::value_of(BigInt(code)), env.th.int_sort());
    }
    if (name == smtlib::STR_FROM_CODE && ps.size() == 1) {
        Term* c_t = eval_impl(env, ps[0]);
        Rational rc;
        if (!extract_ground_rational(c_t, rc) || !rc.is_integral()) return nullptr;
        if (rc.is_negative() || rc.numerator() > BigInt(static_cast<uint64_t>(strings::kMaxCodePoint))) {
            return mk_string_const(env.th, strings::UString{});
        }
        return mk_string_const(env.th,
                               strings::UString::from_char(static_cast<uint32_t>(rc.numerator().to_i64())));
    }
    if ((name == smtlib::STR_LT || name == smtlib::STR_LEQ) && ps.size() == 2) {
        Term* a = eval_impl(env, ps[0]);
        Term* b = eval_impl(env, ps[1]);
        strings::UString ua, ub;
        if (!extract_ground_string(a, ua) || !extract_ground_string(b, ub)) return nullptr;
        const bool ok = (name == smtlib::STR_LT) ? (ua < ub) : (ua <= ub);
        return ok ? env.th.true_term() : env.th.false_term();
    }
    if ((name == smtlib::STR_IN_RE || name == smtlib::STR_IN_RE_LEGACY) && ps.size() == 2) {
        Term* s_t = eval_impl(env, ps[0]);
        strings::UString us;
        if (!extract_ground_string(s_t, us)) return nullptr;
        strings::SymbolicDerive local_derive;
        strings::SymbolicDerive* d = env.derive ? env.derive : &local_derive;
        auto m = d->matches(us, ps[1]);
        if (!m.has_value()) return nullptr;
        return *m ? env.th.true_term() : env.th.false_term();
    }

    return nullptr;
}

double binary_entropy(double p) noexcept {
    if (p <= kEps || p >= 1.0 - kEps) return 0.0;
    return -(p * std::log2(p) + (1.0 - p) * std::log2(1.0 - p));
}

struct IceEntropyAcc {
    double num = 0.0;
    double den = 0.0;

    void add_pos(size_t n = 1) noexcept {
        num += static_cast<double>(n);
        den += static_cast<double>(n);
    }
    void add_neg(size_t n = 1) noexcept {
        den += static_cast<double>(n);
    }
    void add_unc(const IceData& data, SampleId sid) noexcept {
        double deg = data.sample_degree(sid);
        num += 0.5 + std::atan(deg) / kPi;
        den += 1.0;
    }
    double entropy() const noexcept {
        if (den <= 0.0) return 0.0;
        return binary_entropy(num / den);
    }
};

// Try to invert simple 1-variable arithmetic / constructor expressions for clause mining:
//   e.g. `arg = (+ x c)` -> `x = (- pred_var c)`
//        `arg = (- c x)` -> `x = (- c pred_var)`
//        `arg = (- x)`   -> `x = (- pred_var)`
bool try_invert_arith_var(Theory& th, Term* arg, Term* pred_var,
                          TermVariable*& out_clause_var, Term*& out_inv_expr) {
    arg = strip_annotations(arg);
    if (!arg || !arg->is_application()) return false;
    auto* app = arg->as_app();
    std::string_view fn = app->function()->name();
    auto ps = app->parameters();
    Sort* s = arg->sort()->real_sort();
    if (!s->is_numeric_sort()) return false;

    if (fn == smtlib::MINUS && ps.size() == 1 && ps[0]->is_variable()) {
        Sort* s1[1] = {s};
        out_clause_var = ps[0]->as_var();
        out_inv_expr = simplify_chc_term(th, th.term(th.get_function(smtlib::MINUS, s1), pred_var));
        return true;
    }
    if (fn == smtlib::PLUS && ps.size() == 2) {
        Rational c;
        Sort* s2[2] = {s, s};
        if (ps[0]->is_variable() && extract_ground_rational(ps[1], c)) {
            out_clause_var = ps[0]->as_var();
            out_inv_expr = simplify_chc_term(
                th, th.term(th.get_function(smtlib::MINUS, s2), pred_var, mk_numeric_const(th, c, s)));
            return true;
        }
        if (ps[1]->is_variable() && extract_ground_rational(ps[0], c)) {
            out_clause_var = ps[1]->as_var();
            out_inv_expr = simplify_chc_term(
                th, th.term(th.get_function(smtlib::MINUS, s2), pred_var, mk_numeric_const(th, c, s)));
            return true;
        }
    }
    if (fn == smtlib::MINUS && ps.size() == 2) {
        Rational c;
        Sort* s2[2] = {s, s};
        if (ps[0]->is_variable() && extract_ground_rational(ps[1], c)) {
            out_clause_var = ps[0]->as_var();
            out_inv_expr = simplify_chc_term(
                th, th.term(th.get_function(smtlib::PLUS, s2), pred_var, mk_numeric_const(th, c, s)));
            return true;
        }
        if (ps[1]->is_variable() && extract_ground_rational(ps[0], c)) {
            out_clause_var = ps[1]->as_var();
            out_inv_expr = simplify_chc_term(
                th, th.term(th.get_function(smtlib::MINUS, s2), mk_numeric_const(th, c, s), pred_var));
            return true;
        }
    }
    return false;
}

// Check if all free variables of `t` are present in `var_map`
bool all_vars_in_map(const Term* t, const std::unordered_map<TermVariable*, Term*>& var_map) {
    if (!t) return false;
    auto fvs = t->free_vars();
    if (fvs.empty()) return false; // Ground boolean constants are useless as qualifiers
    for (TermVariable* fv : fvs) {
        if (!var_map.count(fv)) return false;
    }
    return true;
}

bool prob_uses_dt_size(const ChcProblem& prob) {
    std::unordered_set<const Term*> vis;
    auto scan = [&](const Term* root) -> bool {
        if (!root) return false;
        std::vector<const Term*> stk{root};
        while (!stk.empty()) {
            const Term* t = stk.back();
            stk.pop_back();
            if (!t || !vis.insert(t).second) continue;
            if (t->is_application()) {
                auto* app = t->as_app();
                if (app->function()->name() == "_size" && app->num_params() == 1) return true;
                for (Term* p : app->parameters()) stk.push_back(p);
            } else if (t->is_let()) {
                for (Term* v : t->as_let()->values()) stk.push_back(v);
                stk.push_back(t->as_let()->subterm());
            } else if (t->is_annotated()) {
                stk.push_back(t->as_annot()->subterm());
            }
        }
        return false;
    };
    for (const HornClause& c : prob.clauses) {
        if (scan(c.constraint)) return true;
        if (c.head.has_value()) {
            for (Term* a : c.head->args) if (scan(a)) return true;
        }
        for (const RelApp& b : c.body) {
            for (Term* a : b.args) if (scan(a)) return true;
        }
    }
    return false;
}

Term* mk_arith_cmp(Theory& th, std::string_view op, Sort* s, Term* a, Term* b) {
    if (op == smtlib::EQUALS) return simplify_chc_term(th, th.mk_eq(a, b));
    Sort* s2[2] = {s, s};
    FunctionSymbol* f = th.get_function(op, s2);
    return f ? simplify_chc_term(th, th.term(f, a, b)) : nullptr;
}

Term* mk_arith_bin(Theory& th, std::string_view op, Sort* s, Term* a, Term* b) {
    Sort* s2[2] = {s, s};
    FunctionSymbol* f = th.get_function(op, s2);
    return f ? simplify_chc_term(th, th.term(f, a, b)) : nullptr;
}

} // namespace

// =========================================================================
// Public Evaluator & Gain API
// =========================================================================

static std::optional<bool> eval_qual_with_derive(Theory& th,
                                                 const RelSym& rel,
                                                 Term* qual,
                                                 const IceSample& sample,
                                                 strings::SymbolicDerive& derive) {
    EvalEnv env{th, rel, sample, {}, 0, &derive};
    Term* res = eval_impl(env, qual);
    if (res == th.true_term()) return true;
    if (res == th.false_term()) return false;
    return std::nullopt;
}

Term* eval_term_on_sample(Theory& th,
                          const RelSym& rel,
                          Term* term,
                          const IceSample& sample) {
    EvalEnv env{th, rel, sample, {}, 0, nullptr};
    return eval_impl(env, term);
}

std::optional<bool> eval_qual_on_sample(Theory& th,
                                        const RelSym& rel,
                                        Term* qual,
                                        const IceSample& sample) {
    Term* res = eval_term_on_sample(th, rel, qual, sample);
    if (res == th.true_term()) return true;
    if (res == th.false_term()) return false;
    return std::nullopt;
}

std::optional<double> compute_simple_gain(Theory& th,
                                          const RelSym& rel,
                                          const IceData& data,
                                          const IceCData& cdata,
                                          Term* qual) {
    const double n_pos = static_cast<double>(cdata.pos.size());
    const double n_neg = static_cast<double>(cdata.neg.size());
    const double card = n_pos + n_neg;
    if (card <= 0.0) return std::nullopt;

    strings::SymbolicDerive derive;
    double q_pos = 0.0, q_neg = 0.0, nq_pos = 0.0, nq_neg = 0.0, none = 0.0;
    for (SampleId sid : cdata.pos) {
        auto v = eval_qual_with_derive(th, rel, qual, data.sample(sid), derive);
        if (!v.has_value()) none += 1.0;
        else if (*v) q_pos += 1.0;
        else nq_pos += 1.0;
    }
    for (SampleId sid : cdata.neg) {
        auto v = eval_qual_with_derive(th, rel, qual, data.sample(sid), derive);
        if (!v.has_value()) none += 1.0;
        else if (*v) q_neg += 1.0;
        else nq_neg += 1.0;
    }

    const double q_sum = q_pos + q_neg;
    const double nq_sum = nq_pos + nq_neg;
    if (q_sum <= 0.0 || nq_sum <= 0.0) return std::nullopt;

    if (none == 0.0 &&
        ((q_pos == 0.0 && nq_pos > 0.0 && q_neg > 0.0 && nq_neg == 0.0) ||
         (q_pos > 0.0 && nq_pos == 0.0 && q_neg == 0.0 && nq_neg > 0.0))) {
        return 1.0;
    }

    const double my_ent = binary_entropy(n_pos / card);
    if (my_ent <= kEps) return 0.0;

    const double q_ent = binary_entropy(q_pos / q_sum);
    const double nq_ent = binary_entropy(nq_pos / nq_sum);
    const double known = q_sum + nq_sum;
    const double none_adj = none / card;
    double gain = (1.0 - none_adj) *
                  (my_ent - (q_sum * q_ent + nq_sum * nq_ent) / known) / my_ent;
    if (!std::isfinite(gain) || gain < 0.0) gain = 0.0;
    if (gain > 1.0) gain = 1.0;
    return gain;
}

std::optional<double> compute_ice_gain(Theory& th,
                                       const RelSym& rel,
                                       const IceData& data,
                                       const IceCData& cdata,
                                       Term* qual) {
    if (cdata.empty()) return std::nullopt;

    strings::SymbolicDerive derive;
    IceEntropyAcc q_ent, nq_ent;
    size_t q_pos = 0, nq_pos = 0, q_neg = 0, nq_neg = 0;
    double q_unc = 0.0, nq_unc = 0.0;
    double none_pn = 0.0;

    for (SampleId sid : cdata.pos) {
        auto v = eval_qual_with_derive(th, rel, qual, data.sample(sid), derive);
        if (!v.has_value()) none_pn += 1.0;
        else if (*v) ++q_pos;
        else ++nq_pos;
    }
    for (SampleId sid : cdata.neg) {
        auto v = eval_qual_with_derive(th, rel, qual, data.sample(sid), derive);
        if (!v.has_value()) none_pn += 1.0;
        else if (*v) ++q_neg;
        else ++nq_neg;
    }

    if (none_pn == 0.0 &&
        ((q_pos == 0 && nq_pos > 0 && q_neg > 0 && nq_neg == 0) ||
         (q_pos > 0 && nq_pos == 0 && q_neg == 0 && nq_neg > 0))) {
        return 1.0;
    }

    q_ent.add_pos(q_pos);
    q_ent.add_neg(q_neg);
    nq_ent.add_pos(nq_pos);
    nq_ent.add_neg(nq_neg);

    IceEntropyAcc my_ent_acc;
    my_ent_acc.add_pos(cdata.pos.size());
    my_ent_acc.add_neg(cdata.neg.size());

    for (SampleId sid : cdata.unc) {
        my_ent_acc.add_unc(data, sid);
        auto v = eval_qual_with_derive(th, rel, qual, data.sample(sid), derive);
        if (!v.has_value()) continue;
        if (*v) {
            q_unc += 1.0;
            q_ent.add_unc(data, sid);
        } else {
            nq_unc += 1.0;
            nq_ent.add_unc(data, sid);
        }
    }

    const double q_sum = static_cast<double>(q_pos + q_neg) + q_unc;
    const double nq_sum = static_cast<double>(nq_pos + nq_neg) + nq_unc;
    if (q_sum <= 0.0 || nq_sum <= 0.0) return std::nullopt;

    const double my_ent = my_ent_acc.entropy();
    if (my_ent <= kEps) return 0.0;

    const double known = q_sum + nq_sum;
    const double pn_tot = static_cast<double>(cdata.pos.size() + cdata.neg.size());
    const double none_adj = (pn_tot > 0.0) ? (none_pn / pn_tot) : 0.0;
    double gain = (1.0 - none_adj) *
                  (my_ent - (q_sum * q_ent.entropy() + nq_sum * nq_ent.entropy()) / known) / my_ent;
    if (!std::isfinite(gain) || gain < 0.0) gain = 0.0;
    if (gain > 1.0) gain = 1.0;
    return gain;
}

std::pair<IceCData, IceCData> split_cdata(Theory& th,
                                          const RelSym& rel,
                                          const IceData& data,
                                          const IceCData& cdata,
                                          Term* qual,
                                          bool& out_strict_progress) {
    IceCData q, nq;
    q.rel_id = cdata.rel_id;
    nq.rel_id = cdata.rel_id;
    q.pos.reserve(cdata.pos.size());
    nq.pos.reserve(cdata.pos.size());
    q.neg.reserve(cdata.neg.size());
    nq.neg.reserve(cdata.neg.size());
    q.unc.reserve(cdata.unc.size());
    nq.unc.reserve(cdata.unc.size());

    strings::SymbolicDerive derive;
    auto route = [&](const std::vector<SampleId>& src,
                     std::vector<SampleId>& dst_q,
                     std::vector<SampleId>& dst_nq) {
        for (SampleId sid : src) {
            auto v = eval_qual_with_derive(th, rel, qual, data.sample(sid), derive);
            if (!v.has_value()) {
                dst_q.push_back(sid);
                dst_nq.push_back(sid);
            } else if (*v) {
                dst_q.push_back(sid);
            } else {
                dst_nq.push_back(sid);
            }
        }
    };

    route(cdata.pos, q.pos, nq.pos);
    route(cdata.neg, q.neg, nq.neg);
    route(cdata.unc, q.unc, nq.unc);

    out_strict_progress = !q.empty() && !nq.empty() &&
                          q.total() < cdata.total() && nq.total() < cdata.total();
    return {std::move(q), std::move(nq)};
}

// =========================================================================
// IceQualStore (Mining & Normalization)
// =========================================================================

IceQualStore::IceQualStore(const ChcProblem& prob, const IceConfig& cfg)
    : prob_(prob),
      th_(*prob.th),
      cfg_(cfg),
      quals_(prob.rels.size()),
      qual_sets_(prob.rels.size()),
      param_sets_(prob.rels.size()) {
    for (size_t r = 0; r < prob.rels.size(); ++r) {
        const auto& ps = prob.rels[r].canonical_params;
        param_sets_[r].insert(ps.begin(), ps.end());
    }
}

Term* IceQualStore::normalize_qual(uint32_t rel_id, Term* q) const {
    if (!q || rel_id >= prob_.rels.size()) return nullptr;
    q = strip_annotations(simplify_chc_term(th_, q));
    if (!q || q == th_.true_term() || q == th_.false_term()) return nullptr;
    if (!q->sort()->real_sort()->is_bool_sort()) return nullptr;
    if (term_has_leaked_aux_symbol(q)) return nullptr;

    // Strip leading negation (DT considers both q and !q symmetrically)
    if (q->is_application() && q->as_app()->function()->name() == smtlib::NOT &&
        q->as_app()->num_params() == 1) {
        q = strip_annotations(q->as_app()->param(0));
        if (!q || q == th_.true_term() || q == th_.false_term()) return nullptr;
    }

    // Canonicalize comparisons (`>=` -> `<=`, `>` -> `<`, Int `< a b` -> `<= (+ a 1) b`, symmetric `=`)
    if (q->is_application()) {
        auto* app = q->as_app();
        std::string_view fn = app->function()->name();
        auto ps = app->parameters();
        if (ps.size() == 2 && ps[0]->sort()->is_numeric_sort()) {
            Sort* s = ps[0]->sort()->real_sort();
            Sort* s2[2] = {s, s};
            if (fn == smtlib::GEQ) {
                q = th_.term(th_.get_function(smtlib::LEQ, s2), ps[1], ps[0]);
            } else if (fn == smtlib::GT) {
                if (s->is_int_sort()) {
                    Term* rp1 = simplify_chc_term(
                        th_, th_.term(th_.get_function(smtlib::PLUS, s2), ps[1], th_.numeral(1, s)));
                    q = th_.term(th_.get_function(smtlib::LEQ, s2), rp1, ps[0]);
                } else {
                    q = th_.term(th_.get_function(smtlib::LT, s2), ps[1], ps[0]);
                }
            } else if (fn == smtlib::LT && s->is_int_sort()) {
                Term* lp1 = simplify_chc_term(
                    th_, th_.term(th_.get_function(smtlib::PLUS, s2), ps[0], th_.numeral(1, s)));
                q = th_.term(th_.get_function(smtlib::LEQ, s2), lp1, ps[1]);
            } else if (fn == smtlib::EQUALS && ps[0]->id() > ps[1]->id()) {
                q = th_.mk_eq(ps[1], ps[0]);
            }
        } else if (fn == smtlib::EQUALS && ps.size() == 2 && ps[0]->id() > ps[1]->id()) {
            q = th_.mk_eq(ps[1], ps[0]);
        } else if (fn == smtlib::DISTINCT && ps.size() == 2) {
            q = (ps[0]->id() <= ps[1]->id()) ? th_.mk_eq(ps[0], ps[1]) : th_.mk_eq(ps[1], ps[0]);
        }
    }

    q = simplify_chc_term(th_, q);
    if (!q || q == th_.true_term() || q == th_.false_term()) return nullptr;
    if (dag_size(q) > 96) return nullptr;

    // Must mention at least one canonical parameter and no foreign variables
    auto fvs = q->free_vars();
    if (fvs.empty()) return nullptr;
    for (TermVariable* fv : fvs) {
        if (!param_sets_[rel_id].count(fv)) return nullptr;
    }
    return q;
}

bool IceQualStore::insert(uint32_t rel_id, Term* qual) {
    if (rel_id >= quals_.size()) return false;
    if (quals_[rel_id].size() >= 1024u) return false;
    Term* norm = normalize_qual(rel_id, qual);
    if (!norm) return false;
    if (qual_sets_[rel_id].insert(norm).second) {
        quals_[rel_id].push_back(norm);
        ++total_quals_;
        return true;
    }
    return false;
}

bool IceQualStore::contains(uint32_t rel_id, Term* qual) const {
    if (rel_id >= qual_sets_.size()) return false;
    Term* norm = normalize_qual(rel_id, qual);
    return norm && qual_sets_[rel_id].count(norm) != 0;
}

void IceQualStore::mine_signature(uint32_t rel_id) {
    const RelSym& r = prob_.rels[rel_id];
    const auto& params = r.canonical_params;
    const size_t n = params.size();

    std::vector<Term*> bool_vars;
    for (size_t i = 0; i < n; ++i) {
        TermVariable* v = params[i];
        Sort* rs = v->sort()->real_sort();

        // Pairwise equalities for same-sort params (bounded for large arities)
        if (n <= 20) {
            for (size_t j = 0; j < i; ++j) {
                if (params[j]->sort()->real_sort()->equals_sort(rs)) {
                    insert(rel_id, th_.mk_eq(params[j], v));
                    if (rs->is_string_sort()) {
                        insert(rel_id, mk_str2(th_, smtlib::STR_PREFIXOF, params[j], v));
                        insert(rel_id, mk_str2(th_, smtlib::STR_PREFIXOF, v, params[j]));
                    }
                }
            }
        }

        if (rs->is_bool_sort()) {
            insert(rel_id, v);
            bool_vars.push_back(v);
        } else if (rs->is_int_sort()) {
            Term* zero = th_.numeral(0, rs);
            insert(rel_id, mk_arith_cmp(th_, smtlib::GEQ, rs, v, zero));
            insert(rel_id, mk_arith_cmp(th_, smtlib::LEQ, rs, v, zero));
            insert(rel_id, th_.mk_eq(v, zero));
        } else if (rs->is_real_sort()) {
            Term* zero = mk_numeric_const(th_, Rational::zero(), rs);
            insert(rel_id, mk_arith_cmp(th_, smtlib::GEQ, rs, v, zero));
            insert(rel_id, mk_arith_cmp(th_, smtlib::LEQ, rs, v, zero));
            insert(rel_id, th_.mk_eq(v, zero));
        } else if (rs->is_string_sort()) {
            Term* empty_s = th_.string_lit("");
            insert(rel_id, th_.mk_eq(v, empty_s));
            Term* len_v = mk_str1(th_, smtlib::STR_LEN, v);
            insert(rel_id, mk_arith_cmp(th_, smtlib::GEQ, th_.int_sort(), len_v, th_.numeral(1, th_.int_sort())));
        } else if (rs->is_datatype_sort()) {
            SortSymbol* dsym = rs->symbol();
            const auto& ctors = dsym->dt_constructors();
            for (size_t ci = 0; ci < ctors.size(); ++ci) {
                FunctionSymbol* tester = th_.instantiate_dt_tester(dsym, ctors[ci].name, rs);
                insert(rel_id, th_.term(tester, v));
                // Also mine Bool selectors guarded by constructor tester
                for (size_t si = 0; si < ctors[ci].selectors.size(); ++si) {
                    FunctionSymbol* sel = th_.instantiate_dt_selector(dsym, ci, si, rs->args());
                    if (sel->return_sort()->real_sort()->is_bool_sort()) {
                        insert(rel_id, th_.mk_and(th_.term(tester, v), th_.term(sel, v)));
                    }
                }
            }
        }
    }

    if (bool_vars.size() >= 2 && bool_vars.size() <= 6) {
        insert(rel_id, mk_conj(th_, bool_vars));
        insert(rel_id, mk_disj(th_, bool_vars));
    }
}

void IceQualStore::mine_arith_combinations(uint32_t rel_id, const std::vector<Term*>& atoms) {
    // HoIce `qual_of_terms`: combine pairs of linear comparisons (<=, <, =) by adding / subtracting
    // to expose relational qualifiers like `x + y <= c` or `x - y = c`.
    struct ArithAtom {
        std::string_view op;
        Sort* sort;
        Term* lhs;
        Term* rhs;
        size_t nvars;
    };
    std::vector<ArithAtom> aatoms;
    aatoms.reserve(atoms.size());
    for (Term* t : atoms) {
        if (!t || !t->is_application()) continue;
        auto* app = t->as_app();
        std::string_view fn = app->function()->name();
        auto ps = app->parameters();
        if (ps.size() != 2 || !ps[0]->sort()->is_numeric_sort()) continue;
        if (fn != smtlib::LEQ && fn != smtlib::LT && fn != smtlib::GEQ &&
            fn != smtlib::GT && fn != smtlib::EQUALS) {
            continue;
        }
        Sort* s = ps[0]->sort()->real_sort();
        // Orient as `lhs <= rhs`, `lhs < rhs`, or `lhs = rhs`
        std::string_view op = fn;
        Term* l = ps[0];
        Term* r = ps[1];
        if (fn == smtlib::GEQ) { op = smtlib::LEQ; std::swap(l, r); }
        else if (fn == smtlib::GT) { op = smtlib::LT; std::swap(l, r); }
        aatoms.push_back(ArithAtom{op, s, l, r, t->free_vars().size()});
        if (aatoms.size() >= 32u) break;
    }

    const size_t n = aatoms.size();
    const bool small_prob = (prob_.clauses.size() < 35u);
    for (size_t i = 0; i < n; ++i) {
        for (size_t j = i + 1; j < n; ++j) {
            const auto& a = aatoms[i];
            const auto& b = aatoms[j];
            if (!a.sort->equals_sort(b.sort)) continue;

            auto try_combine = [&](Term* nlhs, Term* nrhs, std::string_view op) {
                Term* q = mk_arith_cmp(th_, op, a.sort, nlhs, nrhs);
                if (!q) return;
                size_t nv = q->free_vars().size();
                if (small_prob || nv <= 2u || nv < a.nvars + b.nvars) {
                    insert(rel_id, q);
                }
            };

            // Add: (l1 op1 r1) + (l2 op2 r2) => (l1 + l2) op (r1 + r2)
            std::string_view add_op = smtlib::LEQ;
            if (a.op == smtlib::EQUALS && b.op == smtlib::EQUALS) add_op = smtlib::EQUALS;
            else if (a.op == smtlib::LT || b.op == smtlib::LT) add_op = smtlib::LT;
            try_combine(mk_arith_bin(th_, smtlib::PLUS, a.sort, a.lhs, b.lhs),
                        mk_arith_bin(th_, smtlib::PLUS, a.sort, a.rhs, b.rhs),
                        add_op);

            // Subtract when one is equality: (l2 - l1) op (r2 - r1)
            if (a.op == smtlib::EQUALS) {
                try_combine(mk_arith_bin(th_, smtlib::MINUS, a.sort, b.lhs, a.lhs),
                            mk_arith_bin(th_, smtlib::MINUS, a.sort, b.rhs, a.rhs),
                            b.op);
            } else if (b.op == smtlib::EQUALS) {
                try_combine(mk_arith_bin(th_, smtlib::MINUS, a.sort, a.lhs, b.lhs),
                            mk_arith_bin(th_, smtlib::MINUS, a.sort, a.rhs, b.rhs),
                            a.op);
            }
        }
    }
}

void IceQualStore::mine_clause(const HornClause& clause) {
    auto process_app = [&](const RelApp& app) {
        const uint32_t rid = app.rel_id;
        const auto& params = prob_.rels[rid].canonical_params;
        std::unordered_map<TermVariable*, Term*> cvar_to_pexpr;
        std::vector<std::pair<TermVariable*, Term*>> non_var_args;
        std::vector<Term*> app_quals;

        for (size_t i = 0; i < app.args.size() && i < params.size(); ++i) {
            Term* arg = strip_annotations(app.args[i]);
            TermVariable* pvar = params[i];
            if (!arg) continue;

            if (arg->is_variable()) {
                TermVariable* cv = arg->as_var();
                if (auto it = cvar_to_pexpr.find(cv); it != cvar_to_pexpr.end()) {
                    Term* eq = th_.mk_eq(pvar, it->second);
                    app_quals.push_back(eq);
                    insert(rid, eq);
                } else {
                    cvar_to_pexpr.emplace(cv, pvar);
                }
            } else {
                non_var_args.emplace_back(pvar, arg);

                // HoIce modulo pattern: `(* k e)` or `(+ (* k e) r)` -> `(= (mod pvar k) (mod r k))`
                if (arg->sort()->real_sort()->is_int_sort() && arg->is_application()) {
                    Term* maybe_mul = arg;
                    Rational add_off = Rational::zero();
                    auto* aapp = arg->as_app();
                    if (aapp->function()->name() == smtlib::PLUS && aapp->num_params() == 2) {
                        Rational c0, c1;
                        if (extract_ground_rational(aapp->param(0), c0)) {
                            add_off = c0;
                            maybe_mul = aapp->param(1);
                        } else if (extract_ground_rational(aapp->param(1), c1)) {
                            add_off = c1;
                            maybe_mul = aapp->param(0);
                        } else {
                            maybe_mul = nullptr;
                        }
                    }
                    if (maybe_mul && maybe_mul->is_application() &&
                        maybe_mul->as_app()->function()->name() == smtlib::MUL &&
                        maybe_mul->as_app()->num_params() == 2) {
                        auto* mapp = maybe_mul->as_app();
                        Rational k;
                        bool has_k = extract_ground_rational(mapp->param(0), k) ||
                                     extract_ground_rational(mapp->param(1), k);
                        if (has_k && k.is_integral()) {
                            BigInt ak = k.numerator().abs();
                            if (ak >= BigInt(2) && ak <= BigInt(64)) {
                                Sort* is = th_.int_sort();
                                Sort* i2[2] = {is, is};
                                FunctionSymbol* mod_f = th_.get_function(smtlib::MOD, i2);
                                if (mod_f) {
                                    BigInt rem = BigInt::smt_mod(add_off.numerator(), ak);
                                    Term* mod_t = th_.term(mod_f, pvar, th_.numeral(ak, is));
                                    insert(rid, th_.mk_eq(mod_t, th_.numeral(rem, is)));
                                }
                            }
                        }
                    }
                }

                // Invert simple linear expressions
                TermVariable* inv_cv = nullptr;
                Term* inv_expr = nullptr;
                if (try_invert_arith_var(th_, arg, pvar, inv_cv, inv_expr)) {
                    if (auto it = cvar_to_pexpr.find(inv_cv); it != cvar_to_pexpr.end()) {
                        Term* eq = th_.mk_eq(it->second, inv_expr);
                        app_quals.push_back(eq);
                        insert(rid, eq);
                    } else {
                        cvar_to_pexpr.emplace(inv_cv, inv_expr);
                    }
                }

                // Invert ADT constructor application `(C a_0 ... a_{m-1})`
                if (arg->is_application() && arg->as_app()->function()->is_constructor()) {
                    auto* capp = arg->as_app();
                    Sort* ds = arg->sort()->real_sort();
                    SortSymbol* dsym = ds->symbol();
                    std::string_view cname = capp->function()->name();
                    FunctionSymbol* tester = th_.instantiate_dt_tester(dsym, cname, ds);
                    Term* tst = th_.term(tester, pvar);
                    app_quals.push_back(tst);
                    insert(rid, tst);
                    const auto& ctors = dsym->dt_constructors();
                    for (size_t ci = 0; ci < ctors.size(); ++ci) {
                        if (ctors[ci].name != cname) continue;
                        for (size_t si = 0; si < ctors[ci].selectors.size() && si < capp->num_params(); ++si) {
                            Term* ca = strip_annotations(capp->param(si));
                            if (ca && ca->is_variable()) {
                                FunctionSymbol* sel = th_.instantiate_dt_selector(dsym, ci, si, ds->args());
                                Term* sel_t = th_.term(sel, pvar);
                                TermVariable* cv = ca->as_var();
                                if (!cvar_to_pexpr.count(cv)) {
                                    cvar_to_pexpr.emplace(cv, sel_t);
                                }
                            }
                        }
                        break;
                    }
                }
            }
        }

        // Emit equalities for non-variable args expressible in terms of mapped variables
        for (const auto& [pvar, arg] : non_var_args) {
            bool all_ok = true;
            for (TermVariable* fv : arg->free_vars()) {
                if (!cvar_to_pexpr.count(fv)) { all_ok = false; break; }
            }
            if (all_ok) {
                Term* sub = simplify_chc_term(th_, substitute_term(th_, arg, cvar_to_pexpr));
                Term* eq = th_.mk_eq(pvar, sub);
                app_quals.push_back(eq);
                insert(rid, eq);
            }
        }

        if (cvar_to_pexpr.empty() || !clause.constraint || clause.constraint == th_.true_term()) {
            return;
        }

        // Traverse clause constraint, collecting top-level conjuncts and Boolean sub-atoms
        std::vector<Term*> top_conjs;
        flatten_conjunction(clause.constraint, top_conjs);
        std::vector<Term*> mapped_top;
        std::vector<Term*> mapped_atoms;
        std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen_sub;

        for (Term* top : top_conjs) {
            if (all_vars_in_map(top, cvar_to_pexpr)) {
                Term* mt = simplify_chc_term(th_, substitute_term(th_, top, cvar_to_pexpr));
                if (mt && mt != th_.true_term() && mt != th_.false_term()) {
                    mapped_top.push_back(mt);
                    mapped_atoms.push_back(mt);
                    insert(rid, mt);
                }
            }

            std::vector<Term*> stk{top};
            while (!stk.empty()) {
                Term* cur = strip_annotations(stk.back());
                stk.pop_back();
                if (!cur || !seen_sub.insert(cur).second) continue;

                if (cur->is_application()) {
                    auto* a = cur->as_app();
                    std::string_view fn = a->function()->name();
                    if (fn == smtlib::AND || fn == smtlib::OR || fn == smtlib::NOT ||
                        fn == smtlib::IMPLIES || fn == smtlib::XOR) {
                        for (Term* p : a->parameters()) stk.push_back(p);
                        continue;
                    }
                    if (fn == smtlib::ITE && a->num_params() == 3) {
                        stk.push_back(a->param(0));
                        if (a->sort()->real_sort()->is_bool_sort()) {
                            stk.push_back(a->param(1));
                            stk.push_back(a->param(2));
                        }
                        continue;
                    }
                }
                if (cur->sort()->real_sort()->is_bool_sort() && all_vars_in_map(cur, cvar_to_pexpr)) {
                    Term* mt = simplify_chc_term(th_, substitute_term(th_, cur, cvar_to_pexpr));
                    if (mt && mt != th_.true_term() && mt != th_.false_term()) {
                        mapped_atoms.push_back(mt);
                        insert(rid, mt);
                    }
                }
            }
        }

        if (cfg_.mine_conjunctions && prob_.clauses.size() < 500u) {
            if (app_quals.size() >= 2 && app_quals.size() <= 8) {
                insert(rid, mk_conj(th_, app_quals));
            }
            if (mapped_top.size() >= 2 && mapped_top.size() <= 8) {
                insert(rid, mk_conj(th_, mapped_top));
            }
            if (!app_quals.empty() && !mapped_top.empty() &&
                app_quals.size() + mapped_top.size() <= 8) {
                std::vector<Term*> both = app_quals;
                both.insert(both.end(), mapped_top.begin(), mapped_top.end());
                insert(rid, mk_conj(th_, both));
            }
        }

        if (mapped_atoms.size() >= 2) {
            mine_arith_combinations(rid, mapped_atoms);
        }
    };

    for (const RelApp& b : clause.body) process_app(b);
    if (clause.head.has_value()) process_app(*clause.head);
}

void IceQualStore::mine_initial(const std::vector<RelAffineInvariant>* karr_invs,
                                const TimeoutHandler* timeout) {
    // 1. Always import caller-provided seed qualifiers (Preprocessor, Spacer, CEGAR)
    for (const auto& [rid, qlist] : cfg_.initial_quals) {
        if (rid >= quals_.size()) continue;
        for (Term* q : qlist) {
            if (!q) continue;
            std::vector<Term*> flat;
            flatten_conjunction(q, flat);
            for (Term* f : flat) insert(rid, f);
            if (flat.size() > 1 && flat.size() <= 6) insert(rid, q);
        }
    }

    if (!cfg_.mine_qualifiers) return;

    // 2. Signature & clause mining
    for (uint32_t r = 0; r < prob_.rels.size(); ++r) {
        if (is_timed_out(timeout)) return;
        mine_signature(r);
    }
    for (const HornClause& c : prob_.clauses) {
        if (is_timed_out(timeout)) return;
        mine_clause(c);
    }

    // 2b. Compact string literal repetition / prefix mining (e.g. PCP / protocol tokens)
    if (prob_.has_strings() && !is_timed_out(timeout)) {
        std::vector<std::string> lits;
        std::unordered_set<std::string> seen;
        std::unordered_set<const Term*> vis;
        auto scan = [&](const Term* root) {
            if (!root) return;
            std::vector<const Term*> stk{root};
            while (!stk.empty() && lits.size() < 16u) {
                const Term* t = stk.back();
                stk.pop_back();
                if (!t || !vis.insert(t).second) continue;
                if (t->is_constant() && t->as_const()->is_string()) {
                    const auto u = strings::from_utf8(t->as_const()->raw_string());
                    if (u.size() >= 2 && u.size() <= 8) {
                        std::string canon = strings::to_utf8(u);
                        if (seen.insert(canon).second) lits.push_back(std::move(canon));
                    }
                } else if (t->is_application()) {
                    for (Term* p : t->as_app()->parameters()) stk.push_back(p);
                } else if (t->is_let()) {
                    for (Term* v : t->as_let()->values()) stk.push_back(v);
                    stk.push_back(t->as_let()->subterm());
                } else if (t->is_annotated()) {
                    stk.push_back(t->as_annot()->subterm());
                }
            }
        };
        for (const HornClause& c : prob_.clauses) {
            scan(c.constraint);
            if (c.head.has_value()) {
                for (Term* a : c.head->args) scan(a);
            }
            for (const RelApp& b : c.body) {
                for (Term* a : b.args) scan(a);
            }
        }
        if (!lits.empty() && lits.size() <= 12u) {
            for (uint32_t r = 0; r < prob_.rels.size(); ++r) {
                for (TermVariable* p : prob_.rels[r].canonical_params) {
                    if (!p->sort()->real_sort()->is_string_sort()) continue;
                    for (const std::string& lit_s : lits) {
                        Term* lt = th_.string_lit(lit_s);
                        Term* re_plus = mk_str1(th_, smtlib::RE_PLUS, mk_str1(th_, smtlib::STR_TO_RE, lt));
                        insert(r, mk_str2(th_, smtlib::STR_IN_RE, p, re_plus));
                    }
                }
            }
        }
    }

    // 3. Karr affine invariants (either precomputed by ChcSolver or computed locally)
    if (cfg_.use_karr_invariants && (prob_.has_ints() || prob_.has_reals()) &&
        !prob_.has_bv() && prob_.rels.size() <= 128 && !is_timed_out(timeout)) {
        std::vector<RelAffineInvariant> local_karr;
        const std::vector<RelAffineInvariant>* kp = karr_invs;
        if (!kp) {
            local_karr = KarrAffineAnalyzer::analyze(prob_, timeout);
            kp = &local_karr;
        }
        auto exported = KarrAffineAnalyzer::export_invariants(
            prob_, *kp, /*include_unreachable_false=*/false);
        for (const auto& [rid, invs] : exported) {
            for (Term* inv : invs) insert(rid, inv);
        }
    }

    // 4. Numerical interval mining
    if (cfg_.use_interval_mining && (prob_.has_ints() || prob_.has_reals()) &&
        !prob_.has_bv() && prob_.rels.size() <= 128 && !is_timed_out(timeout)) {
        PredStore tmp(prob_);
        IntervalPropagator::mine_predicates(prob_, tmp, /*run_karr=*/false);
        for (uint32_t r = 0; r < prob_.rels.size(); ++r) {
            for (Term* p : tmp.preds(r)) insert(r, p);
        }
    }
}

std::optional<std::pair<Term*, double>> IceQualStore::find_best_qual(
    uint32_t rel_id,
    const IceData& data,
    const IceCData& cdata,
    bool simple_gain,
    double pivot,
    std::mt19937_64& rng,
    const TimeoutHandler* timeout) const {
    if (rel_id >= quals_.size() || quals_[rel_id].empty()) return std::nullopt;
    const RelSym& rel = prob_.rels[rel_id];
    const auto& qlist = quals_[rel_id];

    // Randomize inspection order (HoIce rand_quals) to break bias across iterations
    std::vector<size_t> order(qlist.size());
    for (size_t i = 0; i < qlist.size(); ++i) order[i] = i;
    std::shuffle(order.begin(), order.end(), rng);

    const bool prefer_general = prob_.has_strings();
    auto gen_rank = [&](Term* q) -> int {
        if (!prefer_general || !q || !q->is_application()) return 0;
        auto* a = q->as_app();
        std::string_view fn = a->function()->name();
        if (fn == smtlib::EQUALS && a->num_params() == 2) {
            Term* p0 = strip_annotations(a->param(0));
            Term* p1 = strip_annotations(a->param(1));
            // Penalize exact string-literal equalities with len >= 2 and exact length equalities
            // so ICE-DT prefers generalizing regex / prefix / inequality splits over memorization.
            auto check_str_lit = [](Term* t) -> int {
                if (!t || !t->is_constant() || !t->as_const()->is_string()) return -1;
                return static_cast<int>(strings::from_utf8(t->as_const()->raw_string()).size());
            };
            const int l0 = check_str_lit(p0);
            const int l1 = check_str_lit(p1);
            if (l0 >= 2 || l1 >= 2) return 3;
            if (l0 == 0 || l1 == 0) return 1;
            if ((p0 && p0->is_application() && p0->as_app()->function()->name() == smtlib::STR_LEN) ||
                (p1 && p1->is_application() && p1->as_app()->function()->name() == smtlib::STR_LEN)) {
                return 2;
            }
            return 0;
        }
        if (fn == smtlib::STR_IN_RE || fn == smtlib::STR_IN_RE_LEGACY) return 0;
        return 1;
    };

    std::optional<std::pair<Term*, double>> best;
    int best_rank = 100;
    for (size_t idx : order) {
        if (is_timed_out(timeout)) break;
        Term* q = qlist[idx];
        auto g = simple_gain
                     ? compute_simple_gain(th_, rel, data, cdata, q)
                     : compute_ice_gain(th_, rel, data, cdata, q);
        if (!g.has_value()) continue;

        const double gv = *g;
        const int rk = gen_rank(q);
        if (gv >= 0.9999 && (!prefer_general || rk == 0)) {
            return std::make_pair(q, gv);
        }
        if (!prefer_general && gv >= pivot && gv > 0.0) {
            return std::make_pair(q, gv);
        }
        if (!best.has_value() || gv > best->second + kEps ||
            (std::abs(gv - best->second) <= kEps &&
             (rk < best_rank || (rk == best_rank && dag_size(q) < dag_size(best->first))))) {
            best = std::make_pair(q, gv);
            best_rank = rk;
        }
    }
    return best;
}

// =========================================================================
// IceSynth (Sample-Driven Multi-Level Theory Qualifier Synthesis)
// =========================================================================

IceSynth::IceSynth(const ChcProblem& prob, const IceConfig& cfg)
    : prob_(prob),
      th_(*prob.th),
      cfg_(cfg),
      has_size_fun_(prob_uses_dt_size(prob)),
      has_strings_(prob.has_strings()) {
    if (has_strings_) {
        std::unordered_set<std::string> seen;
        std::unordered_set<const Term*> vis;
        auto scan = [&](const Term* root) {
            if (!root) return;
            std::vector<const Term*> stk{root};
            while (!stk.empty() && str_vocab_utf8_.size() < 64u) {
                const Term* t = stk.back();
                stk.pop_back();
                if (!t || !vis.insert(t).second) continue;
                if (t->is_constant() && t->as_const()->is_string()) {
                    const auto u = strings::from_utf8(t->as_const()->raw_string());
                    std::string canon = strings::to_utf8(u);
                    if (u.size() <= 16 && seen.insert(canon).second) {
                        str_vocab_utf8_.push_back(std::move(canon));
                    }
                } else if (t->is_application()) {
                    for (Term* p : t->as_app()->parameters()) stk.push_back(p);
                } else if (t->is_let()) {
                    for (Term* v : t->as_let()->values()) stk.push_back(v);
                    stk.push_back(t->as_let()->subterm());
                } else if (t->is_annotated()) {
                    stk.push_back(t->as_annot()->subterm());
                }
            }
        };
        for (const HornClause& c : prob_.clauses) {
            scan(c.constraint);
            if (c.head.has_value()) {
                for (Term* a : c.head->args) scan(a);
            }
            for (const RelApp& b : c.body) {
                for (Term* a : b.args) scan(a);
            }
        }
    }
}

void IceSynth::project_to_arith(uint32_t rel_id,
                                const IceSample& sample,
                                Sort* target_sort,
                                std::vector<std::pair<Term*, Rational>>& out) {
    const RelSym& rel = prob_.rels[rel_id];
    const auto& params = rel.canonical_params;
    const bool want_int = target_sort->is_int_sort();
    const bool want_real = target_sort->is_real_sort();

    for (size_t i = 0; i < params.size() && i < sample.vals.size(); ++i) {
        TermVariable* v = params[i];
        Term* val = sample.vals[i];
        if (!val) continue;
        Sort* vs = v->sort()->real_sort();

        if (vs->equals_sort(target_sort)) {
            Rational r;
            if (extract_ground_rational(val, r)) {
                out.emplace_back(v, r);
            }
        } else if (want_real && vs->is_int_sort()) {
            Rational r;
            if (extract_ground_rational(val, r)) {
                out.emplace_back(th_.term(th_.get_to_real_fun(), v), r);
            }
        } else if (want_int && vs->is_string_sort()) {
            strings::UString u;
            if (extract_ground_string(val, u)) {
                Term* len_v = mk_str1(th_, smtlib::STR_LEN, v);
                out.emplace_back(len_v, Rational::value_of(BigInt(static_cast<uint64_t>(u.size()))));
            }
        } else if (want_int && vs->is_real_sort()) {
            Rational r;
            if (extract_ground_rational(val, r)) {
                out.emplace_back(th_.term(th_.get_to_int_fun(), v), r.floor());
            }
        } else if (vs->is_datatype_sort() && val->is_application() &&
                   val->as_app()->function()->is_constructor()) {
            // Project matching ADT selectors of target numeric sort (HoIce AdtSynth::project_val)
            auto* dapp = val->as_app();
            SortSymbol* dsym = vs->symbol();
            std::string_view cname = dapp->function()->name();
            const auto& ctors = dsym->dt_constructors();
            for (size_t ci = 0; ci < ctors.size(); ++ci) {
                if (ctors[ci].name != cname) continue;
                for (size_t si = 0; si < ctors[ci].selectors.size() && si < dapp->num_params(); ++si) {
                    FunctionSymbol* sel = th_.instantiate_dt_selector(dsym, ci, si, vs->args());
                    if (sel->return_sort()->real_sort()->equals_sort(target_sort)) {
                        Rational r;
                        if (extract_ground_rational(dapp->param(si), r)) {
                            out.emplace_back(th_.term(sel, v), r);
                        }
                    }
                }
                break;
            }
            // Project `_size(v)` to Int if problem uses `_size`
            if (want_int && has_size_fun_) {
                BigInt sz;
                if (compute_ground_dt_size(val, sz)) {
                    Term* a1[1] = {v};
                    out.emplace_back(th_.term("_size", a1), Rational::value_of(sz));
                }
            }
        }
    }
}

bool IceSynth::synth_arith_n_terms(const std::vector<std::pair<Term*, Rational>>& items,
                                   Sort* sort,
                                   size_t n_terms,
                                   const std::function<bool(Term*)>& emit) {
    if (items.size() < n_terms || n_terms == 0 || n_terms > 3) return false;
    const size_t cap = (n_terms == 1) ? items.size()
                     : (n_terms == 2) ? std::min<size_t>(items.size(), 12u)
                                      : std::min<size_t>(items.size(), 7u);

    auto emit_triple = [&](Term* lhs, const Rational& rhs_val) -> bool {
        Term* rhs = mk_numeric_const(th_, rhs_val, sort);
        if (!rhs) return false;
        if (emit(mk_arith_cmp(th_, smtlib::EQUALS, sort, lhs, rhs))) return true;
        if (emit(mk_arith_cmp(th_, smtlib::GEQ, sort, lhs, rhs))) return true;
        if (emit(mk_arith_cmp(th_, smtlib::LEQ, sort, lhs, rhs))) return true;
        return false;
    };

    if (n_terms == 1) {
        for (size_t i = 0; i < cap; ++i) {
            if (emit_triple(items[i].first, items[i].second)) return true;
        }
        return false;
    }

    if (n_terms == 2) {
        for (size_t i = 0; i < cap; ++i) {
            for (size_t j = i + 1; j < cap; ++j) {
                Term* sum = mk_arith_bin(th_, smtlib::PLUS, sort, items[i].first, items[j].first);
                if (sum && emit_triple(sum, items[i].second + items[j].second)) return true;

                Term* diff = mk_arith_bin(th_, smtlib::MINUS, sort, items[i].first, items[j].first);
                if (diff && emit_triple(diff, items[i].second - items[j].second)) return true;
            }
        }
        return false;
    }

    // n_terms == 3 (HoIce arith_synth_three_terms: 4 independent sign patterns up to negation)
    for (size_t i = 0; i < cap; ++i) {
        for (size_t j = i + 1; j < cap; ++j) {
            for (size_t k = j + 1; k < cap; ++k) {
                const auto& [t0, v0] = items[i];
                const auto& [t1, v1] = items[j];
                const auto& [t2, v2] = items[k];
                // t0 + t1 + t2
                Term* s01 = mk_arith_bin(th_, smtlib::PLUS, sort, t0, t1);
                Term* d01 = mk_arith_bin(th_, smtlib::MINUS, sort, t0, t1);
                if (s01) {
                    Term* ppp = mk_arith_bin(th_, smtlib::PLUS, sort, s01, t2);
                    if (ppp && emit_triple(ppp, v0 + v1 + v2)) return true;
                    Term* ppm = mk_arith_bin(th_, smtlib::MINUS, sort, s01, t2);
                    if (ppm && emit_triple(ppm, v0 + v1 - v2)) return true;
                }
                if (d01) {
                    Term* pmp = mk_arith_bin(th_, smtlib::PLUS, sort, d01, t2);
                    if (pmp && emit_triple(pmp, v0 - v1 + v2)) return true;
                    Term* pmm = mk_arith_bin(th_, smtlib::MINUS, sort, d01, t2);
                    if (pmm && emit_triple(pmm, v0 - v1 - v2)) return true;
                }
            }
        }
    }
    return false;
}

bool IceSynth::synth_arith_scaled(const std::vector<std::pair<Term*, Rational>>& items,
                                  Sort* sort,
                                  const std::function<bool(Term*)>& emit) {
    const size_t cap = std::min<size_t>(items.size(), 10u);
    const bool is_int = sort->is_int_sort();
    Term* zero = mk_numeric_const(th_, Rational::zero(), sort);
    Sort* s2[2] = {sort, sort};

    // HoIce `non_lin_int_synth` / `non_lin_real_synth`: scaled pairwise relations
    for (size_t i = 0; i < cap; ++i) {
        if (items[i].second.is_zero()) continue;
        for (size_t j = 0; j < cap; ++j) {
            if (i == j || items[j].second.is_zero()) continue;
            if (is_int) {
                BigInt vi = items[i].second.numerator();
                BigInt vj = items[j].second.numerator();
                BigInt q = vi / vj;
                BigInt r = vi % vj;
                if (q.is_zero() || q.abs() > BigInt(16)) continue;
                Term* qt = mk_arith_bin(th_, smtlib::MUL, sort, mk_numeric_const(th_, Rational::value_of(q), sort), items[j].first);
                Term* lhs = mk_arith_bin(th_, smtlib::MINUS, sort, items[i].first, qt);
                Term* rhs = mk_numeric_const(th_, Rational::value_of(r), sort);
                if (!lhs || !rhs) continue;
                if (emit(mk_arith_cmp(th_, smtlib::EQUALS, sort, lhs, rhs))) return true;
                if (emit(mk_arith_cmp(th_, smtlib::GEQ, sort, lhs, rhs))) return true;
                if (emit(mk_arith_cmp(th_, smtlib::LEQ, sort, lhs, rhs))) return true;
            } else {
                Rational coeff = items[i].second / items[j].second;
                if (coeff.is_zero() || coeff.numerator().abs() > BigInt(16) || coeff.denominator() > BigInt(16)) {
                    continue;
                }
                Term* ct = mk_arith_bin(th_, smtlib::MUL, sort, mk_numeric_const(th_, coeff, sort), items[j].first);
                Term* lhs = mk_arith_bin(th_, smtlib::MINUS, sort, items[i].first, ct);
                if (!lhs) continue;
                if (emit(mk_arith_cmp(th_, smtlib::EQUALS, sort, lhs, zero))) return true;
                if (emit(mk_arith_cmp(th_, smtlib::GEQ, sort, lhs, zero))) return true;
                if (emit(mk_arith_cmp(th_, smtlib::LEQ, sort, lhs, zero))) return true;
            }
        }
    }

    // Small-modulus parity/divisibility qualifiers for Int variables (mod v k = r, k in {2, 3, 4})
    if (is_int) {
        FunctionSymbol* mod_f = th_.get_function(smtlib::MOD, s2);
        if (mod_f) {
            static constexpr int64_t kMods[] = {2, 3, 4};
            for (size_t i = 0; i < cap; ++i) {
                BigInt vi = items[i].second.numerator();
                for (int64_t m : kMods) {
                    BigInt rem = BigInt::smt_mod(vi, BigInt(m));
                    Term* mt = th_.term(mod_f, items[i].first, th_.numeral(m, sort));
                    if (emit(th_.mk_eq(mt, th_.numeral(rem, sort)))) return true;
                }
            }
        }
    }
    return false;
}

bool IceSynth::synth_adt(uint32_t rel_id,
                         const IceSample& sample,
                         const std::function<bool(Term*)>& emit) {
    const RelSym& rel = prob_.rels[rel_id];
    const auto& params = rel.canonical_params;
    for (size_t i = 0; i < params.size() && i < sample.vals.size(); ++i) {
        TermVariable* v = params[i];
        Term* val = sample.vals[i];
        if (!val) continue;
        Sort* vs = v->sort()->real_sort();
        if (!vs->is_datatype_sort()) continue;

        // Constant equality `v = val`
        if (emit(th_.mk_eq(v, val))) return true;

        // Constructor tester + nested depth-1 testers & equalities
        if (val->is_application() && val->as_app()->function()->is_constructor()) {
            auto* dapp = val->as_app();
            SortSymbol* dsym = vs->symbol();
            std::string_view cname = dapp->function()->name();
            FunctionSymbol* tester = th_.instantiate_dt_tester(dsym, cname, vs);
            Term* is_c = th_.term(tester, v);
            if (emit(is_c)) return true;

            const auto& ctors = dsym->dt_constructors();
            for (size_t ci = 0; ci < ctors.size(); ++ci) {
                if (ctors[ci].name != cname) continue;
                for (size_t si = 0; si < ctors[ci].selectors.size() && si < dapp->num_params(); ++si) {
                    FunctionSymbol* sel = th_.instantiate_dt_selector(dsym, ci, si, vs->args());
                    Term* sel_v = th_.term(sel, v);
                    Term* field_val = dapp->param(si);
                    Sort* fs = sel->return_sort()->real_sort();
                    if (fs->is_bool_sort()) {
                        if (emit(th_.mk_and(is_c, sel_v))) return true;
                    } else if (fs->is_datatype_sort() && field_val->is_application() &&
                               field_val->as_app()->function()->is_constructor()) {
                        FunctionSymbol* sub_tst = th_.instantiate_dt_tester(
                            fs->symbol(), field_val->as_app()->function()->name(), fs);
                        if (emit(th_.mk_and(is_c, th_.term(sub_tst, sel_v)))) return true;
                    }
                    // Guarded field equality `((_ is C) v) /\ (= (sel v) field_val)`
                    if (emit(th_.mk_and(is_c, th_.mk_eq(sel_v, field_val)))) return true;
                }
                break;
            }
        }

        // Pairwise equalities with earlier ADT params of the same sort
        for (size_t j = 0; j < i; ++j) {
            if (params[j]->sort()->real_sort()->equals_sort(vs)) {
                if (emit(th_.mk_eq(params[j], v))) return true;
            }
        }
    }
    return false;
}

bool IceSynth::synth_strings(uint32_t rel_id,
                             const IceData& data,
                             const IceCData& cdata,
                             const std::function<bool(Term*)>& emit) {
    const RelSym& rel = prob_.rels[rel_id];
    const auto& params = rel.canonical_params;
    strings::SymbolicDerive derive;

    for (size_t col = 0; col < params.size(); ++col) {
        TermVariable* v = params[col];
        if (!v->sort()->real_sort()->is_string_sort()) continue;

        std::vector<strings::UString> pos_words;
        std::vector<strings::UString> neg_words;
        strings::CharSet pos_chars;
        strings::CharSet neg_chars;

        const size_t pos_cap = std::min<size_t>(cdata.pos.size(), 32u);
        const size_t neg_cap = std::min<size_t>(cdata.neg.size(), 32u);
        for (size_t i = 0; i < pos_cap; ++i) {
            const auto& smp = data.sample(cdata.pos[i]);
            strings::UString u;
            if (col < smp.vals.size() && extract_ground_string(smp.vals[col], u)) {
                for (uint32_t cp : u) pos_chars = pos_chars.unite(strings::CharSet::singleton(cp));
                pos_words.push_back(std::move(u));
            }
        }
        for (size_t i = 0; i < neg_cap; ++i) {
            const auto& smp = data.sample(cdata.neg[i]);
            strings::UString u;
            if (col < smp.vals.size() && extract_ground_string(smp.vals[col], u)) {
                for (uint32_t cp : u) neg_chars = neg_chars.unite(strings::CharSet::singleton(cp));
                neg_words.push_back(std::move(u));
            }
        }

        // 1. Problem vocabulary contains/prefix/suffix and repetition atoms
        for (const std::string& utf8 : str_vocab_utf8_) {
            if (utf8.empty()) continue;
            Term* lit = th_.string_lit(utf8);
            if (emit(mk_str2(th_, smtlib::STR_CONTAINS, v, lit))) return true;
            if (emit(mk_str2(th_, smtlib::STR_PREFIXOF, lit, v))) return true;
            if (emit(mk_str2(th_, smtlib::STR_SUFFIXOF, lit, v))) return true;
            const auto u = strings::from_utf8(utf8);
            if (u.size() >= 1 && u.size() <= 8) {
                Term* to_re = mk_str1(th_, smtlib::STR_TO_RE, lit);
                Term* re_plus = mk_str1(th_, smtlib::RE_PLUS, to_re);
                Term* re_star = mk_str1(th_, smtlib::RE_STAR, to_re);
                if (emit(mk_str2(th_, smtlib::STR_IN_RE, v, re_plus))) return true;
                if (emit(mk_str2(th_, smtlib::STR_IN_RE, v, re_star))) return true;
            }
        }

        // 2. Positive CharSet* closure: (str.in_re v (re.* pos_chars))
        if (!pos_chars.empty() && !pos_chars.is_full()) {
            const auto re_id = derive.mk_star(derive.mk_char_class(pos_chars));
            if (Term* re_t = derive.to_term(re_id, th_)) {
                if (emit(mk_str2(th_, smtlib::STR_IN_RE, v, re_t))) return true;
            }
        }

        // 3. Forbidden single chars present in neg but absent from pos
        strings::CharSet only_neg = neg_chars.diff(pos_chars);
        if (!only_neg.empty()) {
            size_t emitted_ch = 0;
            for (const auto& [lo, hi] : only_neg.intervals()) {
                for (uint32_t cp = lo; cp <= hi && emitted_ch < 8u; ++cp, ++emitted_ch) {
                    Term* ch_lit = mk_string_const(th_, strings::UString::from_char(cp));
                    if (emit(mk_str2(th_, smtlib::STR_CONTAINS, v, ch_lit))) return true;
                }
                if (emitted_ch >= 8u) break;
            }
            const auto comp_re = derive.mk_star(derive.mk_char_class(only_neg.complement()));
            if (Term* re_t = derive.to_term(comp_re, th_)) {
                if (emit(mk_str2(th_, smtlib::STR_IN_RE, v, re_t))) return true;
            }
        }

        // 4. LCP / LCS across positive words
        if (pos_words.size() >= 2) {
            strings::UString lcp = pos_words[0];
            size_t lcs_len = pos_words[0].size();
            for (size_t i = 1; i < pos_words.size(); ++i) {
                const size_t pl = lcp.common_prefix_len(pos_words[i]);
                lcp = lcp.prefix(pl);
                const size_t sl = pos_words[0].common_suffix_len(pos_words[i]);
                if (sl < lcs_len) lcs_len = sl;
            }
            if (!lcp.empty() && lcp.size() <= 16) {
                if (emit(mk_str2(th_, smtlib::STR_PREFIXOF, mk_string_const(th_, lcp), v))) return true;
            }
            if (lcs_len > 0 && lcs_len <= 16) {
                const auto lcs = pos_words[0].suffix(lcs_len);
                if (emit(mk_str2(th_, smtlib::STR_SUFFIXOF, mk_string_const(th_, lcs), v))) return true;
            }
        }

        // 5. Exact equality against small observed sample words
        for (size_t i = 0; i < std::min<size_t>(pos_words.size(), 8u); ++i) {
            if (pos_words[i].size() <= 16) {
                if (emit(th_.mk_eq(v, mk_string_const(th_, pos_words[i])))) return true;
            }
        }
        for (size_t i = 0; i < std::min<size_t>(neg_words.size(), 8u); ++i) {
            if (neg_words[i].size() <= 16) {
                if (emit(th_.mk_eq(v, mk_string_const(th_, neg_words[i])))) return true;
            }
        }
    }
    return false;
}

bool IceSynth::synth_sample_level(uint32_t rel_id,
                                  const IceSample& sample,
                                  uint32_t level,
                                  const std::function<bool(Term*)>& emit) {
    const RelSym& rel = prob_.rels[rel_id];
    bool has_int = false, has_real = false, has_adt = false, has_string = false;
    for (Sort* s : rel.arg_sorts) {
        Sort* rs = s->real_sort();
        if (rs->is_int_sort()) has_int = true;
        else if (rs->is_real_sort()) has_real = true;
        else if (rs->is_datatype_sort()) has_adt = true;
        else if (rs->is_string_sort()) has_string = true;
    }

    if (level == 0) {
        if (has_int || has_adt || has_string) {
            std::vector<std::pair<Term*, Rational>> int_items;
            project_to_arith(rel_id, sample, th_.int_sort(), int_items);
            if (!int_items.empty()) {
                if (synth_arith_n_terms(int_items, th_.int_sort(), 1, emit)) return true;
                if (synth_arith_n_terms(int_items, th_.int_sort(), 2, emit)) return true;
            }
        }
        if (has_real || has_adt) {
            std::vector<std::pair<Term*, Rational>> real_items;
            project_to_arith(rel_id, sample, th_.real_sort(), real_items);
            if (!real_items.empty()) {
                if (synth_arith_n_terms(real_items, th_.real_sort(), 1, emit)) return true;
                if (synth_arith_n_terms(real_items, th_.real_sort(), 2, emit)) return true;
            }
        }
        if (has_adt) {
            if (synth_adt(rel_id, sample, emit)) return true;
        }
        return false;
    }

    if (level == 1) {
        if (has_int || has_adt || has_string) {
            std::vector<std::pair<Term*, Rational>> int_items;
            project_to_arith(rel_id, sample, th_.int_sort(), int_items);
            if (!int_items.empty()) {
                if (synth_arith_scaled(int_items, th_.int_sort(), emit)) return true;
            }
        }
        if (has_real || has_adt) {
            std::vector<std::pair<Term*, Rational>> real_items;
            project_to_arith(rel_id, sample, th_.real_sort(), real_items);
            if (!real_items.empty()) {
                if (synth_arith_scaled(real_items, th_.real_sort(), emit)) return true;
            }
        }
        return false;
    }

    if (level == 2) {
        if (has_int || has_adt || has_string) {
            std::vector<std::pair<Term*, Rational>> int_items;
            project_to_arith(rel_id, sample, th_.int_sort(), int_items);
            if (int_items.size() >= 3) {
                if (synth_arith_n_terms(int_items, th_.int_sort(), 3, emit)) return true;
            }
        }
        if (has_real || has_adt) {
            std::vector<std::pair<Term*, Rational>> real_items;
            project_to_arith(rel_id, sample, th_.real_sort(), real_items);
            if (real_items.size() >= 3) {
                if (synth_arith_n_terms(real_items, th_.real_sort(), 3, emit)) return true;
            }
        }
        return false;
    }

    return false;
}

std::optional<std::pair<Term*, double>> IceSynth::synthesize(
    uint32_t rel_id,
    const IceData& data,
    const IceCData& cdata,
    bool simple_gain,
    double gain_pivot_synth,
    IceQualStore& qual_store,
    uint32_t& synth_added_counter,
    const TimeoutHandler* timeout) {
    if (rel_id >= prob_.rels.size() || cdata.empty()) return std::nullopt;
    const RelSym& rel = prob_.rels[rel_id];

    std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen_synth;
    std::optional<std::pair<Term*, double>> best;
    uint32_t eval_budget = 2500u;

    auto handle_candidate = [&](Term* raw) -> bool {
        if (is_timed_out(timeout) || eval_budget == 0) return true;
        Term* q = qual_store.normalize_qual(rel_id, raw);
        if (!q) return false;
        if (qual_store.contains(rel_id, q) || !seen_synth.insert(q).second) return false;

        --eval_budget;
        auto g = simple_gain
                     ? compute_simple_gain(th_, rel, data, cdata, q)
                     : compute_ice_gain(th_, rel, data, cdata, q);
        if (!g.has_value()) return false;

        const double gv = *g;
        if (cfg_.add_synth_qualifiers && gv >= 0.9999) {
            if (qual_store.insert(rel_id, q)) ++synth_added_counter;
        }
        if (!best.has_value() || gv > best->second + kEps ||
            (std::abs(gv - best->second) <= kEps &&
             q->free_vars().size() < best->first->free_vars().size())) {
            best = std::make_pair(q, gv);
        }

        if (gv >= 0.9999 || (gain_pivot_synth >= 0.0 && gv >= gain_pivot_synth && gv > 0.0)) {
            if (cfg_.add_synth_qualifiers) {
                if (qual_store.insert(rel_id, best->first)) ++synth_added_counter;
            }
            return true;
        }
        return false;
    };

    // Collect samples to synthesize from (pos, neg, and unc when !simple_gain)
    std::vector<SampleId> pool;
    pool.reserve(cdata.total());
    pool.insert(pool.end(), cdata.pos.begin(), cdata.pos.end());
    pool.insert(pool.end(), cdata.neg.begin(), cdata.neg.end());
    if (!simple_gain) {
        pool.insert(pool.end(), cdata.unc.begin(), cdata.unc.end());
    }

    // Cap per-level sample fan-out so synthesis remains brisk even with many samples
    const size_t sample_cap = std::min<size_t>(pool.size(), 48u);

    if (has_strings_ && !is_timed_out(timeout) && eval_budget > 0) {
        if (synth_strings(rel_id, data, cdata, handle_candidate)) {
            return best;
        }
        if (best.has_value() && best->second >= 0.9999) {
            return best;
        }
    }

    for (uint32_t level = 0; level <= 2 && !is_timed_out(timeout) && eval_budget > 0; ++level) {
        bool stop = false;
        for (size_t si = 0; si < sample_cap && !stop; ++si) {
            stop = synth_sample_level(rel_id, data.sample(pool[si]), level, handle_candidate);
        }
        if (stop || (best.has_value() && best->second > 0.0)) {
            break;
        }
    }

    // Guaranteed separation fallback: directly inspect a differing coordinate across sample pairs
    if (!best.has_value() && pool.size() >= 2 && !is_timed_out(timeout)) {
        eval_budget = 64u;
        const SampleId s0_id = !cdata.pos.empty() ? cdata.pos[0] : pool[0];
        const IceSample& s0 = data.sample(s0_id);
        std::vector<SampleId> targets;
        if (!cdata.neg.empty()) targets.insert(targets.end(), cdata.neg.begin(), cdata.neg.end());
        if (!simple_gain) targets.insert(targets.end(), cdata.unc.begin(), cdata.unc.end());
        if (targets.empty()) targets = pool;

        auto eval_fallback = [&](Term* raw) {
            Term* q = qual_store.normalize_qual(rel_id, raw);
            if (!q) return;
            auto g = simple_gain
                         ? compute_simple_gain(th_, rel, data, cdata, q)
                         : compute_ice_gain(th_, rel, data, cdata, q);
            if (!g.has_value()) return;
            if (!best.has_value() || *g > best->second + kEps) {
                best = std::make_pair(q, *g);
            }
        };

        for (SampleId s1_id : targets) {
            if (s1_id == s0_id || best.has_value()) continue;
            const IceSample& s1 = data.sample(s1_id);
            for (size_t c = 0; c < rel.canonical_params.size() &&
                               c < s0.vals.size() && c < s1.vals.size(); ++c) {
                if (ground_values_equal(s0.vals[c], s1.vals[c])) continue;
                TermVariable* v = rel.canonical_params[c];
                Sort* rs = v->sort()->real_sort();
                if (rs->is_bool_sort()) {
                    eval_fallback(v);
                } else if (rs->is_numeric_sort()) {
                    eval_fallback(th_.mk_eq(v, s0.vals[c]));
                    eval_fallback(mk_arith_cmp(th_, smtlib::LEQ, rs, v, s0.vals[c]));
                    eval_fallback(mk_arith_cmp(th_, smtlib::GEQ, rs, v, s0.vals[c]));
                } else if (rs->is_string_sort()) {
                    eval_fallback(th_.mk_eq(v, s0.vals[c]));
                } else if (rs->is_datatype_sort()) {
                    eval_fallback(th_.mk_eq(v, s0.vals[c]));
                }
                if (best.has_value()) break;
            }
        }
    }

    if (best.has_value() && cfg_.add_synth_qualifiers) {
        if (qual_store.insert(rel_id, best->first)) ++synth_added_counter;
    }
    return best;
}

} // namespace helix::chc::ice_detail

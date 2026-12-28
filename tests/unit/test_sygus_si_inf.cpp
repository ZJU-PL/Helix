#include "logic/smtlib_constants.hpp"
#include "logic/theory.hpp"
#include "option/option_map.hpp"
#include "sygus/sygus_grammar.hpp"
#include "sygus/sygus_inference.hpp"
#include "sygus/sygus_reconstruct.hpp"
#include "sygus/sygus_single_inv.hpp"
#include "sygus/sygus_solver.hpp"
#include "sygus/sygus_verifier.hpp"
#include "util/logger.hpp"

#include <cstdlib>
#include <iostream>
#include <string>
#include <unordered_set>
#include <vector>

using namespace helix;
using namespace helix::sygus;

#define SI_CHECK(cond)                                                                      \
    do {                                                                                    \
        if (!(cond)) {                                                                      \
            std::cerr << "CHECK FAILED at " << __FILE__ << ":" << __LINE__ << ": " #cond    \
                      << "\n";                                                              \
            std::exit(1);                                                                   \
        }                                                                                   \
    } while (0)

static int g_passed = 0;

static Term* mk_bin(Theory& th, std::string_view op, Term* a, Term* b) {
    Term* args[2] = {a, b};
    return th.term(op, args);
}

static Term* mk_un(Theory& th, std::string_view op, Term* a) {
    Term* args[1] = {a};
    return th.term(op, args);
}

static Term* mk_forall1(Theory& th, TermVariable* v, Term* body) {
    TermVariable* vs[1] = {v};
    return th.forall(vs, body);
}

static bool contains_op(const Term* root, std::string_view op_name) {
    if (!root) return false;
    std::unordered_set<const Term*> vis;
    std::vector<const Term*> st{root};
    while (!st.empty()) {
        const Term* t = st.back();
        st.pop_back();
        if (!t || !vis.insert(t).second) continue;
        if (t->is_application()) {
            const auto* app = t->as_app();
            if (app->function()->name() == op_name) return true;
            for (Term* p : app->parameters()) st.push_back(p);
        } else if (t->is_annotated()) {
            st.push_back(t->as_annot()->subterm());
        } else if (t->is_let()) {
            st.push_back(t->as_let()->subterm());
            for (Term* v : t->as_let()->values()) st.push_back(v);
        }
    }
    return false;
}

static SynthConjecture make_single_conj(Theory& th,
                                        std::string name,
                                        std::vector<TermVariable*> params,
                                        Sort* ret_sort,
                                        std::vector<TermVariable*> vars,
                                        std::vector<Term*> assumes,
                                        std::vector<Term*> constraints,
                                        const SygusGrammar* opt_grammar = nullptr) {
    std::vector<Sort*> psorts;
    for (TermVariable* p : params) psorts.push_back(p->sort()->real_sort());
    FunctionSymbol* fn = th.lookup_declared_fun(name);
    if (!fn) fn = th.declare_fun(name, psorts, ret_sort);

    SynthFunDecl sf;
    sf.name = std::move(name);
    sf.fn = fn;
    sf.params = std::move(params);
    sf.ret_sort = ret_sort;
    if (opt_grammar) {
        sf.has_user_grammar = true;
        sf.grammar = *opt_grammar;
        if (sf.grammar.formal_params.empty()) sf.grammar.formal_params = sf.params;
    }

    SynthConjecture conj;
    conj.synth_funs.push_back(std::move(sf));
    conj.vars = std::move(vars);
    conj.assumes = std::move(assumes);
    conj.constraints = std::move(constraints);
    return conj;
}

// ---------------------------------------------------------------------------
// 1. SingleInvSolver on CLIA: max2, max3, abs, clamping, affine 2*x + 5
// ---------------------------------------------------------------------------
static void test_single_inv_clia() {
    // 1a. max2(x, y)
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        TermVariable* x = th.create_term_variable("x", th.int_sort());
        TermVariable* y = th.create_term_variable("y", th.int_sort());
        Sort* ps[2] = {th.int_sort(), th.int_sort()};
        FunctionSymbol* f = th.declare_fun("max2", ps, th.int_sort());
        Term* fxy = th.term(f, x, y);

        std::vector<Term*> cons = {
            mk_bin(th, smtlib::GEQ, fxy, x),
            mk_bin(th, smtlib::GEQ, fxy, y),
            th.mk_or(th.mk_eq(fxy, x), th.mk_eq(fxy, y)),
        };
        auto conj = make_single_conj(th, "max2", {x, y}, th.int_sort(), {x, y}, {}, cons);

        SingleInvOptions opts;
        opts.check_synth_sol = true;
        SingleInvSolver solver(th, opts);
        auto res = solver.solve(conj);
        SI_CHECK(res.has_value());
        SI_CHECK(res->status == SynthStatus::SOLUTION);
        SI_CHECK(res->solutions.size() == 1 && res->solutions[0].body != nullptr);
        SI_CHECK(solver.stats().detected_single_inv);
    }

    // 1b. max3(x, y, z)
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        TermVariable* x = th.create_term_variable("x", th.int_sort());
        TermVariable* y = th.create_term_variable("y", th.int_sort());
        TermVariable* z = th.create_term_variable("z", th.int_sort());
        Sort* ps[3] = {th.int_sort(), th.int_sort(), th.int_sort()};
        FunctionSymbol* f = th.declare_fun("max3", ps, th.int_sort());
        Term* args[3] = {x, y, z};
        Term* fxyz = th.term(f, args);

        Term* eqs[3] = {th.mk_eq(fxyz, x), th.mk_eq(fxyz, y), th.mk_eq(fxyz, z)};
        std::vector<Term*> cons = {
            mk_bin(th, smtlib::GEQ, fxyz, x),
            mk_bin(th, smtlib::GEQ, fxyz, y),
            mk_bin(th, smtlib::GEQ, fxyz, z),
            th.mk_or(eqs),
        };
        auto conj = make_single_conj(th, "max3", {x, y, z}, th.int_sort(), {x, y, z}, {}, cons);

        SingleInvOptions opts;
        opts.check_synth_sol = true;
        SingleInvSolver solver(th, opts);
        auto res = solver.solve(conj);
        SI_CHECK(res.has_value() && res->status == SynthStatus::SOLUTION);
        SI_CHECK(res->solutions.size() == 1 && res->solutions[0].body != nullptr);
    }

    // 1c. abs(x)
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        TermVariable* x = th.create_term_variable("x", th.int_sort());
        Sort* ps[1] = {th.int_sort()};
        FunctionSymbol* f = th.declare_fun("my_abs", ps, th.int_sort());
        Term* fx = th.term(f, x);

        std::vector<Term*> cons = {
            th.mk_implies(mk_bin(th, smtlib::GEQ, x, th.numeral("0")), th.mk_eq(fx, x)),
            th.mk_implies(mk_bin(th, smtlib::LT, x, th.numeral("0")),
                          th.mk_eq(fx, mk_un(th, smtlib::MINUS, x))),
        };
        auto conj = make_single_conj(th, "my_abs", {x}, th.int_sort(), {x}, {}, cons);

        SingleInvOptions opts;
        opts.check_synth_sol = true;
        SingleInvSolver solver(th, opts);
        auto res = solver.solve(conj);
        SI_CHECK(res.has_value() && res->status == SynthStatus::SOLUTION);
        SI_CHECK(res->solutions.size() == 1 && res->solutions[0].body != nullptr);
    }

    // 1d. Clamping clamp(x, lo, hi) under assume (<= lo hi)
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        TermVariable* x = th.create_term_variable("x", th.int_sort());
        TermVariable* lo = th.create_term_variable("lo", th.int_sort());
        TermVariable* hi = th.create_term_variable("hi", th.int_sort());
        Sort* ps[3] = {th.int_sort(), th.int_sort(), th.int_sort()};
        FunctionSymbol* f = th.declare_fun("clamp", ps, th.int_sort());
        Term* args[3] = {x, lo, hi};
        Term* fxlh = th.term(f, args);

        std::vector<Term*> assumes = {mk_bin(th, smtlib::LEQ, lo, hi)};
        std::vector<Term*> cons = {
            th.mk_implies(mk_bin(th, smtlib::LT, x, lo), th.mk_eq(fxlh, lo)),
            th.mk_implies(mk_bin(th, smtlib::GT, x, hi), th.mk_eq(fxlh, hi)),
            th.mk_implies(th.mk_and(mk_bin(th, smtlib::LEQ, lo, x),
                                    mk_bin(th, smtlib::LEQ, x, hi)),
                          th.mk_eq(fxlh, x)),
        };
        auto conj = make_single_conj(th, "clamp", {x, lo, hi}, th.int_sort(), {x, lo, hi},
                                     assumes, cons);

        SingleInvOptions opts;
        opts.check_synth_sol = true;
        SingleInvSolver solver(th, opts);
        auto res = solver.solve(conj);
        SI_CHECK(res.has_value() && res->status == SynthStatus::SOLUTION);
        SI_CHECK(res->solutions.size() == 1 && res->solutions[0].body != nullptr);
    }

    // 1e. Affine linear 2*x + 5 (1-branch total solution, alpha-normalized from distinct var `a`)
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        TermVariable* x = th.create_term_variable("x", th.int_sort());
        TermVariable* a = th.create_term_variable("a", th.int_sort());
        Sort* ps[1] = {th.int_sort()};
        FunctionSymbol* f = th.declare_fun("lin", ps, th.int_sort());
        Term* fa = th.term(f, a);

        Term* rhs = mk_bin(th, smtlib::PLUS, mk_bin(th, smtlib::MUL, th.numeral("2"), a),
                           th.numeral("5"));
        std::vector<Term*> cons = {th.mk_eq(fa, rhs)};
        auto conj = make_single_conj(th, "lin", {x}, th.int_sort(), {a}, {}, cons);

        SingleInvOptions opts;
        opts.check_synth_sol = true;
        SingleInvSolver solver(th, opts);
        auto res = solver.solve(conj);
        SI_CHECK(res.has_value() && res->status == SynthStatus::SOLUTION);
        SI_CHECK(solver.stats().branches_extracted == 1);
    }

    std::cout << "[PASS] test_single_inv_clia\n";
    ++g_passed;
}

// ---------------------------------------------------------------------------
// 2. SingleInvSolver on LRA (with & without extra-var QE), BV8, and infeasible SI
// ---------------------------------------------------------------------------
static void test_single_inv_lra_bv_and_infeasible() {
    // 2a. LRA strict-interval midpoint: `x < f(x) < x + 1`
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        TermVariable* x = th.create_term_variable("x", th.real_sort());
        Sort* ps[1] = {th.real_sort()};
        FunctionSymbol* f = th.declare_fun("mid_real", ps, th.real_sort());
        Term* fx = th.term(f, x);

        std::vector<Term*> cons = {
            mk_bin(th, smtlib::LT, x, fx),
            mk_bin(th, smtlib::LT, fx,
                   mk_bin(th, smtlib::PLUS, x, th.constant(Rational::one(), th.real_sort()))),
        };
        auto conj = make_single_conj(th, "mid_real", {x}, th.real_sort(), {x}, {}, cons);

        SingleInvOptions opts;
        opts.check_synth_sol = true;
        SingleInvSolver solver(th, opts);
        auto res = solver.solve(conj);
        SI_CHECK(res.has_value() && res->status == SynthStatus::SOLUTION);
    }

    // 2b. Non-ground LRA SI with extra universal variable `w`:
    //     `forall x, w. (w <= x => f(x) >= w)` -> QE eliminates `w` to `f(x) >= x`!
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        TermVariable* x = th.create_term_variable("x", th.real_sort());
        TermVariable* w = th.create_term_variable("w", th.real_sort());
        Sort* ps[1] = {th.real_sort()};
        FunctionSymbol* f = th.declare_fun("dom_real", ps, th.real_sort());
        Term* fx = th.term(f, x);

        std::vector<Term*> cons = {
            th.mk_implies(mk_bin(th, smtlib::LEQ, w, x), mk_bin(th, smtlib::GEQ, fx, w)),
        };
        auto conj = make_single_conj(th, "dom_real", {x}, th.real_sort(), {x, w}, {}, cons);

        SingleInvOptions opts;
        opts.check_synth_sol = true;
        opts.enable_qe_preproc = true;
        SingleInvSolver solver(th, opts);
        auto res = solver.solve(conj);
        SI_CHECK(res.has_value() && res->status == SynthStatus::SOLUTION);
        SI_CHECK(solver.stats().used_qe_preproc);
    }

    // 2c. BV8 single-invocation: `(= (bvxor (f x) x) #x0f)` AND `max_bv(x, y)`
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        Sort* bv8 = th.get_bitvec_sort(8);
        TermVariable* x = th.create_term_variable("x", bv8);
        Sort* ps1[1] = {bv8};
        FunctionSymbol* f = th.declare_fun("xor_inv", ps1, bv8);
        Term* fx = th.term(f, x);
        Term* mask = th.bitvec_const(BigInt(0x0f), 8);

        auto conj1 = make_single_conj(
            th, "xor_inv", {x}, bv8, {x}, {},
            {th.mk_eq(mk_bin(th, smtlib::BVXOR, fx, x), mask)});

        SingleInvOptions opts;
        opts.check_synth_sol = true;
        SingleInvSolver solver(th, opts);
        auto res1 = solver.solve(conj1);
        SI_CHECK(res1.has_value() && res1->status == SynthStatus::SOLUTION);

        // BV8 unsigned max(x, y)
        TermVariable* y = th.create_term_variable("y", bv8);
        Sort* ps2[2] = {bv8, bv8};
        FunctionSymbol* g = th.declare_fun("bvmax", ps2, bv8);
        Term* gxy = th.term(g, x, y);
        auto conj2 = make_single_conj(
            th, "bvmax", {x, y}, bv8, {x, y}, {},
            {mk_bin(th, smtlib::BVUGE, gxy, x),
             mk_bin(th, smtlib::BVUGE, gxy, y),
             th.mk_or(th.mk_eq(gxy, x), th.mk_eq(gxy, y))});
        auto res2 = solver.solve(conj2);
        SI_CHECK(res2.has_value() && res2->status == SynthStatus::SOLUTION);
    }

    // 2d. Infeasible SI (`f(x) > x /\ f(x) < x`) -> exact NO_SOLUTION!
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        TermVariable* x = th.create_term_variable("x", th.int_sort());
        Sort* ps[1] = {th.int_sort()};
        FunctionSymbol* f = th.declare_fun("imp", ps, th.int_sort());
        Term* fx = th.term(f, x);

        std::vector<Term*> cons = {
            mk_bin(th, smtlib::GT, fx, x),
            mk_bin(th, smtlib::LT, fx, x),
        };
        auto conj = make_single_conj(th, "imp", {x}, th.int_sort(), {x}, {}, cons);

        SingleInvSolver solver(th);
        auto res = solver.solve(conj);
        SI_CHECK(res.has_value() && res->status == SynthStatus::NO_SOLUTION);
    }

    // 2e. Non-single-invocation conjecture (`f(x) = f(y) + 1`) -> returns std::nullopt cleanly!
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        TermVariable* x = th.create_term_variable("x", th.int_sort());
        TermVariable* y = th.create_term_variable("y", th.int_sort());
        Sort* ps[1] = {th.int_sort()};
        FunctionSymbol* f = th.declare_fun("non_si", ps, th.int_sort());

        std::vector<Term*> cons = {
            th.mk_eq(th.term(f, x), mk_bin(th, smtlib::PLUS, th.term(f, y), th.numeral("1")))
        };
        auto conj = make_single_conj(th, "non_si", {x}, th.int_sort(), {x, y}, {}, cons);

        SingleInvSolver solver(th);
        auto res = solver.solve(conj);
        SI_CHECK(!res.has_value());
    }

    // 2f. Alpha-rename collision safety: `synth-fun f ((x Int)) Int`, `declare-var x, z Int`,
    //     `(constraint (= (f z) (+ x z)))` MUST NOT collapse `z -> x` into `f(x) = x + x`!
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        TermVariable* x = th.create_term_variable("x", th.int_sort());
        TermVariable* z = th.create_term_variable("z", th.int_sort());
        Sort* ps[1] = {th.int_sort()};
        FunctionSymbol* f = th.declare_fun("collide", ps, th.int_sort());

        std::vector<Term*> cons = {
            th.mk_eq(th.term(f, z), mk_bin(th, smtlib::PLUS, x, z))
        };
        auto conj = make_single_conj(th, "collide", {x}, th.int_sort(), {x, z}, {}, cons);

        SingleInvSolver solver(th);
        auto res = solver.solve(conj);
        SI_CHECK(!res.has_value()); // Extra Int var `x` cannot be eliminated -> safe fallback!
    }

    // 2g. Conditional infeasibility (`x = 7 => f(x) > x /\ f(x) < x`) -> exact NO_SOLUTION,
    //     and vacuous `(assume false)` -> SOLUTION (never false NO_SOLUTION!).
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        TermVariable* x = th.create_term_variable("x", th.int_sort());
        Sort* ps[1] = {th.int_sort()};
        FunctionSymbol* f = th.declare_fun("cond_imp", ps, th.int_sort());
        Term* fx = th.term(f, x);

        std::vector<Term*> assumes1 = {mk_bin(th, smtlib::GEQ, x, th.numeral("0"))};
        std::vector<Term*> cons1 = {
            th.mk_implies(th.mk_eq(x, th.numeral("7")),
                          th.mk_and(mk_bin(th, smtlib::GT, fx, x),
                                    mk_bin(th, smtlib::LT, fx, x)))
        };
        auto conj1 = make_single_conj(th, "cond_imp", {x}, th.int_sort(), {x}, assumes1, cons1);
        SingleInvSolver solver(th);
        auto res1 = solver.solve(conj1);
        SI_CHECK(res1.has_value() && res1->status == SynthStatus::NO_SOLUTION);

        // Vacuous assume `false` -> trivially satisfied!
        auto conj2 = make_single_conj(th, "cond_imp", {x}, th.int_sort(), {x},
                                      {th.false_term()}, {th.false_term()});
        SingleInvOptions opts2;
        opts2.check_synth_sol = true;
        SingleInvSolver solver2(th, opts2);
        auto res2 = solver2.solve(conj2);
        SI_CHECK(res2.has_value() && res2->status == SynthStatus::SOLUTION);
    }

    std::cout << "[PASS] test_single_inv_lra_bv_and_infeasible\n";
    ++g_passed;
}

// ---------------------------------------------------------------------------
// 3. SygusReconstruct: restricted user grammars (exact conformance & safe fallback)
// ---------------------------------------------------------------------------
static void test_sygus_reconstruct() {
    // 3a. Reconstruct unary negation `(- x)` into grammar with ONLY binary `(- I I)` and `0, x`!
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        TermVariable* x = th.create_term_variable("x", th.int_sort());

        SygusGrammar g;
        g.formal_params = {x};
        NtId ni = g.add_nonterminal("I", th.int_sort());
        g.start_nt = ni;
        g.add_rule(ni, GrammarRule::make_var(x));
        g.add_rule(ni, GrammarRule::make_constant(th.numeral("0")));
        g.add_rule(ni, GrammarRule::make_op(smtlib::MINUS, {ni, ni}));

        Term* sol = mk_un(th, smtlib::MINUS, x); // Unary negation (NOT in grammar!)
        SI_CHECK(!SygusSolver::term_matches_grammar(th, g, sol));

        SygusReconstruct recons(th);
        auto rec = recons.reconstruct(g, sol);
        SI_CHECK(rec.has_value() && *rec != nullptr);
        SI_CHECK(SygusSolver::term_matches_grammar(th, g, *rec));
        SI_CHECK(!contains_op(*rec, "*"));
    }

    // 3b. Reconstruct `ite(<= x y, y, x)` into restricted grammar forbidding `<=`
    //     (`Start -> x | y | (ite B Start Start); B -> (>= Start Start)`).
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        TermVariable* x = th.create_term_variable("x", th.int_sort());
        TermVariable* y = th.create_term_variable("y", th.int_sort());

        SygusGrammar g;
        g.formal_params = {x, y};
        NtId st = g.add_nonterminal("Start", th.int_sort());
        NtId nb = g.add_nonterminal("B", th.bool_sort());
        g.start_nt = st;
        g.add_rule(st, GrammarRule::make_var(x));
        g.add_rule(st, GrammarRule::make_var(y));
        g.add_rule(st, GrammarRule::make_op(smtlib::ITE, {nb, st, st}));
        g.add_rule(nb, GrammarRule::make_op(smtlib::GEQ, {st, st}));

        Term* sol = th.mk_ite(mk_bin(th, smtlib::LEQ, x, y), y, x);
        SI_CHECK(!SygusSolver::term_matches_grammar(th, g, sol));

        SygusReconstruct recons(th);
        auto rec = recons.reconstruct(g, sol);
        SI_CHECK(rec.has_value() && *rec != nullptr);
        SI_CHECK(SygusSolver::term_matches_grammar(th, g, *rec));
        SI_CHECK(contains_op(*rec, smtlib::GEQ));
        SI_CHECK(!contains_op(*rec, smtlib::LEQ));
    }

    // 3c. Reconstruct `(+ (* 2 x) 3)` into multiplication-free grammar `I -> x | 1 | (+ I I)`!
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        TermVariable* x = th.create_term_variable("x", th.int_sort());

        SygusGrammar g;
        g.formal_params = {x};
        NtId ni = g.add_nonterminal("I", th.int_sort());
        g.start_nt = ni;
        g.add_rule(ni, GrammarRule::make_var(x));
        g.add_rule(ni, GrammarRule::make_constant(th.numeral("1")));
        g.add_rule(ni, GrammarRule::make_op(smtlib::PLUS, {ni, ni}));

        Term* sol = mk_bin(th, smtlib::PLUS, mk_bin(th, smtlib::MUL, th.numeral("2"), x),
                           th.numeral("3"));
        SI_CHECK(!SygusSolver::term_matches_grammar(th, g, sol));

        SygusReconstruct recons(th);
        auto rec = recons.reconstruct(g, sol);
        SI_CHECK(rec.has_value() && *rec != nullptr);
        SI_CHECK(SygusSolver::term_matches_grammar(th, g, *rec));
        SI_CHECK(!contains_op(*rec, "*"));
    }

    // 3d. End-to-end SingleInvSolver + SygusReconstruct on `max2` with restricted `(>= ...)` grammar!
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        TermVariable* x = th.create_term_variable("x", th.int_sort());
        TermVariable* y = th.create_term_variable("y", th.int_sort());
        Sort* ps[2] = {th.int_sort(), th.int_sort()};
        FunctionSymbol* f = th.declare_fun("max2_g", ps, th.int_sort());
        Term* fxy = th.term(f, x, y);

        SygusGrammar g;
        g.formal_params = {x, y};
        NtId st = g.add_nonterminal("Start", th.int_sort());
        NtId nb = g.add_nonterminal("B", th.bool_sort());
        g.start_nt = st;
        g.add_rule(st, GrammarRule::make_var(x));
        g.add_rule(st, GrammarRule::make_var(y));
        g.add_rule(st, GrammarRule::make_op(smtlib::ITE, {nb, st, st}));
        g.add_rule(nb, GrammarRule::make_op(smtlib::GEQ, {st, st}));

        std::vector<Term*> cons = {
            mk_bin(th, smtlib::GEQ, fxy, x),
            mk_bin(th, smtlib::GEQ, fxy, y),
            th.mk_or(th.mk_eq(fxy, x), th.mk_eq(fxy, y)),
        };
        auto conj = make_single_conj(th, "max2_g", {x, y}, th.int_sort(), {x, y}, {}, cons, &g);

        SingleInvOptions opts;
        opts.check_synth_sol = true;
        SingleInvSolver solver(th, opts);
        auto res = solver.solve(conj);
        SI_CHECK(res.has_value() && res->status == SynthStatus::SOLUTION);
        SI_CHECK(SygusSolver::term_matches_grammar(th, g, res->solutions[0].body));
        SI_CHECK(!contains_op(res->solutions[0].body, smtlib::LEQ));
    }

    // 3e. Unexpressible target (`abs(x)` into monotone grammar `I -> x | 0 | 1 | (+ I I)`):
    //     SygusReconstruct returns std::nullopt, and SingleInvSolver returns std::nullopt
    //     (NEVER falsely returns NO_SOLUTION!).
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        TermVariable* x = th.create_term_variable("x", th.int_sort());
        Sort* ps[1] = {th.int_sort()};
        FunctionSymbol* f = th.declare_fun("abs_imp", ps, th.int_sort());
        Term* fx = th.term(f, x);

        SygusGrammar g;
        g.formal_params = {x};
        NtId ni = g.add_nonterminal("I", th.int_sort());
        g.start_nt = ni;
        g.add_rule(ni, GrammarRule::make_var(x));
        g.add_rule(ni, GrammarRule::make_constant(th.numeral("0")));
        g.add_rule(ni, GrammarRule::make_constant(th.numeral("1")));
        g.add_rule(ni, GrammarRule::make_op(smtlib::PLUS, {ni, ni}));

        Term* abs_sol = th.mk_ite(mk_bin(th, smtlib::GEQ, x, th.numeral("0")),
                                  x, mk_un(th, smtlib::MINUS, x));
        ReconstructOptions ropts;
        ropts.max_rounds = 12;
        ropts.max_concrete_per_nt = 64;
        SygusReconstruct recons(th, ropts);
        SI_CHECK(!recons.reconstruct(g, abs_sol).has_value());

        std::vector<Term*> cons = {
            th.mk_implies(mk_bin(th, smtlib::GEQ, x, th.numeral("0")), th.mk_eq(fx, x)),
            th.mk_implies(mk_bin(th, smtlib::LT, x, th.numeral("0")),
                          th.mk_eq(fx, mk_un(th, smtlib::MINUS, x))),
        };
        auto conj = make_single_conj(th, "abs_imp", {x}, th.int_sort(), {x}, {}, cons, &g);

        SingleInvOptions si_opts;
        si_opts.reconstruct_opts = ropts;
        SingleInvSolver solver(th, si_opts);
        auto res = solver.solve(conj);
        SI_CHECK(!res.has_value()); // Clean fallback, NEVER NO_SOLUTION!
    }

    std::cout << "[PASS] test_sygus_reconstruct\n";
    ++g_passed;
}

// ---------------------------------------------------------------------------
// 4. SygusInferenceSolver: proving SAT on quantified UFLIA & UFBV and
//    returning UNKNOWN (never unsound SAT) on UNSAT quantified UF formulas!
// ---------------------------------------------------------------------------
static void test_sygus_inference() {
    // 4a. UFLIA: `(forall ((x Int)) (= (f (+ x 1)) (+ (f x) 1)))` -> SAT!
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        Sort* i1[1] = {th.int_sort()};
        FunctionSymbol* f = th.declare_fun("f", i1, th.int_sort());
        TermVariable* x = th.create_term_variable("x", th.int_sort());

        Term* a = mk_forall1(
            th, x,
            th.mk_eq(th.term(f, mk_bin(th, smtlib::PLUS, x, th.numeral("1"))),
                     mk_bin(th, smtlib::PLUS, th.term(f, x), th.numeral("1"))));

        SygusInferenceOptions opts;
        opts.mode = SygusInferenceMode::ON;
        SygusInferenceSolver inf(th, opts);
        SI_CHECK(inf.is_applicable({&a, 1}));

        SygusInferenceResult r = inf.infer({&a, 1});
        SI_CHECK(r.status == LBool::SAT);
        SI_CHECK(r.solutions.size() == 1 && r.solutions[0].body != nullptr);
        SI_CHECK(inf.stats().verified);
    }

    // 4b. UFLIA (single-invocation): `(forall ((x Int)) (> (f x) x))` -> SAT via SI fast path!
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        Sort* i1[1] = {th.int_sort()};
        FunctionSymbol* f = th.declare_fun("f", i1, th.int_sort());
        TermVariable* x = th.create_term_variable("x", th.int_sort());

        Term* a = mk_forall1(th, x, mk_bin(th, smtlib::GT, th.term(f, x), x));

        SygusInferenceOptions opts;
        opts.mode = SygusInferenceMode::TRY;
        SygusInferenceSolver inf(th, opts);
        SygusInferenceResult r = inf.infer({&a, 1});
        SI_CHECK(r.status == LBool::SAT);
        SI_CHECK(r.solutions.size() == 1 && r.solutions[0].body != nullptr);
        SI_CHECK(inf.stats().used_single_inv);
        SI_CHECK(inf.stats().verified);
    }

    // 4c. UFBV: `(forall ((x (_ BitVec 8))) (= (f (bvnot x)) (bvnot (f x))))` -> SAT!
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        Sort* bv8 = th.get_bitvec_sort(8);
        Sort* b1[1] = {bv8};
        FunctionSymbol* f = th.declare_fun("f", b1, bv8);
        TermVariable* x = th.create_term_variable("x", bv8);

        Term* a = mk_forall1(
            th, x,
            th.mk_eq(th.term(f, mk_un(th, smtlib::BVNOT, x)),
                     mk_un(th, smtlib::BVNOT, th.term(f, x))));

        SygusInferenceOptions opts;
        opts.mode = SygusInferenceMode::ON;
        SygusInferenceSolver inf(th, opts);
        SygusInferenceResult r = inf.infer({&a, 1});
        SI_CHECK(r.status == LBool::SAT);
        SI_CHECK(r.solutions.size() == 1 && r.solutions[0].body != nullptr);
        SI_CHECK(inf.stats().verified);
    }

    // 4d. Multi-assertion UFLIA with distinct bound variable names `x` and `y`:
    //     `(forall ((x Int)) (>= (f x) x))` /\ `(forall ((y Int)) (>= (f y) (- y)))` -> SAT (`abs`)!
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        Sort* i1[1] = {th.int_sort()};
        FunctionSymbol* f = th.declare_fun("f", i1, th.int_sort());
        TermVariable* x = th.create_term_variable("x", th.int_sort());
        TermVariable* y = th.create_term_variable("y", th.int_sort());

        std::vector<Term*> assertions = {
            mk_forall1(th, x, mk_bin(th, smtlib::GEQ, th.term(f, x), x)),
            mk_forall1(th, y, mk_bin(th, smtlib::GEQ, th.term(f, y), mk_un(th, smtlib::MINUS, y))),
        };

        SygusInferenceOptions opts;
        opts.mode = SygusInferenceMode::ON;
        SygusInferenceSolver inf(th, opts);
        SygusInferenceResult r = inf.infer(assertions);
        SI_CHECK(r.status == LBool::SAT);
        SI_CHECK(r.solutions.size() == 1 && r.solutions[0].body != nullptr);
        SI_CHECK(inf.stats().used_single_inv); // Sort-merged universal variables exposed SI!
        SI_CHECK(inf.stats().verified);
    }

    // 4d2. Quantified UF + free 0-ary constant `c`:
    //      `(forall ((x Int)) (> (f x) x))` /\ `(= (f c) 5)` -> SAT (`f(x) = x + 1`, `c = 4`)!
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        Sort* i1[1] = {th.int_sort()};
        FunctionSymbol* f = th.declare_fun("f", i1, th.int_sort());
        FunctionSymbol* c = th.declare_fun("c", {}, th.int_sort());
        TermVariable* x = th.create_term_variable("x", th.int_sort());

        std::vector<Term*> assertions = {
            mk_forall1(th, x, mk_bin(th, smtlib::GT, th.term(f, x), x)),
            th.mk_eq(th.term(f, th.term(c)), th.numeral("5")),
        };

        SygusInferenceOptions opts;
        opts.mode = SygusInferenceMode::ON;
        SygusInferenceSolver inf(th, opts);
        SygusInferenceResult r = inf.infer(assertions);
        SI_CHECK(r.status == LBool::SAT);
        SI_CHECK(r.solutions.size() == 2 && r.functions.size() == 2);
        SI_CHECK(inf.stats().verified);
    }

    // 4e. UNSAT quantified UF formulas MUST return UNKNOWN (NEVER unsound SAT)!
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        Sort* i1[1] = {th.int_sort()};
        FunctionSymbol* f = th.declare_fun("f", i1, th.int_sort());
        TermVariable* x = th.create_term_variable("x", th.int_sort());

        // Case 1: single-invocation UNSAT `(forall ((x Int)) (and (> (f x) x) (< (f x) x)))`
        Term* u1 = mk_forall1(
            th, x,
            th.mk_and(mk_bin(th, smtlib::GT, th.term(f, x), x),
                      mk_bin(th, smtlib::LT, th.term(f, x), x)));

        SygusInferenceOptions opts;
        opts.mode = SygusInferenceMode::ON;
        opts.timeout_ms = 500;
        SygusInferenceSolver inf(th, opts);
        SygusInferenceResult r1 = inf.infer({&u1, 1});
        SI_CHECK(r1.status == LBool::UNKNOWN);

        // Case 2: non-SI UNSAT `(forall ((x Int)) (= (f x) (+ (f x) 1)))` /\ `(forall ((x Int)) (= (f (+ x 1)) (f x)))`
        Term* u2 = mk_forall1(
            th, x,
            th.mk_and(th.mk_eq(th.term(f, x), mk_bin(th, smtlib::PLUS, th.term(f, x), th.numeral("1"))),
                      th.mk_eq(th.term(f, mk_bin(th, smtlib::PLUS, x, th.numeral("1"))), th.term(f, x))));
        SygusInferenceResult r2 = inf.infer({&u2, 1});
        SI_CHECK(r2.status == LBool::UNKNOWN);

        // Case 3: mode OFF -> immediately UNKNOWN
        opts.mode = SygusInferenceMode::OFF;
        inf.set_options(opts);
        SI_CHECK(!inf.is_applicable({&u1, 1}));
        SI_CHECK(inf.infer({&u1, 1}).status == LBool::UNKNOWN);
    }

    std::cout << "[PASS] test_sygus_inference\n";
    ++g_passed;
}

// ---------------------------------------------------------------------------
// 5. End-to-end SygusSolver integration with SingleInvSolver:
//    unrestricted SI, restricted grammar SI+Reconstruct, :sygus-si false gating,
//    infeasible SI -> NO_SOLUTION, and check-synth-next fallback to CegisEngine!
// ---------------------------------------------------------------------------
static void test_sygus_solver_si_integration() {
    NullLogger log;

    // 5a. Unrestricted SI through SygusSolver::check_synth() with :check-synth-sol true
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        OptionMap opts(log, false);
        opts.set(smtlib::CHECK_SYNTH_SOL, true);
        opts.set(smtlib::SYGUS_SI, true);

        SygusSolver solver(th, opts);
        TermVariable* px = th.create_term_variable("x", th.int_sort());
        TermVariable* py = th.create_term_variable("y", th.int_sort());
        TermVariable* params[2] = {px, py};
        FunctionSymbol* f = solver.synth_fun("max2_e2e", params, th.int_sort());
        TermVariable* vx = solver.declare_sygus_var("vx", th.int_sort());
        TermVariable* vy = solver.declare_sygus_var("vy", th.int_sort());
        Term* fxy = th.term(f, vx, vy);
        solver.add_constraint(mk_bin(th, smtlib::GEQ, fxy, vx));
        solver.add_constraint(mk_bin(th, smtlib::GEQ, fxy, vy));
        solver.add_constraint(th.mk_or(th.mk_eq(fxy, vx), th.mk_eq(fxy, vy)));

        SynthResult r = solver.check_synth();
        SI_CHECK(r.status == SynthStatus::SOLUTION && r.solutions.size() == 1);
        SI_CHECK(solver.last_si_stats().detected_single_inv);
        SI_CHECK(solver.last_si_stats().branches_extracted >= 1);
    }

    // 5b. Restricted user grammar through SygusSolver::check_synth() (SI + SygusReconstruct)
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        OptionMap opts(log, false);
        opts.set(smtlib::CHECK_SYNTH_SOL, true);
        opts.set(smtlib::SYGUS_SI, true);

        TermVariable* px = th.create_term_variable("x", th.int_sort());
        TermVariable* py = th.create_term_variable("y", th.int_sort());
        SygusGrammar g;
        g.formal_params = {px, py};
        NtId st = g.add_nonterminal("Start", th.int_sort());
        NtId nb = g.add_nonterminal("B", th.bool_sort());
        g.start_nt = st;
        g.add_rule(st, GrammarRule::make_var(px));
        g.add_rule(st, GrammarRule::make_var(py));
        g.add_rule(st, GrammarRule::make_op(smtlib::ITE, {nb, st, st}));
        g.add_rule(nb, GrammarRule::make_op(smtlib::GEQ, {st, st}));

        SygusSolver solver(th, opts);
        TermVariable* params[2] = {px, py};
        FunctionSymbol* f = solver.synth_fun("max2_rest", params, th.int_sort(), &g);
        TermVariable* vx = solver.declare_sygus_var("vx", th.int_sort());
        TermVariable* vy = solver.declare_sygus_var("vy", th.int_sort());
        Term* fxy = th.term(f, vx, vy);
        solver.add_constraint(mk_bin(th, smtlib::GEQ, fxy, vx));
        solver.add_constraint(mk_bin(th, smtlib::GEQ, fxy, vy));
        solver.add_constraint(th.mk_or(th.mk_eq(fxy, vx), th.mk_eq(fxy, vy)));

        SynthResult r = solver.check_synth();
        SI_CHECK(r.status == SynthStatus::SOLUTION && r.solutions.size() == 1);
        SI_CHECK(solver.last_si_stats().detected_single_inv);
        SI_CHECK(SygusSolver::term_matches_grammar(th, g, r.solutions[0].body));
        SI_CHECK(!contains_op(r.solutions[0].body, smtlib::LEQ));
    }

    // 5c. :sygus-si false gating disables SingleInvSolver completely!
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        OptionMap opts(log, false);
        opts.set(smtlib::CHECK_SYNTH_SOL, true);
        opts.set(smtlib::SYGUS_SI, false);

        SygusSolver solver(th, opts);
        TermVariable* px = th.create_term_variable("x", th.int_sort());
        TermVariable* params[1] = {px};
        FunctionSymbol* f = solver.synth_fun("id_nosi", params, th.int_sort());
        TermVariable* vx = solver.declare_sygus_var("vx", th.int_sort());
        solver.add_constraint(th.mk_eq(th.term(f, vx), vx));

        SynthResult r = solver.check_synth();
        SI_CHECK(r.status == SynthStatus::SOLUTION && r.solutions.size() == 1);
        SI_CHECK(!solver.last_si_stats().detected_single_inv);
    }

    // 5d. check-synth-next after an SI solution cleanly excludes the 1st solution via CegisEngine!
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        OptionMap opts(log, false);
        opts.set(smtlib::CHECK_SYNTH_SOL, true);
        opts.set(smtlib::SYGUS_SI, true);

        SygusSolver solver(th, opts);
        TermVariable* px = th.create_term_variable("x", th.int_sort());
        TermVariable* params[1] = {px};
        FunctionSymbol* f = solver.synth_fun("gt_next", params, th.int_sort());
        TermVariable* vx = solver.declare_sygus_var("vx", th.int_sort());
        solver.add_constraint(mk_bin(th, smtlib::GEQ, th.term(f, vx), vx));

        SynthResult r1 = solver.check_synth();
        SI_CHECK(r1.status == SynthStatus::SOLUTION && r1.solutions.size() == 1);
        SI_CHECK(solver.last_si_stats().detected_single_inv);

        SynthResult r2 = solver.check_synth_next();
        SI_CHECK(r2.status == SynthStatus::SOLUTION && r2.solutions.size() == 1);
        SI_CHECK(!solver.last_si_stats().detected_single_inv); // check_synth_next skips SI!
        SI_CHECK(r2.solutions[0].body != r1.solutions[0].body);
    }

    // 5e. Infeasible SI through SygusSolver -> NO_SOLUTION via SingleInvSolver!
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        OptionMap opts(log, false);
        opts.set(smtlib::SYGUS_SI, true);

        SygusSolver solver(th, opts);
        TermVariable* px = th.create_term_variable("x", th.int_sort());
        TermVariable* params[1] = {px};
        FunctionSymbol* f = solver.synth_fun("imp_e2e", params, th.int_sort());
        TermVariable* vx = solver.declare_sygus_var("vx", th.int_sort());
        solver.add_constraint(mk_bin(th, smtlib::GT, th.term(f, vx), vx));
        solver.add_constraint(mk_bin(th, smtlib::LT, th.term(f, vx), vx));

        SynthResult r = solver.check_synth();
        SI_CHECK(r.status == SynthStatus::NO_SOLUTION);
        SI_CHECK(solver.last_si_stats().detected_single_inv);
    }

    std::cout << "[PASS] test_sygus_solver_si_integration\n";
    ++g_passed;
}

// ---------------------------------------------------------------------------
// 6. Advanced CLIA: max16 extremal SI, 10-fun linear DAG SI, 2-arg symmetric SI,
//    and homogeneous multi-function diagonal CEGIS.
// ---------------------------------------------------------------------------
static void test_clia_advanced_si_and_multi() {
    NullLogger log;

    // 6a. max16 via constructive forward-ITE extremal pre-check (verifies in O(N)).
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        OptionMap opts(log, false);
        opts.set(smtlib::CHECK_SYNTH_SOL, true);
        opts.set(smtlib::SYGUS_SI, true);

        SygusSolver solver(th, opts);
        constexpr size_t N = 16;
        std::vector<TermVariable*> params;
        std::vector<TermVariable*> vars;
        std::vector<Term*> call_args;
        for (size_t i = 0; i < N; ++i) {
            params.push_back(th.create_term_variable("p" + std::to_string(i), th.int_sort()));
            TermVariable* v = solver.declare_sygus_var("x" + std::to_string(i), th.int_sort());
            vars.push_back(v);
            call_args.push_back(v);
        }
        FunctionSymbol* f = solver.synth_fun("max16", params, th.int_sort());
        Term* call = th.term(f, call_args);
        std::vector<Term*> eqs;
        for (size_t i = 0; i < N; ++i) {
            solver.add_constraint(mk_bin(th, smtlib::GEQ, call, vars[i]));
            eqs.push_back(th.mk_eq(call, vars[i]));
        }
        solver.add_constraint(th.mk_or(eqs));

        SynthResult r = solver.check_synth();
        SI_CHECK(r.status == SynthStatus::SOLUTION && r.solutions.size() == 1);
        SI_CHECK(solver.last_si_stats().detected_single_inv);
    }

    // 6b. 10-function single-invocation linear definitional DAG (`f1..f5, g1..g5`).
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        OptionMap opts(log, false);
        opts.set(smtlib::CHECK_SYNTH_SOL, true);
        opts.set(smtlib::SYGUS_SI, true);

        SygusSolver solver(th, opts);
        auto mk_fn = [&](const std::string& nm) {
            TermVariable* p1 = th.create_term_variable(nm + "_p1", th.int_sort());
            TermVariable* p2 = th.create_term_variable(nm + "_p2", th.int_sort());
            TermVariable* ps[2] = {p1, p2};
            return solver.synth_fun(nm, ps, th.int_sort());
        };
        FunctionSymbol* f1 = mk_fn("f1");
        FunctionSymbol* f2 = mk_fn("f2");
        FunctionSymbol* f3 = mk_fn("f3");
        FunctionSymbol* f4 = mk_fn("f4");
        FunctionSymbol* f5 = mk_fn("f5");
        FunctionSymbol* g1 = mk_fn("g1");
        FunctionSymbol* g2 = mk_fn("g2");
        FunctionSymbol* g3 = mk_fn("g3");
        FunctionSymbol* g4 = mk_fn("g4");
        FunctionSymbol* g5 = mk_fn("g5");

        TermVariable* vx = solver.declare_sygus_var("x", th.int_sort());
        TermVariable* vy = solver.declare_sygus_var("y", th.int_sort());
        auto c = [&](FunctionSymbol* fn) { return th.term(fn, vx, vy); };
        Term* one = th.numeral("1");

        solver.add_constraint(th.mk_eq(mk_bin(th, smtlib::PLUS, c(f1), c(f1)), c(f2)));
        solver.add_constraint(th.mk_eq(mk_bin(th, smtlib::MINUS, mk_bin(th, smtlib::PLUS, c(f1), c(f2)), vy), c(f3)));
        solver.add_constraint(th.mk_eq(mk_bin(th, smtlib::PLUS, c(f2), c(f2)), c(f4)));
        solver.add_constraint(th.mk_eq(mk_bin(th, smtlib::PLUS, c(f4), c(f1)), c(f5)));
        solver.add_constraint(th.mk_eq(mk_bin(th, smtlib::MINUS, c(f1), vy), c(g1)));
        solver.add_constraint(th.mk_eq(mk_bin(th, smtlib::PLUS, one, c(g1)), c(g2)));
        solver.add_constraint(th.mk_eq(mk_bin(th, smtlib::PLUS, one, c(g2)), c(g3)));
        solver.add_constraint(th.mk_eq(mk_bin(th, smtlib::PLUS, c(g3), c(g3)), c(g4)));
        solver.add_constraint(th.mk_eq(mk_bin(th, smtlib::PLUS, c(g4), c(f1)), c(g5)));

        SynthResult r = solver.check_synth();
        SI_CHECK(r.status == SynthStatus::SOLUTION && r.solutions.size() == 10);
        SI_CHECK(solver.last_si_stats().detected_single_inv);
    }

    // 6c. 2-argument symmetric linear single-invocation (`f(x,y) = f(y,x)`, large constants).
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        OptionMap opts(log, false);
        opts.set(smtlib::CHECK_SYNTH_SOL, true);
        opts.set(smtlib::SYGUS_SI, true);

        SygusSolver solver(th, opts);
        TermVariable* px = th.create_term_variable("x", th.int_sort());
        TermVariable* py = th.create_term_variable("y", th.int_sort());
        TermVariable* ps[2] = {px, py};
        FunctionSymbol* f = solver.synth_fun("sym_lin", ps, th.int_sort());

        TermVariable* vx = solver.declare_sygus_var("vx", th.int_sort());
        TermVariable* vy = solver.declare_sygus_var("vy", th.int_sort());
        auto lin = [&](Term* t) {
            return mk_bin(th, smtlib::PLUS, mk_bin(th, smtlib::MUL, t, th.numeral("100")),
                          th.numeral("1000"));
        };
        solver.add_constraint(th.mk_eq(th.term(f, vx, vy), th.term(f, vy, vx)));
        solver.add_constraint(mk_bin(th, smtlib::LEQ, lin(vx), th.term(f, vx, vy)));
        solver.add_constraint(mk_bin(th, smtlib::LEQ, lin(vy), th.term(f, vx, vy)));

        SynthResult r = solver.check_synth();
        SI_CHECK(r.status == SynthStatus::SOLUTION && r.solutions.size() == 1);
        SI_CHECK(solver.last_si_stats().detected_single_inv);
    }

    // 6d. Homogeneous 2-function diagonal CEGIS (`f1 = f2 = ite(= x1 x2, 0, 1)`).
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        OptionMap opts(log, false);
        opts.set(smtlib::CHECK_SYNTH_SOL, true);
        opts.set(smtlib::SYGUS_SI, true);

        SygusSolver solver(th, opts);
        TermVariable* p1a = th.create_term_variable("x1", th.int_sort());
        TermVariable* p1b = th.create_term_variable("x2", th.int_sort());
        TermVariable* p2a = th.create_term_variable("y1", th.int_sort());
        TermVariable* p2b = th.create_term_variable("y2", th.int_sort());
        TermVariable* ps1[2] = {p1a, p1b};
        TermVariable* ps2[2] = {p2a, p2b};
        FunctionSymbol* f1 = solver.synth_fun("h1", ps1, th.int_sort());
        FunctionSymbol* f2 = solver.synth_fun("h2", ps2, th.int_sort());

        TermVariable* x1 = solver.declare_sygus_var("vx1", th.int_sort());
        TermVariable* x2 = solver.declare_sygus_var("vx2", th.int_sort());
        Term* z = th.numeral("0");
        Term* one = th.numeral("1");
        Term* c1 = th.term(f1, x1, x2);
        Term* c2 = th.term(f2, x1, x2);
        Term* next1 = th.term(f1, mk_bin(th, smtlib::PLUS, x1, c1), mk_bin(th, smtlib::PLUS, x2, c2));

        // Coupled non-SI spec satisfied by `f1 = f2 = ite(= x1 x2, 0, 1)`.
        solver.add_constraint(th.mk_implies(th.mk_eq(x1, x2), th.mk_and(th.mk_eq(c1, z), th.mk_eq(c2, z))));
        solver.add_constraint(th.mk_implies(th.mk_not(th.mk_eq(x1, x2)),
                                            th.mk_and(th.mk_eq(c1, one), th.mk_eq(c2, one))));
        solver.add_constraint(th.mk_implies(th.mk_not(th.mk_eq(x1, x2)), th.mk_eq(next1, one)));

        SynthResult r = solver.check_synth();
        SI_CHECK(r.status == SynthStatus::SOLUTION && r.solutions.size() == 2);
    }

    std::cout << "[PASS] test_clia_advanced_si_and_multi\n";
    ++g_passed;
}

int run_sygus_si_inf_tests() {
    test_single_inv_clia();
    test_single_inv_lra_bv_and_infeasible();
    test_sygus_reconstruct();
    test_sygus_inference();
    test_sygus_solver_si_integration();
    test_clia_advanced_si_and_multi();
    std::cout << "All " << g_passed << " sygus_si_inf tests passed!\n";
    return 0;
}

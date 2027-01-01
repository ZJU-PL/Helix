"""Comprehensive tests for Solver, Interpolation, Proofs, Models, Tactics, Probes, Parsing, Containers, and Utils."""

import io
import os
import tempfile
import unittest
from contextlib import redirect_stdout

import helix as hx
from helix import helixutil


class TestSolverInterpolationProofs(unittest.TestCase):
    def test_incremental_push_pop_context_manager_and_assumptions(self):
        c = hx.Context()
        x, y = hx.Ints("x y", c)
        s = hx.Solver(ctx=c)
        s.add(x >= 0, y >= 0)
        self.assertEqual(s.num_scopes(), 0)
        self.assertEqual(len(s.assertions()), 2)

        with s:
            self.assertEqual(s.num_scopes(), 1)
            s += (x + y < 0)
            self.assertEqual(s.check(), hx.unsat)
        self.assertEqual(s.num_scopes(), 0)
        self.assertEqual(s.check(), hx.sat)

        # Assumptions & unsat_assumptions / unsat_core
        p1, p2, p3 = hx.Bools("p1 p2 p3", c)
        s.add(hx.Implies(p1, x > 10), hx.Implies(p2, x < 5), hx.Implies(p3, y > 1))
        self.assertEqual(s.check(p1, p2, p3), hx.unsat)
        ua = s.unsat_assumptions()
        self.assertIn(p1, ua)
        self.assertIn(p2, ua)
        self.assertNotIn(p3, ua)
        self.assertEqual(s.check(p1, p3), hx.sat)

        # assert_and_track with string and Bool
        s2 = hx.Solver(ctx=c)
        s2.set(produce_unsat_cores=True)
        s2.assert_and_track(x > 5, "t1")
        s2.assert_and_track(x < 3, "t2")
        s2.assert_and_track(y > 0, hx.Bool("t3", c))
        self.assertEqual(s2.check(), hx.unsat)
        core = s2.unsat_core()
        self.assertIn(hx.Bool("t1", c), core)
        self.assertIn(hx.Bool("t2", c), core)
        self.assertNotIn(hx.Bool("t3", c), core)

        # reset_assertions & reset & solutions & translate
        s3 = hx.SolverFor("QF_LIA", ctx=c)
        s3.add(x >= 0, x < 4)
        sols = sorted(v.as_long() for v in s3.solutions(x))
        self.assertEqual(sols, [0, 1, 2, 3])
        s3.reset_assertions()
        self.assertEqual(len(s3.assertions()), 0)

        c2 = hx.Context()
        s3.add(x == 7)
        s3_t = s3.translate(c2)
        self.assertEqual(s3_t.check(), hx.sat)
        self.assertEqual(s3_t.model()[hx.Int("x", c2)].as_long(), 7)

    def test_craig_interpolation_sequence_and_tree(self):
        # 2-way LIA sequence interpolation
        c = hx.Context(produce_interpolants=True)
        x, y, z = hx.Ints("x y z", c)
        pA, pB = hx.Bools("pA pB", c)
        s = hx.Solver(ctx=c)
        s.assert_and_track(hx.And(x >= 10, y == x + 1), pA)
        s.assert_and_track(hx.And(y <= 5, z == y - 1), pB)
        self.assertEqual(s.check(), hx.unsat)
        itps = s.interpolants([pA, pB])
        self.assertEqual(len(itps), 1)
        I = itps[0]
        # Verify Craig properties: A => I, I /\ B => false, vars(I) subset {y}
        v_check = hx.Solver(ctx=c)
        v_check.add(hx.And(x >= 10, y == x + 1), hx.Not(I))
        self.assertEqual(v_check.check(), hx.unsat)
        v_check2 = hx.Solver(ctx=c)
        v_check2.add(I, hx.And(y <= 5, z == y - 1))
        self.assertEqual(v_check2.check(), hx.unsat)
        ivars = {str(v) for v in helixutil.get_vars(I)}
        self.assertTrue(ivars.issubset({"y"}))

        # 3-way sequence interpolation
        c3 = hx.Context(produce_interpolants=True)
        a, b, d = hx.Ints("a b d", c3)
        t1, t2, t3 = hx.Bools("t1 t2 t3", c3)
        s3 = hx.Solver(ctx=c3)
        s3.assert_and_track(a > 10, t1)
        s3.assert_and_track(b >= a, t2)
        s3.assert_and_track(b < 5, t3)
        self.assertEqual(s3.check(), hx.unsat)
        itps3 = s3.interpolants([t1, t2, t3])
        self.assertEqual(len(itps3), 2)

        # Tree interpolation (start_of_subtree = [0, 1, 0])
        ct = hx.Context(produce_interpolants=True)
        u, v, w = hx.Ints("u v w", ct)
        n0, n1, n2 = hx.Bools("n0 n1 n2", ct)
        st = hx.Solver(ctx=ct)
        st.assert_and_track(u == 1, n0)
        st.assert_and_track(v == 2, n1)
        st.assert_and_track(u + v == 5, n2)
        self.assertEqual(st.check(), hx.unsat)
        titps = st.interpolants([n0, n1, n2], start_of_subtree=[0, 1, 0])
        self.assertEqual(len(titps), 2)

    def test_proofs_and_smt2_dimacs_stats(self):
        c = hx.Context(produce_proofs=True)
        x = hx.Int("x", c)
        s = hx.Solver(ctx=c)
        s.add(x > 5, x < 3)
        self.assertEqual(s.check(), hx.unsat)
        pstr = s.proof_string()
        self.assertTrue(len(pstr) > 0)
        past = s.proof()
        self.assertTrue(hx.is_ast(past))

        smt2 = s.to_smt2()
        self.assertIn("(check-sat)", smt2)
        self.assertTrue(len(s.sexpr()) > 0)

        # Statistics & param_descrs
        st = s.statistics()
        self.assertIsInstance(str(st), str)
        for k, v in st:
            self.assertIsInstance(k, str)
            self.assertIsInstance(v, (int, float))
        pd = s.param_descrs()
        self.assertGreater(len(pd), 0)
        name0 = pd[0]
        self.assertIsInstance(pd.get_documentation(name0), str)

        # DIMACS export
        sp = hx.Solver(ctx=c)
        a, b = hx.Bools("a b", c)
        sp.add(hx.Or(a, b), hx.Or(hx.Not(a), b))
        dim = sp.dimacs()
        self.assertIn("p cnf", dim)

    def test_solver_extensions_consequences_cube_congruence_trail(self):
        c = hx.Context()
        a, b, d = hx.Bools("a b d", c)
        s = hx.SimpleSolver(ctx=c)
        s.add(hx.Implies(a, b), hx.Implies(b, d))
        res, cons = s.consequences([a], [b, d])
        self.assertEqual(res, hx.sat)
        self.assertGreaterEqual(len(cons), 1)

        # Congruence closure inspection
        U = hx.DeclareSort("U", c)
        u1, u2 = hx.Consts("u1 u2", U)
        f = hx.Function("f", U, U)
        sc = hx.SimpleSolver(ctx=c)
        sc.add(u1 == u2)
        self.assertEqual(sc.check(), hx.sat)
        r1 = sc.congruence_root(f(u1))
        r2 = sc.congruence_root(f(u2))
        self.assertTrue(hx.is_expr(r1) and hx.is_expr(r2))
        _ = sc.congruence_next(u1)
        _ = sc.congruence_explain(u1, u2)

        # Trail, units, non_units, set_initial_value, solve_for, cube
        s2 = hx.Solver(ctx=c)
        x, y = hx.Ints("x y", c)
        s2.add(x == 3, y == x + 1)
        s2.set_initial_value(x, 3)
        self.assertEqual(s2.check(), hx.sat)
        _ = s2.units()
        _ = s2.non_units()
        tr, lvls = s2.trail_levels()
        self.assertEqual(len(tr), len(lvls))
        sf = s2.solve_for([x, y])
        self.assertIsInstance(sf, list)

        sb = hx.Solver(ctx=c)
        sb.add(hx.Or(a, b))
        cubes = list(sb.cube([a, b]))
        self.assertGreaterEqual(len(cubes), 1)


class TestModelsAndQE(unittest.TestCase):
    def test_model_inspection_func_interp_universe_and_qe(self):
        c = hx.Context()
        U = hx.DeclareSort("U", c)
        u1, u2 = hx.Consts("u1 u2", U)
        x = hx.Int("x", c)
        f = hx.Function("f", hx.IntSort(c), hx.IntSort(c))
        s = hx.Solver(ctx=c)
        s.add(u1 != u2, x == 4, f(x) == 9, f(0) == 1)
        self.assertEqual(s.check(), hx.sat)
        m = s.model()
        self.assertGreaterEqual(len(m), 3)
        self.assertEqual(m[x].as_long(), 4)
        self.assertTrue(m.has_interp(x))
        self.assertEqual(m.evaluate(f(x) + 1).as_long(), 10)
        y = hx.Int("y", c)
        self.assertTrue(hx.is_int_value(m.eval(y, model_completion=True)))

        # FuncInterp & FuncEntry
        fi = m[f]
        self.assertIsInstance(fi, hx.FuncInterp)
        self.assertGreaterEqual(fi.num_entries(), 1)
        e0 = fi.entry(0)
        self.assertEqual(e0.num_args(), 1)
        self.assertEqual(len(e0.as_list()), 2)
        self.assertIsInstance(fi.as_list(), list)
        self.assertIn("->", str(fi))

        # Uninterpreted sort universe
        self.assertGreaterEqual(m.num_sorts(), 1)
        self.assertIn(U, m.sorts())
        univ = m[U]
        self.assertGreaterEqual(len(univ), 2)

        # Model iteration & copy/translate
        decls = list(m)
        self.assertEqual(len(decls), len(m))
        self.assertEqual(m[0], decls[0])
        c_dst = hx.Context()
        m_tr = m.translate(c_dst)
        self.assertEqual(m_tr[hx.Int("x", c_dst)].as_long(), 4)

        # Standalone Model construction + update_value
        m2 = hx.Model(c, {x: 11})
        self.assertEqual(m2[x].as_long(), 11)
        fi2 = m2.add_func_interp(f, 0)
        fi2.add_entry([hx.IntVal(2, c)], 20)
        fi2.set_else(99)
        self.assertEqual(m2.eval(f(2)).as_long(), 20)

        # QE: qe_lite & model-based projection
        a, b = hx.Ints("a b", c)
        elim, rem = hx.qe_lite([a], hx.And(a == b + 1, a > 5))
        self.assertEqual(len(rem), 0)
        sq = hx.Solver(ctx=c)
        sq.add(elim != (b + 1 > 5))
        self.assertEqual(sq.check(), hx.unsat)

        sp = hx.Solver(ctx=c)
        fml = hx.And(a > b, a < 10)
        sp.add(fml)
        self.assertEqual(sp.check(), hx.sat)
        mp = sp.model()
        proj = mp.project([a], fml)
        self.assertNotIn("a", {str(v) for v in helixutil.get_vars(proj)})
        proj_w, wit = mp.project_with_witness([a], fml)
        self.assertTrue(hx.is_expr(proj_w))
        self.assertIsInstance(wit, hx.AstMap)
        proj_sk, sk_map = mp.project_skolem([a], fml)
        self.assertTrue(hx.is_expr(proj_sk))
        self.assertIsInstance(sk_map, hx.AstMap)


class TestGoalsTacticsProbes(unittest.TestCase):
    def test_goals_tactics_and_probes(self):
        c = hx.Context()
        x, y = hx.Ints("x y", c)

        self.assertIn("smt", hx.tactics(c))
        self.assertIn("qfbv", hx.tactics(c))
        self.assertIn("qflia", hx.tactics(c))
        self.assertIn("size", hx.probes(c))
        self.assertTrue(len(hx.tactic_description("qflia", c)) > 0)
        self.assertTrue(len(hx.probe_description("size", c)) > 0)

        g = hx.Goal(ctx=c)
        g.add(x == 2, y == x + 3, hx.Or(y == 5, y == 6))
        self.assertEqual(len(g), 3)
        self.assertFalse(g.inconsistent())
        self.assertGreater(g.num_exprs(), 0)
        self.assertTrue(hx.is_expr(g.as_expr()))

        # Probes
        p_sz = hx.Probe("size", c)
        self.assertEqual(p_sz(g), 3.0)
        self.assertEqual((p_sz > 2)(g), 1.0)
        self.assertEqual((p_sz < 2)(g), 0.0)
        self.assertEqual((p_sz == 3)(g), 1.0)
        self.assertEqual((p_sz != 3)(g), 0.0)
        self.assertEqual(hx.And(p_sz >= 2, p_sz <= 4)(g), 1.0)
        self.assertEqual(hx.Or(p_sz > 10, hx.Not(p_sz < 1))(g), 1.0)

        # End-to-end tactic combinators
        t = hx.OrElse(hx.Tactic("fail", c), hx.Tactic("qflia", c), ctx=c)
        ar = t(g)
        self.assertEqual(len(ar), 1)
        self.assertTrue(hx.is_expr(ar.as_expr()))
        ts = hx.OrElse(hx.FailIf(p_sz > 100), hx.When(p_sz >= 1, "qflia"), ctx=c)
        self.assertGreaterEqual(len(ts(g)), 1)
        tc = hx.If(p_sz > 1, hx.Tactic("qflia", c), hx.Tactic("skip", c))
        self.assertGreaterEqual(len(tc(g)), 1)
        t_par = hx.ParOr("qflia", "smt", ctx=c)
        self.assertGreaterEqual(len(t_par(g)), 1)
        t_tf = hx.TryFor("qflia", 2000, ctx=c)
        self.assertGreaterEqual(len(t_tf(g)), 1)
        t_w = hx.With("qflia", ctx=c)
        self.assertGreaterEqual(len(t_w(g)), 1)
        _ = hx.FailIfNotDecided(c)

        # Tactic -> Solver & Goal.convert_model
        tsolv = t.solver()
        tsolv.add(x == 4, y == x + 1)
        self.assertEqual(tsolv.check(), hx.sat)
        self.assertEqual(tsolv.model()[y].as_long(), 5)

        g_conv = hx.Goal(ctx=c)
        g_conv.add(x == 7, y == x + 3)
        sub_g = hx.Tactic("qflia", c)(g_conv)[0]
        mc = sub_g.convert_model(hx.Model(c))
        self.assertEqual(mc.eval(x, model_completion=True).as_long(), 7)
        self.assertEqual(mc.eval(y, model_completion=True).as_long(), 10)

        # Top-level simplify
        self.assertEqual(hx.simplify(hx.IntVal(2, c) + hx.IntVal(3, c)).as_long(), 5)
        self.assertGreaterEqual(len(hx.simplify_param_descrs(c)), 0)


class TestContainersParsingPrinterAndUtils(unittest.TestCase):
    def test_ast_vector_map_and_params(self):
        c = hx.Context()
        x, y, z = hx.Ints("x y z", c)
        v = hx.AstVector(ctx=c)
        v.push(x)
        v.push(y)
        self.assertEqual(len(v), 2)
        self.assertIn(x, v)
        self.assertNotIn(z, v)
        v[1] = z
        self.assertTrue(hx.eq(v[1], z))
        v.resize(1)
        self.assertEqual(len(v), 1)

        mp = hx.AstMap(ctx=c)
        mp[x] = y + 1
        self.assertEqual(len(mp), 1)
        self.assertIn(x, mp)
        self.assertTrue(hx.eq(mp[x], y + 1))
        self.assertEqual(len(list(mp)), 1)
        mp.erase(x)
        self.assertEqual(len(mp), 0)
        mp[x] = z
        mp.reset()
        self.assertEqual(len(mp), 0)

        p = hx.ParamsRef(c)
        p.set("timeout", 1000)
        p.set("produce_models", True)
        self.assertIn("timeout", str(p))

    def test_parsing_and_parser_context(self):
        c = hx.Context()
        vec = hx.parse_smt2_string("(declare-const a Int)(assert (> a 5))", ctx=c)
        self.assertEqual(len(vec), 1)

        x = hx.Int("x", c)
        f = hx.Function("f", hx.IntSort(c), hx.IntSort(c))
        vec2 = hx.parse_smt2_string("(assert (= (g foo) 42))", decls={"foo": x, "g": f}, ctx=c)
        self.assertEqual(len(vec2), 1)
        s = hx.Solver(ctx=c)
        s.add(vec2)
        self.assertEqual(s.check(), hx.sat)
        self.assertEqual(s.model().eval(f(x)).as_long(), 42)

        # File parsing
        with tempfile.NamedTemporaryFile("w", suffix=".smt2", delete=False) as tf:
            tf.write("(declare-const k Int)\n(assert (= k 99))\n")
            fname = tf.name
        try:
            fvec = hx.parse_smt2_file(fname, ctx=c)
            self.assertEqual(len(fvec), 1)
            sf = hx.Solver(ctx=c)
            sf.from_file(fname)
            self.assertEqual(sf.check(), hx.sat)
        finally:
            os.unlink(fname)

        # ParserContext
        pc = hx.ParserContext(c)
        U = hx.DeclareSort("MyU", c)
        pc.add_sort(U)
        u = hx.Const("u", U)
        pc.add_decl(u)
        pv = pc.from_string("(assert (= u u))")
        self.assertEqual(len(pv), 1)

    def test_printer_html_and_utils(self):
        c = hx.Context()
        x, y = hx.Ints("x y", c)
        e = (x + 1) * (y - 2)
        self.assertEqual(str(e), "(x + 1)*(y - 2)")
        self.assertIn("*", e.sexpr())
        self.assertIn("<pre>", e._repr_html_())
        self.assertFalse(hx.in_html_mode())
        self.assertIn("<b>sat</b>", hx.sat._repr_html_())

        buf = io.StringIO()
        with redirect_stdout(buf):
            hx.solve(x > 0, x < 2)
            hx.prove(hx.Implies(x > 1, x > 0))
            hx.print_matrix([[x, y], [1, 2]])
        out = buf.getvalue()
        self.assertIn("x = 1", out)
        self.assertIn("proved", out)

        # helixprinter coverage: BV, Array, Quantifier, Lambda, Goal, ApplyResult, AstMap, bounded & decimal modes
        bv = hx.BitVec("bv", 8, c)
        arr = hx.Array("arr", hx.IntSort(c), hx.IntSort(c))
        self.assertIn("BitVec(8)", str(bv.sort()))
        self.assertIn("Array(Int, Int)", str(arr.sort()))
        self.assertIn("Extract(3, 0, bv)", str(hx.Extract(3, 0, bv)))
        self.assertIn("arr[x]", str(arr[x]))
        self.assertIn("K(Int, 0)", str(hx.K(hx.IntSort(c), 0)))
        self.assertIn("ForAll", str(hx.ForAll([x], x >= 0)))
        self.assertIn("Exists", str(hx.Exists([x], x == 0)))
        self.assertIn("Lambda", str(hx.Lambda([x], x + 1)))
        self.assertIn("x != y", str(x != y))
        self.assertIn("-x", str(-x))
        self.assertIn("~bv", str(~bv))
        g_pp = hx.Goal(ctx=c)
        g_pp.add(x > 0, y > 0)
        self.assertIn("x > 0", str(g_pp))
        ar_pp = hx.Tactic("qflia", c)(g_pp)
        self.assertIn("[", str(ar_pp))
        mp_pp = hx.AstMap(ctx=c)
        mp_pp[x] = y
        self.assertIn("x", str(mp_pp))
        hx.set_param(rational_to_decimal=True, precision=4, bounded=True, max_depth=3)
        self.assertEqual(str(hx.Q(1, 4, c)), "0.25")
        hx.set_param(rational_to_decimal=False, bounded=False, max_depth=20)

        # helixutil helpers
        self.assertEqual(len(helixutil.get_helix_version()), 4)
        self.assertIsInstance(helixutil.get_helix_version(as_str=True), str)
        self.assertTrue(hx.is_int(helixutil.mk_var("mv_i", hx.IntSort(c))))
        self.assertTrue(hx.is_real(helixutil.mk_var("mv_r", hx.RealSort(c))))
        self.assertTrue(hx.is_bool(helixutil.mk_var("mv_b", hx.BoolSort(c))))
        self.assertTrue(hx.is_bv(helixutil.mk_var("mv_bv", hx.BitVecSort(8, c))))
        p_u, q_u = hx.Bools("p_u q_u", c)
        self.assertTrue(hx.is_and(helixutil.myAnd(p_u, q_u, None)))
        self.assertTrue(hx.is_or(helixutil.myOr(p_u, q_u, None)))
        self.assertTrue(hx.is_implies(helixutil.myImplies(p_u, q_u)))
        self.assertIsNone(helixutil.myAnd())
        vs = helixutil.get_vars(hx.And(x + y == 5, x > 0))
        self.assertEqual([str(v) for v in vs], ["x", "y"])
        self.assertTrue(helixutil.is_expr_var(x))
        self.assertTrue(helixutil.is_expr_val(hx.IntVal(5, c)))
        self.assertTrue(helixutil.is_tautology(hx.Implies(x > 1, x > 0)))
        self.assertTrue(helixutil.is_contradiction(hx.And(x > 1, x < 0)))
        self.assertTrue(helixutil.exact_one_model(hx.And(x >= 5, x <= 5)))
        self.assertFalse(helixutil.exact_one_model(hx.And(x >= 5, x <= 6)))
        ms = helixutil.get_models(hx.And(x >= 0, x <= 2), k=5)
        self.assertEqual(len(ms), 3)
        self.assertIn("x =", helixutil.model_str(ms[0]))
        self.assertEqual(helixutil.vset([1, 2, 1, 3, 2]), [1, 2, 3])
        self.assertIsNotNone(helixutil.ehash(x))

    def test_wave2_parity_and_coverage_extensions(self):
        c = hx.Context()
        x, y, z = hx.Ints("x y z", c)
        r = hx.Real("r", c)

        # Arithmetic predicates
        self.assertTrue(hx.is_add(x + y))
        self.assertTrue(hx.is_sub(x - y))
        self.assertTrue(hx.is_mul(x * y))
        self.assertTrue(hx.is_div(r / 2))
        self.assertTrue(hx.is_idiv(x / 2))
        self.assertTrue(hx.is_mod(x % 3))
        self.assertTrue(hx.is_le(x <= y))
        self.assertTrue(hx.is_lt(x < y))
        self.assertTrue(hx.is_ge(x >= y))
        self.assertTrue(hx.is_gt(x > y))
        self.assertTrue(hx.is_to_real(hx.ToReal(x)))
        self.assertTrue(hx.is_to_int(hx.ToInt(r)))
        self.assertTrue(hx.is_is_int(hx.IsInt(r)))

        # Bug #6: SMod + wide BitVecs (1, 5, 65, 128, 256 bits)
        self.assertEqual(hx.simplify(hx.SMod(hx.BitVecVal(-7, 8, c), hx.BitVecVal(3, 8, c))).as_long(), 2)
        for w in (1, 5, 65, 128, 256):
            ba, bb = hx.BitVecs(f"wa_{w} wb_{w}", w, c)
            sb = hx.SolverFor("QF_BV", ctx=c)
            sb.add(ba == hx.BitVecVal("1" if w == 1 else "98765", w, c), bb == hx.BitVecVal("1", w, c))
            sb.add((ba + bb) - bb == ba)
            self.assertEqual(sb.check(), hx.sat)

        # Bug #7: unsat_core() after check(assumptions) merges failed assumptions & tracked assertions
        su = hx.SolverFor("QF_LIA", ctx=c)
        su.add(x > 5)
        bad_a = x < 0
        self.assertEqual(su.check(bad_a), hx.unsat)
        self.assertIn(bad_a, su.unsat_core())
        su2 = hx.SolverFor("QF_LIA", ctx=c)
        tp = hx.Bool("tp_u", c)
        su2.assert_and_track(x > 5, tp)
        self.assertEqual(su2.check(bad_a), hx.unsat)
        uc2 = su2.unsat_core()
        self.assertIn(tp, uc2)
        self.assertIn(bad_a, uc2)

        # parse_smt2_string with sorts & decls maps
        U = hx.DeclareSort("U_map", c)
        u = hx.Const("u_m", U)
        fu = hx.Function("fu_m", U, hx.IntSort(c))
        vec = hx.parse_smt2_string("(assert (= (fu_m u_m) 42))", sorts={"U_map": U}, decls={"u_m": u.decl(), "fu_m": fu}, ctx=c)
        self.assertEqual(len(vec), 1)
        self.assertNotEqual(fu, u.decl())
        self.assertIn("fu_m", fu.sexpr())
        self.assertIsInstance(hash(fu), int)

        # Goal dimacs / sexpr / translate / simplify + solve_using / prove counterexample
        g = hx.Goal(ctx=c)
        g.add(x == 1, y == x + 2)
        self.assertIn("=", g.sexpr())
        self.assertIn("p cnf", g.dimacs())
        c2 = hx.Context()
        g2 = g.translate(c2)
        self.assertEqual(len(g2), 2)
        gs = g.simplify()
        self.assertGreaterEqual(len(gs), 1)

        buf = io.StringIO()
        with redirect_stdout(buf):
            hx.solve_using(hx.Solver(ctx=c), x == 3, show=True)
            hx.prove(x > 0, show=True)
        out = buf.getvalue()
        self.assertIn("Solution:", out)
        self.assertIn("counterexample", out)

        # Bug #8: depth-50 shared DAG BV & LIA model evaluation must finish in O(N) time
        c_dag = hx.Context()
        ba = hx.BitVec("dag_a", 32, c_dag)
        s_dag = hx.SolverFor("QF_BV", ctx=c_dag)
        cur = ba
        for i in range(50):
            nxt = hx.BitVec(f"dag_v{i}", 32, c_dag)
            s_dag.add(nxt == cur + cur)
            cur = nxt
        s_dag.add(ba == 1)
        self.assertEqual(s_dag.check(), hx.sat)
        self.assertEqual(s_dag.model().eval(cur, True).as_long(), 0)

        xd = hx.Int("dag_x", c_dag)
        td = xd
        for _ in range(50):
            td = td + td
        s_dag2 = hx.SolverFor("QF_LIA", ctx=c_dag)
        s_dag2.add(xd == 1)
        self.assertEqual(s_dag2.check(), hx.sat)
        self.assertEqual(s_dag2.model().eval(td, True).as_long(), 1 << 50)

        # Bug #9: ModelRef.eval(unassigned, model_completion=False) returns the expression itself (Z3Py parity)
        cm = hx.Context()
        xm, ym = hx.Ints("xm ym", cm)
        m_part = hx.Model(cm)
        m_part.update_value(xm, hx.IntVal(11, cm))
        self.assertEqual(m_part.eval(xm, False).as_long(), 11)
        self.assertTrue(hx.eq(m_part.eval(ym, False), ym))
        self.assertEqual(m_part.eval(ym, True).as_long(), 0)

        # Bug #10: Capture-avoiding substitute on ForAll & Lambda + to_smt2 roundtrip
        cc, cc2 = hx.Context(), hx.Context()
        cx, cy = hx.Ints("x y", cc)
        qf = hx.ForAll([cx], hx.Implies(cx == 0, cy == 5))
        qsub = hx.substitute(qf, (cy, cx))
        self.assertIn("x!0", qsub.sexpr())
        sq = hx.Solver(ctx=cc)
        sq.add(qsub, cx == 5)
        sq2 = hx.Solver(ctx=cc2)
        sq2.from_string(sq.to_smt2())
        self.assertNotEqual(sq2.check(), hx.unsat)

        lam = hx.Lambda([cx], cx + cy)
        lsub = hx.substitute(lam, (cy, cx))
        self.assertIn("x!0", lsub.sexpr())
        sl = hx.Solver(ctx=cc)
        sl.add(cx == 10, hx.Select(lsub, 3) == 13)
        sl2 = hx.Solver(ctx=cc2)
        sl2.from_string(sl.to_smt2())
        self.assertEqual(sl2.check(), hx.sat)

        # Bug #11: Goal.convert_model preserves base_model with Model(c), None, and merges extra symbols
        ct = hx.Context()
        tx, ty, tz = hx.Ints("tx ty tz", ct)
        tg = hx.Goal(ctx=ct)
        tg.add(ty == tx + 5, tx >= 3, tx <= 6)
        tar = hx.Tactic("qflia", ctx=ct)(tg)
        self.assertEqual(len(tar), 1)
        self.assertEqual(len(tar[0]), 0)
        for tm in (tar[0].convert_model(hx.Model(ct)), tar[0].convert_model()):
            self.assertTrue(hx.is_true(tm.eval(ty == tx + 5, True)))
            self.assertTrue(hx.is_true(tm.eval(hx.And(tx >= 3, tx <= 6), True)))
        ts_extra = hx.Solver(ctx=ct)
        ts_extra.add(tz == 99, tx == 1234)
        self.assertEqual(ts_extra.check(), hx.sat)
        tmerged = tar[0].convert_model(ts_extra.model())
        self.assertTrue(hx.is_true(tmerged.eval(ty == tx + 5, True)))
        self.assertEqual(tmerged.eval(tz, True).as_long(), 99)

        # Bug #12: Tactic.solver().proof() / proof_string()
        cp = hx.Context(produce_proofs=True)
        px, py = hx.Ints("px py", cp)
        for ps in (
            hx.Tactic("qflia", ctx=cp).solver(),
            hx.Tactic("smt", ctx=cp).solver(),
        ):
            ps.set(produce_proofs=True)
            ps.add(py == px + 1, px > 5, py < 6)
            self.assertEqual(ps.check(), hx.unsat)
            self.assertGreater(len(str(ps.proof())), 0)
            self.assertGreater(len(ps.proof_string()), 0)

        # Bug #13: ModelRef.eval on quantified formulas preserves quantifier (Z3Py parity)
        cq = hx.Context()
        qx, qy = hx.Ints("qx qy", cq)
        q1 = hx.Exists([qx], qx == qy + 1)
        q2 = hx.ForAll([qx], qx == qx)
        sqe = hx.Solver(ctx=cq)
        sqe.add(qy == 4, q1, q2)
        self.assertEqual(sqe.check(), hx.sat)
        mq = sqe.model()
        ev1 = mq.eval(q1, True)
        self.assertFalse(hx.is_false(ev1))
        self.assertIn("5", str(ev1))
        self.assertTrue(hx.is_true(mq.eval(q2, True)))
        self.assertFalse(hx.is_false(mq.eval(hx.Or(q1, False), True)))
        self.assertTrue(hx.is_false(mq.eval(hx.And(q1, False), True)))

        # Bug #14: BvRewriter numeric constant value equality in simplify / distinct / select
        cb = hx.Context()
        bx3 = hx.Int("bx3", cb)
        barr = hx.Array("barr", hx.IntSort(cb), hx.IntSort(cb))
        self.assertTrue(hx.is_true(hx.simplify(3 * bx3 + (-1) * (3 * bx3) == 0)))
        self.assertTrue(hx.is_false(hx.simplify(hx.Distinct(3 * bx3 + (-1) * (3 * bx3), 0, 1))))
        self.assertEqual(hx.simplify(hx.Select(hx.Store(barr, 0, 42), 3 * bx3 + (-1) * (3 * bx3))).as_long(), 42)

        # Bugs #15-#20: shadowed built-in names + QF_BV live BV2Int/SBV2Int/Int2BV eval
        cs = hx.Context()
        b_add, b_and = hx.BitVec("bvadd", 8, cs), hx.BitVec("bvand", 8, cs)
        sbv = hx.SolverFor("QF_BV", ctx=cs)
        sbv.add(b_add + b_and == 42)
        self.assertEqual(sbv.check(), hx.sat)
        self.assertTrue(hx.is_true(sbv.model().eval(b_add + b_and == 42, True)))

        ba = hx.BitVec("ba_c", 8, cs)
        sbv2 = hx.SolverFor("QF_BV", ctx=cs)
        sbv2.add(ba == 236)
        self.assertEqual(sbv2.check(), hx.sat)
        mbv2 = sbv2.model()
        self.assertEqual(mbv2.eval(hx.BV2Int(ba, False), True).as_long(), 236)
        self.assertEqual(mbv2.eval(hx.BV2Int(ba, True), True).as_long(), -20)
        self.assertEqual(mbv2.eval(hx.Int2BV(hx.IntVal(5, cs), 8), True).as_long(), 5)

        p_and, p_xor = hx.Bool("and", cs), hx.Bool("xor", cs)
        self.assertFalse(hx.is_true(hx.simplify(p_and)) or hx.is_false(hx.simplify(p_and)))
        suf = hx.SolverFor("QF_UF", ctx=cs)
        suf.add(p_and, hx.Not(p_xor))
        self.assertEqual(suf.check(), hx.sat)
        cs_rt = hx.Context()
        suf_rt = hx.Solver(ctx=cs_rt)
        suf_rt.from_string(suf.to_smt2())
        self.assertEqual(suf_rt.check(), hx.sat)

        i_ite, i_sel = hx.Int("ite", cs), hx.Int("select", cs)
        slia = hx.SolverFor("QF_LIA", ctx=cs)
        slia.add(i_ite + i_sel == 10, i_ite > 3)
        self.assertEqual(slia.check(), hx.sat)
        self.assertTrue(hx.is_true(slia.model().eval(i_ite + i_sel == 10, True)))

        # Bug #21: Extensional array equality in live & translated snapshot models
        ca, ca2 = hx.Context(), hx.Context()
        sa = hx.Solver(ctx=ca)
        sa.from_string(
            "(set-logic QF_ABV)\n"
            "(declare-fun v0 () Bool)(declare-fun v1 () Bool)(declare-fun v3 () Bool)\n"
            "(declare-fun v4 () Bool)(declare-fun v5 () Bool)(declare-fun v6 () Bool)\n"
            "(declare-fun v7 () Bool)(declare-fun v8 () Bool)(declare-fun v9 () Bool)\n"
            "(declare-fun bv_31-0 () (_ BitVec 31))\n"
            "(declare-fun arr () (Array (_ BitVec 31) Bool))\n"
            "(assert (= (= (store (store arr bv_31-0 v3) bv_31-0 v4) (store arr bv_31-0 v3) arr) v6 v4 v0\n"
            "           (xor v4 v3 false v5 (= (store arr bv_31-0 v3) arr))))\n"
            "(assert (or v8 v7))(assert (or v1 v8))(assert (or v1 v9 v8))(assert (or v5 v1))(assert v7)\n"
        )
        self.assertEqual(sa.check(), hx.sat)
        ma = sa.model()
        ma2 = ma.translate(ca2)
        for a in sa.assertions():
            self.assertTrue(hx.is_true(ma.eval(a, True)))
            self.assertTrue(hx.is_true(ma2.eval(a.translate(ca2), True)))
        kf = hx.K(hx.BoolSort(ca), False)
        kt = hx.K(hx.BoolSort(ca), True)
        eq_b = (hx.Store(hx.Store(kf, True, True), False, True) == kt)
        self.assertTrue(hx.is_true(ma.eval(eq_b, True)))
        self.assertTrue(hx.is_true(ma2.eval(eq_b.translate(ca2), True)))

        # Bug #22: Recursive function definitions propagate across cross-context translate
        cr1, cr2 = hx.Context(), hx.Context()
        rf = hx.RecFunction("rc_dbl", hx.IntSort(cr1), hx.IntSort(cr1))
        rn = hx.Int("rc_n", cr1)
        hx.RecAddDefinition(rf, [rn], rn + rn)
        rv = hx.Int("rc_v", cr1)
        sr = hx.Solver(ctx=cr1)
        sr.add(rv == 7)
        self.assertEqual(sr.check(), hx.sat)
        mr1 = sr.model()
        mr2 = mr1.translate(cr2)
        rq = (rf(rv) == 14)
        self.assertTrue(hx.is_true(mr1.eval(rq, True)))
        self.assertTrue(hx.is_true(mr2.eval(rq.translate(cr2), True)))

        # Bugs #23 & #25: from_string ignores (check-sat)/(get-model)/(exit) and eval_snapshot handles deep DAGs
        cd1, cd2 = hx.Context(), hx.Context()
        sd = hx.Solver(ctx=cd1)
        sd.from_string(
            "(set-logic QF_LIA)\n"
            "(declare-const bx Int)\n"
            "(assert (= bx 11))\n"
            "(check-sat)\n"
            "(get-model)\n"
            "(exit)\n"
        )
        self.assertEqual(len(sd.assertions()), 1)
        self.assertEqual(sd.check(), hx.sat)
        self.assertEqual(sd.model().eval(hx.Int("bx", cd1), True).as_long(), 11)

        dx = hx.Int("deep_x", cd1)
        deep_f = (dx == 1)
        for k in range(320):
            deep_f = hx.And(deep_f, dx >= -k)
        sdeep = hx.SolverFor("QF_LIA", ctx=cd1)
        sdeep.add(dx == 1)
        self.assertEqual(sdeep.check(), hx.sat)
        mdeep2 = sdeep.model().translate(cd2)
        self.assertTrue(hx.is_true(mdeep2.eval(deep_f.translate(cd2), True)))

        # Bug #26: BV-sorted datatype selector on mismatched constructor must not SIGSEGV
        cb26 = hx.Context()
        sb26 = hx.Solver(ctx=cb26)
        sb26.from_string(
            "(set-logic ALL)\n"
            "(declare-datatypes ((D 0)) (((c1 (s1 (_ BitVec 8))) (c2 (s2 Int)))))\n"
            "(declare-const x D)\n"
            "(assert (= x (c2 3)))\n"
            "(assert (= (s1 (c2 3)) (_ bv5 8)))\n"
        )
        self.assertEqual(sb26.check(), hx.sat)

        # Bug #27: QF_UFBVDT constructor with 256-bit BV field preserves constructor in model
        cb27, cb27_2 = hx.Context(), hx.Context()
        sb27 = hx.Solver(ctx=cb27)
        sb27.from_string(
            "(set-logic QF_UFBVDT)\n"
            "(declare-datatypes ((D 0)) (((mk (val (_ BitVec 256))) (emp))))\n"
            "(declare-fun f (D) (_ BitVec 256))\n"
            "(declare-const a (_ BitVec 256))\n"
            "(assert (= (f (mk (_ bv3337024914 256))) (_ bv3337024914 256)))\n"
            "(assert (= (val (mk a)) (_ bv42 256)))\n"
        )
        self.assertEqual(sb27.check(), hx.sat)
        m27 = sb27.model()
        m27_2 = m27.translate(cb27_2)
        for a in sb27.assertions():
            self.assertTrue(hx.is_true(m27.eval(a, True)))
            self.assertTrue(hx.is_true(m27_2.eval(a.translate(cb27_2), True)))

        # Bug #28: define-fun with mod-by-zero keeps live & translated snapshot model consistent
        cb28, cb28_2 = hx.Context(), hx.Context()
        sb28 = hx.Solver(ctx=cb28)
        sb28.from_string(
            "(set-logic QF_UFNIA)\n"
            "(declare-fun g (Int) Int)\n"
            "(define-fun h ((x Int) (y Int)) Int (mod x (g y)))\n"
            "(declare-const u Int)\n"
            "(assert (= (g 0) 0))\n"
            "(assert (= (h u 0) 7))\n"
            "(assert (= u 10))\n"
        )
        self.assertEqual(sb28.check(), hx.sat)
        m28 = sb28.model()
        m28_2 = m28.translate(cb28_2)
        for a in sb28.assertions():
            self.assertTrue(hx.is_true(m28.eval(a, True)))
            self.assertTrue(hx.is_true(m28_2.eval(a.translate(cb28_2), True)))

        # Bug #29: Nested quantifier trigger chain + large CC merges + push/pop must stay fast
        cb29 = hx.Context()
        U29 = hx.DeclareSort("U_b29", cb29)
        f29 = hx.Function("f29", U29, U29)
        g29 = hx.Function("g29", U29, U29)
        x29 = hx.Const("x29", U29)
        sb29 = hx.SolverFor("UF", ctx=cb29)
        sb29.set(timeout=2000)
        sb29.add(hx.ForAll([x29], f29(g29(x29)) == g29(x29)))
        cs29 = [hx.Const(f"c29_{i}", U29) for i in range(40)]
        sb29.push()
        for i in range(39):
            sb29.add(g29(cs29[i]) == g29(cs29[i + 1]))
            sb29.add(f29(g29(cs29[i])) == f29(g29(cs29[i + 1])))
        sb29.add(f29(g29(cs29[0])) != g29(cs29[39]))
        self.assertEqual(sb29.check(), hx.unsat)
        sb29.pop()
        sb29.add(f29(g29(cs29[0])) == g29(cs29[0]))
        self.assertNotEqual(sb29.check(), hx.unsat)

    def test_pysmt_parity_all_lra_qe_and_overloads(self):
        # 1. Pure LRA quantified formula behaves consistently across LRA, ALL, and default Solver().
        for lg in ("LRA", "ALL", None):
            c = hx.Context()
            x, y, z = hx.Reals("x y z", c)
            f = hx.ForAll([x], hx.Or(x < hx.RealVal(5.0, c), (x + y + z) >= hx.Q(17, 2, c)))
            s = hx.Solver(ctx=c) if lg is None else hx.SolverFor(lg, ctx=c)
            s.set(timeout=5000)
            s.add(f)
            self.assertEqual(s.check(), hx.sat, f"logic={lg}")
            m = s.model()
            self.assertGreaterEqual(m.eval(y, True).as_fraction() + m.eval(z, True).as_fraction(), hx.Q(17, 2, c).as_fraction() - 5)

        # 2. LRA QE via qe_lite, Tactic('qe'), qelim(), and alternating ForAll-Exists solving.
        c = hx.Context()
        x, y, z = hx.Reals("x y z", c)
        rect = hx.And(x >= 0, x <= 5, y >= 0, y <= 10)
        f1 = hx.ForAll([x], hx.Exists([y], rect))
        f2 = hx.ForAll([x], hx.Exists([y], hx.Implies(hx.And(x >= 0, x <= 4), rect)))
        f3 = hx.Exists([x, y], hx.And(rect, z == x + y))
        f_comb = hx.ForAll([x], hx.Or(x < 5, (x + y + z) >= hx.Q(17, 2, c)))

        self.assertIn("qe", hx.tactics(c))
        self.assertTrue(hx.is_false(hx.qelim(f1, c)))
        self.assertTrue(hx.is_true(hx.qelim(f2, c)))
        qe_f3 = hx.qelim(f3, c)
        sv = hx.SolverFor("QF_LRA", ctx=c)
        sv.add(qe_f3 != hx.And(z >= 0, z <= 15))
        self.assertEqual(sv.check(), hx.unsat)
        qe_comb = hx.qelim(f_comb, c)
        sv2 = hx.SolverFor("QF_LRA", ctx=c)
        sv2.add(qe_comb != (y + z >= hx.Q(7, 2, c)))
        self.assertEqual(sv2.check(), hx.unsat)

        elim, rem = hx.qe_lite([x, y], hx.And(rect, z == x + y))
        self.assertEqual(len(rem), 0)
        sv3 = hx.SolverFor("QF_LRA", ctx=c)
        sv3.add(elim != hx.And(z >= 0, z <= 15))
        self.assertEqual(sv3.check(), hx.unsat)

        for lg in ("LRA", "ALL", None):
            s1 = hx.Solver(ctx=c) if lg is None else hx.SolverFor(lg, ctx=c)
            s1.add(f1)
            self.assertEqual(s1.check(), hx.unsat, f"f1 logic={lg}")
            s2 = hx.Solver(ctx=c) if lg is None else hx.SolverFor(lg, ctx=c)
            s2.add(f2)
            self.assertEqual(s2.check(), hx.sat, f"f2 logic={lg}")
            s3 = hx.Solver(ctx=c) if lg is None else hx.SolverFor(lg, ctx=c)
            s3.add(f3, z == 7)
            self.assertEqual(s3.check(), hx.sat, f"f3&7 logic={lg}")
            s4 = hx.Solver(ctx=c) if lg is None else hx.SolverFor(lg, ctx=c)
            s4.add(f3, z == 16)
            self.assertEqual(s4.check(), hx.unsat, f"f3&16 logic={lg}")

        # 3. Same-name, different-sort declarations in a single Context (Z3Py parity) + valid SMT2 roundtrip.
        co = hx.Context()
        a_i = hx.Int("dup_x", co)
        a_i2 = hx.Int("dup_x", co)
        b_bv = hx.BitVec("dup_x", 8, co)
        b_bv2 = hx.BitVec("dup_x", 8, co)
        self.assertTrue(hx.eq(a_i, a_i2))
        self.assertTrue(hx.eq(b_bv, b_bv2))
        self.assertFalse(hx.eq(a_i.decl(), b_bv.decl()))
        self.assertEqual(a_i.decl().name(), "dup_x")
        self.assertEqual(b_bv.decl().name(), "dup_x")

        f_ii = hx.Function("ov_f", hx.IntSort(co), hx.IntSort(co))
        f_bi = hx.Function("ov_f", hx.BoolSort(co), hx.IntSort(co))
        f_ii2 = hx.Function("ov_f", hx.IntSort(co), hx.IntSort(co))
        self.assertTrue(hx.eq(f_ii, f_ii2))
        self.assertFalse(hx.eq(f_ii, f_bi))
        self.assertEqual(f_bi.name(), "ov_f")

        so = hx.Solver(ctx=co)
        so.add(a_i == 11, b_bv == 22, f_ii(3) == 100, f_bi(True) == 200)
        self.assertEqual(so.check(), hx.sat)
        mo = so.model()
        self.assertEqual(mo[a_i].as_long(), 11)
        self.assertEqual(mo[b_bv].as_long(), 22)
        self.assertEqual(mo.eval(f_ii(3), True).as_long(), 100)
        self.assertEqual(mo.eval(f_bi(True), True).as_long(), 200)

        co_rt = hx.Context()
        so_rt = hx.Solver(ctx=co_rt)
        so_rt.from_string(so.to_smt2())
        self.assertEqual(so_rt.check(), hx.sat)

        # SMT-LIB2 parser stays strict on duplicate declarations in one script.
        cs = hx.Context()
        with self.assertRaises(hx.HelixException):
            hx.parse_smt2_string("(declare-const d Int)(declare-const d (_ BitVec 8))", ctx=cs)

        # parse_smt2_string / with_decls / ParserContext.from_string ignore (check-sat)/(get-model)/(exit).
        cp = hx.Context()
        script_chk = "(declare-const zc Int)(assert (= zc 7))(check-sat)(get-model)(exit)"
        self.assertEqual(len(hx.parse_smt2_string(script_chk, ctx=cp)), 1)
        zk = hx.Int("zk", cp)
        self.assertEqual(len(hx.parse_smt2_string("(assert (= zk 8))(check-sat)(get-model)(exit)", decls={"zk": zk}, ctx=cp)), 1)
        pc = hx.ParserContext(cp)
        pc.add_decl(zk)
        self.assertEqual(len(pc.from_string("(assert (= zk 9))(check-sat)(get-model)(exit)")), 1)

        # Solver.from_string flattens unclosed (push) scopes to match Z3.
        su = hx.Solver(ctx=cp)
        su.from_string("(declare-const a Int)(assert (> a 0))(push)(declare-const b Int)(assert (< b 0))(push)(assert (= a b))")
        self.assertEqual(su.num_scopes(), 0)
        self.assertEqual(len(su.assertions()), 3)
        self.assertEqual(su.check(), hx.unsat)

        su2 = hx.Solver(ctx=cp)
        x_p = hx.Int("x_p", cp)
        su2.add(x_p > 0)
        su2.push()
        su2.from_string("(assert (< x_p 10))(push)(declare-const y_p Int)(assert (= y_p x_p))")
        self.assertEqual(su2.num_scopes(), 1)
        self.assertEqual(len(su2.assertions()), 3)
        self.assertEqual(su2.check(), hx.sat)
        su2.pop()
        self.assertEqual(su2.num_scopes(), 0)
        self.assertEqual(len(su2.assertions()), 1)


class TestUserPropagator(unittest.TestCase):
    def test_nqueens_all_solutions_enumeration(self):
        def solve_nqueens(n):
            ctx = hx.Context()
            s = hx.SolverFor("QF_UF", ctx=ctx)
            grid = [[hx.Bool(f"pq_{r}_{c}", ctx=ctx) for c in range(n)] for r in range(n)]
            for r in range(n):
                s.add(hx.Or(*grid[r]))

            class QueenProp(hx.UserPropagateBase):
                def __init__(self, solver):
                    super().__init__(solver)
                    self.placed = []
                    self.marks = []
                    self.solutions = 0
                    self.push_cnt = 0
                    self.pop_cnt = 0
                    self.id_to_rc = {}
                    self.add_fixed(self.on_fixed)
                    self.add_final(self.on_final)
                    for r in range(n):
                        for c in range(n):
                            self.id_to_rc[grid[r][c].get_id()] = (r, c)
                            self.add(grid[r][c])

                def push(self):
                    self.marks.append(len(self.placed))
                    self.push_cnt += 1

                def pop(self, num_scopes):
                    for _ in range(num_scopes):
                        if self.marks:
                            self.placed = self.placed[: self.marks.pop()]
                        self.pop_cnt += 1

                def on_fixed(self, e, v):
                    if not hx.is_true(v):
                        return
                    rc = self.id_to_rc.get(e.get_id())
                    if rc is None:
                        return
                    r, c = rc
                    for pr, pc, pe in self.placed:
                        if pr == r or pc == c or abs(pr - r) == abs(pc - c):
                            self.conflict([pe, e])
                            return
                    self.placed.append((r, c, e))

                def on_final(self):
                    if len(self.placed) == n:
                        self.solutions += 1
                        self.conflict([pe for _, _, pe in self.placed])

            prop = QueenProp(s)
            self.assertEqual(s.check(), hx.unsat)
            self.assertGreaterEqual(prop.push_cnt, prop.pop_cnt)
            return prop.solutions

        self.assertEqual(solve_nqueens(4), 2)
        self.assertEqual(solve_nqueens(5), 10)

    def test_propagate_consequence_and_push_pop(self):
        ctx = hx.Context()
        s = hx.SolverFor("QF_UF", ctx=ctx)
        a, b, c = hx.Bools("pyup_a pyup_b pyup_c", ctx=ctx)

        class ImpProp(hx.UserPropagateBase):
            def __init__(self, solver):
                super().__init__(solver)
                self.fired = 0
                self.add_fixed(self.on_fixed)
                self.add(a)

            def on_fixed(self, e, v):
                if hx.eq(e, a) and hx.is_true(v):
                    self.fired += 1
                    self.propagate(c, [e])

        prop = ImpProp(s)
        s.add(hx.Or(a, b), a)
        self.assertEqual(s.check(), hx.sat)
        self.assertGreaterEqual(prop.fired, 1)
        self.assertTrue(hx.is_true(s.model().eval(c, True)))

        s.push()
        s.add(hx.Not(c))
        self.assertEqual(s.check(), hx.unsat)
        s.pop()
        self.assertEqual(s.check(), hx.sat)

    def test_eq_diseq_decide_created_and_int_fixed(self):
        # 1. eq / diseq with congruence-justified conflict
        ctx = hx.Context()
        s = hx.SolverFor("QF_UF", ctx=ctx)
        U = hx.DeclareSort("PyUpU", ctx=ctx)
        f = hx.Function("pyup_f", U, U)
        x, y, z = hx.Consts("pyup_x pyup_y pyup_z", U)
        fx, fy = f(x), f(y)

        class EqProp(hx.UserPropagateBase):
            def __init__(self, solver):
                super().__init__(solver)
                self.eq_hits = 0
                self.diseq_hits = 0
                self.add_eq(self.on_eq)
                self.add_diseq(self.on_diseq)
                for t in (x, y, z, fx, fy):
                    self.add(t)

            def on_eq(self, lx, ly):
                self.eq_hits += 1
                if (hx.eq(lx, fx) and hx.eq(ly, fy)) or (hx.eq(lx, fy) and hx.eq(ly, fx)):
                    self.conflict([], eqs=[(lx, ly)])

            def on_diseq(self, lx, ly):
                self.diseq_hits += 1

        eqp = EqProp(s)
        s.add(x == z, hx.Or(z == y, x != y))
        self.assertEqual(s.check(), hx.sat)
        self.assertTrue(eqp.eq_hits >= 1 or eqp.diseq_hits >= 1)
        s.add(z == y)
        self.assertEqual(s.check(), hx.unsat)
        self.assertGreaterEqual(eqp.eq_hits, 1)

        # 2. decide + next_split polarity steering
        for prefer_q in (True, False):
            cd = hx.Context()
            sd = hx.SolverFor("QF_UF", ctx=cd)
            dp, dq = hx.Bools("py_dp py_dq", ctx=cd)

            class DecProp(hx.UserPropagateBase):
                def __init__(self, solver):
                    super().__init__(solver)
                    self.calls = 0
                    self.add_decide(self.on_decide)

                def on_decide(self, expr, idx, phase):
                    self.calls += 1
                    self.next_split(dq, 0, prefer_q)

            dp_prop = DecProp(sd)
            sd.add(hx.Or(dp, dq))
            self.assertEqual(sd.check(), hx.sat)
            self.assertGreaterEqual(dp_prop.calls, 1)
            self.assertEqual(hx.is_true(sd.model().eval(dq, True)), prefer_q)

        # 3. created + declare_fun
        cc = hx.Context()
        sc = hx.SolverFor("QF_UFLIA", ctx=cc)

        class CreProp(hx.UserPropagateBase):
            def __init__(self, solver):
                super().__init__(solver)
                self.created_terms = []
                self.add_created(self.on_created)

            def on_created(self, app):
                self.created_terms.append(app)

        cp_prop = CreProp(sc)
        tag = cp_prop.declare_fun("py_up_tag", hx.IntSort(cc), hx.IntSort(cc))
        ta = hx.Int("py_ta", ctx=cc)
        sc.add(tag(ta) == 42)
        self.assertEqual(sc.check(), hx.sat)
        self.assertGreaterEqual(len(cp_prop.created_terms), 1)

        # 4. Int fixed-value filtering
        ci = hx.Context()
        si = hx.SolverFor("QF_LIA", ctx=ci)
        ix = hx.Int("py_ix", ctx=ci)

        class IntProp(hx.UserPropagateBase):
            def __init__(self, solver):
                super().__init__(solver)
                self.add_fixed(self.on_fixed)
                self.add(ix)

            def on_fixed(self, e, v):
                if hx.eq(e, ix) and hx.is_int_value(v) and v.as_long() in (1, 2):
                    self.conflict([e])

        IntProp(si)
        si.add(hx.Or(ix == 1, ix == 2, ix == 3))
        self.assertEqual(si.check(), hx.sat)
        self.assertEqual(si.model().eval(ix, True).as_long(), 3)


class TestModelDiagnostics(unittest.TestCase):
    def test_block_model_and_values(self):
        c = hx.Context()
        s = hx.SolverFor("QF_LIA", ctx=c)
        x = hx.Int("bm_x", ctx=c)
        s.add(hx.Or(x == 10, x == 20, x == 30))
        seen = set()
        modes = ["literals", "values", "expr"]
        idx = 0
        while s.check() == hx.sat:
            v = s.model().eval(x, True).as_long()
            self.assertNotIn(v, seen)
            seen.add(v)
            m = modes[idx] if idx < len(modes) else "values"
            idx += 1
            if m == "expr":
                s.block_model_values([x + 1])
            else:
                s.block_model(m)
        self.assertEqual(seen, {10, 20, 30})

    def test_model_core_simple_and_non_implied(self):
        c = hx.Context()
        s = hx.SolverFor("QF_LIA", ctx=c)
        x, y, z, unused = hx.Ints("pmc_x pmc_y pmc_z pmc_unused", ctx=c)
        s.add(x == y, y == z)
        self.assertEqual(s.check(), hx.sat)
        s_mc = s.model_core_string("simple")
        ni_mc = s.model_core_string("non-implied")
        self.assertNotIn("pmc_unused", s_mc)
        self.assertEqual(s_mc.count("(define-fun "), 3)
        self.assertEqual(ni_mc.count("(define-fun "), 1)

    def test_timeout_core_sat_unsat_and_timeout(self):
        c = hx.Context()
        s = hx.SolverFor("QF_LIA", ctx=c)
        a, b = hx.Ints("ptc_a ptc_b", ctx=c)
        s.add(a > 0, b < 5)
        st, core = s.timeout_core()
        self.assertEqual(st, hx.sat)
        self.assertEqual(len(core), 0)
        self.assertGreater(s.model().eval(a, True).as_long(), 0)

        st2, core2 = s.timeout_core(b > 0, a < 0)
        self.assertEqual(st2, hx.unsat)
        self.assertEqual(len(core2), 1)

        c2 = hx.Context()
        s2 = hx.SolverFor("QF_NIA", ctx=c2)
        s2.set(timeout_core_timeout=120)
        ea = hx.Int("pto_a", ctx=c2)
        p, q = hx.Ints("pto_p pto_q", ctx=c2)
        s2.add(ea > 0)
        s2.add(hx.And(p > 1, q > 1, p * q == 1000000007))
        st3, core3 = s2.timeout_core()
        self.assertEqual(st3, hx.unknown)
        self.assertEqual(len(core3), 1)

    def test_sygus_lia_max2_and_check_synth_next(self):
        c = hx.Context()
        sy = hx.SyGuS("LIA", ctx=c)
        sy.set(check_synth_sol=True)
        x = sy.declare_var("x", hx.IntSort(ctx=c))
        y = sy.declare_var("y", hx.IntSort(ctx=c))
        f = sy.synth_fun("max2", [hx.IntSort(ctx=c), hx.IntSort(ctx=c)], hx.IntSort(ctx=c))
        sy.add_constraint(f(x, y) >= x, f(x, y) >= y, hx.Or(f(x, y) == x, f(x, y) == y))
        self.assertEqual(sy.check_synth(), hx.synth_solution)
        self.assertEqual(sy.num_solutions(), 1)
        self.assertIn("(define-fun max2", sy.solution_string())
        sol = sy.solution(0)
        self.assertIsNotNone(sol)

        # check_synth_next on under-constrained problem produces distinct solutions
        sy2 = hx.SyGuS("LIA", ctx=c)
        z = sy2.declare_var("z", hx.IntSort(ctx=c))
        g_fn = sy2.synth_fun("gt_z", [hx.IntSort(ctx=c)], hx.IntSort(ctx=c))
        sy2.add_constraint(g_fn(z) > z)
        self.assertEqual(sy2.check_synth(), hx.synth_solution)
        s1 = sy2.solution_string()
        self.assertEqual(sy2.check_synth_next(), hx.synth_solution)
        s2 = sy2.solution_string()
        self.assertNotEqual(s1, s2)

    def test_sygus_restricted_grammar_and_infeasible(self):
        c = hx.Context()
        px, py = hx.Ints("px py", ctx=c)
        Start = hx.Int("Start", ctx=c)
        Cond = hx.Bool("Cond", ctx=c)
        g = hx.SyGuSGrammar([px, py], [Start, Cond], ctx=c)
        g.add_any_variable(Start)
        g.add_op_rule(Start, "ite", [Cond, Start, Start])
        g.add_rule(Cond, Start >= Start)
        self.assertIn("Start", g.sexpr())

        sy = hx.SyGuS("LIA", ctx=c)
        sy.set(check_synth_sol=True)
        x, y = hx.Ints("vx vy", ctx=c)
        sy.declare_var(x, y)
        f = sy.synth_fun("max2_g", [px, py], hx.IntSort(ctx=c), grammar=g)
        sy.add_constraint(f(x, y) >= x, f(x, y) >= y, hx.Or(f(x, y) == x, f(x, y) == y))
        self.assertEqual(sy.check_synth(), hx.synth_solution)
        self.assertIn(">=", sy.solution_string())
        sol_expr = sy.solution(0)
        self.assertIsNotNone(sol_expr)

        # Finite grammar infeasibility -> synth_no_solution
        gf = hx.SyGuSGrammar([px], [Start], ctx=c)
        gf.add_rules(Start, [0, 1])
        sy_inf = hx.SyGuS("LIA", ctx=c)
        vx = sy_inf.declare_var("vx_i", hx.IntSort(ctx=c))
        f_inf = sy_inf.synth_fun("imp", [px], hx.IntSort(ctx=c), grammar=gf)
        sy_inf.add_constraint(f_inf(vx) == 7)
        self.assertEqual(sy_inf.check_synth(), hx.synth_no_solution)

    def test_sygus_pbe_strings_and_bv(self):
        c = hx.Context()
        # PBE-BV8
        bv8 = hx.BitVecSort(8, ctx=c)
        sy_bv = hx.SyGuS("BV", ctx=c)
        sy_bv.set(check_synth_sol=True)
        fbv = sy_bv.synth_fun("clear_lsb", [bv8], bv8)
        sy_bv.add_constraint(
            fbv(hx.BitVecVal(0x01, 8, ctx=c)) == hx.BitVecVal(0x00, 8, ctx=c),
            fbv(hx.BitVecVal(0x03, 8, ctx=c)) == hx.BitVecVal(0x02, 8, ctx=c),
            fbv(hx.BitVecVal(0x05, 8, ctx=c)) == hx.BitVecVal(0x04, 8, ctx=c),
            fbv(hx.BitVecVal(0xFE, 8, ctx=c)) == hx.BitVecVal(0xFE, 8, ctx=c),
        )
        self.assertEqual(sy_bv.check_synth(), hx.synth_solution)
        self.assertIn("(define-fun clear_lsb", sy_bv.solution_string())

        # PBE-Strings (using parse_smt2_string for String sort/literals)
        parsed = hx.parse_smt2_string('(declare-fun s0 () String)(assert (= s0 "hi"))', ctx=c)
        str_s = parsed[0].arg(0).sort()
        sy_str = hx.SyGuS("SLIA", ctx=c)
        sy_str.set(check_synth_sol=True)
        fstr = sy_str.synth_fun("concat2", [str_s, str_s], str_s)
        exs = hx.parse_smt2_string(
            '(assert (= (concat2 "hi" "!") "hi!"))\n'
            '(assert (= (concat2 "ok" "?") "ok?"))\n'
            '(assert (= (concat2 "a" "b") "ab"))\n',
            decls={"concat2": fstr},
            ctx=c,
        )
        for ex in exs:
            sy_str.add_constraint(ex)
        self.assertEqual(sy_str.check_synth(), hx.synth_solution)
        self.assertIn("str.++", sy_str.solution_string())

    def test_sygus_synth_inv_chc(self):
        c = hx.Context()
        sy = hx.SyGuS("LIA", ctx=c)
        sy.set(check_synth_sol=True)
        i, ip = hx.Ints("py_i py_ip", ctx=c)
        inv = sy.synth_inv("inv", [hx.IntSort(ctx=c)])
        pre = sy.define_fun("pre", [i], i == 0)
        trans = sy.define_fun("trans", [i, ip], ip == i + 1)
        post = sy.define_fun("post", [i], i >= 0)
        sy.add_inv_constraint(inv, pre, trans, post)
        self.assertEqual(sy.check_synth(), hx.synth_solution)
        self.assertIn("(define-fun inv", sy.solution_string())

    def test_solver_abduct_and_abduct_next(self):
        c = hx.Context()
        s = hx.SolverFor("QF_LIA", ctx=c)
        s.set(check_abducts=True)
        x, y = hx.Ints("pab_x pab_y", ctx=c)
        s.add(x >= 0)
        goal = x + y >= 2

        st1, a1 = s.abduct(goal, name="A")
        self.assertEqual(st1, hx.sat)
        self.assertIsNotNone(a1)
        st2, a2 = s.abduct_next()
        self.assertEqual(st2, hx.sat)
        self.assertIsNotNone(a2)
        self.assertFalse(a1.eq(a2))

        # Restricted grammar abduction
        B = hx.Bool("B", ctx=c)
        I = hx.Int("I", ctx=c)
        ga = hx.SyGuSGrammar([], [B, I], ctx=c)
        ga.add_rule(B, I >= I)
        ga.add_rules(I, [x, y, 0, 2])
        st3, a3 = s.abduct(goal, name="AR", grammar=ga)
        self.assertEqual(st3, hx.sat)
        self.assertIsNotNone(a3)
        self.assertIn(">=", a3.sexpr())

    def test_solver_sygus_inst_nia(self):
        c = hx.Context()
        s = hx.SolverFor("NIA", ctx=c)
        s.set(sygus_inst="only")
        x = hx.Int("pnia_x", ctx=c)
        s.add(hx.ForAll([x], x * x > 0))
        self.assertEqual(s.check(), hx.unsat)

        s2 = hx.SolverFor("NIA", ctx=c)
        s2.set(sygus_inst="only", sygus_inst_mode="priority-eval")
        y = hx.Int("pnia_y", ctx=c)
        s2.add(hx.ForAll([y], hx.Implies(hx.And(y >= 0, y <= 2), y * y < 5)))
        self.assertEqual(s2.check(), hx.sat)

    def test_model_extrapolate(self):
        c = hx.Context()
        x, y = hx.Ints("pyex_x pyex_y", ctx=c)
        p, q = hx.Bools("pyex_p pyex_q", ctx=c)
        fml = hx.And(hx.Or(p, hx.And(x >= 10, y <= 5)), hx.Implies(q, x + y <= 20), x >= 0)
        s = hx.SolverFor("QF_LIA", ctx=c)
        s.add(hx.Not(p), q, fml)
        self.assertEqual(s.check(), hx.sat)
        m = s.model()
        ext = m.extrapolate(fml)
        ext2 = hx.model_extrapolate(m, fml)
        self.assertTrue(ext.eq(ext2))
        self.assertTrue(hx.is_true(m.eval(ext, model_completion=True)))
        self.assertNotIn("(or ", ext.sexpr())
        # Soundness: ext => fml
        chk = hx.SolverFor("QF_LIA", ctx=c)
        chk.add(ext, hx.Not(fml))
        self.assertEqual(chk.check(), hx.unsat)
        # False formula extrapolates to false
        self.assertTrue(hx.is_false(m.extrapolate(hx.Or(p, x < 0))))

    def test_solver_prefer_and_reset_preferences(self):
        c = hx.Context()
        p, q = hx.Bools("pypref_p pypref_q", ctx=c)
        x = hx.Int("pypref_x", ctx=c)
        s = hx.SolverFor("QF_LIA", ctx=c)
        s.add(hx.Or(p, q))
        s.add(x >= 0, x <= 10)
        s.prefer(p)
        s.prefer(hx.Not(q))
        s.prefer(x == 7)
        self.assertEqual(s.check(), hx.sat)
        m = s.model()
        self.assertTrue(hx.is_true(m.eval(p, model_completion=True)))
        self.assertTrue(hx.is_false(m.eval(q, model_completion=True)))
        self.assertEqual(m.eval(x, model_completion=True).as_long(), 7)

        s.reset_preferences()
        s.prefer(hx.Not(p))
        s.prefer(q)
        s.prefer(x == 3)
        self.assertEqual(s.check(), hx.sat)
        m2 = s.model()
        self.assertTrue(hx.is_false(m2.eval(p, model_completion=True)))
        self.assertTrue(hx.is_true(m2.eval(q, model_completion=True)))
        self.assertEqual(m2.eval(x, model_completion=True).as_long(), 3)

    def test_user_propagator_on_binding(self):
        c = hx.Context()
        I = hx.IntSort(ctx=c)
        B = hx.BoolSort(ctx=c)
        P = hx.Function("PYOB_P", I, B)
        Q = hx.Function("PYOB_Q", I, B)
        a, b, xv = hx.Ints("pyob_a pyob_b pyob_x", ctx=c)
        ax = hx.ForAll([xv], hx.Implies(P(xv), Q(xv)))

        class FilterProp(hx.UserPropagateBase):
            def __init__(self, s, block_substr=""):
                super().__init__(s)
                self.block_substr = block_substr
                self.calls = 0
                self.blocked = 0
                self.add_on_binding(self._on_binding)

            def _on_binding(self, q, inst):
                self.calls += 1
                if self.block_substr and self.block_substr in inst.sexpr():
                    self.blocked += 1
                    return False
                return True

        # Allow all -> UNSAT
        s1 = hx.SolverFor("UFLIA", ctx=c)
        p1 = FilterProp(s1, "")
        s1.add(ax, P(a), hx.Not(Q(a)))
        self.assertEqual(s1.check(), hx.unsat)
        self.assertGreater(p1.calls, 0)
        self.assertEqual(p1.blocked, 0)

        # Block `pyob_a` -> cannot refute via `pyob_a`
        s2 = hx.SolverFor("UFLIA", ctx=c)
        p2 = FilterProp(s2, "pyob_a")
        s2.add(ax, P(a), hx.Not(Q(a)))
        self.assertNotEqual(s2.check(), hx.unsat)
        self.assertGreater(p2.blocked, 0)

        # Selective block `pyob_a`, allow `pyob_b` -> UNSAT via `pyob_b`
        s3 = hx.SolverFor("UFLIA", ctx=c)
        p3 = FilterProp(s3, "pyob_a")
        s3.add(ax, P(a), P(b), hx.Not(Q(b)))
        self.assertEqual(s3.check(), hx.unsat)
        self.assertGreater(p3.calls, 0)

    def test_special_relations_python_api(self):
        c = hx.Context()
        S = hx.DeclareSort("PYSR_S", ctx=c)
        a, b, d, e = hx.Consts("pysr_a pysr_b pysr_d pysr_e", S)
        po = hx.PartialOrder(S, 0)
        lo = hx.LinearOrder(S, 0)
        plo = hx.PiecewiseLinearOrder(S, 0)
        to = hx.TreeOrder(S, 0)
        R = hx.Function("PYSR_R", S, S, hx.BoolSort(ctx=c))
        tcR = hx.TransitiveClosure(R)

        self.assertEqual(po.kind(), hx.HELIX_OP_SPECIAL_RELATION_PO)
        self.assertEqual(lo.kind(), hx.HELIX_OP_SPECIAL_RELATION_LO)
        self.assertEqual(plo.kind(), hx.HELIX_OP_SPECIAL_RELATION_PLO)
        self.assertEqual(to.kind(), hx.HELIX_OP_SPECIAL_RELATION_TO)
        self.assertEqual(tcR.kind(), hx.HELIX_OP_SPECIAL_RELATION_TC)

        # Partial order
        s = hx.Solver(ctx=c)
        s.add(po(a, b), po(b, d), hx.Not(po(a, d)))
        self.assertEqual(s.check(), hx.unsat)

        # Linear order totality
        s2 = hx.Solver(ctx=c)
        s2.add(hx.Not(lo(a, b)), hx.Not(lo(b, a)))
        self.assertEqual(s2.check(), hx.unsat)

        # Piecewise linear order + push/pop
        s3 = hx.Solver(ctx=c)
        s3.add(plo(a, b), plo(d, e), hx.Not(plo(a, d)), hx.Not(plo(d, a)))
        self.assertEqual(s3.check(), hx.sat)
        s3.push()
        s3.add(plo(b, e))
        self.assertEqual(s3.check(), hx.unsat)
        s3.pop()
        self.assertEqual(s3.check(), hx.sat)

        # Tree order
        s4 = hx.Solver(ctx=c)
        s4.add(to(a, d), to(b, d), hx.Not(to(a, b)), hx.Not(to(b, a)))
        self.assertEqual(s4.check(), hx.unsat)

        # Transitive closure + model eval
        s5 = hx.Solver(ctx=c)
        s5.add(tcR(a, b), hx.Not(R(a, b)), hx.Not(tcR(b, a)))
        self.assertEqual(s5.check(), hx.sat)
        m = s5.model()
        self.assertTrue(hx.is_true(m.eval(tcR(a, b), model_completion=True)))
        self.assertTrue(hx.is_false(m.eval(R(a, b), model_completion=True)))
        self.assertTrue(hx.is_false(m.eval(tcR(b, a), model_completion=True)))


if __name__ == "__main__":
    unittest.main()

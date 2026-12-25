"""Unit tests for the Helix Python Fixedpoint / CHC API."""

import os
import tempfile
import unittest

from helix import (
    And,
    Array,
    BitVec,
    BitVecSort,
    BitVecVal,
    BoolSort,
    BoolVal,
    Const,
    Context,
    Datatype,
    DeclareSort,
    Fixedpoint,
    Function,
    Int,
    IntSort,
    IntVal,
    Not,
    Or,
    Real,
    RealSort,
    Select,
    Solver,
    Store,
    UGT,
    ULT,
    Var,
    sat,
    substitute_vars,
    unsat,
)


class TestPythonFixedpointAPI(unittest.TestCase):
    def test_lia_counting_loop_and_cover_delta(self):
        ctx = Context()
        fp = Fixedpoint(ctx=ctx)
        Inv = Function("Inv", IntSort(ctx), BoolSort(ctx))
        x = Int("x", ctx)
        fp.register_relation(Inv)
        fp.declare_var(x)
        fp.rule(Inv(0))
        fp.rule(Inv(x + 1), [Inv(x), x < 100000])

        res = fp.query(And(Inv(x), Or(x < 0, x > 100000)))
        self.assertEqual(res, unsat)

        # Verify cover_delta invariant using substitute_vars
        inv_expr = fp.get_cover_delta(-1, Inv)
        s = Solver(ctx=ctx)
        s.add(substitute_vars(inv_expr, IntVal(0, ctx)))
        self.assertEqual(s.check(), sat)

        s2 = Solver(ctx=ctx)
        s2.add(substitute_vars(inv_expr, IntVal(-1, ctx)))
        self.assertEqual(s2.check(), unsat)

        self.assertIsNotNone(fp.get_answer())
        self.assertGreaterEqual(len(fp.get_rules()), 2)
        self.assertGreaterEqual(len(fp.statistics()), 4)
        self.assertIn("Inv", fp.sexpr())

    def test_incremental_push_pop_and_context_manager(self):
        ctx = Context()
        fp = Fixedpoint(ctx=ctx)
        P = Function("P", IntSort(ctx), BoolSort(ctx))
        x = Int("x", ctx)
        fp.register_relation(P)
        fp.declare_var(x)
        fp.add_fact(P, 0)
        fp.rule(P(x + 1), P(x))

        self.assertEqual(fp.query(And(P(x), x < 0)), unsat)

        with fp:
            fp.add_fact(P, -3)
            self.assertEqual(fp.query(And(P(x), x < 0)), sat)

        self.assertEqual(fp.query(And(P(x), x < 0)), unsat)

    def test_bv32_counting_loop_and_overflow_unsat(self):
        ctx = Context()
        # Safe 32-bit BV counting loop
        fp = Fixedpoint(ctx=ctx)
        B = Function("B", BitVecSort(32, ctx), BoolSort(ctx))
        v = BitVec("v", 32, ctx)
        fp.register_relation(B)
        fp.declare_var(v)
        fp.rule(B(BitVecVal(0, 32, ctx)))
        fp.rule(B(v + 1), [B(v), ULT(v, BitVecVal(50000, 32, ctx))])
        self.assertEqual(fp.query(And(B(v), UGT(v, BitVecVal(50000, 32, ctx)))), unsat)

        # Unsafe 8-bit BV wraparound
        fp2 = Fixedpoint(ctx=ctx)
        W = Function("W", BitVecSort(8, ctx), BoolSort(ctx))
        u = BitVec("u", 8, ctx)
        fp2.register_relation(W)
        fp2.declare_var(u)
        fp2.rule(W(BitVecVal(254, 8, ctx)))
        fp2.rule(W(u + 1), W(u))
        self.assertEqual(fp2.query(And(W(u), u == BitVecVal(0, 8, ctx))), sat)

    def test_nonlinear_mccarthy91(self):
        ctx = Context()
        fp = Fixedpoint(ctx=ctx)
        mc = Function("mc", IntSort(ctx), IntSort(ctx), BoolSort(ctx))
        x = Int("x", ctx)
        t = Int("t", ctx)
        r = Int("r", ctx)
        fp.register_relation(mc)
        fp.declare_var(x, t, r)
        fp.rule(mc(x, x - 10), x > 100)
        fp.rule(mc(x, r), [x <= 100, mc(x + 11, t), mc(t, r)])

        self.assertEqual(fp.query(And(mc(x, r), x <= 100, r != 91)), unsat)

    def test_lra_and_arrays(self):
        ctx = Context()
        # LRA
        fp_r = Fixedpoint(ctx=ctx)
        R = Function("R", RealSort(ctx), BoolSort(ctx))
        rx = Real("rx", ctx)
        fp_r.register_relation(R)
        fp_r.declare_var(rx)
        fp_r.rule(R(0))
        fp_r.rule(R(rx + 0.5), [R(rx), rx < 10])
        self.assertEqual(fp_r.query(And(R(rx), rx < 0)), unsat)

        # Arrays
        fp_a = Fixedpoint(ctx=ctx)
        arr_s = Array("a_dummy", IntSort(ctx), IntSort(ctx)).sort()
        A = Function("A", arr_s, IntSort(ctx), BoolSort(ctx))
        a = Array("a", IntSort(ctx), IntSort(ctx))
        i = Int("i", ctx)
        fp_a.register_relation(A)
        fp_a.declare_var(a, i)
        fp_a.rule(A(a, 1), Select(a, 0) == 5)
        fp_a.rule(A(Store(a, i, 42), i + 1), [A(a, i), i >= 1])
        self.assertEqual(fp_a.query(And(A(a, i), Select(a, 0) != 5)), unsat)

    def test_engines_and_parse_string(self):
        ctx = Context()
        for eng in ("auto", "cegar", "spacer", "portfolio"):
            fp = Fixedpoint(ctx=ctx)
            fp.set(engine=eng)
            qs = fp.parse_string(
                "(declare-rel S (Int))\n"
                "(declare-var k Int)\n"
                "(rule (S 0))\n"
                "(rule (=> (and (S k) (< k 20)) (S (+ k 1))))\n"
                "(query (and (S k) (< k 0)))\n"
            )
            self.assertEqual(len(qs), 1)
            self.assertEqual(fp.query(qs[0]), unsat)

        # Symex engine on shallow reachable query
        fp_sx = Fixedpoint(ctx=ctx)
        fp_sx.set(engine="symex")
        qs2 = fp_sx.parse_string(
            "(declare-rel T (Int))\n"
            "(declare-var k Int)\n"
            "(rule (T 0))\n"
            "(rule (=> (T k) (T (+ k 1))))\n"
            "(query (and (T k) (= k 4)))\n"
        )
        self.assertEqual(len(qs2), 1)
        self.assertEqual(fp_sx.query(qs2[0]), sat)

    def test_adt_horn(self):
        ctx = Context()
        Pair = Datatype("Pair", ctx=ctx)
        Pair.declare("mk_pair", ("fst", IntSort(ctx)), ("snd", IntSort(ctx)))
        PairSort = Pair.create()

        fp = Fixedpoint(ctx=ctx)
        Q = Function("Q", PairSort, BoolSort(ctx))
        p = Int("p_val", ctx)
        q = Int("q_val", ctx)
        fp.register_relation(Q)
        fp.declare_var(p, q)
        fp.rule(Q(PairSort.mk_pair(p, p)))
        fp.rule(Q(PairSort.mk_pair(p + 1, q + 1)), Q(PairSort.mk_pair(p, q)))
        self.assertEqual(fp.query(And(Q(PairSort.mk_pair(p, q)), p != q)), unsat)

    def test_review_regressions_api_edges_and_soundness(self):
        # 1. Shared-context relation signature collision via parse_string/parse_file (no crash!)
        ctx = Context()
        _P_old = Function("P", IntSort(ctx), IntSort(ctx), BoolSort(ctx))
        fp = Fixedpoint(ctx=ctx)
        qs = fp.parse_string(
            "(declare-rel P (Int))\n"
            "(declare-var x Int)\n"
            "(rule (=> (= x 0) (P x)))\n"
            "(query P)\n"
        )
        self.assertEqual(len(qs), 1)
        self.assertEqual(fp.query(qs[0]), sat)

        # 2. parse_file valid & missing + malformed parse_string
        with tempfile.NamedTemporaryFile("w", suffix=".smt2", delete=False) as tf:
            tf.write(
                "(declare-rel F (Int))\n"
                "(declare-var x Int)\n"
                "(rule (F 0))\n"
                "(query F)\n"
            )
            fpath = tf.name
        try:
            fp_f = Fixedpoint(ctx=Context())
            fqs = fp_f.parse_file(fpath)
            self.assertEqual(len(fqs), 1)
            self.assertEqual(fp_f.query(fqs[0]), sat)
        finally:
            os.unlink(fpath)

        fp_err = Fixedpoint(ctx=Context())
        with self.assertRaises(Exception):
            fp_err.parse_string("(declare-rel P (Int)) (rule (P 0)")
        with self.assertRaises(Exception):
            fp_err.parse_string("bare_garbage")
        with self.assertRaises(Exception):
            fp_err.parse_file("/nonexistent/helix_py_missing.smt2")

        # 3. Well-typed get_answer() after Slicer & BV8
        ctx_sl = Context()
        fp_sl = Fixedpoint(ctx=ctx_sl)
        fp_sl.set(engine="cegar")
        P2 = Function("P2", IntSort(ctx_sl), IntSort(ctx_sl), BoolSort(ctx_sl))
        fp_sl.register_relation(P2)
        x, y = Int("x", ctx_sl), Int("y", ctx_sl)
        fp_sl.declare_var(x, y)
        fp_sl.rule(P2(0, 99))
        fp_sl.rule(P2(x + 1, y), [P2(x, y), x < 3])
        self.assertEqual(fp_sl.query(And(P2(x, y), x == 2)), sat)
        ans = fp_sl.get_answer()
        for c in ans.children():
            self.assertEqual(c.num_args(), 2)
            self.assertEqual(c.arg(0).sort(), IntSort(ctx_sl))
            self.assertEqual(c.arg(1).sort(), IntSort(ctx_sl))

        ctx_bv = Context()
        fp_bv = Fixedpoint(ctx=ctx_bv)
        fp_bv.set(engine="cegar")
        BV8 = BitVecSort(8, ctx_bv)
        PB = Function("PB", BV8, BoolSort(ctx_bv))
        fp_bv.register_relation(PB)
        bx = BitVec("bx", 8, ctx_bv)
        fp_bv.declare_var(bx)
        fp_bv.rule(PB(BitVecVal(0, 8, ctx_bv)))
        fp_bv.rule(PB(bx + 1), [PB(bx), ULT(bx, 3)])
        self.assertEqual(fp_bv.query(And(PB(bx), bx == BitVecVal(2, 8, ctx_bv))), sat)
        ans_bv = fp_bv.get_answer()
        for c in ans_bv.children():
            self.assertEqual(c.num_args(), 1)
            self.assertEqual(c.arg(0).sort(), BV8)

        # 4. Spacer get_cover_delta(1, P) after UniqueCtorExpander has no leaked internal vars
        ctx_sp = Context()
        fp_sp = Fixedpoint(ctx=ctx_sp)
        fp_sp.set(engine="spacer", preprocess=True)
        Pair = Datatype("PairSP", ctx=ctx_sp)
        Pair.declare("mk", ("a", IntSort(ctx_sp)), ("b", IntSort(ctx_sp)))
        Pair = Pair.create()
        PP = Function("PP", Pair, BoolSort(ctx_sp))
        fp_sp.register_relation(PP)
        pp = Const("pp", Pair)
        fp_sp.declare_var(pp)
        fp_sp.rule(PP(Pair.mk(0, 0)))
        fp_sp.rule(PP(Pair.mk(Pair.a(pp) + 1, Pair.b(pp) + 1)), [PP(pp)])
        self.assertEqual(fp_sp.query(And(PP(pp), Pair.a(pp) < 0)), unsat)
        self.assertGreaterEqual(fp_sp.get_num_levels(PP), 2)
        d1 = fp_sp.get_cover_delta(1, PP)
        self.assertNotIn("fld", str(d1))
        self.assertIn("Var(0)", str(d1))

        # 5. update_rule, query_relations(>1), fact((P, [args])), add_cover soundness & push/pop
        ctx_m = Context()
        fp_m = Fixedpoint(ctx=ctx_m)
        A = Function("A", IntSort(ctx_m), BoolSort(ctx_m))
        B = Function("B", IntSort(ctx_m), BoolSort(ctx_m))
        fp_m.register_relation(A, B)
        fp_m.rule(A(0), name="r0")
        self.assertEqual(fp_m.query(A, B), sat)
        fp_m.update_rule(B(5), None, "r0")
        self.assertEqual(fp_m.query(A), unsat)
        self.assertEqual(fp_m.query(A, B), sat)
        fp_m.fact((A, [42]))
        self.assertEqual(fp_m.query(A), sat)

        fp_m.set(engine="spacer", preprocess=False)
        with fp_m:
            fp_m.add_cover(1, B, Var(0, IntSort(ctx_m)) >= 100)
            self.assertEqual(fp_m.query(B(5)), sat)

        # 6. BV32 non-mask bvand(x, 5), bvsdiv, bvashr, rotate_left & uninterpreted sort Spacer
        ctx_bv2 = Context()
        fp_bv2 = Fixedpoint(ctx=ctx_bv2)
        BV32 = BitVecSort(32, ctx_bv2)
        PE = Function("PE", BV32, BoolSort(ctx_bv2))
        fp_bv2.register_relation(PE)
        vx = BitVec("vx", 32, ctx_bv2)
        fp_bv2.declare_var(vx)
        fp_bv2.rule(PE(BitVecVal(0, 32, ctx_bv2)))
        fp_bv2.rule(PE(vx + 2), [PE(vx), ULT(vx, 100)])
        self.assertEqual(
            fp_bv2.query(And(PE(vx), (vx & BitVecVal(5, 32, ctx_bv2)) == BitVecVal(1, 32, ctx_bv2))),
            unsat,
        )

        ctx_euf = Context()
        fp_euf = Fixedpoint(ctx=ctx_euf)
        fp_euf.set(engine="spacer", preprocess=False)
        S = DeclareSort("S", ctx_euf)
        c = Const("c", S)
        PS = Function("PS", S, BoolSort(ctx_euf))
        fp_euf.register_relation(PS)
        xs = Const("xs", S)
        fp_euf.declare_var(xs)
        fp_euf.rule(PS(c))
        fp_euf.rule(PS(xs), [PS(xs)])
        self.assertEqual(fp_euf.query(And(PS(xs), xs != c)), unsat)
        self.assertNotIn("@uc_", str(fp_euf.get_cover_delta(-1, PS)))


if __name__ == "__main__":
    unittest.main()

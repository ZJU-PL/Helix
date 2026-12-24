"""Comprehensive core unit tests for the Helix Python API (sorts, expressions, theories)."""

import copy
from fractions import Fraction
import unittest

import helix as hx


class TestCoreAndContexts(unittest.TestCase):
    def test_version_and_params(self):
        ver = hx.get_version()
        self.assertEqual(len(ver), 4)
        self.assertTrue(hx.get_version_string())
        self.assertTrue(hx.get_full_version())

        hx.reset_params()
        hx.set_param("timeout", 1234)
        self.assertEqual(hx.get_param("timeout"), "1234")
        hx.set_option(random_seed=7)
        self.assertEqual(hx.get_param("random_seed"), "7")
        hx.reset_params()
        with self.assertRaises(hx.HelixException):
            hx.get_param("nonexistent_param_xyz")

        hx.enable_trace("test_tag")
        hx.disable_trace("test_tag")

    def test_contexts_translation_and_mismatch(self):
        c1 = hx.Context(timeout=5000)
        c2 = hx.Context()
        self.assertNotEqual(c1, c2)
        self.assertEqual(hx.get_ctx(c1), c1)
        self.assertEqual(hx.get_ctx(None), hx.main_ctx())

        c1.set_ast_print_mode(hx.HELIX_PRINT_SMTLIB2_COMPLIANT)
        self.assertEqual(c1.get_ast_print_mode(), hx.HELIX_PRINT_SMTLIB2_COMPLIANT)
        c1.update_param_value("timeout", 2500)
        pd = c1.param_descrs()
        self.assertGreater(len(pd), 0)

        x1 = hx.Int("x", c1)
        y2 = hx.Int("y", c2)
        self.assertFalse(hx.eq(x1, y2))
        with self.assertRaises(hx.HelixException):
            _ = x1 + y2

        x1_in_c2 = x1.translate(c2)
        self.assertEqual(x1_in_c2.ctx, c2)
        expr = x1_in_c2 + y2
        self.assertEqual(expr.ctx, c2)

        x1_copy = copy.copy(x1)
        x1_deep = copy.deepcopy(x1)
        self.assertTrue(hx.eq(x1, x1_copy))
        self.assertTrue(hx.eq(x1, x1_deep))

    def test_ast_identity_hash_dict_bool_and_serialize(self):
        c = hx.Context()
        x, y = hx.Ints("x y", c)
        self.assertTrue(hx.is_ast(x))
        self.assertTrue(hx.is_expr(x))
        self.assertTrue(hx.is_app(x))
        self.assertTrue(hx.is_const(x))
        self.assertFalse(hx.is_var(x))

        # Symbolic expressions work as dict keys / set elements (Z3 idiom)
        d = {x: "first", y: "second"}
        self.assertEqual(d[x], "first")
        self.assertEqual(d[y], "second")
        self.assertEqual(len({x, y, x}), 2)

        # Concrete bools cast to Python bool; symbolic raises HelixException
        self.assertTrue(bool(hx.BoolVal(True, c)))
        self.assertFalse(bool(hx.BoolVal(False, c)))
        self.assertTrue(bool(x == x))
        self.assertFalse(bool(x == y))
        with self.assertRaises(hx.HelixException):
            bool(x > 0)

        self.assertFalse(x == None)  # noqa: E711
        self.assertTrue(x != None)  # noqa: E711

        e = (x + y) * 3 - 5
        ser = e.serialize()
        e2 = hx.deserialize(ser, c)
        s = hx.Solver(ctx=c)
        s.add(e != e2)
        self.assertEqual(s.check(), hx.unsat)


class TestBooleansAndFunctions(unittest.TestCase):
    def test_boolean_operators_and_coercion(self):
        c = hx.Context()
        p, q, r = hx.Bools("p q r", c)
        pv = hx.BoolVector("bv", 4, c)
        self.assertEqual(len(pv), 4)
        fb = hx.FreshBool("fb", c)
        self.assertTrue(hx.is_bool(fb))

        self.assertTrue(hx.is_true(hx.BoolVal(True, c)))
        self.assertTrue(hx.is_false(hx.BoolVal(False, c)))
        self.assertIs(hx.BoolVal(True, c).py_value(), True)
        self.assertIs(hx.BoolVal(False, c).py_value(), False)
        self.assertTrue(hx.is_and(hx.And(p, q)))
        self.assertTrue(hx.is_or(hx.Or(p, q)))
        self.assertTrue(hx.is_not(hx.Not(p)))
        self.assertTrue(hx.is_implies(hx.Implies(p, q)))
        self.assertTrue(hx.is_distinct(hx.Distinct(p, q)))
        self.assertTrue(hx.eq(hx.mk_not(hx.Not(p)), p))

        # Bitwise operators on BoolRef and generator inputs
        s = hx.Solver(ctx=c)
        f1 = (p & q) | (~r ^ p)
        f2 = hx.Or(hx.And(p, q), hx.Xor(hx.Not(r), p))
        s.add(f1 != f2)
        self.assertEqual(s.check(), hx.unsat)

        # Bool-to-Arith coercion (+ and *) & Bool == Python bool & If with Python scalars
        x = hx.Int("x", c)
        s2 = hx.Solver(ctx=c)
        s2.add(
            p == True,
            False == q,
            x == 10,
            (p + q) == 1,
            (p * x) == 10,
            (q * x) == 0,
            hx.If(p, 1, 0) == 1,
            hx.If(q, 1.5, 2) == 2.0,
            hx.If(p, True, False),
        )
        self.assertEqual(s2.check(), hx.sat)
        m = s2.model()
        self.assertIs(m[p].py_value(), True)
        self.assertIs(m[q].py_value(), False)

        # Empty And / Or and generators
        self.assertTrue(hx.is_true(hx.And([], c)))
        self.assertTrue(hx.is_false(hx.Or([], c)))
        gen_and = hx.And(v for v in pv)
        self.assertEqual(gen_and.num_args(), 4)

    def test_uninterpreted_and_recursive_functions(self):
        c = hx.Context()
        U = hx.DeclareSort("U", c)
        a, b = hx.Consts("a b", U)
        self.assertEqual(U.name(), "U")
        self.assertTrue(U == U)
        self.assertFalse(U == hx.IntSort(c))

        f = hx.Function("f", U, hx.IntSort(c), U)
        self.assertTrue(hx.is_func_decl(f))
        self.assertEqual(f.arity(), 2)
        self.assertEqual(f.domain(0), U)
        self.assertEqual(f.domain(1), hx.IntSort(c))
        self.assertEqual(f.range(), U)
        self.assertEqual(f.name(), "f")

        t = f(a, 5)
        self.assertEqual(t.decl(), f)
        self.assertEqual(t.num_args(), 2)
        t_upd = t.update(b, hx.IntVal(6, c))
        self.assertTrue(hx.eq(t_upd, f(b, 6)))

        ff = hx.FreshFunction(hx.IntSort(c), hx.IntSort(c), prefix="g")
        self.assertEqual(ff.arity(), 1)

        # Recursive function
        fac = hx.RecFunction("fac", hx.IntSort(c), hx.IntSort(c))
        n = hx.Int("n", c)
        hx.RecAddDefinition(fac, n, hx.If(n <= 0, 1, n * fac(n - 1)))
        s = hx.Solver(ctx=c)
        s.add(fac(4) != 24)
        self.assertEqual(s.check(), hx.unsat)
        s2 = hx.Solver(ctx=c)
        s2.add(fac(3) != 6)
        self.assertEqual(s2.check(), hx.unsat)


class TestArithmetic(unittest.TestCase):
    def test_int_real_operators_and_numerals(self):
        c = hx.Context()
        x, y, z = hx.Ints("x y z", c)
        r1, r2 = hx.Reals("r1 r2", c)
        self.assertEqual(len(hx.IntVector("iv", 3, c)), 3)
        self.assertEqual(len(hx.RealVector("rv", 2, c)), 2)
        self.assertTrue(hx.is_int(hx.FreshInt("fi", c)))
        self.assertTrue(hx.is_real(hx.FreshReal("fr", c)))

        # Big integers & exact rationals
        big = 10**40 + 7
        bv = hx.IntVal(big, c)
        self.assertTrue(hx.is_int_value(bv))
        self.assertEqual(bv.as_long(), big)
        self.assertEqual(bv.py_value(), big)
        self.assertEqual(hx.IntVal(10, c).as_binary_string(), "1010")

        q = hx.Q(-3, 4, c)
        self.assertTrue(hx.is_rational_value(q))
        self.assertEqual(q.numerator_as_long(), -3)
        self.assertEqual(q.denominator_as_long(), 4)
        self.assertEqual(q.as_fraction(), Fraction(-3, 4))
        self.assertEqual(q.py_value(), Fraction(-3, 4))
        self.assertEqual(q.as_decimal(4), "-0.75")
        self.assertFalse(q.is_int_value())
        self.assertTrue(hx.RealVal(5, c).is_int_value())
        self.assertEqual(hx.RealVal(5, c).as_long(), 5)
        self.assertEqual(hx.RealVal(0.1, c).as_fraction(), Fraction(1, 10))
        self.assertEqual(hx.RealVal("1e-3", c).as_fraction(), Fraction(1, 1000))

        # Int->Real automatic promotion
        mixed = x + r1
        self.assertTrue(hx.is_real(mixed))
        self.assertTrue(hx.IntSort(c).subsort(hx.RealSort(c)))
        self.assertTrue(hx.RealSort(c) > hx.IntSort(c))

        # Div, Mod, Rem, Abs, Divisible, Power, Sum, Product, ToReal, ToInt, IsInt
        s = hx.Solver(ctx=c)
        s.add(
            x == 17,
            y == 5,
            z == x / y,
            (x % y) == 2,
            hx.Rem(x, y) == 2,
            abs(hx.IntVal(-9, c)) == 9,
            hx.Divisible(x + 3, 5),
            hx.IntVal(2, c) ** 5 == 32,
            hx.Sum(x, y, z) == 25,
            hx.Product(y, z) == 15,
            r1 == hx.ToReal(x) / 2,
            r2 == hx.RealVal("0.5", c),
            hx.ToInt(r1) == 8,
            hx.Not(hx.IsInt(r1)),
            hx.IsInt(r1 + r2),
        )
        self.assertEqual(s.check(), hx.sat)
        m = s.model()
        self.assertEqual(m[z].as_long(), 3)
        self.assertEqual(m[r1].as_fraction(), Fraction(17, 2))

    def test_reflected_arith_operators(self):
        c = hx.Context()
        x = hx.Int("x", c)
        r = hx.Real("r", c)
        s = hx.Solver(ctx=c)
        s.add(
            10 - x == 3,
            2 + x == 9,
            3 * x == 21,
            14 / x == 2,
            15 % x == 1,
            2 ** hx.IntVal(4, c) == 16,
            1.5 + r == 2.0,
            1.0 - r == 0.5,
            2.0 * r == 1.0,
            1.0 / r == 2.0,
        )
        self.assertEqual(s.check(), hx.sat)
        m = s.model()
        self.assertEqual(m[x].as_long(), 7)
        self.assertEqual(m[r].as_fraction(), Fraction(1, 2))


class TestBitVectors(unittest.TestCase):
    def test_bv_ops_and_numerals(self):
        c = hx.Context()
        a, b = hx.BitVecs("a b", 8, c)
        self.assertEqual(a.size(), 8)
        self.assertTrue(hx.is_bv(a))
        self.assertTrue(hx.is_bv_sort(a.sort()))
        self.assertEqual(len(hx.BitVecVector("v", 3, 16, c)), 3)

        # Numerals: negative, bit-list (LSB first), wide 128-bit
        n_neg = hx.BitVecVal(-1, 8, c)
        self.assertEqual(n_neg.as_long(), 255)
        self.assertEqual(n_neg.as_signed_long(), -1)
        self.assertEqual(n_neg.as_binary_string(), "11111111")
        self.assertEqual(n_neg.py_value(), 255)

        n_bits = hx.BitVecVal([True, False, True, False], 4, c)  # 0b0101 = 5
        self.assertEqual(n_bits.as_long(), 5)

        wide_val = (1 << 100) + 12345
        n_wide = hx.BitVecVal(wide_val, 128, c)
        self.assertEqual(n_wide.as_long(), wide_val)

        # Arithmetic, bitwise, shifts, rotate, extract, concat, extend, repeat, comp, red
        s = hx.SolverFor("QF_BV", ctx=c)
        s.add(
            a == 0xA5,
            b == 0x3C,
            (a + b) == 0xE1,
            (a - b) == 0x69,
            (a & b) == (0xA5 & 0x3C),
            (a | b) == (0xA5 | 0x3C),
            (a ^ b) == (0xA5 ^ 0x3C),
            (~a) == (0xFF ^ 0xA5),
            (-b) == ((-0x3C) & 0xFF),
            hx.BvNand(a, b) == ~(a & b),
            hx.BvNor(a, b) == ~(a | b),
            hx.BvXnor(a, b) == ~(a ^ b),
            hx.Extract(7, 4, a) == 0xA,
            hx.Extract(3, 0, a) == 0x5,
            hx.Concat(hx.Extract(7, 4, a), hx.Extract(3, 0, a)) == a,
            hx.ZeroExt(8, a) == 0x00A5,
            hx.SignExt(8, a) == 0xFFA5,
            hx.RepeatBitVec(2, hx.BitVecVal(0xA, 4, c)) == 0xAA,
            hx.RotateLeft(a, 4) == 0x5A,
            hx.RotateRight(a, 4) == 0x5A,
            hx.RotateLeft(a, hx.BitVecVal(4, 8, c)) == 0x5A,
            hx.RotateRight(a, hx.BitVecVal(4, 8, c)) == 0x5A,
            hx.LShR(a, 4) == 0x0A,
            (a >> 4) == 0xFA,
            (b << 2) == 0xF0,
            hx.UDiv(a, b) == (0xA5 // 0x3C),
            hx.URem(a, b) == (0xA5 % 0x3C),
            hx.UGT(a, b),
            hx.UGE(a, b),
            hx.ULT(b, a),
            hx.ULE(b, a),
            a < b,  # signed: -91 < 60
            hx.BVComp(a, a) == hx.BitVecVal(1, 1, c),
            hx.BVComp(a, b) == hx.BitVecVal(0, 1, c),
            hx.BVRedAnd(hx.BitVecVal(0xFF, 8, c)) == hx.BitVecVal(1, 1, c),
            hx.BVRedAnd(a) == hx.BitVecVal(0, 1, c),
            hx.BVRedOr(hx.BitVecVal(0, 8, c)) == hx.BitVecVal(0, 1, c),
            hx.BVRedOr(a) == hx.BitVecVal(1, 1, c),
            # Reflected Python int ops on BitVecRef & Sum/Product on BV
            (1 + b) == 0x3D,
            (0xFF - b) == 0xC3,
            (2 * b) == 0x78,
            (0xF0 & b) == (0xF0 & 0x3C),
            (0x0F | b) == (0x0F | 0x3C),
            (0xFF ^ b) == (0xFF ^ 0x3C),
            (1 << hx.BitVecVal(3, 8, c)) == 8,
            (0x80 >> hx.BitVecVal(1, 8, c)) == 0xC0,
            hx.Sum(a, b, 1) == ((0xA5 + 0x3C + 1) & 0xFF),
            hx.Product(hx.BitVecVal(3, 8, c), hx.BitVecVal(7, 8, c)) == 21,
        )
        self.assertEqual(s.check(), hx.sat)

    def test_bv2int_int2bv(self):
        c = hx.Context()
        x = hx.BitVec("x", 8, c)
        s = hx.Solver(ctx=c)
        s.add(x == hx.BitVecVal(250, 8, c))
        s.add(hx.BV2Int(x, is_signed=False) == 250)
        s.add(hx.BV2Int(x, is_signed=True) == -6)
        s.add(hx.Int2BV(hx.IntVal(250, c), 8) == x)
        self.assertEqual(s.check(), hx.sat)


class TestArraysSetsLambdasDatatypes(unittest.TestCase):
    def test_arrays_1d_2d_k_ext_map_and_lambda(self):
        c = hx.Context()
        I = hx.IntSort(c)
        a = hx.Array("a", I, I)
        i, j = hx.Ints("i j", c)
        self.assertTrue(hx.is_array(a))
        self.assertTrue(hx.is_array_sort(a.sort()))
        self.assertEqual(a.domain(), I)
        self.assertEqual(a.range(), I)

        st = hx.Store(a, i, 42)
        self.assertTrue(hx.is_store(st))
        self.assertTrue(hx.is_select(st[i]))

        k0 = hx.K(I, 7)
        self.assertTrue(hx.is_K(k0))
        self.assertTrue(hx.is_const_array(k0))

        s = hx.Solver(ctx=c)
        s.add(st[i] == 42, k0[j] == 7, i != j, st[j] == a[j])
        self.assertEqual(s.check(), hx.sat)

        # Extensionality
        b = hx.Array("b", I, I)
        s_ext = hx.Solver(ctx=c)
        s_ext.add(a != b, a[hx.Ext(a, b)] == b[hx.Ext(a, b)])
        self.assertEqual(s_ext.check(), hx.unsat)

        # 2D curried array
        grid = hx.Array("grid", I, I, I)
        self.assertEqual(grid.domain_n(0), I)
        self.assertEqual(grid.domain_n(1), I)
        g2 = hx.Store(grid, 1, 2, 99)
        s2d = hx.Solver(ctx=c)
        s2d.add(g2[1, 2] != 99)
        self.assertEqual(s2d.check(), hx.unsat)

        # Lambda & select(store(lambda))
        lv = hx.Int("lv", c)
        lam = hx.Lambda([lv], lv + 10)
        self.assertTrue(lam.is_lambda())
        self.assertTrue(hx.is_lambda(lam))
        lam_st = hx.Store(lam, 5, 999)
        s_lam = hx.Solver(ctx=c)
        s_lam.add(lam[3] == 13, lam_st[5] == 999, lam_st[3] == 13)
        self.assertEqual(s_lam.check(), hx.sat)

        # AsArray & Map
        inc = hx.Function("inc", I, I)
        aa = hx.AsArray(inc)
        self.assertTrue(hx.is_as_array(aa))
        self.assertEqual(hx.get_as_array_func(aa), inc)
        mapped = hx.Map(inc, k0)
        s_map = hx.Solver(ctx=c)
        s_map.add(inc(7) == 8, mapped[0] != 8)
        self.assertEqual(s_map.check(), hx.unsat)

    def test_sets(self):
        c = hx.Context()
        I = hx.IntSort(c)
        S = hx.SetSort(I)
        self.assertEqual(S.domain(), I)
        self.assertEqual(S.range(), hx.BoolSort(c))

        e = hx.EmptySet(I)
        u = hx.FullSet(I)
        s1 = hx.SetAdd(hx.SetAdd(e, 1), 2)
        s2 = hx.SetAdd(hx.SetAdd(e, 2), 3)
        uni = hx.SetUnion(s1, s2)
        inter = hx.SetIntersect(s1, s2)
        diff = hx.SetDifference(s1, s2)
        comp = hx.SetComplement(s1)
        s1_del = hx.SetDel(s1, 1)

        sol = hx.Solver(ctx=c)
        sol.add(
            hx.IsMember(1, s1),
            hx.Not(hx.IsMember(3, s1)),
            hx.IsMember(3, uni),
            hx.IsMember(2, inter),
            hx.Not(hx.IsMember(1, inter)),
            hx.IsMember(1, diff),
            hx.Not(hx.IsMember(2, diff)),
            hx.Not(hx.IsMember(1, comp)),
            hx.IsMember(99, comp),
            hx.Not(hx.IsMember(1, s1_del)),
            hx.IsMember(2, s1_del),
            hx.IsMember(42, u),
        )
        self.assertEqual(sol.check(), hx.sat)

        # Prove subset property (unsat of negation)
        sol_sub = hx.Solver(ctx=c)
        sol_sub.add(hx.Not(hx.IsSubset(inter, s1)))
        self.assertEqual(sol_sub.check(), hx.unsat)

    def test_datatypes_enum_tuple_sum_and_mutually_recursive(self):
        c = hx.Context()
        # EnumSort
        Color, (red, green, blue) = hx.EnumSort("Color", ["red", "green", "blue"], c)
        self.assertTrue(hx.is_datatype_sort(Color))
        col = hx.Const("col", Color)
        se = hx.Solver(ctx=c)
        se.add(col != red, col != blue)
        self.assertEqual(se.check(), hx.sat)
        self.assertTrue(hx.eq(se.model()[col], green))

        # TupleSort & update_field
        Pair, mk_pair, (fst, snd) = hx.TupleSort("Pair", [hx.IntSort(c), hx.BoolSort(c)], c)
        p = hx.Const("p", Pair)
        p2 = p.update_field(fst, hx.IntVal(77, c))
        st = hx.Solver(ctx=c)
        st.add(p == mk_pair(10, True), fst(p2) == 77, snd(p2) == True)
        self.assertEqual(st.check(), hx.sat)

        # DisjointSum
        Either, ((inL, outL), (inR, outR)) = hx.DisjointSum("Either", [hx.IntSort(c), hx.BoolSort(c)], c)
        v = hx.Const("v", Either)
        ss = hx.Solver(ctx=c)
        ss.add(v == inL(123), outL(v) == 123)
        self.assertEqual(ss.check(), hx.sat)

        # Mutually recursive datatypes: Tree & Forest
        Tree = hx.Datatype("Tree", c)
        Forest = hx.Datatype("Forest", c)
        Tree.declare("leaf", ("val", hx.IntSort(c)))
        Tree.declare("node", ("kids", Forest))
        Forest.declare("fnil")
        Forest.declare("fcons", ("head", Tree), ("tail", Forest))
        Tree, Forest = hx.CreateDatatypes(Tree, Forest)

        self.assertEqual(Tree.num_constructors(), 2)
        t = Tree.node(Forest.fcons(Tree.leaf(5), Forest.fnil))
        sm = hx.Solver(ctx=c)
        sm.add(Tree.is_node(t), Tree.val(Forest.head(Tree.kids(t))) == 5)
        self.assertEqual(sm.check(), hx.sat)


class TestQuantifiersSubstitutionAndPB(unittest.TestCase):
    def test_quantifiers_patterns_and_substitution(self):
        c = hx.Context()
        I = hx.IntSort(c)
        f = hx.Function("f", I, I)
        x, y = hx.Ints("x y", c)
        q = hx.ForAll([x], f(x) == x + 1, patterns=[hx.MultiPattern(f(x))])
        self.assertTrue(hx.is_quantifier(q))
        self.assertTrue(q.is_forall())
        self.assertFalse(q.is_exists())
        self.assertEqual(q.num_vars(), 1)
        self.assertEqual(q.var_name(0), "x")
        self.assertEqual(q.var_sort(0), I)
        self.assertEqual(q.num_patterns(), 1)
        self.assertTrue(hx.is_pattern(q.pattern(0)))

        # Bound var inspection & substitute_vars
        v0 = hx.Var(0, I)
        self.assertTrue(hx.is_var(v0))
        self.assertEqual(hx.get_var_index(v0), 0)
        self.assertEqual(len(hx.RealVarVector(3, c)), 3)
        sv = hx.substitute_vars(f(v0) + 1, y)
        self.assertTrue(hx.eq(sv, f(y) + 1))

        # Term & function substitution
        sub = hx.substitute(x + y, (x, y + 2))
        s = hx.Solver(ctx=c)
        s.add(y == 5, sub != 12)
        self.assertEqual(s.check(), hx.unsat)

        sub_f = hx.substitute_funs(f(x) + f(y), (f, hx.Var(0, I) * 2))
        s2 = hx.Solver(ctx=c)
        s2.add(x == 3, y == 4, sub_f != 14)
        self.assertEqual(s2.check(), hx.unsat)

        # Solving quantified formula
        sq = hx.Solver(ctx=c)
        sq.add(q, f(10) != 11)
        self.assertEqual(sq.check(), hx.unsat)

        qe = hx.Exists([x], x * 2 == 10)
        self.assertTrue(qe.is_exists())

    def test_pseudo_boolean_constraints(self):
        c = hx.Context()
        a, b, d = hx.Bools("a b d", c)
        s = hx.Solver(ctx=c)
        s.add(hx.AtMost(a, b, d, 2), hx.AtLeast(a, b, d, 2))
        s.add(hx.PbEq([(a, 1), (2, b), (d, 3)], 4))
        s.add(hx.PbLe([(a, 1), (b, 1)], 2), hx.PbGe([(a, 1), (d, 1)], 1))
        self.assertEqual(s.check(), hx.sat)
        m = s.model()
        score = (1 if m[a].py_value() else 0) + (2 if m[b].py_value() else 0) + (3 if m[d].py_value() else 0)
        self.assertEqual(score, 4)
        count = sum(1 for v in (a, b, d) if m[v].py_value())
        self.assertEqual(count, 2)

        # Empty edge cases
        self.assertTrue(hx.is_true(hx.PbLe([], 0, c)))
        self.assertTrue(hx.is_false(hx.PbLe([], -1, c)))
        self.assertTrue(hx.is_true(hx.PbGe([], 0, c)))
        self.assertTrue(hx.is_false(hx.PbGe([], 1, c)))
        self.assertTrue(hx.is_true(hx.PbEq([], 0, c)))
        self.assertTrue(hx.is_false(hx.PbEq([], 1, c)))

    def test_pb_negative_mus_and_on_clause(self):
        c = hx.Context()
        a, b, d = hx.Bools("a b d", c)
        s = hx.Solver(ctx=c)
        s.add(hx.PbLe([(a, 2), (b, -3), (d, 1)], -2))
        self.assertEqual(s.check(), hx.sat)
        m = s.model()
        self.assertTrue(m[b].py_value())
        self.assertFalse(m[a].py_value())

        # MUS minimization
        sm = hx.Solver(ctx=c)
        sm.set("core.minimize", True)
        x = hx.Int("x", c)
        t1, t2, t3 = hx.Bools("t1 t2 t3", c)
        sm.assert_and_track(x >= 10, t1)
        sm.assert_and_track(x <= 5, t2)
        sm.assert_and_track(x >= 0, t3)
        self.assertEqual(sm.check(), hx.unsat)
        core = [str(e) for e in sm.unsat_core()]
        self.assertEqual(set(core), {"t1", "t2"})

        # on_clause callback on PHP(4,3)
        seen = []
        scb = hx.SolverFor("QF_UF", ctx=c)
        scb.register_on_clause(lambda _h, deps, lits: seen.append((deps, len(lits))))
        ps = [[hx.Bool(f"p_{i}_{j}", c) for j in range(3)] for i in range(4)]
        for i in range(4):
            scb.add(hx.Or(ps[i]))
        for j in range(3):
            scb.add(hx.AtMost(*[ps[i][j] for i in range(4)], 1))
        self.assertEqual(scb.check(), hx.unsat)
        self.assertGreater(len(seen), 0)
        prev = len(seen)
        scb.register_on_clause(None)
        self.assertEqual(scb.check(), hx.unsat)
        self.assertEqual(len(seen), prev)


if __name__ == "__main__":
    unittest.main()

#include <helix/helix++.h>

#include <algorithm>
#include <atomic>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <iterator>
#include <random>
#include <sstream>
#include <string>
#include <thread>
#include <vector>

namespace {

void check(bool cond, const std::string& msg) {
    if (!cond) {
        std::cerr << "FAIL: " << msg << "\n";
        std::exit(1);
    }
}

void test_global_params_and_solver_sugar() {
    helix::reset_params();
    helix::set_param("produce-models", true);
    helix::set_param("timeout", 5000);
    helix::set_param("proof-format", "alethe");

    Helix_string val = nullptr;
    check(Helix_global_param_get("produce-models", &val) && std::string(val) == "true", "global param bool");
    check(Helix_global_param_get("timeout", &val) && std::string(val) == "5000", "global param int");
    check(Helix_global_param_get("proof-format", &val) && std::string(val) == "alethe", "global param str");
    check(!Helix_global_param_get("nonexistent-key", &val), "global param missing");

    {
        helix::config cfg;
        helix::context c(cfg);
        helix::solver s(c, c.str_symbol("QF_LIA"));
        s.set("proof-format", c.str_symbol("resolute"));
        helix::expr x = c.int_const("x");
        helix::expr y = c.int_const("y");
        s.add({x >= 3, y >= 4, x + y == 7});
        check(s.check() == helix::sat, "solver(symbol) + add(init_list) sat");
        std::string smt2 = s.to_smt2("sat");
        check(smt2.find("(set-info :status sat)") != std::string::npos, "to_smt2 status");
        check(s.get_model().eval(x).get_numeral_int() == 3, "x == 3");
    }

    // Free function helix::function(...) overloads, sort(c, Helix_ast), sort::id, operator Helix_app
    {
        helix::context c;
        helix::sort I = c.int_sort();
        helix::sort B = c.bool_sort();
        helix::sort I2(c, static_cast<Helix_ast>(I));
        check(I2 == I && I.id() == I2.id() && !I.is_finite_field(), "sort(ctx, ast) and sort::id");
        helix::sort_vector sv(c);
        sv.push_back(I);
        sv.push_back(I);
        helix::func_decl f1 = helix::function("f1", I, I);
        helix::func_decl f2 = helix::function("f2", I, I, I);
        helix::func_decl f3 = helix::function("f3", I, I, I, I);
        helix::func_decl f4 = helix::function("f4", I, I, I, I, I);
        helix::func_decl f5 = helix::function("f5", I, I, I, I, I, B);
        helix::func_decl fsym = helix::function(c.str_symbol("fsym"), sv, B);
        helix::func_decl fstr = helix::function(std::string("fstr"), sv, I);
        helix::expr x = c.int_const("x");
        check(!x.is_finite_field(), "expr is_finite_field false");
        Helix_app ap = static_cast<Helix_app>(f1(x));
        check(ap != nullptr, "expr operator Helix_app()");
        check(f2.arity() == 2 && f3.arity() == 3 && f4.arity() == 4 && f5.arity() == 5 &&
              fsym.arity() == 2 && fstr.arity() == 2, "free function overloads");
        helix::expr fcall = f5(x, 1, 2, 3, 4);
        check(fcall.num_args() == 5 && fcall.is_bool(), "5-arg call");
        helix::sort d6[6] = {I, I, I, I, I, I};
        helix::func_decl f6 = helix::function("f6", 6, d6, I);
        helix::expr c6 = f6(x, x, x, x, x, x);
        check(c6.num_args() == 6, "6-arg all-expr call");
        helix::expr c6m = f6(x, 1, x, 2, x, 3);
        check(c6m.num_args() == 6, "6-arg mixed call");
    }

    helix::reset_params();
    check(!Helix_global_param_get("timeout", &val), "reset_params cleared");
    std::cout << "[PASS] test_global_params_and_solver_sugar\n";
}

void test_model_func_interp_and_sort_universe() {
    // 1. QF_UF with uninterpreted sort universe + unary/binary UFs + Bool predicate
    {
        helix::context c;
        helix::solver s(c, "QF_UF");
        helix::sort U = c.uninterpreted_sort("U");
        helix::func_decl f = helix::function("f", U, U);
        helix::func_decl g = helix::function("g", U, U, U);
        helix::func_decl p = helix::function("p", U, c.bool_sort());
        helix::expr u1 = c.constant("u1", U);
        helix::expr u2 = c.constant("u2", U);
        helix::expr u3 = c.constant("u3", U);
        helix::expr_vector ds(c);
        ds.push_back(u1);
        ds.push_back(u2);
        ds.push_back(u3);
        s.add(helix::distinct(ds));
        s.add(f(u1) == u2 && f(u2) == u3 && g(u1, u2) == u3 && p(u1) && !p(u2));
        check(s.check() == helix::sat, "QF_UF sat");
        helix::model m = s.get_model();
        check(m.num_consts() == 3, "QF_UF num_consts == 3");
        check(m.num_funcs() == 3, "QF_UF num_funcs == 3");
        check(m.size() == 6, "QF_UF model size == consts + funcs");
        check(m[0].is_const() && !m[3].is_const(), "model operator[] const vs func");
        check(m.has_interp(f) && m.has_interp(g) && m.has_interp(p), "has_interp on UFs");
        check(m.num_sorts() == 1 && m.get_sort(0) == U, "QF_UF num_sorts == 1");
        helix::expr_vector univ = m.sort_universe(U);
        check(univ.size() >= 3, "QF_UF sort_universe >= 3");
        for (unsigned i = 0; i < univ.size(); ++i) {
            check(univ[i].get_sort() == U, "universe element sort U");
        }
        helix::func_interp fi = m.get_func_interp(f);
        check(static_cast<bool>(fi) && fi.num_entries() >= 2, "func_interp f entries");
        for (unsigned i = 0; i < fi.num_entries(); ++i) {
            helix::func_entry e = fi.entry(i);
            check(e.num_args() == 1, "f entry arity 1");
            check(helix::eq(m.eval(f(e.arg(0))), e.value()), "f entry agrees with model.eval");
        }
        check(static_cast<bool>(fi.else_value()), "f else_value non-null");
        helix::func_interp gi = m.get_func_interp(g);
        check(gi.num_entries() >= 1 && gi.entry(0).num_args() == 2, "g entry arity 2");
        for (unsigned i = 0; i < gi.num_entries(); ++i) {
            helix::func_entry e = gi.entry(i);
            check(helix::eq(m.eval(g(e.arg(0), e.arg(1))), e.value()), "g entry agrees with eval");
        }
    }

    // 2. QF_UFLIA + func_interp
    {
        helix::context c;
        helix::solver s(c, "QF_UFLIA");
        helix::func_decl f = helix::function("f", c.int_sort(), c.int_sort());
        helix::expr a = c.int_const("a");
        helix::expr b = c.int_const("b");
        s.add(a == 2 && b == 5 && f(a) == 10 && f(b) == 25);
        check(s.check() == helix::sat, "QF_UFLIA sat");
        helix::model m = s.get_model();
        helix::func_interp fi = m.get_func_interp(f);
        check(fi.num_entries() >= 2, "QF_UFLIA f entries");
        check(m.eval(f(2)).get_numeral_int() == 10 && m.eval(f(5)).get_numeral_int() == 25, "QF_UFLIA eval");
        for (unsigned i = 0; i < fi.num_entries(); ++i) {
            helix::func_entry e = fi.entry(i);
            check(helix::eq(m.eval(f(e.arg(0))), e.value()), "QF_UFLIA entry agrees");
        }
    }

    // 3. QF_UFBV fast path + QF_AUFBV bv_to_int path
    for (int mode = 0; mode < 2; ++mode) {
        helix::config cfg;
        if (mode == 1) {
            cfg.set("proof", true);
            cfg.set("interpolants", true);
        }
        helix::context c(cfg);
        helix::solver s(c, mode == 0 ? "QF_UFBV" : "QF_AUFBV");
        helix::sort bv8 = c.bv_sort(8);
        helix::func_decl f = helix::function("f", bv8, bv8);
        helix::expr x = c.bv_const("x", 8);
        helix::expr y = c.bv_const("y", 8);
        s.add(x == 4u && y == 9u && f(x) == 0x2au && f(x + 1u) == y);
        if (mode == 1) {
            helix::sort arr_s = c.array_sort(bv8, bv8);
            helix::expr a = c.constant("a", arr_s);
            s.add(helix::select(a, x) == 0x55u);
        }
        check(s.check() == helix::sat, "UFBV/AUFBV sat");
        helix::model m = s.get_model();
        check(m.to_string().find("(as @") == std::string::npos, "no placeholder in BV model");
        check(m.num_funcs() == 1 && m.has_interp(f), "UFBV/AUFBV num_funcs == 1");
        helix::func_interp fi = m.get_func_interp(f);
        check(fi.num_entries() >= 2, "UFBV/AUFBV f entries >= 2");
        check(m.eval(f(4u)).as_uint64() == 0x2aULL, "f(4) == 0x2a");
        check(m.eval(f(5u)).as_uint64() == 9ULL, "f(5) == 9");
        for (unsigned i = 0; i < fi.num_entries(); ++i) {
            helix::func_entry e = fi.entry(i);
            check(helix::eq(m.eval(f(e.arg(0))), e.value()), "UFBV/AUFBV entry agrees");
        }
    }

    // 4. Lifetime safety: func_interp & func_entry outlive both solver and model!
    {
        helix::context c;
        helix::func_decl f = helix::function("f", c.int_sort(), c.int_sort());
        helix::func_interp fi;
        helix::func_entry fe;
        {
            helix::solver s(c, "QF_UFLIA");
            helix::expr x = c.int_const("x");
            s.add(x == 7 && f(x) == 49);
            check(s.check() == helix::sat, "lifetime sat");
            helix::model m = s.get_model();
            fi = m.get_func_interp(f);
            check(fi.num_entries() >= 1, "lifetime entries >= 1");
            fe = fi.entry(0);
        }
        check(fe.num_args() == 1 && static_cast<bool>(fe.value()), "fe alive after model destroyed");
        helix::expr_vector args(c);
        args.push_back(c.int_val(99));
        fi.add_entry(args, c.int_val(123));
        fi.set_else(c.int_val(-1));
        check(fi.else_value().get_numeral_int() == -1, "fi mutate after model destroyed");
    }
    std::cout << "[PASS] test_model_func_interp_and_sort_universe\n";
}

void test_manual_mutated_stale_and_translated_models() {
    // 1. Empty mutable model constructed directly via model(c)
    helix::context c;
    helix::model m(c);
    check(m.num_consts() == 0 && m.num_funcs() == 0 && m.size() == 0, "empty model");
    helix::expr x = c.int_const("x");
    helix::expr y = c.int_const("y");
    helix::func_decl f = helix::function("f", c.int_sort(), c.int_sort());
    m.add_const_interp(x.decl(), c.int_val(5));
    m.add_const_interp(y.decl(), c.int_val(3));
    helix::func_interp fi = m.add_func_interp(f, c.int_val(100));
    helix::expr_vector a5(c);
    a5.push_back(c.int_val(5));
    fi.add_entry(a5, c.int_val(25));
    check(m.size() == 3 && m.has_interp(x.decl()) && m.has_interp(f), "manual model size/has_interp");
    check(m.eval(f(x) + y * 2).get_numeral_int() == 31, "manual model eval hit");
    check(m.eval(f(9)).get_numeral_int() == 100, "manual model eval else");
    // Overwrite duplicate entry
    fi.add_entry(a5, c.int_val(42));
    check(fi.num_entries() == 1 && m.eval(f(x)).get_numeral_int() == 42, "manual model overwrite entry");
    fi.set_else(c.int_val(7));
    check(m.eval(f(9)).get_numeral_int() == 7, "manual model set_else");
    check(m.to_string().find("42") != std::string::npos && m.to_string().find("7") != std::string::npos,
          "mutated model to_string");

    // Missing const with model_completion = false
    helix::expr z = c.int_const("z");
    c.set_enable_exceptions(false);
    helix::expr mv = m.eval(z, false);
    check(!static_cast<bool>(mv) && c.check_error() == HELIX_OK, "eval missing with model_completion=false returns null AST");
    c.set_enable_exceptions(true);
    check(m.eval(z, true).get_numeral_int() == 0, "eval missing with model_completion=true returns 0");

    // 2. Stale model evaluation after push/pop/assert/reset
    {
        helix::solver s(c, "QF_UFLIA");
        s.add(x == 11 && f(x) == 121);
        check(s.check() == helix::sat, "stale base sat");
        helix::model sm = s.get_model();
        s.push();
        s.add(x == 999);
        check(s.check() == helix::unsat || s.check() == helix::sat, "solver modified");
        s.pop();
        s.reset();
        check(sm.eval(x + f(x) + 1).get_numeral_int() == 133, "stale snapshot complex eval");
    }

    // 3. Cross-context model translation (with UF & uninterpreted sort universe)
    {
        helix::context c1;
        helix::solver s(c1, "QF_UF");
        helix::sort U = c1.uninterpreted_sort("U");
        helix::func_decl h = helix::function("h", U, U);
        helix::expr a = c1.constant("a", U);
        helix::expr b = c1.constant("b", U);
        s.add(a != b && h(a) == b);
        check(s.check() == helix::sat, "translate src sat");
        helix::model src_m = s.get_model();
        helix::context c2;
        helix::model dst_m(src_m, c2, helix::model::translate{});
        helix::expr a2 = a.translate(c2);
        helix::expr b2 = b.translate(c2);
        helix::func_decl h2 = helix::to_func_decl(c2, Helix_translate(c1, h, c2));
        helix::sort U2 = helix::to_sort(c2, Helix_translate(c1, U, c2));
        check(dst_m.num_consts() == src_m.num_consts() && dst_m.num_funcs() == src_m.num_funcs(),
              "translated model counts");
        check(dst_m.num_sorts() == 1 && dst_m.sort_universe(U2).size() >= 2, "translated sort universe");
        check(dst_m.eval(h2(a2) == b2).is_true(), "translated model eval h(a)==b");
        check(dst_m.eval(a2 != b2).is_true(), "translated model eval a!=b");
    }

    // 4. Translated / mutated BV & Int model evaluates ALL BV ops + overflow predicates + divisible
    {
        helix::context c1;
        helix::model m1(c1);
        helix::expr x = c1.bv_const("x", 8);
        helix::expr y = c1.bv_const("y", 8);
        helix::expr n = c1.int_const("n");
        m1.add_const_interp(x.decl(), c1.bv_val(0xf0u, 8));
        m1.add_const_interp(y.decl(), c1.bv_val(0x03u, 8));
        m1.add_const_interp(n.decl(), c1.int_val(15));
        helix::context c2;
        helix::model m2(m1, c2, helix::model::translate{});
        helix::expr x2 = x.translate(c2);
        helix::expr y2 = y.translate(c2);
        helix::expr n2 = n.translate(c2);
        check(m2.eval(helix::sdiv(x2, y2)).as_uint64() == 0xfbULL, "snapshot sdiv");
        check(m2.eval(helix::srem(x2, y2)).as_uint64() == 0xffULL, "snapshot srem");
        check(m2.eval(helix::smod(x2, y2)).as_uint64() == 0x02ULL, "snapshot smod");
        check(m2.eval(helix::ashr(x2, 2u)).as_uint64() == 0xfcULL, "snapshot ashr");
        check(m2.eval(helix::lshr(x2, 2u)).as_uint64() == 0x3cULL, "snapshot lshr");
        check(m2.eval(helix::shl(y2, 2u)).as_uint64() == 0x0cULL, "snapshot shl");
        check(m2.eval(helix::nand(x2, y2)).as_uint64() == 0xffULL, "snapshot nand");
        check(m2.eval(helix::nor(x2, y2)).as_uint64() == 0x0cULL, "snapshot nor");
        check(m2.eval(helix::xnor(x2, y2)).as_uint64() == 0x0cULL, "snapshot xnor");
        check(m2.eval(helix::bvcomp(x2, x2)).as_uint64() == 1ULL, "snapshot bvcomp eq");
        check(m2.eval(x2.zext(4)).as_uint64() == 0x0f0ULL, "snapshot zext");
        check(m2.eval(x2.sext(4)).as_uint64() == 0xff0ULL, "snapshot sext");
        check(m2.eval(y2.repeat(2)).as_uint64() == 0x0303ULL, "snapshot repeat");
        check(m2.eval(x2.rotate_left(4)).as_uint64() == 0x0fULL, "snapshot rotate_left");
        check(m2.eval(x2.rotate_right(4)).as_uint64() == 0x0fULL, "snapshot rotate_right");
        check(m2.eval(helix::bvnego(c2.bv_val(0x80u, 8))).is_true(), "snapshot bvnego");
        check(m2.eval(helix::bvuaddo(x2, c2.bv_val(0x20u, 8))).is_true(), "snapshot bvuaddo");
        check(m2.eval(helix::bvsaddo(c2.bv_val(0x7fu, 8), c2.bv_val(1u, 8))).is_true(), "snapshot bvsaddo");
        check(m2.eval(helix::bvusubo(y2, x2)).is_true(), "snapshot bvusubo");
        check(m2.eval(helix::bvssubo(c2.bv_val(0x80u, 8), c2.bv_val(1u, 8))).is_true(), "snapshot bvssubo");
        check(m2.eval(helix::bvumulo(x2, y2)).is_true(), "snapshot bvumulo");
        check(m2.eval(helix::bvsmulo(c2.bv_val(0x40u, 8), c2.bv_val(2u, 8))).is_true(), "snapshot bvsmulo");
        check(m2.eval(helix::bvsdivo(c2.bv_val(0x80u, 8), c2.bv_val(0xffu, 8))).is_true(), "snapshot bvsdivo");
        check(m2.eval(helix::bv2int(x2, false)).get_numeral_int() == 240, "snapshot bv2int unsigned");
        check(m2.eval(helix::bv2int(x2, true)).get_numeral_int() == -16, "snapshot bv2int signed");
        check(m2.eval(helix::int2bv(8, n2)).as_uint64() == 15ULL, "snapshot int2bv");
        check(m2.eval(helix::divisible(n2, 5)).is_true(), "snapshot divisible 5");
        check(m2.eval(helix::divisible(n2, 4)).is_false(), "snapshot divisible 4");
    }
    std::cout << "[PASS] test_manual_mutated_stale_and_translated_models\n";
}

void test_substitute_funs_update_field_decimal_and_simplify() {
    helix::context c;
    helix::sort I = c.int_sort();

    // 1. substitute(expr_vector) and substitute(func_decl_vector, expr_vector)
    {
        helix::expr v0 = c.variable(0, I);
        helix::expr v1 = c.variable(1, I);
        helix::expr body = v0 + v1 * 2;
        helix::expr_vector subs(c);
        subs.push_back(c.int_val(10));
        subs.push_back(c.int_val(3));
        check(body.substitute(subs).simplify().get_numeral_int() == 16, "expr::substitute(expr_vector)");

        helix::func_decl f = helix::function("f", I, I);
        helix::func_decl g = helix::function("g", I, I, I);
        helix::expr x = c.int_const("x");
        helix::expr y = c.int_const("y");
        helix::func_decl_vector funs(c);
        funs.push_back(f);
        funs.push_back(g);
        helix::expr_vector bodies(c);
        bodies.push_back(f(v0) + 1); // non-recursive check: must expand only once!
        bodies.push_back(v0 * 3 - v1);
        helix::expr e = g(f(x), y);
        helix::expr res = e.substitute(funs, bodies);
        helix::solver s(c, "QF_UFLIA");
        s.add(res != ((f(x) + 1) * 3 - y));
        check(s.check() == helix::unsat, "substitute_funs exact semantics + non-recursive");

        // Nested inside quantifier with pattern
        helix::expr_vector bvs(c);
        bvs.push_back(x);
        helix::expr_vector pats(c);
        pats.push_back(f(x));
        helix::expr q = helix::forall(bvs, g(x, 1) > 0, 1, pats);
        helix::expr q2 = q.substitute(funs, bodies);
        check(q2.is_forall() && q2.num_patterns() == 1, "substitute_funs preserves quantifier & pattern");
        check(q2.pattern(0).to_string().find("(+ (f x) 1)") != std::string::npos,
              "substitute_funs rewrites pattern: " + q2.pattern(0).to_string());
    }

    // 2. update_field (concrete ctor, symbolic, non-matching ctor) + solver::to_smt2() DT round-trip
    {
        const char* fnames[2] = {"px", "py"};
        helix::sort fsorts[2] = {I, I};
        helix::func_decl mk_pt(c);
        helix::func_decl_vector projs(c);
        helix::sort Pt = c.tuple_sort("Point", 2, fnames, fsorts, mk_pt, projs);
        helix::expr concrete = mk_pt(1, 2);
        helix::expr updated = concrete.update_field(projs[0], c.int_val(42));
        check(updated.is_app() && updated.num_args() == 2, "update_field concrete folded");
        check(updated.arg(0).get_numeral_int() == 42 && updated.arg(1).get_numeral_int() == 2,
              "update_field concrete values");

        helix::expr p = c.constant("p", Pt);
        helix::expr psym = p.update_field(projs[0], c.int_val(99));
        helix::solver s(c, "ALL");
        s.add(projs[0](p) == 7 && projs[1](p) == 8);
        s.push();
        s.add(projs[0](psym) != 99 || projs[1](psym) != 8);
        check(s.check() == helix::unsat, "update_field symbolic semantics");
        s.pop();
        check(s.check() == helix::sat, "DT solver sat");
        std::string smt2 = s.to_smt2();
        check(smt2.find("declare-datatypes") != std::string::npos, "to_smt2 emits declare-datatypes");
        helix::solver s2(c);
        s2.from_string(smt2.c_str());
        check(s2.check() == helix::sat, "DT to_smt2 round-trip sat");

        // Multi-constructor datatype: update_field on wrong constructor leaves term unchanged
        helix::constructors cs(c);
        cs.add(c.str_symbol("None"), c.str_symbol("is_None"), 0, nullptr, nullptr, nullptr);
        helix::symbol val_sym = c.str_symbol("val");
        cs.add(c.str_symbol("Some"), c.str_symbol("is_Some"), 1, &val_sym, &I, nullptr);
        helix::sort Opt = c.datatype("OptionInt", cs);
        helix::func_decl none_c(c), none_t(c), some_c(c), some_t(c);
        helix::func_decl_vector none_a(c), some_a(c);
        cs.query(0, none_c, none_t, none_a);
        cs.query(1, some_c, some_t, some_a);
        check(helix::eq(none_c().update_field(some_a[0], c.int_val(5)), none_c()),
              "update_field on wrong ctor leaves unchanged");
        helix::expr ov = c.constant("ov", Opt);
        helix::solver os(c, "ALL");
        os.add(ov == none_c() && ov.update_field(some_a[0], c.int_val(5)) != none_c());
        check(os.check() == helix::unsat, "symbolic update_field on wrong ctor");
        check(c.datatype_sort("OptionInt") == Opt, "context::datatype_sort returns DT sort");
    }

    // 3. get_decimal_string(precision), is_numeral(s, precision), simplify(params)
    {
        std::string ds;
        helix::expr third = c.real_val(1, 3);
        check(third.is_numeral(ds, 4) && ds == "0.3333?", "1/3 prec 4: " + ds);
        check(third.get_decimal_string(0) == "0?", "1/3 prec 0");
        check(c.real_val(1, 4).get_decimal_string(6) == "0.25", "1/4 exact");
        check(c.real_val(-7, 2).get_decimal_string(4) == "-3.5", "-7/2 exact");
        check(c.int_val(42).get_decimal_string(4) == "42", "int 42");
        check(c.bv_val(255u, 8).get_decimal_string(4) == "255", "bv 255");

        helix::expr bx = c.bv_const("bx", 8);
        helix::params p_on(c);
        p_on.set("bv_rewriting", true);
        helix::params p_off(c);
        p_off.set("bv_rewriting", false);
        check((bx ^ bx).simplify(p_on).as_uint64() == 0ULL, "simplify(bv_rewriting=true) folds x^x==0");
        check((bx ^ bx).simplify(p_off).num_args() == 2, "simplify(bv_rewriting=false) skips BvRewriter");
    }
    std::cout << "[PASS] test_substitute_funs_update_field_decimal_and_simplify\n";
}

void test_quantifier_patterns_and_reflection() {
    helix::context c;
    helix::sort U = c.uninterpreted_sort("U");
    helix::func_decl f = helix::function("f", U, U);
    helix::func_decl P = helix::function("P", U, c.bool_sort());
    helix::expr x = c.constant("x", U);
    helix::expr a = c.constant("a", U);
    helix::expr_vector xs(c);
    xs.push_back(x);
    helix::expr_vector pats(c);
    pats.push_back(f(x));
    helix::expr q = helix::forall(xs, helix::implies(P(f(x)), P(x)), 3, pats);
    check(q.is_quantifier() && q.is_forall() && !q.is_exists(), "forall flags");
    check(q.num_bound() == 1 && q.bound_name(0).str() == "x" && q.bound_sort(0) == U, "quant bound reflection");
    check(q.num_patterns() == 1 && q.pattern(0).to_string().find("(f x)") != std::string::npos, "quant pattern reflection");
    helix::solver s(c, "UF");
    s.add(q && P(f(a)) && !P(a));
    check(s.check() == helix::unsat, "triggered forall unsat");

    helix::expr ex = helix::exists(xs, P(x), 2, pats);
    check(ex.is_exists() && ex.num_bound() == 1 && ex.num_patterns() == 1, "exists with pattern reflection");
    std::cout << "[PASS] test_quantifier_patterns_and_reflection\n";
}

void test_ast_vector_stl_and_translate_and_ast_map() {
    helix::context c1;
    helix::expr_vector v(c1);
    for (int i = 0; i < 10; ++i) v.push_back(c1.int_val(i));
    check(std::distance(v.begin(), v.end()) == 10, "expr_vector std::distance");
    auto it = std::find_if(v.begin(), v.end(), [](const helix::expr& e) { return e.get_numeral_int() == 5; });
    check(it != v.end() && (*it).get_numeral_int() == 5, "expr_vector std::find_if");
    it.set(c1.int_val(55));
    check(v[5].get_numeral_int() == 55, "expr_vector iterator::set");
    auto cnt = std::count_if(v.begin(), v.end(), [](const helix::expr& e) { return e.get_numeral_int() > 7; });
    check(cnt == 3, "expr_vector std::count_if"); // 8, 9, 55

    helix::expr sum_e = c1.int_val(1) + c1.int_val(2) + c1.int_val(3);
    check(std::distance(sum_e.begin(), sum_e.end()) == sum_e.num_args(), "expr::iterator std::distance");

    helix::context c2;
    helix::expr_vector v2 = v.translate(c2);
    check(v2.size() == 10 && v2[5].get_numeral_int() == 55, "ast_vector_tpl::translate");
    helix::expr_vector v3(c2, v);
    check(v3.size() == 10 && v3[5].get_numeral_int() == 55, "ast_vector_tpl(ctx, src)");

    helix::ast_map am(c1);
    for (int i = 0; i < 200; ++i) am.insert(c1.int_val(i), c1.int_val(i * i));
    check(am.size() == 200 && am.contains(c1.int_val(13)), "ast_map 200 entries");
    check(helix::to_expr(c1, am.find(c1.int_val(13))).get_numeral_int() == 169, "ast_map find");
    am.erase(c1.int_val(13));
    check(!am.contains(c1.int_val(13)) && am.size() == 199 && am.keys().size() == 199, "ast_map erase/keys");
    am.reset();
    check(am.empty(), "ast_map reset");
    std::cout << "[PASS] test_ast_vector_stl_and_translate_and_ast_map\n";
}

void test_randomized_model_and_uf_fuzz() {
    std::mt19937 rng(0xC0FFEE42u);
    for (int trial = 0; trial < 60; ++trial) {
        int kind = trial % 6;
        helix::config cfg;
        if (kind == 4) {
            cfg.set("proof", true);
            cfg.set("interpolants", true);
        }
        helix::context c(cfg);
        helix::context c2;
        if (kind == 0) { // QF_UF
            helix::solver s(c, "QF_UF");
            helix::sort U = c.uninterpreted_sort("U");
            helix::func_decl f = helix::function("f", U, U);
            helix::expr a = c.constant("a", U), b = c.constant("b", U), d = c.constant("d", U);
            helix::expr_vector eqs(c);
            eqs.push_back(a != b);
            eqs.push_back(f(a) == d);
            if (rng() & 1) eqs.push_back(f(b) == a);
            else eqs.push_back(b != d);
            s.add(eqs);
            check(s.check() == helix::sat, "fuzz QF_UF sat");
            helix::model m = s.get_model();
            check(m.size() == m.num_consts() + m.num_funcs(), "fuzz UF size");
            helix::expr_vector univ = m.sort_universe(U);
            for (unsigned i = 0; i < eqs.size(); ++i) check(m.eval(eqs[i]).is_true(), "fuzz UF assert");
            for (unsigned i = 0; i < m.num_consts(); ++i) {
                helix::func_decl cd = m.get_const_decl(i);
                check(univ.contains(m.get_const_interp(cd)), "fuzz UF const in universe");
            }
            helix::func_interp fi = m.get_func_interp(f);
            for (unsigned i = 0; i < fi.num_entries(); ++i) {
                helix::func_entry e = fi.entry(i);
                check(helix::eq(m.eval(f(e.arg(0))), e.value()), "fuzz UF entry");
            }
            helix::model m2(m, c2, helix::model::translate{});
            for (unsigned i = 0; i < eqs.size(); ++i) check(m2.eval(eqs[i].translate(c2)).is_true(), "fuzz UF translated");
        } else if (kind == 1) { // QF_UFLIA
            helix::solver s(c, "QF_UFLIA");
            helix::func_decl f = helix::function("f", c.int_sort(), c.int_sort());
            int v1 = static_cast<int>(rng() % 50) - 25;
            int v2 = v1 + 1 + static_cast<int>(rng() % 10);
            int r1 = static_cast<int>(rng() % 100);
            int r2 = static_cast<int>(rng() % 100);
            helix::expr x = c.int_const("x"), y = c.int_const("y");
            s.add({x == v1, y == v2, f(x) == r1, f(y) == r2});
            check(s.check() == helix::sat, "fuzz UFLIA sat");
            helix::model m = s.get_model();
            helix::func_interp fi = m.get_func_interp(f);
            for (unsigned i = 0; i < fi.num_entries(); ++i) {
                helix::func_entry e = fi.entry(i);
                check(helix::eq(m.eval(f(e.arg(0))), e.value()), "fuzz UFLIA entry");
            }
            helix::model m2(m, c2, helix::model::translate{});
            check(m2.eval(x.translate(c2) == v1 && y.translate(c2) == v2).is_true(), "fuzz UFLIA trans");
        } else if (kind == 2) { // QF_UFBV fast
            helix::solver s(c, "QF_UFBV");
            helix::sort bv8 = c.bv_sort(8);
            helix::func_decl f = helix::function("f", bv8, bv8);
            uint32_t v1 = rng() % 256, r1 = rng() % 256;
            helix::expr x = c.bv_const("x", 8);
            s.add({x == v1, f(x) == r1});
            check(s.check() == helix::sat, "fuzz UFBV fast sat");
            helix::model m = s.get_model();
            check(m.eval(f(x)).as_uint64() == r1, "fuzz UFBV fast eval");
            helix::func_interp fi = m.get_func_interp(f);
            for (unsigned i = 0; i < fi.num_entries(); ++i) {
                helix::func_entry e = fi.entry(i);
                check(helix::eq(m.eval(f(e.arg(0))), e.value()), "fuzz UFBV fast entry");
            }
        } else if (kind == 3) { // QF_AUFBV fast
            helix::solver s(c, "QF_AUFBV");
            helix::sort bv8 = c.bv_sort(8);
            helix::func_decl f = helix::function("f", bv8, bv8);
            helix::expr arr = c.constant("arr", c.array_sort(bv8, bv8));
            uint32_t k = rng() % 256, val = rng() % 256;
            s.add(helix::select(arr, k) == val && f(helix::select(arr, k)) == ((val + 7u) & 0xffu));
            check(s.check() == helix::sat, "fuzz AUFBV sat");
            helix::model m = s.get_model();
            check(m.eval(f(val)).as_uint64() == ((val + 7u) & 0xffu), "fuzz AUFBV eval");
        } else if (kind == 4) { // QF_BV with proof + interpolants (bv_to_int backfill)
            helix::solver s(c, "QF_BV");
            helix::expr a = c.bv_const("a", 8), b = c.bv_const("b", 8);
            uint32_t av = rng() % 256, bv = rng() % 256;
            s.add({a == av, (a + b) == ((av + bv) & 0xffu)});
            check(s.check() == helix::sat, "fuzz bv2int sat");
            helix::model m = s.get_model();
            check(m.to_string().find("(as @") == std::string::npos, "fuzz bv2int no placeholder");
            check(m.eval(b).as_uint64() == bv, "fuzz bv2int eval b");
            helix::model m2(m, c2, helix::model::translate{});
            check(m2.eval(a.translate(c2) + b.translate(c2)).as_uint64() == ((av + bv) & 0xffu),
                  "fuzz bv2int translated");
        } else { // QF_UFDT
            const char* fn[2] = {"l", "r"};
            helix::sort fs[2] = {c.int_sort(), c.int_sort()};
            helix::func_decl mk(c);
            helix::func_decl_vector pr(c);
            helix::sort P = c.tuple_sort("Pair", 2, fn, fs, mk, pr);
            helix::expr p = c.constant("p", P);
            int lv = static_cast<int>(rng() % 30), rv = static_cast<int>(rng() % 30);
            helix::solver s(c, "ALL");
            s.add({pr[0](p) == lv, pr[1](p) == rv});
            check(s.check() == helix::sat, "fuzz DT sat");
            helix::model m = s.get_model();
            check(m.eval(pr[0](p.update_field(pr[1], c.int_val(99)))).get_numeral_int() == lv,
                  "fuzz DT update_field l");
            check(m.eval(pr[1](p.update_field(pr[1], c.int_val(99)))).get_numeral_int() == 99,
                  "fuzz DT update_field r");
        }
    }
    std::cout << "[PASS] test_randomized_model_and_uf_fuzz (60 solves)\n";
}

void test_adversarial_errors_and_no_except() {
    helix::context c;
    c.set_enable_exceptions(false);
    helix::sort I = c.int_sort();
    helix::sort B = c.bool_sort();
    helix::expr x = c.int_const("x");
    helix::func_decl f = helix::function("f", I, I);
    helix::model m(c);

    // 1. add_const_interp wrong arity / wrong sort
    m.add_const_interp(f, c.int_val(1));
    check(c.check_error() == HELIX_INVALID_ARG, "add_const_interp non-const");
    m.add_const_interp(x.decl(), c.bool_val(true));
    check(c.check_error() == HELIX_SORT_ERROR, "add_const_interp sort mismatch");

    // 2. add_func_interp 0-arity / wrong return sort
    (void)m.add_func_interp(x.decl(), c.int_val(0));
    check(c.check_error() == HELIX_INVALID_ARG, "add_func_interp 0-arity");
    (void)m.add_func_interp(f, c.bool_val(false));
    check(c.check_error() == HELIX_SORT_ERROR, "add_func_interp sort mismatch");

    // 3. func_interp add_entry wrong arity / arg sort / value sort, set_else wrong sort
    helix::func_interp fi = m.add_func_interp(f, c.int_val(0));
    check(c.check_error() == HELIX_OK && static_cast<bool>(fi), "add_func_interp valid");
    helix::expr_vector bad_arity(c);
    fi.add_entry(bad_arity, c.int_val(1));
    check(c.check_error() == HELIX_INVALID_ARG, "add_entry arity mismatch");
    helix::expr_vector bad_sort(c);
    bad_sort.push_back(c.bool_val(true));
    fi.add_entry(bad_sort, c.int_val(1));
    check(c.check_error() == HELIX_SORT_ERROR, "add_entry arg sort mismatch");
    helix::expr_vector good_arg(c);
    good_arg.push_back(c.int_val(1));
    fi.add_entry(good_arg, c.bool_val(true));
    check(c.check_error() == HELIX_SORT_ERROR, "add_entry value sort mismatch");
    fi.set_else(c.bool_val(true));
    check(c.check_error() == HELIX_SORT_ERROR, "set_else sort mismatch");

    // 4. OOB accesses
    (void)m.get_const_decl(0);
    check(c.check_error() == HELIX_IOB, "get_const_decl OOB");
    (void)m.get_func_decl(99);
    check(c.check_error() == HELIX_IOB, "get_func_decl OOB");
    (void)m.get_sort(0);
    check(c.check_error() == HELIX_IOB, "get_sort OOB");
    (void)fi.entry(0);
    check(c.check_error() == HELIX_IOB, "entry OOB");

    // 5. substitute_funs size mismatch & sort mismatch
    helix::func_decl_vector funs(c);
    funs.push_back(f);
    helix::expr_vector bodies(c);
    (void)f(x).substitute(funs, bodies);
    // Size mismatch returns empty expr without throwing when exceptions disabled
    bodies.push_back(c.bool_val(true));
    (void)f(x).substitute(funs, bodies);
    check(c.check_error() == HELIX_SORT_ERROR, "substitute_funs sort mismatch");

    // 6. update_field on non-selector
    const char* fn[1] = {"a"};
    helix::sort fs[1] = {I};
    helix::func_decl mk(c);
    helix::func_decl_vector pr(c);
    helix::sort Box = c.tuple_sort("Box", 1, fn, fs, mk, pr);
    helix::expr b = c.constant("b", Box);
    (void)b.update_field(f, c.int_val(1));
    check(c.check_error() == HELIX_INVALID_ARG, "update_field non-selector");
    (void)b.update_field(pr[0], c.bool_val(false));
    check(c.check_error() == HELIX_SORT_ERROR, "update_field value sort mismatch");

    // 7. decimal string on non-numeral
    (void)Helix_get_numeral_decimal_string(c, x, 4);
    check(c.check_error() == HELIX_INVALID_ARG, "decimal string non-numeral");

    // 8. Throwing mode confirms exceptions fire
    c.set_enable_exceptions(true);
    bool threw = false;
    try { (void)m.get_func_decl(99); } catch (const helix::exception&) { threw = true; }
    check(threw, "throwing mode throws helix::exception");
    (void)B;
    std::cout << "[PASS] test_adversarial_errors_and_no_except\n";
}

void test_multithreaded_parity_stress() {
    std::atomic<int> failures{0};
    std::vector<std::thread> threads;
    for (int tid = 0; tid < 8; ++tid) {
        threads.emplace_back([tid, &failures]() {
            try {
                for (int iter = 0; iter < 25; ++iter) {
                    int val = tid * 100 + iter;
                    helix::set_param("produce-models", true);
                    Helix_string gv = nullptr;
                    if (!Helix_global_param_get("produce-models", &gv)) ++failures;
                    helix::config cfg;
                    if (iter % 5 == 0) {
                        cfg.set("proof", true);
                        cfg.set("interpolants", true);
                    }
                    helix::context c(cfg);
                    switch (iter % 5) {
                        case 0: { // QF_BV + proof + interpolants + translate
                            helix::solver s(c, "QF_BV");
                            helix::expr a = c.bv_const("a", 16), b = c.bv_const("b", 16);
                            s.add({a == static_cast<unsigned>(val), (a + b) == static_cast<unsigned>(val + 33)});
                            if (s.check() != helix::sat) { ++failures; break; }
                            helix::model m = s.get_model();
                            helix::context c2;
                            helix::model m2(m, c2, helix::model::translate{});
                            if (m2.eval(b.translate(c2)).as_uint64() != 33ULL) ++failures;
                            break;
                        }
                        case 1: { // QF_UF + sort_universe + func_interp
                            helix::solver s(c, "QF_UF");
                            helix::sort U = c.uninterpreted_sort("U");
                            helix::func_decl f = helix::function("f", U, U);
                            helix::expr a = c.constant("a", U), b = c.constant("b", U);
                            s.add(a != b && f(a) == b);
                            if (s.check() != helix::sat) { ++failures; break; }
                            helix::model m = s.get_model();
                            if (m.sort_universe(U).size() < 2 || m.get_func_interp(f).num_entries() < 1) ++failures;
                            break;
                        }
                        case 2: { // substitute_funs + pattern forall
                            helix::func_decl f = helix::function("f", c.int_sort(), c.int_sort());
                            helix::expr x = c.int_const("x");
                            helix::expr v0 = c.variable(0, c.int_sort());
                            helix::func_decl_vector fs(c); fs.push_back(f);
                            helix::expr_vector bs(c); bs.push_back(v0 + 1);
                            helix::expr res = f(val).substitute(fs, bs).simplify();
                            if (res.get_numeral_int() != val + 1) ++failures;
                            break;
                        }
                        case 3: { // update_field + DT round-trip
                            const char* fn[2] = {"a", "b"};
                            helix::sort fs[2] = {c.int_sort(), c.int_sort()};
                            helix::func_decl mk(c);
                            helix::func_decl_vector pr(c);
                            helix::sort P = c.tuple_sort("P", 2, fn, fs, mk, pr);
                            helix::expr p = c.constant("p", P);
                            helix::solver s(c, "ALL");
                            s.add(pr[0](p) == val && pr[1](p) == val + 1);
                            if (s.check() != helix::sat) { ++failures; break; }
                            if (s.get_model().eval(pr[0](p.update_field(pr[0], c.int_val(77)))).get_numeral_int() != 77)
                                ++failures;
                            break;
                        }
                        case 4: { // QF_UFLIA + manual model eval
                            helix::model m(c);
                            helix::func_decl f = helix::function("f", c.int_sort(), c.int_sort());
                            helix::func_interp fi = m.add_func_interp(f, c.int_val(val));
                            helix::expr_vector args(c); args.push_back(c.int_val(1));
                            fi.add_entry(args, c.int_val(val * 2));
                            if (m.eval(f(1) + f(2)).get_numeral_int() != val * 3) ++failures;
                            break;
                        }
                    }
                }
            } catch (const std::exception& e) {
                std::cerr << "Thread " << tid << " exception: " << e.what() << "\n";
                ++failures;
            }
        });
    }
    for (auto& t : threads) t.join();
    helix::reset_params();
    check(failures.load() == 0, "multithreaded parity stress failed");
    std::cout << "[PASS] test_multithreaded_parity_stress (8 threads x 25 solves)\n";
}

} // namespace

int run_cpp_api_parity_tests() {
    test_global_params_and_solver_sugar();
    test_model_func_interp_and_sort_universe();
    test_manual_mutated_stale_and_translated_models();
    test_substitute_funs_update_field_decimal_and_simplify();
    test_quantifier_patterns_and_reflection();
    test_ast_vector_stl_and_translate_and_ast_map();
    test_randomized_model_and_uf_fuzz();
    test_adversarial_errors_and_no_except();
    test_multithreaded_parity_stress();
    std::cout << "All C++20 API parity tests passed!\n";
    return 0;
}

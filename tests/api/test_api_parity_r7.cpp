#include <helix/helix++.h>

#include <cstdlib>
#include <iostream>
#include <set>
#include <sstream>
#include <string>
#include <vector>

namespace {

void check(bool cond, const char* msg) {
    if (!cond) {
        std::cerr << "FAIL: " << msg << "\n";
        std::exit(1);
    }
}

void test_lambdas_and_as_array() {
    helix::context c;
    helix::sort I = c.int_sort();
    helix::expr x = c.int_const("x");
    helix::expr y = c.int_const("y");

    // 1-arg lambda construction & introspection
    helix::expr lam1 = helix::lambda(x, x + 1);
    check(lam1.is_lambda(), "lam1 is_lambda");
    check(lam1.is_quantifier(), "lam1 is_quantifier (Z3 AST kind)");
    check(lam1.num_bound() == 1, "lam1 num_bound == 1");
    check(lam1.bound_name(0).str() == "x", "lam1 bound_name");
    check(helix::eq(lam1.bound_sort(0), I), "lam1 bound_sort");
    check(lam1.get_sort().is_array() && lam1.get_sort().array_domain().is_int() &&
              lam1.get_sort().array_range().is_int(),
          "lam1 array sort");

    // update() on lambda body
    helix::expr_vector nb(c);
    nb.push_back(lam1.body() + 10);
    helix::expr lam1_u = lam1.update(nb);
    check(lam1_u.is_lambda(), "lam1 update keeps lambda");

    // Beta reduction: select(lambda(x, x + 1), 5) == 6
    {
        helix::solver s(c, "ALL");
        s.add(helix::select(lam1, 5) == 7);
        check(s.check() == helix::unsat, "select(lambda, 5) == 7 unsat");
    }
    {
        helix::solver s(c, "ALL");
        s.add(helix::select(lam1, 5) == y);
        check(s.check() == helix::sat, "select(lambda, 5) == y sat");
        helix::model m = s.get_model();
        check(m.eval(y, true).get_numeral_int() == 6, "select(lambda, 5) model == 6");
        check(m.eval(helix::select(helix::lambda(x, x + y), 5), true).get_numeral_int() == 11,
              "model::eval beta-reduces lambda");
        // Translated detached model also beta-reduces
        helix::context c2;
        helix::model m2(m, c2, helix::model::translate{});
        helix::expr x2 = c2.int_const("x"), y2 = c2.int_const("y");
        check(m2.eval(helix::select(helix::lambda(x2, x2 + y2), 5), true).get_numeral_int() == 11,
              "translated model::eval beta-reduces lambda");
    }

    // Array equality lifting (quantified axiom in ALL)
    {
        helix::expr a = c.constant("a", c.array_sort(I, I));
        helix::solver s(c, "ALL");
        s.add(a == lam1);
        s.add(a[5] == 7);
        check(s.check() == helix::unsat, "a == lambda && a[5] == 7 unsat");
        check(s.assertions().size() == 2, "solver assertions preserve original lambda (no leaked @lambda axioms)");
    }

    // Finite-support lambda lowers to const_array/store even in QF_ALIA!
    {
        helix::expr a = c.constant("af", c.array_sort(I, I));
        helix::expr fin = helix::lambda(x, helix::ite(x == 3, c.int_val(9), c.int_val(7)));
        helix::solver s(c, "QF_ALIA");
        s.add(a == fin);
        s.add(a[3] == 9 && a[10] == 7);
        check(s.check() == helix::sat, "finite-support lambda in QF_ALIA sat");
        s.push();
        s.add(a[10] != 7);
        check(s.check() == helix::unsat, "finite-support lambda default value unsat");
        s.pop();
    }

    // Non-finite lambda in quantifier-free logic is rejected cleanly
    {
        helix::expr a = c.constant("aq", c.array_sort(I, I));
        helix::solver s(c, "QF_ALIA");
        bool threw = false;
        try {
            s.add(a == lam1);
            (void)s.check();
        } catch (const helix::exception&) {
            threw = true;
        }
        check(threw, "non-finite lambda rejected in QF_ALIA");
    }

    // Multi-variable (curried) lambda & as_array
    {
        helix::func_decl f = c.function("f2", I, I, I);
        helix::expr lam2 = helix::lambda(x, y, f(x, y));
        check(lam2.is_lambda(), "curried lam2 is_lambda");
        helix::solver s(c, "ALL");
        s.add(helix::select(helix::select(lam2, 1), 2) != f(1, 2));
        check(s.check() == helix::unsat, "curried lambda beta reduction");

        helix::func_decl g = c.function("g1", I, I);
        helix::expr arr_g = helix::as_array(g);
        check(arr_g.is_lambda(), "as_array builds lambda");
        helix::solver s2(c, "ALL");
        s2.add(helix::select(arr_g, x) != g(x));
        check(s2.check() == helix::unsat, "select(as_array(g), x) == g(x)");
    }

    std::cout << "[PASS] test_lambdas_and_as_array\n";
}

void test_sets_and_power() {
    helix::context c;
    helix::sort I = c.int_sort();
    helix::sort S = c.set_sort(I);
    helix::expr A = c.constant("A", S);
    helix::expr B = c.constant("B", S);
    helix::expr k = c.int_const("k");

    // De Morgan's law on sets
    {
        helix::solver s(c, "ALL");
        helix::expr lhs = helix::set_member(k, helix::set_complement(helix::set_union(A, B)));
        helix::expr rhs = helix::set_member(k, helix::set_intersect(helix::set_complement(A),
                                                                    helix::set_complement(B)));
        s.add(lhs != rhs);
        check(s.check() == helix::unsat, "set De Morgan valid");
    }

    // Difference, add, del, empty, full, subset
    {
        helix::expr e = helix::empty_set(I);
        helix::expr f = helix::full_set(I);
        helix::expr s1 = helix::set_add(helix::set_add(e, c.int_val(1)), c.int_val(2));
        helix::expr s2 = helix::set_add(e, c.int_val(2));
        helix::expr diff = helix::set_difference(s1, s2);
        helix::solver s(c, "ALL");
        s.add(!helix::set_member(c.int_val(1), diff) || helix::set_member(c.int_val(2), diff));
        check(s.check() == helix::unsat, "set_difference {1,2} \\ {2} == {1}");

        helix::solver s_sub(c, "ALL");
        s_sub.add(helix::set_subset(s2, s1) && helix::set_subset(s1, f));
        s_sub.add(helix::set_member(c.int_val(2), helix::set_del(s1, c.int_val(2))));
        check(s_sub.check() == helix::unsat, "set_del removes element");

        helix::solver s_sub2(c, "ALL");
        s_sub2.add(!helix::set_subset(s2, s1));
        check(s_sub2.check() == helix::unsat, "{2} subseteq {1,2}");
    }

    // Power pw()
    {
        helix::expr x = c.int_const("px");
        helix::solver s(c, "QF_NIA");
        s.add(x == 3);
        s.add(helix::pw(x, 3) != 27);
        check(s.check() == helix::unsat, "pw(3, 3) == 27");

        helix::solver s2(c, "QF_LRA");
        helix::expr r = helix::pw(c.real_val(2), -2);
        s2.add(r != c.real_val(1, 4));
        check(s2.check() == helix::unsat, "pw(2.0, -2) == 1/4");

        helix::solver s3(c, "QF_LIA");
        s3.add(helix::pw(c.int_val(5), 0) != 1);
        check(s3.check() == helix::unsat, "pw(5, 0) == 1");

        c.set_enable_exceptions(false);
        (void)helix::pw(x, x);
        check(Helix_get_error_code(c) != HELIX_OK, "pw rejects symbolic exponent");
        Helix_context_reset_error_code(c);
        (void)helix::pw(c.int_val(2), -1);
        check(Helix_get_error_code(c) != HELIX_OK, "pw rejects negative Int exponent");
        Helix_context_reset_error_code(c);
        c.set_enable_exceptions(true);
    }

    std::cout << "[PASS] test_sets_and_power\n";
}

void test_recfun_and_qe() {
    helix::context c;
    helix::sort I = c.int_sort();

    // Recursive factorial
    helix::func_decl fact = c.recfun("fact", I, I);
    helix::expr n = c.int_const("n");
    helix::expr_vector fargs(c);
    fargs.push_back(n);
    c.recdef(fact, fargs, helix::ite(n <= 0, c.int_val(1), n * fact(n - 1)));

    {
        helix::solver s(c, "ALL");
        s.add(fact(4) != 24);
        check(s.check() == helix::unsat, "recfun fact(4) == 24");
    }
    {
        helix::solver s(c, "ALL");
        helix::expr y = c.int_const("ry");
        s.push();
        s.add(y == 5);
        check(s.check() == helix::sat, "recfun model eval sat");
        helix::model m = s.get_model();
        check(m.eval(fact(y), true).get_numeral_int() == 120, "model::eval unfolds fact(5) == 120");
        s.pop();
        s.add(fact(3) != 6);
        check(s.check() == helix::unsat, "recfun re-asserts axioms cleanly after pop");
    }

    // 2-arg recfun overload
    helix::func_decl add2 = c.recfun("radd", I, I, I);
    helix::expr a = c.int_const("ra"), b = c.int_const("rb");
    helix::expr_vector aargs(c);
    aargs.push_back(a);
    aargs.push_back(b);
    c.recdef(add2, aargs, helix::ite(a <= 0, b, 1 + add2(a - 1, b)));
    {
        helix::solver s(c, "ALL");
        s.add(add2(3, 4) != 7);
        check(s.check() == helix::unsat, "2-arg recfun add2(3, 4) == 7");
    }

    // qe_lite
    {
        helix::expr x = c.int_const("qx"), y = c.int_const("qy"), z = c.int_const("qz");
        helix::expr p = c.bool_const("qp");
        helix::expr_vector vars(c);
        vars.push_back(x);
        vars.push_back(p);
        vars.push_back(z);
        helix::expr body = (x == y + 1) && p && (x + z > 10);
        helix::expr res = helix::qe_lite(vars, body);
        check(vars.size() == 1 && helix::eq(vars[0], z), "qe_lite keeps only uneliminated var z");
        helix::solver s(c, "QF_LIA");
        s.add(res != ((y + 1) + z > 10));
        check(s.check() == helix::unsat, "qe_lite result equivalent");
    }

    // qe_model_project_skolem & qe_model_project_with_witness
    {
        helix::expr x = c.int_const("mx"), y = c.int_const("my");
        helix::expr body = (x >= y) && (x <= y + 3) && (y >= 1);
        helix::solver s(c, "QF_LIA");
        s.add(body);
        check(s.check() == helix::sat, "mbp setup sat");
        helix::model m = s.get_model();
        helix::expr_vector bounds(c);
        bounds.push_back(x);

        helix::ast_map wmap(c);
        helix::expr proj_w = helix::qe_model_project_with_witness(m, bounds, body, wmap);
        check(m.eval(proj_w, true).is_true(), "qe_model_project_with_witness true in model");
        check(wmap.contains(x), "witness map contains projected var");
        helix::expr wval = helix::to_expr(c, wmap.find(x));
        check(m.eval(body.substitute(x, wval), true).is_true(), "witness satisfies body in model");

        helix::ast_map smap(c);
        helix::expr proj_s = helix::qe_model_project_skolem(m, bounds, body, smap);
        check(m.eval(proj_s, true).is_true(), "qe_model_project_skolem true in model");
        check(smap.contains(x), "skolem map contains projected var");
    }

    std::cout << "[PASS] test_recfun_and_qe\n";
}

void test_param_descrs_and_misc() {
    helix::context c;
    helix::enable_trace("test_tag");
    helix::disable_trace("test_tag");

    helix::param_descrs gd = helix::param_descrs::global_param_descrs(c);
    check(gd.size() > 10, "global_param_descrs non-empty");
    check(gd.kind(c.str_symbol("timeout")) == HELIX_PK_UINT, "timeout kind is UINT");
    check(gd.kind(c.str_symbol("produce_models")) == HELIX_PK_BOOL, "produce_models kind is BOOL");
    check(!gd.documentation(c.str_symbol("timeout")).empty(), "timeout documentation non-empty");
    check(!gd.to_string().empty(), "param_descrs to_string");

    helix::param_descrs sd = helix::param_descrs::simplify_param_descrs(c);
    check(sd.size() >= 1, "simplify_param_descrs non-empty");

    helix::params p(c);
    p.set("timeout", 1000u);
    p.set("model", true);
    p.validate(gd); // valid

    // Invalid parameter name & type must fail validation
    c.set_enable_exceptions(false);
    helix::params pbad(c);
    pbad.set("no_such_option_xyz", true);
    pbad.validate(gd);
    check(Helix_get_error_code(c) != HELIX_OK, "validate rejects unknown param");
    Helix_context_reset_error_code(c);

    helix::params ptype(c);
    ptype.set("timeout", true);
    ptype.validate(gd);
    check(Helix_get_error_code(c) != HELIX_OK, "validate rejects wrong param type");
    Helix_context_reset_error_code(c);
    c.set_enable_exceptions(true);

    // ast_vector_tpl::iterator::operator->
    helix::expr_vector ev(c);
    ev.push_back(c.int_const("iv"));
    check(ev.begin()->is_int(), "ast_vector iterator operator->");

    // parameter non-int accessors error cleanly on int parameter
    helix::expr bv = c.bv_const("pbv", 8).extract(5, 2);
    helix::parameter prm = bv.decl()[0];
    check(prm.kind() == HELIX_PARAMETER_INT && prm.get_int() == 5, "extract int param");
    c.set_enable_exceptions(false);
    (void)prm.get_double();
    check(Helix_get_error_code(c) != HELIX_OK, "get_double on int param sets error");
    Helix_context_reset_error_code(c);
    (void)prm.get_rational();
    check(Helix_get_error_code(c) != HELIX_OK, "get_rational on int param sets error");
    Helix_context_reset_error_code(c);
    (void)prm.get_sort();
    check(Helix_get_error_code(c) != HELIX_OK, "get_sort on int param sets error");
    Helix_context_reset_error_code(c);
    c.set_enable_exceptions(true);

    std::cout << "[PASS] test_param_descrs_and_misc\n";
}

void test_solver_extensions() {
    helix::context c;

    // solver::simple + get_param_descrs + dimacs
    {
        helix::solver s(c, helix::solver::simple{});
        check(s.get_param_descrs().size() > 10, "solver::get_param_descrs");
        helix::expr p = c.bool_const("dp"), q = c.bool_const("dq");
        s.add(p || q);
        s.add(!p || q);
        std::string dm = s.dimacs(true);
        check(dm.find("p cnf ") == 0, "solver::dimacs starts with p cnf");
        check(dm.find("c 1 ") != std::string::npos, "solver::dimacs includes var names");
        std::string dm_noname = s.dimacs(false);
        check(dm_noname.find("c 1 ") == std::string::npos, "solver::dimacs(false) omits names");
        check(s.check() == helix::sat, "simple solver sat");
    }

    // consequences
    {
        helix::solver s(c, "QF_LIA");
        helix::expr a = c.bool_const("ca"), b = c.bool_const("cb"), d = c.bool_const("cd");
        helix::expr x = c.int_const("cx"), y = c.int_const("cy");
        s.add(helix::implies(a, b));
        s.add(helix::implies(a, x == 42));
        s.add(y >= 0);
        helix::expr_vector assumps(c), vars(c), conseq(c);
        assumps.push_back(a);
        vars.push_back(b);
        vars.push_back(d);
        vars.push_back(x);
        vars.push_back(y);
        check(s.consequences(assumps, vars, conseq) == helix::sat, "consequences sat");
        check(conseq.size() == 2, "exactly b and x==42 are fixed by a");
        // Verify each consequence is genuinely entailed by assertions
        for (unsigned i = 0; i < conseq.size(); ++i) {
            helix::solver chk(c, "QF_LIA");
            chk.add(s.assertions());
            chk.add(!conseq[i]);
            check(chk.check() == helix::unsat, "consequence entailed");
        }
    }

    // cubes() generator
    {
        helix::solver s(c, "QF_UF");
        helix::expr p = c.bool_const("kp"), q = c.bool_const("kq");
        s.add(p || q);
        helix::expr_vector cvars(c);
        cvars.push_back(p);
        cvars.push_back(q);
        unsigned n_cubes = 0;
        helix::expr_vector disj(c);
        auto gen = s.cubes(cvars);
        gen.set_cutoff(2);
        for (const auto& cb : gen) {
            ++n_cubes;
            disj.push_back(helix::mk_and(cb));
        }
        check(n_cubes == 3, "p || q splits into 3 satisfiable cubes over {p, q}");
        // Equivalence: (p || q) <=> \/ cubes
        helix::solver chk(c, "QF_UF");
        chk.add((p || q) != helix::mk_or(disj));
        check(chk.check() == helix::unsat, "cubes partition exact");

        // Unsat solver yields 0 cubes
        helix::solver su(c, "QF_UF");
        su.add(p && !p);
        unsigned unsat_cubes = 0;
        for (const auto& cb : su.cubes()) { (void)cb; ++unsat_cubes; }
        check(unsat_cubes == 0, "unsat solver yields 0 cubes");
    }

    // set_initial_value (Bool + Int)
    {
        helix::solver s(c, "QF_LIA");
        helix::expr p = c.bool_const("ip");
        helix::expr x = c.int_const("ix");
        s.add(p || !p);
        s.add(x >= 0);
        s.set_initial_value(p, true);
        s.set_initial_value(x, 7);
        check(s.check() == helix::sat, "set_initial_value sat");
        helix::model m = s.get_model();
        check(m.eval(p, true).is_true(), "set_initial_value guided Bool p=true");
        check(m.eval(x, true).get_numeral_int() == 7, "set_initial_value guided Int x=7");
        // Contradictory hint must NEVER change satisfiability!
        s.add(x == 3);
        check(s.check() == helix::sat, "conflicting hint still sat");
        check(s.get_model().eval(x, true).get_numeral_int() == 3, "model satisfies assertion over hint");
    }

    // solve_for
    {
        helix::solver s(c, "QF_LRA");
        helix::expr x = c.real_const("sx"), y = c.real_const("sy"), z = c.real_const("sz");
        s.add(2 * x + y == 10);
        s.add(y - z == 4);
        helix::expr_vector vars(c), terms(c), guards(c);
        vars.push_back(y);
        vars.push_back(x);
        s.solve_for(vars, terms, guards);
        check(terms.size() == 2 && guards.size() == 2, "solve_for solved both y and x");
        // Substitute solution back into equations: must be identities for all z!
        helix::expr sy_sol = terms[0];
        helix::expr sx_sol = terms[1];
        helix::solver chk(c, "QF_LRA");
        chk.add(2 * sx_sol + sy_sol != 10 || sy_sol - z != 4);
        check(chk.check() == helix::unsat, "solve_for triangular solution exact");
    }

    // import_model_converter
    {
        helix::expr x = c.int_const("mcx"), y = c.int_const("mcy");
        helix::solver base_s(c, "QF_LIA");
        helix::simplifier simp(c, "solve-eqs");
        helix::solver s1(base_s, simp);
        s1.add(x == y + 2);
        s1.add(y >= 5);
        check(s1.check() == helix::sat, "simplifier solver s1 sat");

        helix::solver s2(c, "QF_LIA");
        s2.import_model_converter(s1);
        s2.add(y == 10);
        check(s2.check() == helix::sat, "s2 sat");
        helix::model m2 = s2.get_model();
        check(m2.eval(y, true).get_numeral_int() == 10, "s2 model y == 10");
        check(m2.eval(x, true).get_numeral_int() == 12, "import_model_converter recovered x == 12");
    }

    std::cout << "[PASS] test_solver_extensions\n";
}

void test_goals_tactics_probes_simplifiers() {
    helix::context c;
    check(c.num_tactics() >= 20, "num_tactics >= 20");
    check(c.num_probes() >= 20, "num_probes >= 20");
    check(c.num_simplifiers() >= 8, "num_simplifiers >= 8");
    check(!c.tactic_description(c.tactic_name(0).c_str()).empty(), "tactic_description");
    check(!c.probe_description(c.probe_name(0).c_str()).empty(), "probe_description");
    check(!c.simplifier_description(c.simplifier_name(0).c_str()).empty(), "simplifier_description");

    helix::expr x = c.int_const("tx"), y = c.int_const("ty");
    helix::expr p = c.bool_const("tp"), q = c.bool_const("tq");

    // Probes on goals
    {
        helix::goal g(c);
        g.add(x == y + 3);
        g.add(y > 0);
        check(g.size() == 2 && g.num_exprs() >= 4 && !g.inconsistent(), "goal metrics");
        check(!g.as_expr().is_true(), "goal as_expr");
        check(g.dimacs().find("p cnf ") == 0, "goal dimacs");

        helix::probe p_lia(c, "is-qflia");
        helix::probe p_bv(c, "is-qfbv");
        helix::probe p_sz(c, "size");
        check(p_lia(g) == 1.0, "probe is-qflia == 1");
        check(p_bv(g) == 0.0, "probe is-qfbv == 0");
        check((p_sz == 2.0)(g) == 1.0, "probe size == 2");
        check((p_sz > 1.0 && !p_bv)(g) == 1.0, "compound probe");
        check((p_sz < 1.0 || p_lia)(g) == 1.0, "compound probe or");
    }

    // solve-eqs + convert_model + goal translate
    {
        helix::goal g(c);
        g.add(x == y + 5);
        g.add(y >= 10);
        helix::tactic t(c, "solve-eqs");
        helix::apply_result r = t(g);
        check(r.size() == 1, "solve-eqs 1 subgoal");
        helix::goal sg = r[0];
        check(sg.depth() == 1, "subgoal depth incremented");
        helix::solver s(c, "QF_LIA");
        for (unsigned i = 0; i < sg.size(); ++i) s.add(sg[i]);
        check(s.check() == helix::sat, "subgoal sat");
        helix::model raw_m = s.get_model();
        helix::model conv_m = sg.convert_model(raw_m);
        check(conv_m.eval(x == y + 5 && y >= 10, true).is_true(), "goal::convert_model restores eliminated x");

        // Translate goal to another context
        helix::context c2;
        helix::goal sg2(c2, sg, helix::goal::translate{});
        check(sg2.size() == sg.size() && sg2.depth() == sg.depth(), "goal translate preserves structure");
    }

    // split-clause + repeat + smt + get_model
    {
        helix::goal g(c);
        g.add((x == 1) || (x == 2));
        g.add(x != 1);
        helix::tactic t = helix::tactic(c, "split-clause") & helix::tactic(c, "smt");
        helix::apply_result r = t(g);
        check(r.size() == 2, "split-clause produces 2 subgoals");
        check(r[0].is_decided_unsat(), "branch 1 unsat");
        check(r[1].is_decided_sat(), "branch 2 sat");
        helix::model m = r[1].get_model();
        check(m.eval(x, true).get_numeral_int() == 2, "decided goal get_model gives x=2");
    }

    // Combinators: cond, when, fail_if, or_else, par_or, par_and_then, try_for, with, repeat
    {
        helix::goal g(c);
        g.add(!(p && q));
        g.add(p);
        helix::tactic nnf(c, "nnf");
        helix::tactic cnf(c, "tseitin-cnf");
        helix::tactic simp(c, "simplify");
        helix::tactic smt(c, "smt");
        helix::probe is_prop(c, "is-propositional");
        helix::params pr(c);
        pr.set("bv_rewriting", true);

        helix::tactic pipe =
            helix::when(is_prop, helix::with(simp, pr) & nnf & cnf) &
            helix::cond(helix::probe(c, "size") > 0.0,
                        (helix::fail_if(helix::probe(c, "size") > 0.0) | helix::try_for(smt, 5000)),
                        helix::tactic(c, "skip"));
        helix::apply_result r = pipe(g);
        check(r.size() == 1 && r[0].is_decided_sat(), "combinator pipeline sat");
        check(r[0].get_model().eval(!q && p, true).is_true(), "combinator pipeline model");

        helix::tactic ts[2] = {helix::tactic(c, "fail"), smt};
        helix::tactic por = helix::par_or(2, ts);
        helix::apply_result rp = por(g);
        check(rp.size() == 1 && rp[0].is_decided_sat(), "par_or fallback succeeds");

        helix::tactic pat = helix::par_and_then(helix::repeat(simp, 3), smt);
        helix::apply_result rpa = pat(g);
        check(rpa.size() == 1 && rpa[0].is_decided_sat(), "par_and_then + repeat succeeds");
    }

    // tactic::mk_solver()
    {
        helix::tactic t = helix::tactic(c, "simplify") & helix::tactic(c, "solve-eqs") & helix::tactic(c, "smt");
        helix::solver s = t.mk_solver();
        s.add(x == y + 7);
        s.add(y == 3);
        check(s.check() == helix::sat, "tactic solver sat");
        check(s.get_model().eval(x, true).get_numeral_int() == 10, "tactic solver model x == 10");
        s.push();
        s.add(x == 99);
        check(s.check() == helix::unsat, "tactic solver push unsat");
        s.pop();
        check(s.check() == helix::sat, "tactic solver pop sat");
    }

    // simplifier & solver(s, simplifier)
    {
        helix::simplifier s1(c, "simplify");
        helix::simplifier s2(c, "solve-eqs");
        helix::params pr(c);
        pr.set("bv_rewriting", true);
        helix::simplifier comp = helix::with(s1, pr) & s2;
        check(!comp.help().empty() && comp.get_param_descrs().size() >= 1, "simplifier help & descrs");

        helix::solver base(c, "QF_LIA");
        helix::solver ss(base, comp);
        ss.add(x == y + 4);
        ss.add(y >= 1);
        helix::expr a1 = (x < 5);
        helix::expr a2 = (y >= 10);
        check(ss.check({a1}) == helix::unsat, "simplifier solver unsat with assumption");
        helix::expr_vector ua = ss.unsat_assumptions();
        check(ua.size() == 1 && helix::eq(ua[0], a1), "simplifier solver unsat_assumptions maps back to original");
        check(ss.check({a2}) == helix::sat, "simplifier solver sat with assumption");
        check(ss.get_model().eval(x == y + 4 && y >= 10, true).is_true(), "simplifier solver model");

        // Adding simplifier to non-empty solver must fail
        c.set_enable_exceptions(false);
        helix::solver nonempty(c, "QF_LIA");
        nonempty.add(x > 0);
        (void)Helix_solver_add_simplifier(c, nonempty, comp);
        check(Helix_get_error_code(c) != HELIX_OK, "add_simplifier rejects solver with assertions");
        Helix_context_reset_error_code(c);
        c.set_enable_exceptions(true);
    }

    // DER & factor & elim-and tactics
    {
        helix::goal g(c);
        helix::expr z = c.int_const("dz");
        g.add(helix::forall(z, helix::implies(z == 5, x == z)));
        helix::apply_result r = helix::tactic(c, "der")(g);
        check(r.size() == 1 && r[0].size() == 1 && !r[0][0].is_quantifier(), "der eliminates quantifier");
        helix::solver s(c, "QF_LIA");
        s.add(r[0][0]);
        s.add(x != 5);
        check(s.check() == helix::unsat, "der result equivalent to x == 5");
    }

    std::cout << "[PASS] test_goals_tactics_probes_simplifiers\n";
}

} // namespace

int main() {
    test_lambdas_and_as_array();
    test_sets_and_power();
    test_recfun_and_qe();
    test_param_descrs_and_misc();
    test_solver_extensions();
    test_goals_tactics_probes_simplifiers();
    std::cout << "All API parity round 7 tests passed!\n";
    return 0;
}

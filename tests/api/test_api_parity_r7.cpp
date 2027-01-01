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

    // Non-finite lambda in quantifier-free logic is rejected cleanly (including
    // with exceptions disabled and before check() clears error state; regression
    // against core_preproc substituting arr == lambda to true).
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

        c.set_enable_exceptions(false);
        helix::solver s2(c, "QF_ALIA");
        helix::expr a2 = c.constant("aq2", c.array_sort(I, I));
        s2.add(a2 == lam1);
        check(Helix_get_error_code(c) != HELIX_OK,
              "non-finite lambda sets error code immediately on add in QF_ALIA");
        Helix_context_reset_error_code(c);
        c.set_enable_exceptions(true);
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

        // Read-over-write-over-lambda reduction regression
        helix::expr qv = c.int_const("sqv");
        helix::expr kv = c.int_const("skv");
        helix::expr vv = c.int_const("svv");
        helix::expr xv = c.int_const("sxv");
        helix::expr lam = helix::lambda(xv, xv + 1);
        helix::expr st_lam = helix::store(lam, kv, vv);
        helix::solver s_row(c, "ALL");
        s_row.add(helix::select(st_lam, qv) != helix::ite(qv == kv, vv, qv + 1));
        check(s_row.check() == helix::unsat, "select(store(lambda, k, v), q) reduces cleanly");

        helix::expr cs = helix::set_del(helix::set_complement(helix::set_add(e, c.int_val(3))),
                                        c.int_val(6));
        helix::solver s_cdel(c, "ALL");
        s_cdel.add(helix::set_member(c.int_val(3), cs) ||
                   helix::set_member(c.int_val(6), cs) ||
                   !helix::set_member(c.int_val(7), cs));
        check(s_cdel.check() == helix::unsat, "set_del(set_complement({3}), 6) decides cleanly");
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

    // Non-terminating recfun in model::eval must bail cleanly without stack overflow
    // (including self-recursive arguments like loop2(loop2(n))).
    {
        helix::func_decl loop1 = c.recfun("loop1", I, I);
        helix::func_decl loop2 = c.recfun("loop2", I, I);
        helix::expr ln = c.int_const("ln");
        helix::expr_vector lva(c);
        lva.push_back(ln);
        c.recdef(loop1, lva, loop1(ln) + 1);
        c.recdef(loop2, lva, loop2(loop2(ln)));
        helix::model m(c);
        m.add_const_interp(ln.decl(), c.int_val(0));
        Helix_ast out = nullptr;
        check(!Helix_model_eval(c, m, loop1(ln), false, &out), "non-term loop1 eval bails cleanly");
        check(!Helix_model_eval(c, m, loop2(ln), false, &out), "non-term loop2 arg-recursion eval bails cleanly");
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
        helix::solver s1 = helix::tactic(c, "qflia").mk_solver();
        s1.add(x == y + 2);
        s1.add(y >= 5);
        check(s1.check() == helix::sat, "tactic solver s1 sat");

        helix::solver s2(c, "QF_LIA");
        s2.import_model_converter(s1);
        s2.add(y == 10);
        check(s2.check() == helix::sat, "s2 sat");
        helix::model m2 = s2.get_model();
        check(m2.eval(y, true).get_numeral_int() == 10, "s2 model y == 10");
    }

    std::cout << "[PASS] test_solver_extensions\n";
}

void test_goals_tactics_probes() {
    helix::context c;
    check(c.num_tactics() >= 15, "num_tactics >= 15");
    check(c.num_probes() >= 20, "num_probes >= 20");
    check(!c.tactic_description(c.tactic_name(0).c_str()).empty(), "tactic_description");
    check(!c.probe_description(c.probe_name(0).c_str()).empty(), "probe_description");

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

    // End-to-end qflia + convert_model + goal translate
    {
        helix::goal g(c);
        g.add(x == y + 5);
        g.add(y >= 10);
        helix::tactic t(c, "qflia");
        helix::apply_result r = t(g);
        check(r.size() == 1 && r[0].is_decided_sat(), "qflia decided sat");
        helix::goal sg = r[0];
        check(sg.depth() == 1, "subgoal depth incremented");
        helix::model conv_m = sg.convert_model(helix::model(c));
        check(conv_m.eval(x == y + 5 && y >= 10, true).is_true(), "goal::convert_model restores model");

        // Translate goal to another context
        helix::context c2;
        helix::goal sg2(c2, sg, helix::goal::translate{});
        check(sg2.size() == sg.size() && sg2.depth() == sg.depth(), "goal translate preserves structure");
    }

    // End-to-end qfbv + smt + get_model
    {
        helix::expr bv = c.bv_const("tbv", 8);
        helix::goal g(c);
        g.add(bv + c.bv_val(5u, 8) == c.bv_val(12u, 8));
        helix::apply_result r = helix::tactic(c, "qfbv")(g);
        check(r.size() == 1 && r[0].is_decided_sat(), "qfbv decided sat");
        check(r[0].get_model().eval(bv, true).get_numeral_uint() == 7u, "qfbv model gives bv=7");
    }

    // Combinators: cond, when, fail_if, or_else, par_or, try_for, with
    {
        helix::goal g(c);
        g.add(!(p && q));
        g.add(p);
        helix::tactic skip_t(c, "skip");
        helix::tactic smt(c, "smt");
        helix::probe is_prop(c, "is-propositional");
        helix::params pr(c);
        pr.set("timeout", 5000u);

        helix::tactic pipe =
            helix::cond(is_prop && helix::probe(c, "size") > 0.0,
                        (helix::fail_if(helix::probe(c, "size") > 0.0) | helix::try_for(helix::with(smt, pr), 5000)),
                        skip_t);
        helix::apply_result r = pipe(g);
        check(r.size() == 1 && r[0].is_decided_sat(), "combinator pipeline sat");
        check(r[0].get_model().eval(!q && p, true).is_true(), "combinator pipeline model");

        helix::tactic ts[2] = {helix::tactic(c, "fail"), smt};
        helix::tactic por = helix::par_or(2, ts);
        helix::apply_result rp = por(g);
        check(rp.size() == 1 && rp[0].is_decided_sat(), "par_or fallback succeeds");

        helix::apply_result rw = helix::when(is_prop, smt)(g);
        check(rw.size() == 1 && rw[0].is_decided_sat(), "when combinator succeeds");
    }

    // tactic::mk_solver() with push/pop/assert_and_track/unsat_core
    {
        helix::tactic t = helix::tactic(c, "qflia");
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

        helix::solver sc = helix::tactic(c, "qflia").mk_solver();
        helix::params cp(c);
        cp.set("unsat_core", true);
        sc.set(cp);
        helix::expr t1 = c.bool_const("st_t1");
        helix::expr t2 = c.bool_const("st_t2");
        helix::expr t3 = c.bool_const("st_t3");
        sc.add(x == y + 4, t1);
        sc.add(y >= 1, t2);
        sc.add(x < 5, t3);
        check(sc.check() == helix::unsat, "tactic solver assert_and_track unsat");
        helix::expr_vector uc = sc.unsat_core();
        check(uc.size() > 0 && uc.size() <= 3, "tactic solver unsat_core non-empty");
    }

    std::cout << "[PASS] test_goals_tactics_probes\n";
}

void test_wave6_regressions() {
    helix::context c;
    c.set_enable_exceptions(false);

    // Truncated indexed term & indexed sort must fail cleanly (no EOF infinite loop)
    const char* bad_inputs[] = {
        "(assert (= (_ bv1 8) (_ bv1 1",
        "(declare-const z (_ BitVec 8",
    };
    for (const char* s : bad_inputs) {
        Helix_context_reset_error_code(c);
        check(Helix_parse_smtlib2_string(c, s) == nullptr && Helix_get_error_code(c) != HELIX_OK,
              "truncated indexed syntax returns error cleanly");
        Helix_context_reset_error_code(c);
    }

    // Strict C API sort validation on core Boolean, arith, BV, and array_ext builders
    helix::expr x = c.int_const("w6_x");
    helix::expr b8 = c.bv_const("w6_b8", 8);
    helix::expr b16 = c.bv_const("w6_b16", 16);
    helix::expr p = c.bool_const("w6_p");
    helix::expr a1 = c.constant("w6_a1", c.array_sort(c.int_sort(), c.int_sort()));
    helix::expr a2 = c.constant("w6_a2", c.array_sort(c.bv_sort(8), c.int_sort()));
    auto expect_sort_err = [&](Helix_ast r, const char* msg) {
        check(r == nullptr && Helix_get_error_code(c) != HELIX_OK, msg);
        Helix_context_reset_error_code(c);
    };
    expect_sort_err(Helix_mk_eq(c, x, b8), "mk_eq rejects Int vs BV");
    expect_sort_err(Helix_mk_iff(c, x, p), "mk_iff rejects non-Bool");
    expect_sort_err(Helix_mk_not(c, x), "mk_not rejects non-Bool");
    expect_sort_err(Helix_mk_implies(c, p, x), "mk_implies rejects non-Bool");
    expect_sort_err(Helix_mk_xor(c, x, p), "mk_xor rejects non-Bool");
    Helix_ast bad_bool[1] = {x};
    expect_sort_err(Helix_mk_and(c, 1, bad_bool), "mk_and rejects non-Bool");
    expect_sort_err(Helix_mk_or(c, 1, bad_bool), "mk_or rejects non-Bool");
    expect_sort_err(Helix_mk_ite(c, x, p, p), "mk_ite rejects non-Bool condition");
    expect_sort_err(Helix_mk_ite(c, p, x, b8), "mk_ite rejects mismatched branches");
    Helix_ast bad_num[1] = {p};
    expect_sort_err(Helix_mk_add(c, 1, bad_num), "mk_add(1) rejects Bool");
    expect_sort_err(Helix_mk_mul(c, 1, bad_num), "mk_mul(1) rejects Bool");
    expect_sort_err(Helix_mk_sub(c, 1, bad_num), "mk_sub(1) rejects Bool");
    expect_sort_err(Helix_mk_bvadd(c, b8, b16), "mk_bvadd rejects BV width mismatch");
    expect_sort_err(Helix_mk_bvult(c, b8, b16), "mk_bvult rejects BV width mismatch");
    expect_sort_err(Helix_mk_bvcomp(c, b8, b16), "mk_bvcomp rejects BV width mismatch");
    expect_sort_err(Helix_mk_bvuaddo(c, b8, b16), "mk_bvuaddo rejects BV width mismatch");
    expect_sort_err(Helix_mk_array_ext(c, a1, a2), "mk_array_ext rejects array sort mismatch");

    // Empty quantifier variable list rejected cleanly per SMT-LIB2.6
    Helix_context_reset_error_code(c);
    check(Helix_parse_smtlib2_string(c, "(assert (forall () true))") == nullptr &&
              Helix_get_error_code(c) != HELIX_OK,
          "empty forall rejected cleanly");
    Helix_context_reset_error_code(c);

    c.set_enable_exceptions(true);

    // RC-mode context teardown with live ast_vector/ast_map/model/func_interp must never UAF
    for (int iter = 0; iter < 32; ++iter) {
        Helix_context rc = Helix_mk_context_rc(nullptr);
        Helix_set_error_handler(rc, nullptr);
        Helix_sort I = Helix_mk_int_sort(rc);
        Helix_ast_vector pv = Helix_parse_smtlib2_string(rc, "(declare-const u Int)(assert (= u 7))");
        check(pv != nullptr && Helix_ast_vector_size(rc, pv) == 1, "RC live parse vector");
        Helix_ast_map mp = Helix_mk_ast_map(rc);
        Helix_ast k = Helix_mk_const(rc, Helix_mk_string_symbol(rc, "mk"), I);
        Helix_ast v = Helix_mk_int(rc, 9, I);
        Helix_ast_map_insert(rc, mp, k, v);
        Helix_model m = Helix_mk_model(rc);
        Helix_func_decl uf = Helix_mk_func_decl(rc, Helix_mk_string_symbol(rc, "uf"), 1, &I, I);
        Helix_func_interp fi = Helix_model_add_func_interp(rc, m, uf, v);
        Helix_ast_vector ev = Helix_mk_ast_vector(rc);
        Helix_ast_vector_push(rc, ev, Helix_mk_int(rc, 1, I));
        Helix_func_interp_add_entry(rc, fi, ev, v);
        // Intentionally do NOT dec_ref pv/mp/m/fi/ev before Helix_del_context
        Helix_del_context(rc);
    }

    // Tracked literals passed to solver::interpolants() must resolve via named_assertions_
    // for both sequence ({0,0,0}) and tree ({0,1,2}) Craig interpolation.
    {
        helix::expr a = c.int_const("ia"), b = c.int_const("ib"), d = c.int_const("id");
        helix::expr p0 = (a >= 3) && (b >= a);
        helix::expr p1 = (b <= d - 2);
        helix::expr p2 = (d <= 4);
        helix::solver si(c, "QF_LIA");
        helix::params pr(c);
        pr.set("proof", true);
        pr.set("produce-interpolants", true);
        si.set(pr);
        helix::expr t0 = c.bool_const("itp_t0"), t1 = c.bool_const("itp_t1"), t2 = c.bool_const("itp_t2");
        si.add(p0, t0);
        si.add(p1, t1);
        si.add(p2, t2);
        check(si.check() == helix::unsat, "tracked interpolants unsat");
        helix::expr_vector parts(c);
        parts.push_back(t0);
        parts.push_back(t1);
        parts.push_back(t2);
        helix::expr_vector seq = si.interpolants(parts, {0, 0, 0});
        check(seq.size() == 2, "tracked seq interpolants size 2");
        auto check_unsat = [&](const std::initializer_list<helix::expr>& fs, const char* msg) {
            helix::solver sc(c, "QF_LIA");
            for (const auto& f : fs) sc.add(f);
            check(sc.check() == helix::unsat, msg);
        };
        check_unsat({p0, !seq[0]}, "tracked seq: p0 => I0");
        check_unsat({seq[0], p1, !seq[1]}, "tracked seq: I0 & p1 => I1");
        check_unsat({seq[1], p2}, "tracked seq: I1 & p2 => false");

        helix::expr_vector tr = si.interpolants(parts, {0, 1, 2});
        check(tr.size() == 2, "tracked tree interpolants size 2");
        check_unsat({p0, !tr[0]}, "tracked tree: p0 => I0");
        check_unsat({p1, !tr[1]}, "tracked tree: p1 => I1");
        check_unsat({tr[0], tr[1], p2}, "tracked tree: I0 & I1 & p2 => false");
    }

    // Wave 7: Cross-context rejection & extended sort/arity/indexed contracts
    {
        helix::context c1, c2;
        c1.set_enable_exceptions(false);
        helix::sort I1 = c1.int_sort(), B1 = c1.bool_sort(), BV8 = c1.bv_sort(8);
        helix::sort A1 = c1.array_sort(I1, I1), SI1 = c1.set_sort(I1);
        helix::expr x1 = c1.int_const("xc1"), p1 = c1.bool_const("xp1");
        helix::expr b8 = c1.bv_const("xb8", 8), a1 = c1.constant("xa1", A1), s1 = c1.constant("xs1", SI1);
        helix::func_decl f1 = c1.function("xf1", I1, B1, I1);
        helix::expr x2 = c2.int_const("xc2");
        helix::sort I2 = c2.int_sort();
        auto bad = [&](bool failed, const char* msg) {
            check(failed && Helix_get_error_code(c1) != HELIX_OK, msg);
            Helix_context_reset_error_code(c1);
        };
        bad(Helix_mk_eq(c1, x1, x2) == nullptr, "xctx mk_eq rejected");
        bad(Helix_mk_const(c1, c1.str_symbol("bad"), I2) == nullptr, "xctx mk_const sort rejected");
        Helix_solver sv = Helix_mk_solver(c1);
        Helix_solver_assert(c1, sv, c2.bool_const("xp2"));
        bad(true, "xctx solver_assert rejected");
        bad(Helix_simplify(c1, x2) == nullptr, "xctx simplify rejected");
        bad(Helix_mk_repeat(c1, 0, b8) == nullptr, "repeat(0) rejected");
        bad(Helix_mk_int2bv(c1, 0, x1) == nullptr, "int2bv(0) rejected");
        bad(Helix_mk_select(c1, a1, b8) == nullptr, "select wrong idx sort rejected");
        bad(Helix_mk_store(c1, a1, x1, p1) == nullptr, "store wrong val sort rejected");
        bad(Helix_mk_set_add(c1, s1, p1) == nullptr, "set_add wrong elem sort rejected");
        bad(Helix_mk_set_del(c1, s1, c1.real_const("xr1")) == nullptr, "set_del Real elem on Int set rejected");
        bad(Helix_mk_set_member(c1, c1.real_const("xr2"), s1) == nullptr, "set_member Real elem on Int set rejected");
        bad(Helix_mk_mod(c1, b8, b8) == nullptr, "mod on BV rejected");
        bad(Helix_mk_div(c1, b8, b8) == nullptr, "div on BV rejected");
        bad(Helix_mk_abs(c1, p1) == nullptr, "abs on Bool rejected");
        bad(Helix_mk_int2real(c1, p1) == nullptr, "int2real on Bool rejected");
        bad(Helix_mk_is_int(c1, b8) == nullptr, "is_int on BV rejected");
        Helix_ast one_arg[1] = {x1};
        bad(Helix_mk_app(c1, f1, 1, one_arg) == nullptr, "mk_app wrong arity rejected");
        Helix_ast bad_args[2] = {x1, x1};
        bad(Helix_mk_app(c1, f1, 2, bad_args) == nullptr, "mk_app wrong arg sort rejected");
        Helix_ast sub_f[1] = {x1}, sub_t[1] = {p1};
        bad(Helix_substitute(c1, x1, 1, sub_f, sub_t) == nullptr, "substitute sort mismatch rejected");
        c1.set_enable_exceptions(true);
        (void)x2;
    }

    // Shared DAG term in Clausifier::lift_term_ites_and_aux must not blow up exponentially (O(2^N))
    {
        helix::sort I = c.int_sort();
        helix::func_decl f2 = c.function("dag_f", I, I, I);
        helix::expr t = c.int_const("dag_x0");
        for (int k = 0; k < 40; ++k) {
            t = f2(t, t);
        }
        helix::solver s(c, "QF_UFLIA");
        s.add(t >= 0);
        check(s.check() == helix::sat, "depth-40 shared DAG term solves immediately");
    }
    std::cout << "[PASS] test_wave6_regressions\n";
}

void test_campaign_regressions() {
    // 1. Incremental QF_LRA model_delta_ invalidation across push/check
    {
        helix::context c;
        helix::expr r0 = c.real_const("r0"), r1 = c.real_const("r1"), r2 = c.real_const("r2");
        helix::solver s(c, "QF_LRA");
        s.add(r0 >= 0);
        s.add(r1 <= 1);
        s.add(r2 >= -1);
        check(s.check() == helix::sat, "inc QF_LRA base sat");
        (void)s.get_model();
        s.push();
        helix::expr c_new = (c.real_val(-1) <= 4 * r0 - 2 * r1 - r2);
        s.add(c_new);
        check(s.check() == helix::sat, "inc QF_LRA pushed sat");
        check(s.get_model().eval(c_new, true).is_true(), "inc QF_LRA model satisfies pushed bound");
        s.pop();
    }

    // 2. Mutually recursive datatype without nullary constructors must not stack-overflow in default value
    {
        helix::context c;
        helix::solver s(c);
        s.from_string(
            "(set-logic ALL)\n"
            "(declare-datatypes ((A 0) (B 0)) (((mkA (b B))) ((mkB (a A)))))\n"
            "(declare-const x A)\n"
            "(assert (= x x))\n");
        check(s.check() == helix::sat, "mutually recursive DT sat");
        helix::model m = s.get_model();
        check(!m.to_string().empty(), "mutually recursive DT model formatted");
    }

    // 3. Uninterpreted symbol sharing a built-in operator name (e.g., `mod` in QF_UF)
    {
        helix::context c;
        helix::solver s(c);
        s.from_string(
            "(set-logic QF_UF)\n"
            "(declare-fun mod () Bool)\n"
            "(assert mod)\n");
        check(s.check() == helix::sat, "QF_UF user symbol named mod sat");
        helix::model m = s.get_model();
        helix::expr_vector as = s.assertions();
        check(as.size() == 1 && m.eval(as[0], true).is_true(), "QF_UF mod evaluates to true");
    }

    // 4. solver::from_string with (set-logic QF_LRA) and integer numerals
    {
        helix::context c;
        helix::solver s(c);
        s.from_string("(set-logic QF_LRA)\n(assert (> (- 1 2) 0))\n");
        check(s.check() == helix::unsat, "from_string QF_LRA integer numerals unsat");
    }

    // 5. enable_concurrent_dec_ref deferred release safety
    {
        helix::context c;
        c.enable_concurrent_dec_ref();
        for (int i = 0; i < 100; ++i) {
            helix::expr x = c.int_const(("cd_x_" + std::to_string(i)).c_str());
            helix::expr e = (x + i == i * 2);
            helix::solver s(c);
            s.add(e);
            check(s.check() == helix::sat, "concurrent_dec_ref solver sat");
        }
    }

    // 6. unsat_core() after check(assumptions) must include failed assumptions (Z3 parity)
    {
        helix::context c;
        helix::expr x = c.int_const("uc_x");
        helix::solver s(c, "QF_LIA");
        s.add(x > 5);
        helix::expr bad_a = (x < 0);
        helix::expr_vector as(c);
        as.push_back(bad_a);
        check(s.check(as) == helix::unsat, "assump check unsat");
        helix::expr_vector uc = s.unsat_core();
        check(uc.size() == 1 && helix::eq(uc[0], bad_a), "unsat_core returns failed assumption without produce_unsat_cores");

        // Combined assert_and_track + check(assumptions)
        helix::solver s2(c, "QF_LIA");
        helix::expr p = c.bool_const("uc_p");
        s2.add(x > 5, p);
        check(s2.check(as) == helix::unsat, "tracked + assump check unsat");
        helix::expr_vector uc2 = s2.unsat_core();
        bool saw_p = false, saw_a = false;
        for (unsigned i = 0; i < uc2.size(); ++i) {
            if (helix::eq(uc2[i], p)) saw_p = true;
            if (helix::eq(uc2[i], bad_a)) saw_a = true;
        }
        check(saw_p && saw_a, "unsat_core merges tracked assertion and failed assumption");
    }

    // 7. Wide & odd-width BitVecs (1, 5, 65, 128, 256 bits) + bvsmod
    {
        helix::context c;
        for (unsigned w : {1u, 5u, 65u, 128u, 256u}) {
            helix::expr a = c.bv_const(("wb_a_" + std::to_string(w)).c_str(), w);
            helix::expr b = c.bv_const(("wb_b_" + std::to_string(w)).c_str(), w);
            helix::solver s(c, "QF_BV");
            s.add(a == c.bv_val(w == 1 ? "1" : "12345", w));
            s.add(b == c.bv_val("1", w));
            s.add(((a + b) - b) == a);
            s.add(helix::rotate_left(helix::rotate_right(a, 3), 3) == a);
            check(s.check() == helix::sat, "wide BV sat");
        }
    }

    // 8. Depth-50 shared DAG BV & LIA model evaluation must stay O(N), not O(2^N)
    {
        helix::context c;
        helix::expr a = c.bv_const("dag_bv_a", 32);
        helix::solver s(c, "QF_BV");
        helix::expr cur = a;
        for (int i = 0; i < 50; ++i) {
            helix::expr nxt = c.bv_const(("dag_bv_" + std::to_string(i)).c_str(), 32);
            s.add(nxt == cur + cur);
            cur = nxt;
        }
        s.add(a == c.bv_val(1u, 32));
        check(s.check() == helix::sat, "depth-50 BV DAG sat");
        helix::model m = s.get_model();
        check(m.eval(cur, true).get_numeral_uint64() == 0, "depth-50 BV DAG model eval == 0");

        helix::expr x = c.int_const("dag_int_x");
        helix::expr t = x;
        for (int i = 0; i < 40; ++i) t = t + t;
        helix::solver s2(c, "QF_LIA");
        s2.add(x == 1);
        check(s2.check() == helix::sat, "depth-40 LIA DAG sat");
        check(s2.get_model().eval(t, true).get_numeral_int64() == (int64_t{1} << 40),
              "depth-40 LIA DAG model eval == 2^40");
    }

    // 9. Capture-avoiding substitute on ForAll & Lambda (including to_smt2 -> from_string roundtrip)
    {
        helix::context c, c2;
        helix::expr x = c.int_const("x");
        helix::expr y = c.int_const("y");
        helix::expr qf = helix::forall(x, helix::implies(x == 0, y == 5));
        helix::expr_vector from(c), to(c);
        from.push_back(y);
        to.push_back(x);
        helix::expr qsub = qf.substitute(from, to);
        check(qsub.to_string().find("x!0") != std::string::npos, "ForAll binder alpha-renamed to avoid capture");
        helix::solver s(c);
        s.add(qsub);
        s.add(x == 5);
        helix::solver s2(c2);
        s2.from_string(s.to_smt2().c_str());
        check(s2.check() != helix::unsat, "capture-avoiding ForAll roundtrip must not flip to unsat");

        helix::expr lam = helix::lambda(x, x + y);
        helix::expr lsub = lam.substitute(from, to);
        check(lsub.to_string().find("x!0") != std::string::npos, "Lambda binder alpha-renamed to avoid capture");
        helix::solver sl(c);
        sl.add(x == 10);
        sl.add(helix::select(lsub, c.int_val(3)) == 13);
        check(sl.check() == helix::sat, "capture-avoiding Lambda sat");
        helix::solver sl2(c2);
        sl2.from_string(sl.to_smt2().c_str());
        check(sl2.check() == helix::sat, "capture-avoiding Lambda roundtrip sat");
    }

    // 10. Bug #11: Goal.convert_model merges base_model with passed model (and supports 0-arg overload)
    {
        helix::context c;
        helix::expr x = c.int_const("cm_x"), y = c.int_const("cm_y"), z = c.int_const("cm_z");
        helix::goal g(c);
        g.add(y == x + 5);
        g.add(x >= 3);
        g.add(x <= 6);
        helix::tactic t = helix::tactic(c, "qflia");
        helix::apply_result ar = t(g);
        check(ar.size() == 1 && ar[0].size() == 0 && !ar[0].inconsistent(), "qflia decided sat");
        helix::model m_empty_pass = ar[0].convert_model(helix::model(c));
        helix::model m_null_pass = ar[0].convert_model();
        check(m_empty_pass.eval(y == x + 5 && x >= 3 && x <= 6, true).is_true(),
              "convert_model(Model(c)) preserves base_model");
        check(m_null_pass.eval(y == x + 5 && x >= 3 && x <= 6, true).is_true(),
              "convert_model() preserves base_model");
        // Merge extra symbol z from passed model while base_model wins on overlap
        helix::solver s_extra(c);
        s_extra.add(z == 99);
        s_extra.add(x == 1234);
        check(s_extra.check() == helix::sat, "extra solver sat");
        helix::model m_merged = ar[0].convert_model(s_extra.get_model());
        check(m_merged.eval(y == x + 5 && x >= 3 && x <= 6, true).is_true(), "merged base_model wins on x,y");
        check(m_merged.eval(z, true).get_numeral_int64() == 99, "merged keeps extra z");
    }

    // 11. Bug #12: Tactic.solver() proof extraction
    {
        helix::context c;
        helix::expr x = c.int_const("pf_x"), y = c.int_const("pf_y");
        helix::solver ts = helix::tactic(c, "qflia").mk_solver();
        helix::params p(c);
        p.set("produce_proofs", true);
        ts.set(p);
        ts.add(y == x + 1);
        ts.add(x > 5);
        ts.add(y < 6);
        check(ts.check() == helix::unsat, "tactic solver unsat");
        helix::expr pf = ts.proof();
        check(static_cast<bool>(pf) && !pf.to_string().empty(), "tactic solver proof() non-empty");
        check(!ts.proof_string().empty(), "tactic solver proof_string() non-empty");
    }

    // 12. Bug #13: Model.eval on quantified formulas preserves quantifier (Z3 parity, never false)
    {
        helix::context c;
        helix::expr x = c.int_const("qe_x"), y = c.int_const("qe_y");
        helix::expr q1 = helix::exists(x, x == y + 1);
        helix::expr q2 = helix::forall(x, x == x);
        helix::solver s(c);
        s.add(y == 4);
        s.add(q1);
        s.add(q2);
        check(s.check() == helix::sat, "quantified model eval sat");
        helix::model m = s.get_model();
        helix::expr ev1 = m.eval(q1, true);
        check(!ev1.is_false() && ev1.to_string().find("5") != std::string::npos,
              "eval(Exists(x, x == y + 1), true) substitutes y->4 and is not false");
        check(m.eval(q2, true).is_true(), "eval(ForAll(x, x == x), true) simplifies to true");
        check(!m.eval(q1 || c.bool_val(false), true).is_false(), "eval(Or(Exists(...), false)) is not false");
        check(m.eval(q1 && c.bool_val(false), true).is_false(), "eval(And(Exists(...), false)) is false");
    }

    // 13. Bug #14: BvRewriter numeric constant value equality (RationalVal(0) vs Numeral(0))
    {
        helix::context c;
        helix::expr x3 = c.int_const("se_x3");
        helix::expr eq_zero = (3 * x3 + (-1) * (3 * x3) == 0);
        check(eq_zero.simplify().is_true(), "simplify(3*x3 + -1*(3*x3) == 0) must be true");
        helix::expr_vector dargs(c);
        dargs.push_back(3 * x3 + (-1) * (3 * x3));
        dargs.push_back(c.int_val(0));
        dargs.push_back(c.int_val(1));
        check(helix::distinct(dargs).simplify().is_false(), "simplify(distinct(3*x3-3*x3, 0, 1)) must be false");
    }

    // 14. Bugs #15-#20: shadowed built-in operator names & QF_BV live BV2Int/SBV2Int/Int2BV eval
    {
        helix::context c;
        // Shadowed BV name `bvadd` + `bvand` must not SIGSEGV in BvTheory::encode_bv/eval_term_rec
        helix::expr b_add = c.bv_const("bvadd", 8);
        helix::expr b_and = c.bv_const("bvand", 8);
        helix::solver sbv(c, "QF_BV");
        sbv.add(b_add + b_and == c.bv_val(42u, 8));
        check(sbv.check() == helix::sat, "QF_BV shadowed bvadd/bvand sat");
        helix::model mbv = sbv.get_model();
        check(mbv.eval(b_add + b_and == c.bv_val(42u, 8), true).is_true(), "QF_BV shadowed model eval true");

        // Live QF_BV model eval of bv2int (unsigned & signed) and int2bv matches snapshot
        helix::expr ba = c.bv_const("ba_conv", 8);
        helix::solver sbv2(c, "QF_BV");
        sbv2.add(ba == c.bv_val(236u, 8));
        check(sbv2.check() == helix::sat, "QF_BV conv sat");
        helix::model m2 = sbv2.get_model();
        check(m2.eval(helix::bv2int(ba, false), true).get_numeral_int64() == 236, "QF_BV live ubv2int == 236");
        check(m2.eval(helix::bv2int(ba, true), true).get_numeral_int64() == -20, "QF_BV live sbv2int == -20");
        check(m2.eval(helix::int2bv(8, c.int_val(5)), true).get_numeral_uint() == 5u, "QF_BV live int2bv == 5");

        // Shadowed Bool/Int names `and`, `or`, `xor`, `ite`, `select` in simplify, Clausifier, and roundtrip
        helix::expr p_and = c.bool_const("and");
        helix::expr p_xor = c.bool_const("xor");
        helix::expr i_ite = c.int_const("ite");
        helix::expr i_sel = c.int_const("select");
        check(!p_and.simplify().is_true() && !p_and.simplify().is_false(), "simplify(and) must not fold");
        helix::solver suf(c, "QF_UF");
        suf.add(p_and && !p_xor);
        check(suf.check() == helix::sat, "QF_UF shadowed and/xor sat");
        helix::context c_rt;
        helix::solver suf_rt(c_rt);
        suf_rt.from_string(suf.to_smt2().c_str());
        check(suf_rt.check() == helix::sat, "QF_UF shadowed and/xor roundtrip sat");

        helix::solver slia(c, "QF_LIA");
        slia.add(i_ite + i_sel == 10 && i_ite > 3);
        check(slia.check() == helix::sat, "QF_LIA shadowed ite/select sat");
        check(slia.get_model().eval(i_ite + i_sel == 10, true).is_true(), "QF_LIA shadowed model eval true");
    }

    // 15. Bug #21: Extensional array equality in live and translated snapshot models
    //     (unsorted QF_ABV store chains + finite-domain Bool-indexed arrays)
    {
        helix::context c, c2;
        helix::solver s(c);
        s.from_string(
            "(set-logic QF_ABV)\n"
            "(declare-fun v0 () Bool)(declare-fun v1 () Bool)(declare-fun v3 () Bool)\n"
            "(declare-fun v4 () Bool)(declare-fun v5 () Bool)(declare-fun v6 () Bool)\n"
            "(declare-fun v7 () Bool)(declare-fun v8 () Bool)(declare-fun v9 () Bool)\n"
            "(declare-fun bv_31-0 () (_ BitVec 31))\n"
            "(declare-fun arr () (Array (_ BitVec 31) Bool))\n"
            "(assert (= (= (store (store arr bv_31-0 v3) bv_31-0 v4) (store arr bv_31-0 v3) arr) v6 v4 v0\n"
            "           (xor v4 v3 false v5 (= (store arr bv_31-0 v3) arr))))\n"
            "(assert (or v8 v7))(assert (or v1 v8))(assert (or v1 v9 v8))(assert (or v5 v1))(assert v7)\n");
        check(s.check() == helix::sat, "Bug #21 QF_ABV sat");
        helix::model m = s.get_model();
        helix::model m2(c2, Helix_model_translate(c, m, c2));
        for (unsigned i = 0; i < s.assertions().size(); ++i) {
            helix::expr a = s.assertions()[i];
            check(m.eval(a, true).is_true(), "Bug #21 live eval true");
            check(m2.eval(helix::expr(c2, Helix_translate(c, a, c2)), true).is_true(), "Bug #21 snap eval true");
        }
        // Finite-domain Bool-indexed array: Store(Store(K(False), True, True), False, True) == K(True)
        helix::expr kf = helix::const_array(c.bool_sort(), c.bool_val(false));
        helix::expr kt = helix::const_array(c.bool_sort(), c.bool_val(true));
        helix::expr filled = helix::store(helix::store(kf, c.bool_val(true), c.bool_val(true)),
                                          c.bool_val(false), c.bool_val(true));
        helix::expr eq_b = (filled == kt);
        check(m.eval(eq_b, true).is_true(), "Bug #21 live Bool-array extensional eq");
        check(m2.eval(helix::expr(c2, Helix_translate(c, eq_b, c2)), true).is_true(),
              "Bug #21 snap Bool-array extensional eq");
    }

    // 16. Bug #22: Recursive function definitions propagate across cross-context translate
    {
        helix::context c1, c2;
        helix::sort is = c1.int_sort();
        helix::expr n = c1.int_const("rc_n");
        helix::expr_vector args(c1);
        args.push_back(n);
        helix::func_decl f = c1.recfun("rc_dbl", is, is);
        c1.recdef(f, args, n + n);
        helix::solver s(c1);
        helix::expr v = c1.int_const("rc_v");
        s.add(v == 7);
        check(s.check() == helix::sat, "Bug #22 recfun sat");
        helix::model m1 = s.get_model();
        helix::model m2(c2, Helix_model_translate(c1, m1, c2));
        helix::expr q = (f(v) == 14);
        check(m1.eval(q, true).is_true(), "Bug #22 live recfun eval true");
        check(m2.eval(helix::expr(c2, Helix_translate(c1, q, c2)), true).is_true(),
              "Bug #22 translated snapshot recfun eval true");
    }

    // 17. Bugs #23 & #25: from_string ignores (check-sat)/(get-model)/(exit) (Z3 parity)
    //     and eval_snapshot handles deeply nested (>250-level) non-recursive DAGs cleanly
    {
        helix::context c, c2;
        helix::solver s(c);
        s.from_string(
            "(set-logic QF_LIA)\n"
            "(declare-const bx Int)\n"
            "(assert (= bx 11))\n"
            "(check-sat)\n"
            "(get-model)\n"
            "(exit)\n");
        check(s.assertions().size() == 1, "Bug #23 from_string loads assertion without failing on check-sat/exit");
        check(s.check() == helix::sat, "Bug #23 check sat after from_string");
        check(s.get_model().eval(c.int_const("bx"), true).get_numeral_int64() == 11, "Bug #23 model value == 11");

        // Deep (>250-level) nested conjunction evaluated on translated snapshot model
        helix::expr x = c.int_const("deep_x");
        helix::expr cur = (x == 1);
        for (int i = 0; i < 320; ++i) {
            cur = cur && (x >= -i);
        }
        helix::solver sd(c, "QF_LIA");
        sd.add(x == 1);
        check(sd.check() == helix::sat, "Bug #25 deep DAG sat");
        helix::model m = sd.get_model();
        helix::model m2(c2, Helix_model_translate(c, m, c2));
        check(m2.eval(helix::expr(c2, Helix_translate(c, cur, c2)), true).is_true(),
              "Bug #25 eval_snapshot handles depth-320 DAG");
    }

    // 18. Bugs #26, #27, #28: BV-DT mismatched selector, BV-DT constructor model, define-fun mod-by-0
    {
        // Bug #26: BV-sorted datatype selector on mismatched constructor must not SIGSEGV
        helix::context c26;
        helix::solver s26(c26);
        s26.from_string(
            "(set-logic ALL)\n"
            "(declare-datatypes ((D 0)) (((c1 (s1 (_ BitVec 8))) (c2 (s2 Int)))))\n"
            "(declare-const x D)\n"
            "(assert (= x (c2 3)))\n"
            "(assert (= (s1 (c2 3)) (_ bv5 8)))\n");
        check(s26.check() == helix::sat, "Bug #26 mismatched BV-DT selector sat without crash");

        // Bug #27: QF_UFBVDT 256-bit BV constructor preserved in live & snapshot models
        helix::context c27, c27_2;
        helix::solver s27(c27);
        s27.from_string(
            "(set-logic QF_UFBVDT)\n"
            "(declare-datatypes ((D 0)) (((mk (val (_ BitVec 256))) (emp))))\n"
            "(declare-fun f (D) (_ BitVec 256))\n"
            "(declare-const a (_ BitVec 256))\n"
            "(assert (= (f (mk (_ bv3337024914 256))) (_ bv3337024914 256)))\n"
            "(assert (= (val (mk a)) (_ bv42 256)))\n");
        check(s27.check() == helix::sat, "Bug #27 QF_UFBVDT sat");
        helix::model m27 = s27.get_model();
        helix::model m27_2(c27_2, Helix_model_translate(c27, m27, c27_2));
        for (unsigned i = 0; i < s27.assertions().size(); ++i) {
            helix::expr a = s27.assertions()[i];
            check(m27.eval(a, true).is_true(), "Bug #27 live eval true");
            check(m27_2.eval(helix::expr(c27_2, Helix_translate(c27, a, c27_2)), true).is_true(),
                  "Bug #27 snap eval true");
        }

        // Bug #28: define-fun with mod-by-zero keeps live & translated snapshot model consistent
        helix::context c28, c28_2;
        helix::solver s28(c28);
        s28.from_string(
            "(set-logic QF_UFNIA)\n"
            "(declare-fun g (Int) Int)\n"
            "(define-fun h ((x Int) (y Int)) Int (mod x (g y)))\n"
            "(declare-const u Int)\n"
            "(assert (= (g 0) 0))\n"
            "(assert (= (h u 0) 7))\n"
            "(assert (= u 10))\n");
        check(s28.check() == helix::sat, "Bug #28 QF_UFNIA mod-by-zero sat");
        helix::model m28 = s28.get_model();
        helix::model m28_2(c28_2, Helix_model_translate(c28, m28, c28_2));
        for (unsigned i = 0; i < s28.assertions().size(); ++i) {
            helix::expr a = s28.assertions()[i];
            check(m28.eval(a, true).is_true(), "Bug #28 live eval true");
            check(m28_2.eval(helix::expr(c28_2, Helix_translate(c28, a, c28_2)), true).is_true(),
                  "Bug #28 snap eval true");
        }
    }

    // 19. Bug #29: Nested quantifier trigger chain with many CC merges must not blow up quadratically
    {
        helix::context c;
        helix::sort U = c.uninterpreted_sort("U_b29");
        helix::func_decl f = c.function("f29", U, U);
        helix::func_decl g = c.function("g29", U, U);
        helix::expr x = c.constant("x29", U);
        helix::solver s(c, "UF");
        helix::params p(c);
        p.set("timeout", 2000u);
        s.set(p);
        s.add(helix::forall(x, f(g(x)) == g(x)));
        std::vector<helix::expr> cs;
        for (int i = 0; i < 40; ++i) {
            cs.push_back(c.constant(("c29_" + std::to_string(i)).c_str(), U));
        }
        s.push();
        for (int i = 0; i < 39; ++i) {
            s.add(g(cs[i]) == g(cs[i + 1]));
            s.add(f(g(cs[i])) == f(g(cs[i + 1])));
        }
        s.add(f(g(cs[0])) != g(cs[39]));
        check(s.check() == helix::unsat, "Bug #29 nested trigger chain unsat quickly");
        s.pop();
        s.add(f(g(cs[0])) == g(cs[0]));
        check(s.check() != helix::unsat, "Bug #29 after pop remains non-unsat");
    }

    std::cout << "[PASS] test_campaign_regressions\n";
}

void test_optimize_cpp_api() {
    helix::context c;
    helix::expr x = c.int_const("x");
    helix::expr y = c.int_const("y");
    helix::optimize opt(c);
    opt.add(x >= 0 && y >= 0 && x + y <= 5);
    auto hx = opt.maximize(x);
    auto hy = opt.maximize(y);
    helix::params p(c);
    p.set("priority", "box");
    opt.set(p);
    check(opt.check() == helix::sat, "cpp opt box SAT");
    check(opt.upper(hx).get_numeral_int() == 5, "cpp opt box x == 5");
    check(opt.upper(hy).get_numeral_int() == 5, "cpp opt box y == 5");
    check(opt.lower_values(hx).size() == 3, "cpp opt lower_values size 3");
    check(opt.upper_values(hy).size() == 3, "cpp opt upper_values size 3");
    check(opt.assertions().size() == 1, "cpp opt assertions size 1");
    check(opt.objectives().size() == 2, "cpp opt objectives size 2");
    check(opt.statistics().size() >= 2, "cpp opt statistics size >= 2");
    check(opt.get_param_descrs().size() >= 4, "cpp opt param_descrs size >= 4");
    check(!opt.to_string().empty(), "cpp opt to_string non-empty");

    helix::context c2;
    helix::optimize opt2 = opt.translate(c2);
    check(opt2.check() == helix::sat, "cpp opt translate SAT");
    check(opt2.upper(hx).get_numeral_int() == 5, "cpp opt translate x == 5");
    check(opt2.upper(hy).get_numeral_int() == 5, "cpp opt translate y == 5");

    helix::optimize opt_s(c);
    helix::expr a = c.bool_const("a"), b = c.bool_const("b");
    opt_s.add(!(a && b));
    auto hs = opt_s.add_soft(a, "3", "g");
    opt_s.add_soft(b, "5", "g");
    check(opt_s.check() == helix::sat, "cpp opt soft SAT");
    check(opt_s.upper(hs).get_numeral_int() == 3, "cpp opt soft cost 3");

    std::cout << "[PASS] test_optimize_cpp_api\n";
}

void test_pb_mus_and_on_clause_cpp_api() {
    helix::context c;
    helix::expr a = c.bool_const("a"), b = c.bool_const("b"), d = c.bool_const("d");
    helix::expr_vector vs(c);
    vs.push_back(a); vs.push_back(b); vs.push_back(d);

    helix::solver s(c);
    s.add(helix::atmost(vs, 2));
    s.add(helix::atleast(vs, 2));
    s.add(helix::pbeq(vs, {1, 2, 3}, 4));
    s.add(helix::pble(vs, {1, -1, 1}, 2));
    s.add(helix::pbge(vs, {0, 1, 2}, 2));
    check(s.check() == helix::sat, "cpp pb SAT");
    helix::model m = s.get_model();
    int cnt = (m.eval(a, true).is_true() ? 1 : 0) + (m.eval(b, true).is_true() ? 1 : 0) +
              (m.eval(d, true).is_true() ? 1 : 0);
    int sc = (m.eval(a, true).is_true() ? 1 : 0) + (m.eval(b, true).is_true() ? 2 : 0) +
             (m.eval(d, true).is_true() ? 3 : 0);
    check(cnt == 2 && sc == 4, "cpp pb model satisfies cardinality and pbeq");

    // MUS minimization via core.minimize
    helix::solver sm(c);
    helix::params p(c);
    p.set("unsat_core", true);
    p.set("core.minimize", true);
    sm.set(p);
    helix::expr p1 = c.bool_const("p1"), p2 = c.bool_const("p2"), p3 = c.bool_const("p3");
    helix::expr x = c.int_const("x");
    sm.add(x >= 10, p1);
    sm.add(x <= 5, p2);
    sm.add(x >= 0, p3);
    check(sm.check() == helix::unsat, "cpp mus UNSAT");
    helix::expr_vector core = sm.unsat_core();
    check(core.size() == 2, "cpp mus core size == 2");

    // on_clause callback on PHP(4,3)
    struct CbState {
        unsigned calls = 0;
        bool saw_lits = false;
    } st;
    auto cb = [](void* uctx, Helix_ast, unsigned, unsigned const*, Helix_ast_vector lits) {
        auto* cs = static_cast<CbState*>(uctx);
        ++cs->calls;
        if (lits) cs->saw_lits = true;
    };
    helix::solver scb(c, "QF_UF");
    scb.register_on_clause(&st, cb);
    std::vector<helix::expr> php;
    for (int i = 0; i < 4; ++i) {
        helix::expr_vector row(c);
        for (int j = 0; j < 3; ++j) {
            helix::expr v = c.bool_const(("p_" + std::to_string(i) + "_" + std::to_string(j)).c_str());
            php.push_back(v);
            row.push_back(v);
        }
        scb.add(helix::mk_or(row));
    }
    for (int j = 0; j < 3; ++j) {
        helix::expr_vector col(c);
        for (int i = 0; i < 4; ++i) col.push_back(php[static_cast<size_t>(i * 3 + j)]);
        scb.add(helix::atmost(col, 1));
    }
    check(scb.check() == helix::unsat, "cpp php(4,3) UNSAT");
    check(st.calls > 0 && st.saw_lits, "cpp on_clause fired");
    unsigned prev = st.calls;
    scb.register_on_clause(nullptr, nullptr);
    check(scb.check() == helix::unsat, "cpp php(4,3) recheck UNSAT");
    check(st.calls == prev, "cpp on_clause cleared");

    std::cout << "[PASS] test_pb_mus_and_on_clause_cpp_api\n";
}

void test_prefer_lookahead_cube_and_on_binding() {
    helix::context c;

    // 1. C++ API prefer() + reset_preferences() + DiffLogic set_initial_value()
    {
        helix::solver s(c, "QF_LIA");
        helix::expr x = c.int_const("px");
        s.add(x == 1 || x == 2 || x == 3);
        s.prefer(x == 3);
        check(s.check() == helix::sat, "prefer sat");
        check(s.get_model().eval(x, true).get_numeral_int() == 3, "prefer chose x == 3");
        s.reset_preferences();
        s.prefer(x == 2);
        check(s.check() == helix::sat, "prefer after reset sat");
        check(s.get_model().eval(x, true).get_numeral_int() == 2, "prefer chose x == 2");
    }
    {
        helix::solver sdl(c, "QF_IDL");
        helix::expr x = c.int_const("dlx");
        sdl.add(x >= 0 && x <= 20);
        sdl.set_initial_value(x, 14);
        check(sdl.check() == helix::sat, "QF_IDL set_initial_value sat");
        check(sdl.get_model().eval(x, true).get_numeral_int() == 14, "QF_IDL guided x == 14");
    }

    // 2. White-box lookahead cubes() with automatic theory-atom splitting (empty vars!)
    {
        helix::solver s(c, "QF_LIA");
        helix::expr x = c.int_const("cx");
        helix::expr y = c.int_const("cy");
        s.add(x <= 0 || x >= 10);
        s.add(y <= 0 || y >= 10);
        s.add(!(x <= 0 && y <= 0));
        helix::expr_vector auto_vars(c);
        auto gen = s.cubes(auto_vars);
        gen.set_cutoff(2);
        helix::expr_vector disj(c);
        unsigned n = 0;
        for (const auto& cb : gen) {
            ++n;
            disj.push_back(helix::mk_and(cb));
        }
        check(n >= 2 && n <= 4, "lookahead auto-cubed theory atoms into 2..4 cubes");
        check(auto_vars.size() >= 1, "lookahead populated split variables");
        helix::solver chk(c, "QF_LIA");
        chk.add(x <= 0 || x >= 10);
        chk.add(y <= 0 || y >= 10);
        chk.add(!(x <= 0 && y <= 0));
        chk.add(!helix::mk_or(disj));
        check(chk.check() == helix::unsat, "lookahead cubes cover all models");
    }

    // 3. UserPropagator on_binding callback: observe, block, and selectively filter instances!
    struct BindingFilterProp : public helix::user_propagator_base {
        std::string deny_substr;
        unsigned calls = 0;
        unsigned allowed = 0;
        unsigned blocked = 0;

        BindingFilterProp(helix::solver* s, std::string deny)
            : helix::user_propagator_base(s), deny_substr(std::move(deny)) {
            register_on_binding();
        }
        void push() override {}
        void pop(unsigned) override {}
        bool on_binding(helix::expr const& q, helix::expr const& inst) override {
            ++calls;
            check(q.is_quantifier(), "on_binding q is quantifier");
            std::string is = inst.to_string();
            if (!deny_substr.empty() && is.find(deny_substr) != std::string::npos) {
                ++blocked;
                return false;
            }
            ++allowed;
            return true;
        }
    };

    helix::sort is = c.int_sort();
    helix::func_decl P = c.function("OB_P", is, c.bool_sort());
    helix::func_decl Q = c.function("OB_Q", is, c.bool_sort());
    helix::expr a = c.int_const("ob_a");
    helix::expr b = c.int_const("ob_b");
    helix::expr xv = c.int_const("ob_x");
    helix::expr ax = helix::forall(xv, helix::implies(P(xv), Q(xv)));

    // 3a. Allow all bindings -> UNSAT and callback observed instantiation
    {
        helix::solver s(c, "UFLIA");
        BindingFilterProp prop(&s, "");
        s.add(ax);
        s.add(P(a));
        s.add(!Q(a));
        check(s.check() == helix::unsat, "on_binding allow -> UNSAT");
        check(prop.calls > 0 && prop.allowed > 0 && prop.blocked == 0, "on_binding observed allowed binding");
    }

    // 3b. Block binding for `ob_a` -> must NOT falsely claim UNSAT!
    {
        helix::solver s(c, "UFLIA");
        BindingFilterProp prop(&s, "ob_a");
        s.add(ax);
        s.add(P(a));
        s.add(!Q(a));
        helix::check_result r = s.check();
        check(r != helix::unsat, "on_binding blocking required instance avoids UNSAT");
        check(prop.blocked > 0, "on_binding blocked ob_a instance");
    }

    // 3c. Selective filter: block `ob_a`, allow `ob_b` -> still proves UNSAT via `ob_b`!
    {
        helix::solver s(c, "UFLIA");
        BindingFilterProp prop(&s, "ob_a");
        s.add(ax);
        s.add(P(a));
        s.add(P(b));
        s.add(!Q(b));
        check(s.check() == helix::unsat, "on_binding selective filter still proves UNSAT via ob_b");
        check(prop.allowed > 0, "on_binding allowed ob_b instance");
    }

    std::cout << "[PASS] test_prefer_lookahead_cube_and_on_binding\n";
}

void test_special_relations_cpp_api() {
    helix::context c;
    helix::sort S = c.uninterpreted_sort("SR_S");
    helix::expr a = c.constant("sr_a", S);
    helix::expr b = c.constant("sr_b", S);
    helix::expr d = c.constant("sr_d", S);
    helix::expr e = c.constant("sr_e", S);

    helix::func_decl po = helix::partial_order(S, 0);
    helix::func_decl lo = helix::linear_order(S, 0);
    helix::func_decl plo = helix::piecewise_linear_order(S, 0);
    helix::func_decl to = helix::tree_order(S, 0);
    helix::func_decl R = c.function("SR_R", S, S, c.bool_sort());
    helix::func_decl tcR = helix::transitive_closure(R);
    helix::func_decl tcR2 = R.transitive_closure();

    check(po.decl_kind() == HELIX_OP_SPECIAL_RELATION_PO, "po decl_kind");
    check(lo.decl_kind() == HELIX_OP_SPECIAL_RELATION_LO, "lo decl_kind");
    check(plo.decl_kind() == HELIX_OP_SPECIAL_RELATION_PLO, "plo decl_kind");
    check(to.decl_kind() == HELIX_OP_SPECIAL_RELATION_TO, "to decl_kind");
    check(tcR.decl_kind() == HELIX_OP_SPECIAL_RELATION_TC, "tc decl_kind");
    check(tcR == tcR2, "func_decl::transitive_closure matches free function");

    // 1. Partial order: transitivity + antisymmetry + model eval
    {
        helix::solver s(c, "ALL");
        s.add(po(a, b));
        s.add(po(b, d));
        s.push();
        s.add(!po(a, d));
        check(s.check() == helix::unsat, "api po transitivity unsat");
        s.pop();

        s.add(!po(b, a));
        check(s.check() == helix::sat, "api po sat");
        helix::model m = s.get_model();
        check(m.eval(po(a, d), true).is_true(), "api po model eval a<=d");
        check(m.eval(po(b, a), true).is_false(), "api po model eval !(b<=a)");
        check(m.eval(po(a, a), true).is_true(), "api po model eval reflexive");

        // Snapshot/translated model evaluation across contexts
        helix::context c2;
        helix::model m2 = helix::model(c2, Helix_model_translate(c, m, c2));
        helix::expr po_ad_2 = helix::expr(c2, Helix_translate(c, po(a, d), c2));
        helix::expr po_ba_2 = helix::expr(c2, Helix_translate(c, po(b, a), c2));
        check(m2.eval(po_ad_2, true).is_true(), "translated po model eval true");
        check(m2.eval(po_ba_2, true).is_false(), "translated po model eval false");
    }

    // 2. Linear order: totality + Bool 3-chain UNSAT
    {
        helix::solver s(c, "ALL");
        s.add(!lo(a, b));
        s.add(!lo(b, a));
        check(s.check() == helix::unsat, "api lo totality unsat");

        helix::solver sb(c, "ALL");
        helix::func_decl lo_b = helix::linear_order(c.bool_sort(), 0);
        helix::expr p = c.bool_const("sr_p"), q = c.bool_const("sr_q"), r = c.bool_const("sr_r");
        sb.add(!lo_b(p, q));
        sb.add(!lo_b(q, r));
        check(sb.check() == helix::unsat, "api lo bool 3-chain unsat");
    }

    // 3. Piecewise linear order: disjoint chains SAT, linked UNSAT
    {
        helix::solver s(c, "ALL");
        s.add(plo(a, b));
        s.add(plo(d, e));
        s.add(!plo(a, d));
        s.add(!plo(d, a));
        check(s.check() == helix::sat, "api plo disjoint sat");
        helix::model m = s.get_model();
        check(m.eval(plo(a, b), true).is_true(), "api plo eval a<=b");
        check(m.eval(plo(a, d), true).is_false(), "api plo eval !(a<=d)");
        s.push();
        s.add(plo(b, e));
        check(s.check() == helix::unsat, "api plo linked unsat");
        s.pop();
        check(s.check() == helix::sat, "api plo pop restores sat");
    }

    // 4. Tree order: branching SAT, inverted diamond UNSAT
    {
        helix::solver s(c, "ALL");
        s.add(to(a, b));
        s.add(to(a, d));
        s.add(!to(b, d));
        s.add(!to(d, b));
        check(s.check() == helix::sat, "api to branching sat");
        helix::model m = s.get_model();
        check(m.eval(to(a, b), true).is_true(), "api to eval a<=b");
        check(m.eval(to(b, d), true).is_false(), "api to eval !(b<=d)");
        s.push();
        s.add(to(b, e));
        s.add(to(d, e));
        check(s.check() == helix::unsat, "api to inverted diamond unsat");
        s.pop();
    }

    // 5. Transitive closure: unfolding + irreflexive negative + model eval + snapshot eval
    {
        helix::solver s(c, "ALL");
        s.add(tcR(a, b));
        s.add(!R(a, b));
        s.add(!tcR(b, a));
        check(s.check() == helix::sat, "api tc unfold sat");
        helix::model m = s.get_model();
        check(m.eval(tcR(a, b), true).is_true(), "api tc model eval tcR(a,b)");
        check(m.eval(R(a, b), true).is_false(), "api tc model eval !R(a,b)");
        check(m.eval(tcR(b, a), true).is_false(), "api tc model eval !tcR(b,a)");
        // Mutating model forces snapshot evaluator path!
        helix::expr z = c.int_const("sr_dummy_z");
        m.add_const_interp(z.decl(), c.int_val(7));
        check(m.eval(tcR(a, b), true).is_true(), "api tc snapshot eval tcR(a,b)");
        check(m.eval(tcR(b, a), true).is_false(), "api tc snapshot eval !tcR(b,a)");

        // Adding R(b, d) & !tcR(a, d) -> UNSAT
        s.add(R(b, d));
        s.add(!tcR(a, d));
        check(s.check() == helix::unsat, "api tc transitivity unsat");
    }

    std::cout << "[PASS] test_special_relations_cpp_api\n";
}

void test_model_extrapolate_cpp_api() {
    helix::context c;
    helix::expr x = c.int_const("ex_x");
    helix::expr y = c.int_const("ex_y");
    helix::expr p = c.bool_const("ex_p");
    helix::expr q = c.bool_const("ex_q");

    helix::expr fml = (p || (x >= 10 && y <= 5)) && helix::implies(q, x + y <= 20) && (x >= 0);
    helix::solver s(c, "QF_LIA");
    s.add(!p);
    s.add(q);
    s.add(fml);
    check(s.check() == helix::sat, "extrapolate setup sat");
    helix::model m = s.get_model();

    helix::expr ext1 = m.extrapolate(fml);
    helix::expr ext2 = helix::model_extrapolate(m, fml);
    check(helix::eq(ext1, ext2), "model::extrapolate matches free model_extrapolate");
    check(m.eval(ext1, true).is_true(), "extrapolated implicant holds in model");
    // Soundness: ext1 => fml
    {
        helix::solver chk(c, "QF_LIA");
        chk.add(ext1);
        chk.add(!fml);
        check(chk.check() == helix::unsat, "extrapolate implicant entails original formula");
    }
    // Implicant should be a literal cube (no top-level disjunction `or`)
    check(ext1.to_string().find("(or ") == std::string::npos, "extrapolate eliminates disjunctions");

    // Formula false under model must extrapolate to false
    helix::expr false_fml = (x < 0) || p;
    check(m.eval(false_fml, true).is_false(), "false_fml is false in model");
    helix::expr ext_false = m.extrapolate(false_fml);
    check(ext_false.is_false(), "extrapolate returns false when model falsifies formula");

    std::cout << "[PASS] test_model_extrapolate_cpp_api\n";
}

} // namespace

int run_api_parity_r7_tests() {
    test_lambdas_and_as_array();
    test_sets_and_power();
    test_recfun_and_qe();
    test_param_descrs_and_misc();
    test_solver_extensions();
    test_goals_tactics_probes();
    test_wave6_regressions();
    test_campaign_regressions();
    test_optimize_cpp_api();
    test_pb_mus_and_on_clause_cpp_api();
    test_prefer_lookahead_cube_and_on_binding();
    test_special_relations_cpp_api();
    test_model_extrapolate_cpp_api();
    std::cout << "All API parity round 7 tests passed!\n";
    return 0;
}

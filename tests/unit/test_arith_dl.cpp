#include "test_helpers.hpp"

#include "logic/formula_features.hpp"
#include "logic/smtlib_constants.hpp"
#include "theory/difflogic/diff_logic_theory.hpp"
#include "theory/linar/diophantine_systems.hpp"
#include "theory/linar/integrality_constraints.hpp"
#include "theory/nl/nl_icp.hpp"
#include "theory/linar/offset_equalities.hpp"

#include <algorithm>

#include <iostream>
#include <string>
#include <vector>

using namespace helix;

static int g_passed = 0;

static void test_integrality_constraints() {
    IntegralityConstraint ic;
    ic.add_nonfixed(1, Rational::value_of(1, 2));
    ic.add_nonfixed(2, Rational::value_of(1, 3));
    ic.add_fixed(3, Rational::value_of(1, 6), Rational::value_of(1, 1), true);
    std::vector<uint32_t> expl;
    CHECK(ic.is_feasible(expl));
    Rational P, Q;
    CHECK(ic.period_and_phase(0, P, Q, expl));
    CHECK(P == Rational::value_of(2, 1) && Q == Rational::value_of(1, 1));
    CHECK(ic.period_and_phase(1, P, Q, expl));
    CHECK(P == Rational::value_of(3, 1) && Q == Rational::value_of(1, 1));

    IntegralityConstraint ic_bad;
    ic_bad.add_nonfixed(1, Rational::value_of(1, 2));
    ic_bad.add_fixed(2, Rational::value_of(1, 3), Rational::value_of(1, 2), false);
    CHECK(!ic_bad.is_feasible(expl));
    CHECK(expl.size() == 1 && expl[0] == 2);

    IntegralityConstraint ic3;
    ic3.add_nonfixed(1, Rational::value_of(1, 6));
    ic3.add_nonfixed(2, Rational::value_of(1, 4));
    CHECK(ic3.is_feasible(expl));
    CHECK(ic3.period_and_phase(0, P, Q, expl));
    CHECK(P == Rational::value_of(3, 1) && Q == Rational::value_of(0, 1));

    std::cout << "[PASS] test_integrality_constraints\n";
    ++g_passed;
}

static void test_offset_equalities() {
    OffsetEqualityTable tbl;
    tbl.register_poly(10, {{1, Rational::one()}, {2, Rational::value_of(2, 1)}}, Rational::value_of(1, 1));
    tbl.register_poly(20, {{3, Rational::one()}, {2, Rational::value_of(2, 1)}}, Rational::value_of(2, 1));
    size_t m0 = tbl.mark();
    std::vector<OffsetEqualityTable::ImpliedEq> eqs;
    CHECK(tbl.assert_offset_eq(1, 3, Rational::value_of(1, 1), 77, eqs));
    CHECK(eqs.size() == 1);
    CHECK((eqs[0].term1_tag == 10 && eqs[0].term2_tag == 20) ||
          (eqs[0].term1_tag == 20 && eqs[0].term2_tag == 10));
    CHECK(!eqs[0].edge_indices.empty());
    CHECK(tbl.edge(eqs[0].edge_indices[0]).reason_tag == 77);
    tbl.backtrack_to(m0);
    std::vector<uint32_t> path;
    CHECK(!tbl.explain_same_class(1, 3, path));
    eqs.clear();
    CHECK(tbl.assert_offset_eq(1, 3, Rational::value_of(1, 1), 88, eqs));
    CHECK(eqs.size() == 1);

    std::cout << "[PASS] test_offset_equalities\n";
    ++g_passed;
}

static void test_diophantine_solver() {
    DiophantineSolver ds;
    ds.add_equation(0, {{1, BigInt(2)}, {2, BigInt(3)}}, BigInt(-1));
    ds.add_equation(1, {{1, BigInt(4)}, {2, BigInt(6)}}, BigInt(-3));
    CHECK(ds.solve() == DiophantineSolver::Status::UNSAT);
    CHECK(!ds.unsat_rows().empty());

    ds.clear();
    ds.add_equation(0, {{1, BigInt(2)}, {2, BigInt(3)}}, BigInt(-5));
    ds.add_equation(1, {{1, BigInt(1)}, {2, BigInt(-1)}}, BigInt(0));
    CHECK(ds.solve() == DiophantineSolver::Status::SAT);

    ds.clear();
    ds.add_equation(5, {{1, BigInt(2)}, {2, BigInt(4)}, {3, BigInt(6)}}, BigInt(-1));
    CHECK(ds.solve() == DiophantineSolver::Status::UNSAT);
    CHECK(ds.unsat_rows().size() == 1 && ds.unsat_rows()[0] == 5);

    std::cout << "[PASS] test_diophantine_solver\n";
    ++g_passed;
}

static void test_diff_logic_yices_parity() {
    // Adaptive routing policy checks (Yices2-style RDL density/size dispatch + IDL full cap).
    CHECK(dl::DiffLogicSolver::should_use_fw(false, 150, 200, 50));      // small RDL -> FW
    CHECK(dl::DiffLogicSolver::should_use_fw(false, 500, 600, 0));       // no-eq RDL -> FW
    CHECK(dl::DiffLogicSolver::should_use_fw(false, 500, 4000, 10));     // dense RDL (8.0 >= 7.0) -> FW
    CHECK(!dl::DiffLogicSolver::should_use_fw(false, 500, 1000, 10));    // sparse RDL with eq -> LinAr
    CHECK(!dl::DiffLogicSolver::should_use_fw(false, 1000, 12000, 5));   // >= 1000 vars RDL with eq -> LinAr
    CHECK(dl::DiffLogicSolver::should_use_fw(true, 2500, 3000, 500));    // IDL <= kMaxIdlDim -> FW
    CHECK(!dl::DiffLogicSolver::should_use_fw(true, 4096, 5000, 0));     // > kMaxIdlDim - 1 -> LinAr

    std::cout << "[PASS] test_diff_logic_yices_parity\n";
    ++g_passed;
}

static void test_formula_features_inference() {
    Theory th;
    th.set_logic(Logics::all_logic());
    Sort* is = th.int_sort();
    Sort* rs = th.real_sort();
    Sort* bs = th.bool_sort();
    Sort* bv8 = th.get_bitvec_sort(8);
    Sort* arr_ii = th.get_array_sort(is, is);
    Sort* i2[2] = {is, is};
    Sort* r2[2] = {rs, rs};

    Term* x = th.term(th.declare_fun("x", {}, is));
    Term* y = th.term(th.declare_fun("y", {}, is));
    Term* rx = th.term(th.declare_fun("rx", {}, rs));
    Term* a = th.term(th.declare_fun("a", {}, arr_ii));
    Term* bv = th.term(th.declare_fun("bv", {}, bv8));
    Sort* i1[1] = {is};
    FunctionSymbol* uf = th.declare_fun("f", i1, is);

    // 1. Pure QF_LIA
    {
        Term* t = th.term(th.get_function(smtlib::LT, i2),
                          th.term(th.get_function(smtlib::PLUS, i2), x, y),
                          th.numeral(5, is));
        std::array<Term*, 1> as{t};
        FormulaFeatures ff = scan_formula_features(as);
        CHECK(ff.has_int && !ff.has_real && !ff.has_nonlinear_arith() && !ff.has_uf && !ff.has_quant);
        CHECK(ff.infer_logic().name() == "QF_LIA");
    }

    // 2. Nonlinear Int (`*` with 2 non-const args) -> QF_NIA
    {
        Term* t = th.mk_eq(th.term(th.get_function(smtlib::MUL, i2), x, y), th.numeral(12, is));
        std::array<Term*, 1> as{t};
        FormulaFeatures ff = scan_formula_features(as);
        CHECK(ff.has_nonlinear_int && ff.has_nonlinear_arith());
        CHECK(ff.infer_logic().name() == "QF_NIA");
    }

    // 3. Linear Int with constant multiplier stays QF_LIA
    {
        Term* t = th.mk_eq(th.term(th.get_function(smtlib::MUL, i2), th.numeral(-3, is), x), y);
        std::array<Term*, 1> as{t};
        FormulaFeatures ff = scan_formula_features(as);
        CHECK(ff.has_int && !ff.has_nonlinear_int);
        CHECK(ff.infer_logic().name() == "QF_LIA");
    }

    // 4. Array + UF + Int -> QF_AUFLIA
    {
        Term* t = th.mk_eq(th.term(th.get_select_fun(arr_ii), a, x), th.term(uf, y));
        std::array<Term*, 1> as{t};
        FormulaFeatures ff = scan_formula_features(as);
        CHECK(ff.has_arrays && ff.has_uf && ff.has_int);
        CHECK(ff.infer_logic().name() == "QF_AUFLIA");
    }

    // 5. Quantified Real with UF -> UFLRA
    {
        TermVariable* qv = th.create_term_variable("q", rs);
        Term* body = th.term(th.get_function(smtlib::GEQ, r2), qv, rx);
        Term* qf = th.forall(std::array<TermVariable*, 1>{qv}, body);
        std::array<Term*, 1> as{qf};
        FormulaFeatures ff = scan_formula_features(as);
        CHECK(ff.has_quant && ff.has_real && !ff.has_int && !ff.has_nonlinear_arith());
        CHECK(ff.infer_logic().name() == "LRA");
    }

    // 6. Pure BitVec -> QF_BV; explicit logic is preserved by resolve_effective_logic
    {
        Term* t = th.mk_eq(bv, th.bitvec_const(BigInt(7), 8));
        std::array<Term*, 1> as{t};
        FormulaFeatures ff = scan_formula_features(as);
        CHECK(ff.has_bv && !ff.has_non_bv_fp_theory());
        CHECK(ff.infer_logic().name() == "QF_BV");

        Logics all_lg = Logics::all_logic();
        Logics qf_aufbv = Logics::value_of("QF_AUFBV");
        CHECK(ff.resolve_effective_logic(nullptr).name() == "QF_BV");
        CHECK(ff.resolve_effective_logic(&all_lg).name() == "QF_BV");
        CHECK(ff.resolve_effective_logic(&qf_aufbv).name() == "QF_AUFBV");
    }

    // 7. Pure Bool -> QF_SAT
    {
        Term* b = th.term(th.declare_fun("pb", {}, bs));
        std::array<Term*, 1> as{b};
        FormulaFeatures ff = scan_formula_features(as);
        CHECK(ff.infer_logic().name() == "QF_SAT");
    }

    // 8. Truncated walk fails safe to ALL
    {
        Term* t = th.mk_eq(x, y);
        std::array<Term*, 1> as{t};
        FormulaFeatures ff = scan_formula_features(as, {}, 0);
        CHECK(ff.truncated);
        CHECK(ff.infer_logic().name() == "ALL");
    }

    std::cout << "[PASS] test_formula_features_inference\n";
    ++g_passed;
}

static void test_nl_patching_and_candidate_icp() {
#ifdef HELIX_HAS_LIBPOLY
    // 1. Standalone CandidateIcp: linear + quadratic chain contraction + minimal DAG origins.
    {
        using namespace helix::nl_icp;
        CandidateIcp icp;
        uint32_t x = icp.add_var(false);
        uint32_t y = icp.add_var(false);
        uint32_t z = icp.add_var(false);
        uint32_t w = icp.add_var(false);

        CHECK(icp.set_initial_lower(x, Rational::value_of(1, 1), false, 10));
        CHECK(icp.set_initial_upper(x, Rational::value_of(2, 1), false, 11));
        CHECK(icp.set_initial_lower(w, Rational::zero(), false, 99)); // unrelated

        // y - 2*x - 1 = 0  (origin 12)
        IcpPoly p_y;
        p_y.terms.push_back({BigInt(1), {{y, 1}}});
        p_y.terms.push_back({BigInt(-2), {{x, 1}}});
        p_y.terms.push_back({BigInt(-1), {}});
        CHECK(icp.add_constraint(p_y, IcpRel::EQ, 12));

        // z - y^2 - 1 = 0  (origin 13)
        IcpPoly p_z;
        p_z.terms.push_back({BigInt(1), {{z, 1}}});
        p_z.terms.push_back({BigInt(-1), {{y, 2}}});
        p_z.terms.push_back({BigInt(-1), {}});
        CHECK(icp.add_constraint(p_z, IcpRel::EQ, 13));

        CHECK(icp.propagate());
        CHECK(!icp.has_conflict());
        CHECK(icp.lo_improved(y) && icp.hi_improved(y));
        CHECK(icp.interval(y).lo == Rational::value_of(3, 1));
        CHECK(icp.interval(y).hi == Rational::value_of(5, 1));
        CHECK(icp.lo_improved(z) && icp.hi_improved(z));
        CHECK(icp.interval(z).lo == Rational::value_of(10, 1));
        CHECK(icp.interval(z).hi == Rational::value_of(26, 1));

        std::vector<int32_t> z_lo_origins;
        CHECK(icp.collect_lo_origins(z, z_lo_origins, 16));
        auto has_origin = [&](int32_t id) {
            return std::find(z_lo_origins.begin(), z_lo_origins.end(), id) != z_lo_origins.end();
        };
        CHECK(has_origin(10) && has_origin(12) && has_origin(13));
        CHECK(!has_origin(99)); // unrelated constraint excluded!
    }

    // 2. Standalone CandidateIcp: unbounded even-power refutation on round 0 with exact origin.
    {
        using namespace helix::nl_icp;
        CandidateIcp icp;
        uint32_t x = icp.add_var(false);
        uint32_t y = icp.add_var(false);
        uint32_t z = icp.add_var(false);
        CHECK(icp.set_initial_lower(z, Rational::value_of(5, 1), false, 77));

        IcpPoly p;
        p.terms.push_back({BigInt(1), {{x, 2}}});
        p.terms.push_back({BigInt(1), {{y, 2}}});
        p.terms.push_back({BigInt(1), {}});
        bool ok = icp.add_constraint(p, IcpRel::LE, 42);
        if (ok) icp.propagate();
        CHECK(icp.has_conflict());
        CHECK(icp.conflict_origins().size() == 1 && icp.conflict_origins()[0] == 42);
    }

    // 3. Standalone CandidateIcp: quadratic circle contraction x^2 + y^2 - 4 <= 0 -> x,y in [-2, 2].
    {
        using namespace helix::nl_icp;
        CandidateIcp icp;
        uint32_t x = icp.add_var(false);
        uint32_t y = icp.add_var(false);
        IcpPoly p;
        p.terms.push_back({BigInt(1), {{x, 2}}});
        p.terms.push_back({BigInt(1), {{y, 2}}});
        p.terms.push_back({BigInt(-4), {}});
        CHECK(icp.add_constraint(p, IcpRel::LE, 20));
        CHECK(icp.propagate());
        CHECK(!icp.has_conflict());
        CHECK(icp.interval(x).has_lo && icp.interval(x).lo == Rational::value_of(-2, 1));
        CHECK(icp.interval(x).has_hi && icp.interval(x).hi == Rational::value_of(2, 1));
        CHECK(icp.interval(y).has_lo && icp.interval(y).lo == Rational::value_of(-2, 1));
        CHECK(icp.interval(y).has_hi && icp.interval(y).hi == Rational::value_of(2, 1));
    }

    // 4. Standalone CandidateIcp: integer tightening (x > 0, x^2 <= 2 -> x == 1) & strict emptiness.
    {
        using namespace helix::nl_icp;
        CandidateIcp icp;
        uint32_t x = icp.add_var(true);
        CHECK(icp.set_initial_lower(x, Rational::zero(), true, 1));
        IcpPoly p;
        p.terms.push_back({BigInt(1), {{x, 2}}});
        p.terms.push_back({BigInt(-2), {}});
        CHECK(icp.add_constraint(p, IcpRel::LE, 2));
        icp.propagate();
        CHECK(!icp.has_conflict());
        CHECK(icp.interval(x).is_point() && icp.interval(x).lo == Rational::one());

        CandidateIcp icp2;
        uint32_t a = icp2.add_var(false);
        CHECK(icp2.set_initial_lower(a, Rational::value_of(2, 1), false, 5));
        CHECK(!icp2.set_initial_upper(a, Rational::value_of(2, 1), true, 6));
        CHECK(icp2.has_conflict());
        CHECK(icp2.conflict_origins().size() == 2);
    }

    // 5. Standalone CandidateIcp: when conflict origins exceed max_conflict_origins,
    //    conflict_origins() must be cleared rather than truncated to an unsound subset.
    {
        using namespace helix::nl_icp;
        IcpConfig cfg;
        cfg.max_conflict_origins = 1;
        CandidateIcp icp(cfg);
        uint32_t x = icp.add_var(true);
        CHECK(icp.set_initial_lower(x, Rational::value_of(5, 1), false, 10));
        CHECK(!icp.set_initial_upper(x, Rational::value_of(2, 1), false, 20));
        CHECK(icp.has_conflict());
        CHECK(icp.conflict_origins().empty());
    }
#endif // HELIX_HAS_LIBPOLY

    std::cout << "[PASS] test_nl_patching_and_candidate_icp\n";
    ++g_passed;
}

int run_arith_dl_tests() {
    test_integrality_constraints();
    test_offset_equalities();
    test_diophantine_solver();
    test_diff_logic_yices_parity();
    test_formula_features_inference();
    test_nl_patching_and_candidate_icp();
    std::cout << "All " << g_passed << " arith/difflogic tests passed!\n";
    return 0;
}

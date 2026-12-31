#include "test_helpers.hpp"

#include "logic/theory.hpp"
#include "dpll/dpll_engine.hpp"
#include "theory/cclosure/cclosure.hpp"
#include "theory/cclosure/fun_stratification.hpp"
#include "theory/quant/ematching.hpp"
#include "util/uint_learner.hpp"

#include <iostream>
#include <string>
#include <vector>

using namespace helix;

static int g_passed = 0;

static void test_stratified_arrays() {
    Theory th;
    th.set_logic(Logics::value_of("QF_AUFLIA"));
    Sort* b = th.bool_sort();
    Sort* bb = th.get_array_sort(b, b);
    Sort* bbi = th.get_array_sort(bb, th.int_sort());
    SortLevelTable slt;
    CHECK(slt.level(b) == 0);
    CHECK(slt.level(bb) == 1);
    CHECK(slt.level(bbi) == 2);
    CHECK(slt.finite_cardinality(b, 16) == 2);
    CHECK(slt.finite_cardinality(bb, 16) == 4);
    CHECK(slt.finite_cardinality(bbi, 16) == 0);

    std::cout << "[PASS] test_stratified_arrays\n";
    ++g_passed;
}

static void test_quant_rl_learner() {
    UintLearner ul(42u);
    ul.ensure_size(4);
    ul.update_index_reward(2, 500.0);
    ul.update_index_reward(0, 10.0);
    ul.set_epsilon(0);
    std::vector<uint32_t> order{0, 1, 2, 3};
    ul.order_candidates(order);
    CHECK(order[0] == 2);
    CHECK(order.back() == 0);
    ul.decay_epsilon();
    ul.resize(2);
    CHECK(ul.q_value(0) < 100.0);

    std::cout << "[PASS] test_quant_rl_learner\n";
    ++g_passed;
}

static void test_ground_term_rl_ordering() {
    // Directly test EMatchingEngine::execute reordering ground terms in FIND/REVERSE by Q-value.
    helix_test::SilentLogger log;
    Theory th;
    th.set_logic(Logics::value_of("UF"));
    th.declare_sort("U", 0);
    Sort* U = th.get_sort("U");
    Sort* u1[1] = {U};
    FunctionSymbol* f = th.declare_fun("f", u1, U);
    Term* a = th.term(th.declare_fun("a", {}, U));
    Term* b = th.term(th.declare_fun("b", {}, U));
    Term* c = th.term(th.declare_fun("c", {}, U));
    Term* fa = th.term(f, a);
    Term* fb = th.term(f, b);
    Term* fc = th.term(f, c);

    DPLLEngine eng(th, log);
    CClosure cc(eng);
    CCTerm* ca = cc.create_base_term(a);
    CCTerm* cb = cc.create_base_term(b);
    CCTerm* c_c = cc.create_base_term(c);
    CCAppTerm* cfa = cc.create_app_term(fa, f, {ca});
    CCAppTerm* cfb = cc.create_app_term(fb, f, {cb});
    CCAppTerm* cfc = cc.create_app_term(fc, f, {c_c});

    TermVariable* x = th.create_term_variable("x", U);
    Term* pat = th.term(f, x);
    EMatchingProgram prog = EMatchingEngine::compile(cc, {x}, {pat});
    CHECK(prog.valid);

    UintLearner tl(7u);
    tl.set_epsilon(0); // pure exploitation
    tl.update_index_reward(cfc->id(), 500.0);
    tl.update_index_reward(cfb->id(), 200.0);
    tl.update_index_reward(cfa->id(), 10.0);

    std::vector<EMatchResult> res;
    EMatchingEngine::execute(cc, prog, nullptr, nullptr, 1, 16, res, &tl);
    CHECK(res.size() == 3);
    CHECK(res[0].matched_term_ids.size() == 1 && res[0].matched_term_ids[0] == cfc->id());
    CHECK(res[1].matched_term_ids.size() == 1 && res[1].matched_term_ids[0] == cfb->id());
    CHECK(res[2].matched_term_ids.size() == 1 && res[2].matched_term_ids[0] == cfa->id());

    // Flip Q-values and verify order flips immediately.
    tl.update_index_reward(cfa->id(), 2000.0);
    tl.update_index_reward(cfc->id(), 0.0);
    res.clear();
    EMatchingEngine::execute(cc, prog, nullptr, nullptr, 1, 16, res, &tl);
    CHECK(res.size() == 3);
    CHECK(res[0].matched_term_ids[0] == cfa->id());

    std::cout << "[PASS] test_ground_term_rl_ordering\n";
    ++g_passed;
}

static void test_ematch_priority_scheduler() {
    using namespace helix;
    helix_test::SilentLogger log;
    Theory th(Logics::value_of("QF_UF"));
    DPLLEngine eng(th, log);
    CClosure cc(eng);

    Sort* u = th.get_sort(th.declare_sort("U", 0)->name());
    Sort* u2[2] = {u, u};
    Sort* u1[1] = {u};
    FunctionSymbol* f = th.declare_fun("f", u2, u);
    FunctionSymbol* g = th.declare_fun("g", u2, u);
    FunctionSymbol* h = th.declare_fun("h", u2, u);
    FunctionSymbol* k = th.declare_fun("k", u1, u);
    Term* a = th.term(th.declare_fun("a", {}, u));
    Term* b = th.term(th.declare_fun("b", {}, u));
    Term* c = th.term(th.declare_fun("c", {}, u));
    Term* d = th.term(th.declare_fun("d", {}, u));

    // Populate CClosure: h(c, a), g(b, c), f(d, b), plus repeated k(b)
    Term* ga = th.term(h, c, a);
    Term* gb = th.term(g, b, c);
    Term* gc = th.term(f, d, b);
    Term* kb = th.term(k, b);
    Term* fkk = th.term(f, kb, kb);
    CCTerm* ca = cc.create_base_term(a);
    CCTerm* cb = cc.create_base_term(b);
    CCTerm* c_c = cc.create_base_term(c);
    CCTerm* cd = cc.create_base_term(d);
    cc.create_app_term(ga, h, {c_c, ca});
    cc.create_app_term(gb, g, {cb, c_c});
    cc.create_app_term(gc, f, {cd, cb});
    CCTerm* ckb = cc.create_app_term(kb, k, {cb});
    cc.create_app_term(fkk, f, {ckb, ckb});

    // Multi-pattern {f(x, y), g(y, z), h(z, a)}:
    // Dynamic 4-bucket scheduler MUST start from ground `a` in h(z, a) -> REVERSE h -> REVERSE g -> REVERSE f,
    // emitting ZERO global FIND instructions!
    TermVariable* vx = th.create_term_variable("x", u);
    TermVariable* vy = th.create_term_variable("y", u);
    TermVariable* vz = th.create_term_variable("z", u);
    Term* pf = th.term(f, vx, vy);
    Term* pg = th.term(g, vy, vz);
    Term* ph = th.term(h, vz, a);

    EMatchingProgram prog = EMatchingEngine::compile(cc, {vx, vy, vz}, {pf, pg, ph});
    CHECK(prog.valid);
    size_t find_cnt = 0;
    size_t rev_cnt = 0;
    for (const auto& ins : prog.code) {
        if (ins.op == EMInstr::Op::FIND) ++find_cnt;
        if (ins.op == EMInstr::Op::REVERSE) ++rev_cnt;
    }
    CHECK(find_cnt == 0);
    CHECK(rev_cnt == 3);

    std::vector<EMatchResult> res;
    EMatchingEngine::execute(cc, prog, nullptr, nullptr, 1, 16, res);
    CHECK(res.size() == 1);
    CHECK(res[0].subst[vx] == d);
    CHECK(res[0].subst[vy] == b);
    CHECK(res[0].subst[vz] == c);

    // Repeated nested subpattern f(k(y), k(y)) must emit COMPARE and match f(k(b), k(b)).
    Term* pky = th.term(k, vy);
    Term* pfkk = th.term(f, pky, pky);
    EMatchingProgram prog2 = EMatchingEngine::compile(cc, {vy}, {pfkk});
    CHECK(prog2.valid);
    bool has_cmp = false;
    for (const auto& ins : prog2.code) {
        if (ins.op == EMInstr::Op::COMPARE) has_cmp = true;
    }
    CHECK(has_cmp);
    res.clear();
    EMatchingEngine::execute(cc, prog2, nullptr, nullptr, 1, 16, res);
    CHECK(res.size() == 1);
    CHECK(res[0].subst[vy] == b);

    std::cout << "[PASS] test_ematch_priority_scheduler\n";
    ++g_passed;
}

static void test_ematch_upgrade_and_push_pop() {
    // Direct EMatchingEngine pop-safe caching (init_terms resolved live across CClosure::push/pop!)
    // AND arithmetic-offset trigger matching (`f(x + 1)` vs `f(a)` / `f(5)`, `f(x, x + 1)` via COMPARE_OFFSET).
    {
        helix_test::SilentLogger log;
        Theory th(Logics::value_of("UFLIA"));
        Sort* is = th.int_sort();
        Sort* i1[1] = {is};
        Sort* i2[2] = {is, is};
        FunctionSymbol* f = th.declare_fun("f", i1, is);
        FunctionSymbol* g = th.declare_fun("g", i2, is);
        Term* a = th.term(th.declare_fun("a", {}, is));
        Term* b = th.term(th.declare_fun("b", {}, is));
        Term* c0 = th.numeral(0, is);
        Term* c1 = th.numeral(1, is);
        Term* c5 = th.numeral(5, is);
        Term* c6 = th.numeral(6, is);

        DPLLEngine eng(th, log);
        CClosure cc(eng);
        CCTerm* ca = cc.create_base_term(a);
        CCTerm* c_0 = cc.create_base_term(c0);
        cc.create_app_term(th.term(g, a, c0), g, {ca, c_0});

        TermVariable* vx = th.create_term_variable("x", is);
        // Compile pattern g(x, 0) BEFORE push; ground term `0` is stored as Term* in init_terms.
        EMatchIndex idx;
        idx.sync(cc);
        EMatchingProgram prog = EMatchingEngine::compile(cc, {vx}, {th.term(g, vx, c0)}, &idx);
        CHECK(prog.valid);

        cc.push();
        CCTerm* cb = cc.create_base_term(b);
        cc.create_app_term(th.term(g, b, c0), g, {cb, c_0});
        idx.sync(cc);
        std::vector<EMatchResult> res;
        EMatchingEngine::execute(cc, prog, nullptr, nullptr, 1, 16, res, nullptr, {}, &idx);
        CHECK(res.size() == 2);

        // Pop removes `g(b, 0)` and `b` from CClosure; executing the SAME cached program MUST NOT
        // dereference dangling CCTerm* pointers and must yield only {x -> a}!
        cc.pop();
        idx.sync(cc);
        res.clear();
        EMatchingEngine::execute(cc, prog, nullptr, nullptr, 1, 16, res, nullptr, {}, &idx);
        CHECK(res.size() == 1);
        CHECK(res[0].subst[vx] == a);

        // Arithmetic-offset pattern `f(x + 1)` matching `f(a)` and `f(5)` -> `x := a - 1` and `x := 4`!
        CCTerm* c_5 = cc.create_base_term(c5);
        CCTerm* c_6 = cc.create_base_term(c6);
        cc.create_app_term(th.term(f, a), f, {ca});
        cc.create_app_term(th.term(f, c5), f, {c_5});
        cc.create_app_term(th.term(g, c5, c6), g, {c_5, c_6});
        idx.sync(cc);

        Term* xp1 = th.term("+", std::vector<Term*>{vx, c1});
        EMatchingProgram p_off = EMatchingEngine::compile(cc, {vx}, {th.term(f, xp1)}, &idx);
        CHECK(p_off.valid);
        CHECK(p_off.has_offset_vars);
        res.clear();
        EMatchingEngine::execute(cc, p_off, nullptr, nullptr, 1, 16, res, nullptr, {}, &idx);
        CHECK(res.size() == 2);
        bool saw_4 = false;
        bool saw_am1 = false;
        Term* four = th.constant(Rational::value_of(4, 1), is);
        for (const auto& er : res) {
            Term* v = er.subst.at(vx);
            if (v == four) saw_4 = true;
            else saw_am1 = true;
        }
        CHECK(saw_4 && saw_am1);

        // Repeated offset pattern `g(x, x + 1)` must emit COMPARE_OFFSET and match ONLY `g(5, 6)`, NOT `g(a, 0)`!
        EMatchingProgram p_cmp_off = EMatchingEngine::compile(cc, {vx}, {th.term(g, vx, xp1)}, &idx);
        CHECK(p_cmp_off.valid);
        bool has_cmp_off = false;
        for (const auto& ins : p_cmp_off.code) {
            if (ins.op == EMInstr::Op::COMPARE_OFFSET) has_cmp_off = true;
        }
        CHECK(has_cmp_off);
        res.clear();
        EMatchingEngine::execute(cc, p_cmp_off, nullptr, nullptr, 1, 16, res, nullptr, {}, &idx);
        CHECK(res.size() == 1);
        CHECK(res[0].subst[vx] == c5);
    }

    std::cout << "[PASS] test_ematch_upgrade_and_push_pop\n";
    ++g_passed;
}

int run_arrays_quant_tests() {
    test_stratified_arrays();
    test_quant_rl_learner();
    test_ground_term_rl_ordering();
    test_ematch_priority_scheduler();
    test_ematch_upgrade_and_push_pop();
    std::cout << "All " << g_passed << " arrays/quant tests passed!\n";
    return 0;
}

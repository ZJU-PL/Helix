#include <helix/helix++.h>

#include <atomic>
#include <cstdint>
#include <cstdlib>
#include <iostream>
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

void test_bool_bitwise_and_bv_unsigned_minmax() {
    helix::context c;

    // 1. Bool overloads for &, |, nand, nor, xnor (matching z3++.h:2190-2204)
    {
        helix::expr p = c.bool_const("p");
        helix::expr q = c.bool_const("q");
        helix::solver s(c, "QF_UF");
        s.add(((p & q) != (p && q)) ||
              ((p | q) != (p || q)) ||
              (helix::nand(p, q) != !(p && q)) ||
              (helix::nor(p, q) != !(p || q)) ||
              (helix::xnor(p, q) != !(p ^ q)));
        check(s.check() == helix::unsat, "Bool &, |, nand, nor, xnor match Z3++");

        // Snapshot evaluator agrees on all 4 truth assignments
        for (int bp = 0; bp <= 1; ++bp) {
            for (int bq = 0; bq <= 1; ++bq) {
                helix::model m(c);
                m.add_const_interp(p.decl(), c.bool_val(bp != 0));
                m.add_const_interp(q.decl(), c.bool_val(bq != 0));
                check(m.eval(p & q).is_true() == ((bp & bq) != 0), "snapshot Bool &");
                check(m.eval(p | q).is_true() == ((bp | bq) != 0), "snapshot Bool |");
                check(m.eval(helix::nand(p, q)).is_true() == (!(bp && bq)), "snapshot Bool nand");
                check(m.eval(helix::nor(p, q)).is_true() == (!(bp || bq)), "snapshot Bool nor");
                check(m.eval(helix::xnor(p, q)).is_true() == (bp == bq), "snapshot Bool xnor");
            }
        }
    }

    // 2. BV min/max use UNSIGNED comparison (matching z3++.h:2205-2235)
    for (unsigned w : {1u, 2u, 4u, 8u, 16u}) {
        helix::context cw;
        helix::expr a = cw.bv_const("a", w);
        helix::expr b = cw.bv_const("b", w);
        helix::solver s(cw, "QF_BV");
        s.add((helix::min(a, b) != helix::ite(helix::ule(a, b), a, b)) ||
              (helix::max(a, b) != helix::ite(helix::uge(a, b), a, b)));
        check(s.check() == helix::unsat, "BV unsigned min/max width " + std::to_string(w));
    }
    {
        // Specifically verify 0xff vs 1 on 8-bit BV (signed would wrongly flip these!)
        helix::expr a = c.bv_val(0xffu, 8);
        helix::expr b = c.bv_val(1u, 8);
        helix::model m(c);
        check(m.eval(helix::min(a, b)).as_uint64() == 1ULL, "min(0xff, 1) == 1 unsigned");
        check(m.eval(helix::max(a, b)).as_uint64() == 0xffULL, "max(0xff, 1) == 0xff unsigned");
        check(m.eval(helix::min(a, 1)).as_uint64() == 1ULL, "min(bv, int) unsigned");
        check(m.eval(helix::max(1, a)).as_uint64() == 0xffULL, "max(int, bv) unsigned");
    }

    std::cout << "[PASS] test_bool_bitwise_and_bv_unsigned_minmax\n";
}

void test_bv_overflow_underflow_and_ext_rotate_exhaustive() {
    for (unsigned w : {1u, 2u, 3u, 4u, 8u}) {
        helix::context c;
        helix::expr a = c.bv_const("a", w);
        helix::expr b = c.bv_const("b", w);

        // Compare every Z3-named no-overflow / no-underflow predicate against wide arithmetic!
        helix::expr sa = a.sext(w);
        helix::expr sb = b.sext(w);
        helix::expr ua = a.zext(w);
        helix::expr ub = b.zext(w);

        helix::expr smin = (w == 1) ? c.bv_val(1u, 2) : c.bv_val(~uint64_t{0}, w).sext(w).extract(2 * w - 1, 0);
        (void)smin;
        // Exact signed bounds in width 2*w: [-2^(w-1), 2^(w-1)-1]
        int64_t s_lo = -(1LL << (w - 1));
        int64_t s_hi = (1LL << (w - 1)) - 1;
        uint64_t u_hi = (1ULL << w) - 1;
        helix::expr lo_e = c.bv_val(s_lo, 2 * w);
        helix::expr hi_e = c.bv_val(s_hi, 2 * w);
        helix::expr uhi_e = c.bv_val(u_hi, 2 * w);

        helix::solver s(c, "QF_BV");
        helix::expr s_add = sa + sb;
        helix::expr u_add = ua + ub;
        helix::expr s_sub = sa - sb;
        helix::expr u_sub = ua - ub;
        helix::expr s_mul = sa * sb;
        helix::expr u_mul = ua * ub;
        helix::expr s_neg = -sa;

        s.add((helix::bvneg_no_overflow(a) != helix::sle(s_neg, hi_e)) ||
              (helix::bvadd_no_overflow(a, b, false) != helix::ule(u_add, uhi_e)) ||
              (helix::bvadd_no_overflow(a, b, true) != helix::sle(s_add, hi_e)) ||
              (helix::bvadd_no_underflow(a, b) != helix::sge(s_add, lo_e)) ||
              (helix::bvsub_no_overflow(a, b) != helix::sle(s_sub, hi_e)) ||
              (helix::bvsub_no_underflow(a, b, false) != helix::ule(b, a)) ||
              (helix::bvsub_no_underflow(a, b, true) != helix::sge(s_sub, lo_e)) ||
              (helix::bvmul_no_overflow(a, b, false) != helix::ule(u_mul, uhi_e)) ||
              (helix::bvmul_no_overflow(a, b, true) != helix::sle(s_mul, hi_e)) ||
              (helix::bvmul_no_underflow(a, b) != helix::sge(s_mul, lo_e)) ||
              (helix::bvsdiv_no_overflow(a, b) !=
               !((a == c.bv_val(uint64_t{1} << (w - 1), w)) && (b == ~c.bv_val(0u, w)))));
        check(s.check() == helix::unsat, "BV overflow/underflow exact at width " + std::to_string(w));

        // ext_rotate_left / ext_rotate_right exact check for all shift amounts 0..2*w
        if (w <= 4u) {
            helix::model m(c);
            uint64_t mask = (1ULL << w) - 1;
            for (uint64_t av = 0; av <= mask; ++av) {
                for (uint64_t nv = 0; nv <= mask; ++nv) {
                    uint64_t sh = nv % w;
                    uint64_t el = ((av << sh) | (sh ? (av >> (w - sh)) : 0)) & mask;
                    uint64_t er = ((av >> sh) | (sh ? (av << (w - sh)) : 0)) & mask;
                    helix::expr ea = c.bv_val(av, w);
                    helix::expr en = c.bv_val(nv, w);
                    check(m.eval(helix::ext_rotate_left(ea, en)).as_uint64() == el, "ext_rotate_left exact");
                    check(m.eval(helix::ext_rotate_right(ea, en)).as_uint64() == er, "ext_rotate_right exact");
                }
            }
        }
    }
    std::cout << "[PASS] test_bv_overflow_underflow_and_ext_rotate_exhaustive\n";
}

void test_mixed_int_real_and_eval_snapshot() {
    helix::context c;
    helix::expr i = c.int_const("i");
    helix::expr r = c.real_const("r");
    helix::solver s(c, "QF_LIRA");
    s.add(i == -7 && r == c.real_val(-3, 2));
    s.add(i + r == c.real_val(-17, 2));
    s.add(helix::to_int(r) == -2);
    s.add(!helix::is_int(r) && helix::is_int(c.real_val(-4, 2)));
    s.add(helix::min(i, r) == c.real_val(-7));
    s.add(helix::max(i, r) == c.real_val(-3, 2));
    s.add(helix::abs(r) == c.real_val(3, 2));
    check(s.check() == helix::sat, "QF_LIRA mixed Int/Real sat");

    helix::model m = s.get_model();
    s.reset(); // force snapshot evaluator!
    check(m.eval(i + r == c.real_val(-17, 2)).is_true(), "snapshot mixed i+r");
    check(m.eval(i - r == c.real_val(-11, 2)).is_true(), "snapshot mixed i-r");
    check(m.eval(i * r == c.real_val(21, 2)).is_true(), "snapshot mixed i*r");
    check(m.eval(helix::to_int(r)).get_numeral_int() == -2, "snapshot to_int(-1.5) == -2");
    check(m.eval(helix::to_int(c.real_val(3, 2))).get_numeral_int() == 1, "snapshot to_int(1.5) == 1");
    check(m.eval(helix::is_int(r)).is_false(), "snapshot is_int(-1.5) == false");
    check(m.eval(helix::is_int(c.real_val(-6, 3))).is_true(), "snapshot is_int(-2.0) == true");
    check(m.eval(i / 3).get_numeral_int() == -3, "snapshot div(-7, 3) == -3");
    check(m.eval(i % 3).get_numeral_int() == 2, "snapshot mod(-7, 3) == 2");
    check(m.eval(i / -3).get_numeral_int() == 3, "snapshot div(-7, -3) == 3");
    check(m.eval(helix::mod(i, -3)).get_numeral_int() == 2, "snapshot mod(-7, -3) == 2");
    check(m.eval(helix::rem(i, -3)).get_numeral_int() == -2, "snapshot rem(-7, -3) == -2");
    check(m.eval(helix::rem(7, c.int_val(-3))).get_numeral_int() == -1, "snapshot rem(7, -3) == -1");
    check(m.eval(c.real_val(-7, 2)).numerator().get_numeral_int() == -7, "numerator(-7/2)");
    check(m.eval(c.real_val(-7, 2)).denominator().get_numeral_int() == 2, "denominator(-7/2)");

    // Empty/singleton vector helpers
    helix::expr_vector empty(c);
    check(helix::mk_and(empty).is_true(), "mk_and empty == true");
    check(helix::mk_or(empty).is_false(), "mk_or empty == false");
    check(helix::mk_xor(empty).is_false(), "mk_xor empty == false");
    check(helix::sum(empty).get_numeral_int() == 0, "sum empty == 0");
    helix::expr_vector one(c);
    one.push_back(i);
    check(helix::eq(helix::sum(one), i), "sum singleton == i");

    // 128-bit BV via bv_val(sz, bits) LSB-first
    bool bits[128] = {};
    bits[0] = true;
    bits[7] = true;
    bits[127] = true;
    helix::expr b128 = c.bv_val(128u, bits);
    check(b128.get_sort().bv_size() == 128u, "128-bit BV sort");
    check(m.eval(b128.extract(7, 0)).as_uint64() == 0x81ULL, "128-bit LSB-first extract [7:0]");
    check(m.eval(b128.extract(127, 120)).as_uint64() == 0x80ULL, "128-bit LSB-first extract [127:120]");

    std::cout << "[PASS] test_mixed_int_real_and_eval_snapshot\n";
}

void test_mutually_recursive_dt_and_reset_assertions() {
    helix::context c;
    helix::sort I = c.int_sort();

    // Mutually recursive Tree / Forest using context::datatypes
    helix::constructors tree_cs(c);
    helix::symbol val_s = c.str_symbol("tval");
    helix::symbol kids_s = c.str_symbol("kids");
    helix::symbol tnames[2] = {val_s, kids_s};
    helix::sort tsorts[2] = {I, helix::sort(c)};
    unsigned trefs[2] = {0, 1}; // kids has sort Forest (index 1)
    tree_cs.add(c.str_symbol("Node"), c.str_symbol("is_Node"), 2, tnames, tsorts, trefs);

    helix::constructors forest_cs(c);
    forest_cs.add(c.str_symbol("NilF"), c.str_symbol("is_NilF"), 0, nullptr, nullptr, nullptr);
    helix::symbol hd_s = c.str_symbol("hd");
    helix::symbol tl_s = c.str_symbol("tl");
    helix::symbol fnames[2] = {hd_s, tl_s};
    helix::sort fsorts[2] = {helix::sort(c), helix::sort(c)};
    unsigned frefs[2] = {0, 1}; // hd: Tree (0), tl: Forest (1)
    forest_cs.add(c.str_symbol("ConsF"), c.str_symbol("is_ConsF"), 2, fnames, fsorts, frefs);

    helix::constructor_list tree_cl(tree_cs);
    helix::constructor_list forest_cl(forest_cs);
    helix::symbol dt_names[2] = {c.str_symbol("TreeR4"), c.str_symbol("ForestR4")};
    helix::constructor_list* cls[2] = {&tree_cl, &forest_cl};
    helix::sort_vector dts = c.datatypes(2, dt_names, cls);
    check(dts.size() == 2 && dts[0].is_datatype() && dts[1].is_datatype(), "mutual DT created");

    helix::func_decl node_c(c), node_t(c), nil_c(c), nil_t(c), cons_c(c), cons_t(c);
    helix::func_decl_vector node_a(c), nil_a(c), cons_a(c);
    tree_cs.query(0, node_c, node_t, node_a);
    forest_cs.query(0, nil_c, nil_t, nil_a);
    forest_cs.query(1, cons_c, cons_t, cons_a);

    helix::solver s(c, "ALL");
    helix::expr leaf = node_c(42, nil_c());
    helix::expr root = node_c(10, cons_c(leaf, nil_c()));
    s.add(node_a[0](root) == 10 && node_a[0](cons_a[0](node_a[1](root))) == 42);
    check(s.check() == helix::sat, "mutual DT sat");
    s.add(node_a[0](cons_a[0](node_a[1](root))) != 42);
    check(s.check() == helix::unsat, "mutual DT contradiction unsat");

    // reset_assertions clears assertions while keeping solver usable!
    s.reset_assertions();
    check(s.assertions().empty() && s.num_scopes() == 0, "reset_assertions cleared");
    s.add(node_a[0](root) == 10);
    check(s.check() == helix::sat, "mutual DT sat after reset_assertions");

    // Quantifier direct-arg shorthands & capture-avoiding substitute
    helix::expr x = c.int_const("x");
    helix::expr y = c.int_const("y");
    helix::expr z = c.int_const("z");
    helix::expr q = helix::forall(x, y, helix::exists(z, x + y == z));
    check(q.is_forall() && q.num_bound() == 2 && q.body().is_exists(), "forall/exists shorthands");
    helix::expr q2 = helix::forall(x, x + y > 0).substitute(y, x);
    check(q2.is_forall(), "capture-avoiding substitute stays forall");
    // Must not capture inner x: there exists y=x -> forall x'. x' + x > 0 is false when x = 0, x' = -1!
    helix::solver qs(c, "LIA");
    qs.add(x == 0 && q2);
    check(qs.check() != helix::sat, "capture-avoiding substitute preserves semantics");

    std::cout << "[PASS] test_mutually_recursive_dt_and_reset_assertions\n";
}

void test_12_thread_mega_stress() {
    std::atomic<int> failures{0};
    std::vector<std::thread> threads;
    constexpr int NUM_THREADS = 12;
    constexpr int ITERS = 50;
    for (int tid = 0; tid < NUM_THREADS; ++tid) {
        threads.emplace_back([tid, &failures]() {
            try {
                for (int it = 0; it < ITERS; ++it) {
                    int v = tid * 97 + it + 1;
                    helix::context c;
                    switch (it % 6) {
                        case 0: { // BV min/max/mod/overflow
                            helix::solver s(c, "QF_BV");
                            helix::expr a = c.bv_const("a", 8), b = c.bv_const("b", 8);
                            s.add(a == static_cast<unsigned>(v & 0xff) && b == 0xfdu);
                            s.add(helix::min(a, b) != helix::ite(helix::ule(a, b), a, b) ||
                                  helix::mod(a, b) != (a % b));
                            if (s.check() != helix::unsat) ++failures;
                            break;
                        }
                        case 1: { // Bool &, |, nand, nor, xnor
                            helix::solver s(c, "QF_UF");
                            helix::expr p = c.bool_const("p"), q = c.bool_const("q");
                            s.add(helix::nand(p, q) != !(p & q) || helix::nor(p, q) != !(p | q));
                            if (s.check() != helix::unsat) ++failures;
                            break;
                        }
                        case 2: { // LIA rem + qe_model_project
                            helix::solver s(c, "QF_LIA");
                            helix::expr x = c.int_const("x"), y = c.int_const("y");
                            helix::expr body = (x + y <= v) && (x >= 0) && (y >= 0) && (helix::rem(y, -5) <= 0);
                            s.add(body);
                            if (s.check() != helix::sat) { ++failures; break; }
                            helix::model m = s.get_model();
                            helix::expr_vector bs(c); bs.push_back(y);
                            helix::expr proj = helix::qe_model_project(m, bs, body);
                            if (!m.eval(proj).is_true()) ++failures;
                            break;
                        }
                        case 3: { // QF_UF congruence + units + trail
                            helix::solver s(c, "QF_UF");
                            helix::sort U = c.uninterpreted_sort("U");
                            helix::func_decl f = helix::function("f", U, U);
                            helix::expr a = c.constant("a", U), b = c.constant("b", U);
                            s.add(a == b && f(a) == f(b));
                            helix::array<unsigned> lvls;
                            if (s.check() != helix::sat || s.trail(lvls).size() != lvls.size() ||
                                s.congruence_explain(a, b).is_false()) ++failures;
                            break;
                        }
                        case 4: { // solver::translate + define-fun to_smt2
                            helix::solver s1(c);
                            std::string src = "(set-logic QF_LIA)\n(define-fun g ((x Int)) Int (+ x 5))\n"
                                              "(declare-const a Int)\n(assert (= (g a) " + std::to_string(v + 5) + "))\n";
                            s1.from_string(src.c_str());
                            helix::context c2;
                            helix::solver s2(c2, s1, helix::solver::translate{});
                            if (s2.check() != helix::sat) ++failures;
                            break;
                        }
                        case 5: { // Mixed Int/Real + stale snapshot
                            helix::solver s(c, "QF_LIRA");
                            helix::expr i = c.int_const("i"), r = c.real_const("r");
                            s.add(i == v && r == c.real_val(1, 2));
                            if (s.check() != helix::sat) { ++failures; break; }
                            helix::model m = s.get_model();
                            s.reset();
                            if (!m.eval(i + r == c.real_val(2 * v + 1, 2)).is_true()) ++failures;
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
    check(failures.load() == 0, "12-thread mega stress failed");
    std::cout << "[PASS] test_12_thread_mega_stress (12 threads x 50 solves = 600 solves)\n";
}

} // namespace

int run_cpp_api_parity_r4_tests() {
    test_bool_bitwise_and_bv_unsigned_minmax();
    test_bv_overflow_underflow_and_ext_rotate_exhaustive();
    test_mixed_int_real_and_eval_snapshot();
    test_mutually_recursive_dt_and_reset_assertions();
    test_12_thread_mega_stress();
    std::cout << "All round-4 C++20 API parity tests passed!\n";
    return 0;
}

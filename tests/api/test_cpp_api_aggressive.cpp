#include <helix/helix++.h>

#include <atomic>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <random>
#include <sstream>
#include <string>
#include <thread>
#include <vector>

namespace {

void check(bool cond, const std::string& msg) {
    if (!cond) {
        std::cerr << "FAIL: " << msg << "\n";
        std::abort();
    }
}

int64_t to_signed(uint64_t x, unsigned w) {
    uint64_t mask = (w == 64) ? ~0ULL : ((1ULL << w) - 1ULL);
    x &= mask;
    if (w == 64) return static_cast<int64_t>(x);
    uint64_t sign_bit = 1ULL << (w - 1);
    if (x & sign_bit) return static_cast<int64_t>(x) - static_cast<int64_t>(1ULL << w);
    return static_cast<int64_t>(x);
}

// Exhaustive exact truth-table test over all pairs (a, b) for widths w = 1, 2, 3, 4
// covering every Z3-named BV overflow/underflow, reduction, and dynamic rotate helper.
void test_bv_semantics_exhaustive() {
    helix::context c;
    helix::solver s(c, "QF_BV");
    for (unsigned w = 1; w <= 4; ++w) {
        uint64_t card = 1ULL << w;
        uint64_t mask = card - 1ULL;
        int64_t smin = -(1LL << (w - 1));
        int64_t smax = (1LL << (w - 1)) - 1LL;

        for (uint64_t a = 0; a < card; ++a) {
            helix::expr ea = c.bv_val(a, w);
            int64_t sa = to_signed(a, w);

            bool exp_neg_no_ov = (-sa >= smin && -sa <= smax);
            bool exp_redand = (a == mask);
            bool exp_redor = (a != 0);

            s.push();
            s.add(helix::bvneg_no_overflow(ea) == exp_neg_no_ov);
            s.add(helix::bvredand(ea) == c.bv_val(exp_redand ? 1u : 0u, 1));
            s.add(helix::bvredor(ea) == c.bv_val(exp_redor ? 1u : 0u, 1));
            for (unsigned bi = 0; bi < w; ++bi) {
                bool bit = ((a >> bi) & 1ULL) != 0;
                s.add(ea.bit2bool(bi) == bit);
            }
            check(s.check() == helix::sat, "bv unary exhaustive w=" + std::to_string(w) + " a=" + std::to_string(a));
            s.pop();

            for (uint64_t b = 0; b < card; ++b) {
                helix::expr eb = c.bv_val(b, w);
                int64_t sb = to_signed(b, w);

                bool exp_uadd_no_ov = (a + b) <= mask;
                bool exp_sadd_no_ov = (sa + sb) <= smax;
                bool exp_sadd_no_un = (sa + sb) >= smin;
                bool exp_ssub_no_ov = (sa - sb) <= smax;
                bool exp_ssub_no_un = (sa - sb) >= smin;
                bool exp_usub_no_un = a >= b;
                bool exp_umul_no_ov = (a * b) <= mask;
                bool exp_smul_no_ov = (sa * sb) <= smax;
                bool exp_smul_no_un = (sa * sb) >= smin;
                bool exp_sdiv_no_ov = !(sa == smin && sb == -1);

                unsigned sh = static_cast<unsigned>(b % w);
                uint64_t exp_rotl = ((a << sh) | (sh == 0 ? 0ULL : (a >> (w - sh)))) & mask;
                uint64_t exp_rotr = ((a >> sh) | (sh == 0 ? 0ULL : (a << (w - sh)))) & mask;

                s.push();
                s.add(helix::bvadd_no_overflow(ea, eb, false) == exp_uadd_no_ov);
                s.add(helix::bvadd_no_overflow(ea, eb, true) == exp_sadd_no_ov);
                s.add(helix::bvadd_no_underflow(ea, eb) == exp_sadd_no_un);
                s.add(helix::bvsub_no_overflow(ea, eb) == exp_ssub_no_ov);
                s.add(helix::bvsub_no_underflow(ea, eb, true) == exp_ssub_no_un);
                s.add(helix::bvsub_no_underflow(ea, eb, false) == exp_usub_no_un);
                s.add(helix::bvmul_no_overflow(ea, eb, false) == exp_umul_no_ov);
                s.add(helix::bvmul_no_overflow(ea, eb, true) == exp_smul_no_ov);
                s.add(helix::bvmul_no_underflow(ea, eb) == exp_smul_no_un);
                s.add(helix::bvsdiv_no_overflow(ea, eb) == exp_sdiv_no_ov);
                s.add(helix::ext_rotate_left(ea, eb) == exp_rotl);
                s.add(helix::ext_rotate_right(ea, eb) == exp_rotr);
                // Also verify bv*o consistency with Z3 no_overflow/no_underflow
                s.add(helix::bvuaddo(ea, eb) == !exp_uadd_no_ov);
                s.add(helix::bvsaddo(ea, eb) == (!exp_sadd_no_ov || !exp_sadd_no_un));
                s.add(helix::bvusubo(ea, eb) == !exp_usub_no_un);
                s.add(helix::bvssubo(ea, eb) == (!exp_ssub_no_ov || !exp_ssub_no_un));
                s.add(helix::bvumulo(ea, eb) == !exp_umul_no_ov);
                s.add(helix::bvsmulo(ea, eb) == (!exp_smul_no_ov || !exp_smul_no_un));
                s.add(helix::bvsdivo(ea, eb) == !exp_sdiv_no_ov);
                check(s.check() == helix::sat,
                      "bv binary exhaustive w=" + std::to_string(w) + " a=" + std::to_string(a) +
                          " b=" + std::to_string(b));
                s.pop();
            }
        }
    }

    // Check non-power-of-two width (w = 5) and wide width (w = 32) dynamic rotate + no-overflow
    {
        helix::expr x5 = c.bv_const("x5", 5);
        helix::expr n5 = c.bv_const("n5", 5);
        s.push();
        s.add(x5 == 0b10110u);
        s.add(n5 == 7u); // 7 % 5 == 2
        s.add(x5.ext_rotate_left(n5) != 0b11010u);
        check(s.check() == helix::unsat, "w=5 ext_rotate_left by 7 == rotl 2");
        s.pop();

        s.push();
        s.add(x5 == 0b10110u);
        s.add(n5 == 7u);
        s.add(x5.ext_rotate_right(n5) != 0b10101u);
        check(s.check() == helix::unsat, "w=5 ext_rotate_right by 7 == rotr 2");
        s.pop();

        helix::expr x32 = c.bv_const("x32", 32);
        helix::expr y32 = c.bv_const("y32", 32);
        s.push();
        s.add(x32 == 0x80000000u);
        s.add(y32 == 0xffffffffu);
        s.add(helix::bvsdiv_no_overflow(x32, y32));
        check(s.check() == helix::unsat, "32-bit INT_MIN / -1 overflows");
        s.pop();
    }
    std::cout << "[PASS] test_bv_semantics_exhaustive\n";
}

void test_new_z3pp_apis() {
    helix::context c;

    // 1. constructors / constructor_list / context::datatype / datatypes / sort::constructors/recognizers / func_decl::accessors
    {
        helix::constructors cs(c);
        cs.add(c.str_symbol("Empty"), c.str_symbol("is-Empty"), 0, nullptr, nullptr);
        helix::symbol fn[2] = {c.str_symbol("val"), c.str_symbol("next")};
        helix::sort fs[2] = {c.int_sort(), helix::sort()};
        unsigned refs[2] = {0, 0};
        cs.add(c.str_symbol("Node"), c.str_symbol("is-Node"), 2, fn, fs, refs);
        helix::sort list_s = c.datatype(c.str_symbol("IList"), cs);
        check(list_s.is_datatype() && list_s.id() > 0, "datatype via constructors");

        helix::func_decl c_node, t_node;
        helix::func_decl_vector accs(c);
        cs.query(1, c_node, t_node, accs);
        check(accs.size() == 2, "query node accessors");
        check(list_s.constructors().size() == 2, "sort::constructors()");
        check(list_s.recognizers().size() == 2, "sort::recognizers()");
        check(c_node.accessors().size() == 2, "func_decl::accessors()");
        check(c_node.accessors()[0] == accs[0] && c_node.accessors()[1] == accs[1], "accessor match");

        // Mutually recursive via context::datatypes + constructor_list
        helix::constructors tc(c), fc(c);
        helix::symbol tf[2] = {c.str_symbol("tv"), c.str_symbol("tk")};
        helix::sort ts[2] = {c.int_sort(), helix::sort()};
        unsigned tr[2] = {0, 1};
        tc.add(c.str_symbol("mkT"), c.str_symbol("is-mkT"), 2, tf, ts, tr);
        fc.add(c.str_symbol("nilF"), c.str_symbol("is-nilF"), 0, nullptr, nullptr);
        helix::symbol ff[2] = {c.str_symbol("fh"), c.str_symbol("ft")};
        helix::sort fss[2] = {helix::sort(), helix::sort()};
        unsigned fr[2] = {0, 1};
        fc.add(c.str_symbol("consF"), c.str_symbol("is-consF"), 2, ff, fss, fr);
        helix::constructor_list cl_t(tc), cl_f(fc);
        helix::constructor_list* cls[2] = {&cl_t, &cl_f};
        helix::symbol dnames[2] = {c.str_symbol("T"), c.str_symbol("F")};
        helix::sort_vector mr = c.datatypes(2, dnames, cls);
        check(mr.size() == 2 && mr[0].is_datatype() && mr[1].is_datatype(), "context::datatypes mutual");

        helix::solver s(c, "ALL");
        helix::expr nd = c_node(c.int_val(42), list_s.constructors()[0]());
        s.add(t_node(nd));
        s.add(accs[0](nd) == 42);
        check(s.check() == helix::sat, "datatype node solve sat");
    }

    // 2. context::variable, expr::index, pattern inspection, substitute_vars
    {
        helix::sort I = c.int_sort();
        helix::func_decl f = c.function("f_pat", I, I);
        helix::expr v0 = c.variable(0, I);
        helix::expr v1 = c.variable(1, I);
        check(v0.is_var() && v0.index() == 0, "variable 0 index");
        check(v1.is_var() && v1.index() == 1, "variable 1 index");

        helix::expr_vector to(c);
        to.push_back(c.int_val(11));
        to.push_back(c.int_val(22));
        helix::expr sv = (v0 + v1).substitute_vars(to).simplify();
        check(sv.get_numeral_int() == 33, "substitute_vars 11+22==33");

        helix::expr pat_e = f(v0);
        Helix_ast pat_terms[1] = {pat_e};
        Helix_pattern pat = Helix_mk_pattern(c, 1, pat_terms);
        Helix_sort ds[1] = {I};
        Helix_symbol dn[1] = {c.str_symbol("x")};
        helix::expr body_e = (f(v0) == v0);
        helix::expr q(c, Helix_mk_forall(c, 0, 1, &pat, 1, ds, dn, body_e));
        check(q.is_forall() && q.num_patterns() == 1, "quantifier num_patterns == 1");
        check(q.pattern(0).to_string().find("f_pat") != std::string::npos, "quantifier pattern(0)");
    }

    // 3. expr::args, begin/end, hi/lo, num_parameters, update, numerals (binary/double/i64/u64)
    {
        helix::expr x = c.bv_const("bx", 16);
        helix::expr y = c.bv_const("by", 16);
        helix::expr ex = x.extract(11, 4);
        check(ex.hi() == 11 && ex.lo() == 4, "extract hi/lo");
        check(ex.decl().num_parameters() == 2, "extract decl num_parameters == 2");

        helix::expr sum_xy = x + y;
        check(sum_xy.args().size() == 2, "expr::args() size 2");
        unsigned iter_cnt = 0;
        for (helix::expr a : sum_xy) {
            check(a.is_bv(), "expr iterator arg is bv");
            ++iter_cnt;
        }
        check(iter_cnt == 2, "expr range-for count == 2");

        helix::expr_vector new_args(c);
        new_args.push_back(c.bv_val(3u, 16));
        new_args.push_back(c.bv_val(4u, 16));
        check(sum_xy.update(new_args).simplify().as_uint64() == 7ULL, "update(expr_vector)");
        helix::expr arr_args[2] = {c.bv_val(5u, 16), c.bv_val(6u, 16)};
        check(sum_xy.update(2, arr_args).simplify().as_int64() == 11, "update(n, ptr)");

        std::string bin;
        check(c.bv_val(0u, 8).as_binary(bin) && bin == "0", "as_binary(0) == 0");
        check(c.bv_val(5u, 8).as_binary(bin) && bin == "101", "as_binary(5) == 101");
        check(c.bv_val(255u, 8).as_binary(bin) && bin == "11111111", "as_binary(255)");
        double dv = 0.0;
        check(c.real_val(3, 2).is_numeral(dv) && dv == 1.5, "is_numeral(double) 3/2 == 1.5");
        check(c.real_val(5, 4).as_double() == 1.25, "as_double() 5/4 == 1.25");
    }

    // 4. PB constraints (pble/pbge/pbeq/atmost/atleast), min/max, array-backed sets
    {
        helix::expr b0 = c.bool_const("pb0");
        helix::expr b1 = c.bool_const("pb1");
        helix::expr b2 = c.bool_const("pb2");
        helix::expr_vector bs(c);
        bs.push_back(b0);
        bs.push_back(b1);
        bs.push_back(b2);
        int coeffs[3] = {2, 3, 5};
        helix::solver s(c, "QF_LIA");
        s.add(helix::pbeq(bs, coeffs, 7));
        s.add(helix::pble(bs, coeffs, 8));
        s.add(helix::pbge(bs, coeffs, 7));
        s.add(helix::atmost(bs, 2));
        s.add(helix::atleast(bs, 2));
        check(s.check() == helix::sat, "PB constraints sat");
        helix::model m = s.get_model();
        check(m.eval(b0).is_true() && !m.eval(b1).is_true() && m.eval(b2).is_true(), "unique PB model 2+5==7");

        helix::expr_vector empty_bs(c);
        s.push();
        s.add(helix::atleast(empty_bs, 1));
        check(s.check() == helix::unsat, "empty atleast 1 unsat");
        s.pop();

        // min / max on Int and signed BV
        helix::expr ix = c.int_const("mx"), iy = c.int_const("my");
        s.push();
        s.add(ix == 3 && iy == 9);
        s.add(helix::min(ix, iy) != 3 || helix::max(ix, iy) != 9 || helix::min(1, ix) != 1 || helix::max(10, iy) != 10);
        check(s.check() == helix::unsat, "min/max Int exact");
        s.pop();

        // Array-backed sets
        helix::solver ss(c, "AUFLIA");
        helix::expr st = helix::empty_set(c.int_sort());
        st = helix::set_add(st, c.int_val(1));
        st = helix::set_add(st, c.int_val(2));
        st = helix::set_del(st, c.int_val(1));
        ss.add(!helix::set_member(c.int_val(2), st) || helix::set_member(c.int_val(1), st));
        check(ss.check() == helix::unsat, "set_add/del/member exact");
        ss.push();
        ss.add(!helix::set_member(c.int_val(99), helix::full_set(c.int_sort())));
        check(ss.check() == helix::unsat, "full_set contains everything");
        ss.pop();

        // ast_vector_tpl contains / clear
        check(bs.contains(b1) && !bs.contains(c.bool_const("nope")), "expr_vector::contains");
        bs.clear();
        check(bs.empty(), "expr_vector::clear");
    }
    std::cout << "[PASS] test_new_z3pp_apis\n";
}

void test_randomized_bv_fuzz_and_self_check() {
    std::mt19937_64 rng(0xC0FFEE12345678ULL);
    int sat_count = 0, unsat_count = 0;

    for (int trial = 0; trial < 200; ++trial) {
        helix::context c;
        unsigned w = std::vector<unsigned>{4, 8, 12, 16}[rng() % 4];
        std::vector<helix::expr> vars;
        for (int i = 0; i < 4; ++i) {
            vars.push_back(c.bv_const("v" + std::to_string(i), w));
        }

        auto gen_bv = [&](auto&& self, int depth) -> helix::expr {
            if (depth == 0 || (rng() % 4 == 0)) {
                if (rng() % 3 == 0) return c.bv_val(static_cast<uint64_t>(rng() % (1ULL << std::min(w, 16u))), w);
                return vars[rng() % vars.size()];
            }
            helix::expr a = self(self, depth - 1);
            helix::expr b = self(self, depth - 1);
            switch (rng() % 18) {
                case 0: return a + b;
                case 1: return a - b;
                case 2: return a * b;
                case 3: return a & b;
                case 4: return a | b;
                case 5: return a ^ b;
                case 6: return ~a;
                case 7: return -a;
                case 8: return helix::nand(a, b);
                case 9: return helix::nor(a, b);
                case 10: return helix::xnor(a, b);
                case 11: return helix::shl(a, b);
                case 12: return helix::lshr(a, b);
                case 13: return helix::ashr(a, b);
                case 14: return a.ext_rotate_left(b);
                case 15: return a.ext_rotate_right(b);
                case 16: return helix::ite(helix::ult(a, b), a, b);
                default: return helix::concat(a.extract(w - 1, w / 2), b.extract((w / 2) - 1, 0));
            }
        };

        helix::solver s(c, "QF_BV");
        helix::expr_vector asserted(c);
        int n_assert = 2 + static_cast<int>(rng() % 3);
        for (int k = 0; k < n_assert; ++k) {
            helix::expr l = gen_bv(gen_bv, 2);
            helix::expr r = gen_bv(gen_bv, 2);
            helix::expr pred;
            switch (rng() % 8) {
                case 0: pred = (l == r); break;
                case 1: pred = (l != r); break;
                case 2: pred = helix::ult(l, r); break;
                case 3: pred = helix::ule(l, r); break;
                case 4: pred = helix::slt(l, r); break;
                case 5: pred = helix::sge(l, r); break;
                case 6: pred = helix::bvadd_no_overflow(l, r, (rng() % 2) != 0); break;
                default: pred = (helix::bvredor(l) == 1u); break;
            }
            s.add(pred);
            asserted.push_back(pred);
        }

        auto res = s.check();
        if (res == helix::sat) {
            ++sat_count;
            helix::model m = s.get_model();
            for (const helix::expr& e : asserted) {
                check(m.eval(e).is_true(), "BV fuzz model violates asserted expr on trial " + std::to_string(trial));
            }
            // Verify to_smt2 round-trip parses cleanly
            std::string smt2 = s.to_smt2();
            helix::solver s2(c);
            s2.from_string(smt2.c_str());
            check(s2.check() == helix::sat, "BV fuzz to_smt2 round-trip changed SAT on trial " + std::to_string(trial));
        } else if (res == helix::unsat) {
            ++unsat_count;
            std::string smt2 = s.to_smt2();
            helix::solver s2(c);
            s2.from_string(smt2.c_str());
            check(s2.check() == helix::unsat, "BV fuzz to_smt2 round-trip changed UNSAT on trial " + std::to_string(trial));
        }
    }
    check(sat_count > 10 && unsat_count > 10,
          "expected mix of SAT/UNSAT in BV fuzz (got sat=" + std::to_string(sat_count) +
              " unsat=" + std::to_string(unsat_count) + ")");
    std::cout << "[PASS] test_randomized_bv_fuzz_and_self_check (sat=" << sat_count
              << ", unsat=" << unsat_count << ")\n";
}

void test_incremental_push_pop_and_adversarial_no_except() {
    // 1. 40-round push/pop + assumptions + cores + model snapshot fallback
    {
        helix::config cfg;
        cfg.set("unsat_core", true);
        helix::context c(cfg);
        helix::solver s(c, "QF_LIA");
        helix::expr x = c.int_const("x");
        helix::expr y = c.int_const("y");
        s.add(x >= 0 && y >= 0, "base_nonneg");

        for (int i = 0; i < 40; ++i) {
            s.push();
            s.add(x == i, "eq_x");
            s.add(y == (i * 2 + 1), "eq_y");
            check(s.check() == helix::sat, "inc sat");
            helix::model m = s.get_model();
            check(m.eval(x + y).get_numeral_int() == (3 * i + 1), "inc eval x+y");

            // Push conflict and verify snapshot fallback on m still gives original x
            s.push();
            s.add(x < 0, "neg_x");
            check(s.check() == helix::unsat, "inc conflict unsat");
            check(s.unsat_core().size() >= 2, "inc core >= 2");
            check(m.eval(x).get_numeral_int() == i, "inc snapshot x preserved");
            s.pop();
            check(s.num_scopes() == 1, "inc scope 1");
            s.pop();
            check(s.num_scopes() == 0, "inc scope 0");
        }
    }

    // 2. Adversarial error paths with exceptions disabled (zero crashes, zero leaks)
    {
        helix::context c;
        c.set_enable_exceptions(false);
        helix::solver s(c, "QF_LIA");
        s.add(c.bool_val(false));
        check(s.check() == helix::unsat, "false unsat");
        check(!s.get_model(), "get_model on unsat returns null");
        check(c.check_error() == HELIX_EXCEPTION, "error code set for get_model on unsat");
        Helix_context_reset_error_code(c);

        check(c.parse_string("(assert (+ 1").empty(), "bad parse returns empty");
        check(c.check_error() == HELIX_PARSER_ERROR, "bad parse error code");
        Helix_context_reset_error_code(c);

        check(c.parse_file("/nonexistent/helix_missing_file.smt2").empty(), "missing file returns empty");
        check(c.check_error() == HELIX_FILE_ACCESS_ERROR, "missing file error code");
        Helix_context_reset_error_code(c);

        helix::expr x = c.int_const("x");
        std::string bin;
        check(!c.int_val(-5).as_binary(bin), "negative as_binary fails cleanly");
        Helix_context_reset_error_code(c);
        check(!c.real_val(3, 2).as_binary(bin), "non-integral as_binary fails cleanly");
        Helix_context_reset_error_code(c);
        (void)x;

        helix::ast_map mp(c);
        check(!mp.find(x), "missing key in ast_map returns null");
        Helix_context_reset_error_code(c);

        // Stale model complex eval fails cleanly without throwing
        s.reset();
        s.add(x == 7);
        check(s.check() == helix::sat, "sat for stale check");
        helix::model m = s.get_model();
        s.push();
        helix::expr stale = m.eval(x + 1);
        check(static_cast<bool>(stale) && stale.get_numeral_int() == 8, "stale complex eval uses snapshot");
        check(c.check_error() == HELIX_OK, "stale complex eval no error");
    }
    std::cout << "[PASS] test_incremental_push_pop_and_adversarial_no_except\n";
}

void test_multithreaded_multi_theory_stress() {
    std::atomic<int> failures{0};
    std::vector<std::thread> threads;
    for (int tid = 0; tid < 8; ++tid) {
        threads.emplace_back([tid, &failures]() {
            try {
                for (int iter = 0; iter < 20; ++iter) {
                    int val = tid * 100 + iter;
                    helix::config cfg;
                    cfg.set("unsat_core", true);
                    cfg.set("proof", true);
                    cfg.set("interpolants", true);
                    helix::context c(cfg);

                    switch (iter % 5) {
                        case 0: { // QF_BV + proof + interpolants (exercises bv_to_int model backfill)
                            helix::solver s(c, "QF_BV");
                            helix::expr a = c.bv_const("a", 16);
                            helix::expr b = c.bv_const("b", 16);
                            s.add(a == static_cast<unsigned>(val) && (a + b) == static_cast<unsigned>(val + 77));
                            s.add(helix::bvadd_no_overflow(a, b, false));
                            if (s.check() != helix::sat) { ++failures; break; }
                            helix::model m = s.get_model();
                            if (m.eval(b).as_uint64() != 77ULL ||
                                m.eval(a + b).as_uint64() != static_cast<uint64_t>(val + 77) ||
                                !m.eval(helix::bvadd_no_overflow(a, b, false)).is_true() ||
                                m.to_string().find("(as @") != std::string::npos) {
                                ++failures;
                            }
                            break;
                        }
                        case 1: { // QF_LIA + proof + core
                            helix::solver s(c, "QF_LIA");
                            helix::expr x = c.int_const("x");
                            s.add(x > val, "c1");
                            s.add(x < val, "c2");
                            if (s.check() != helix::unsat || s.unsat_core().size() != 2 || s.proof_string().empty())
                                ++failures;
                            break;
                        }
                        case 2: { // QF_ABV
                            helix::solver s(c, "QF_ABV");
                            helix::sort bv8 = c.bv_sort(8);
                            helix::expr arr = helix::const_array(bv8, c.bv_val(0u, 8));
                            helix::expr i = c.bv_const("i", 8);
                            helix::expr j = c.bv_const("j", 8);
                            arr = helix::store(arr, i, 55u);
                            s.add(i == j && arr[j] != 55u);
                            if (s.check() != helix::unsat) ++failures;
                            break;
                        }
                        case 3: { // QF_LIA interpolants
                            helix::solver s(c, "QF_LIA");
                            helix::expr x = c.int_const("x");
                            helix::expr y = c.int_const("y");
                            helix::expr_vector parts(c);
                            parts.push_back(x >= y && y >= val);
                            parts.push_back(x <= val - 1);
                            s.add(parts);
                            if (s.check() != helix::unsat || s.interpolants(parts, {0, 1}).size() != 1) ++failures;
                            break;
                        }
                        case 4: { // QF_UF + cross-context translate
                            helix::solver s(c, "QF_UF");
                            helix::sort U = c.uninterpreted_sort("U");
                            helix::func_decl f = c.function("f", U, U);
                            helix::expr u1 = c.constant("u1", U);
                            helix::expr u2 = c.constant("u2", U);
                            s.add(u1 == u2 && f(u1) != f(u2));
                            if (s.check() != helix::unsat) ++failures;
                            helix::context c2;
                            helix::expr tr = (f(u1) == u2).translate(c2);
                            if (!tr.is_bool()) ++failures;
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
    check(failures.load() == 0, "multithreaded multi-theory stress had failures");
    std::cout << "[PASS] test_multithreaded_multi_theory_stress (8 threads x 20 solves)\n";
}

} // namespace

int run_cpp_api_aggressive_tests() {
    test_bv_semantics_exhaustive();
    test_new_z3pp_apis();
    test_randomized_bv_fuzz_and_self_check();
    test_incremental_push_pop_and_adversarial_no_except();
    test_multithreaded_multi_theory_stress();
    std::cout << "All aggressive C++20 API tests passed!\n";
    return 0;
}

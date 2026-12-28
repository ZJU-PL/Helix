#include "logic/smtlib_constants.hpp"
#include "logic/theory.hpp"
#include "sygus/find_synth.hpp"
#include "sygus/sygus_grammar.hpp"
#include "sygus/sygus_grammar_cons.hpp"
#include "sygus/sygus_sampler.hpp"
#include "theory/fp/fp_value.hpp"

#include <cstdlib>
#include <iostream>
#include <string>
#include <unordered_set>
#include <vector>

using namespace helix;
using namespace helix::sygus;

#define FS_CHECK(cond)                                                                      \
    do {                                                                                    \
        if (!(cond)) {                                                                      \
            std::cerr << "CHECK FAILED at " << __FILE__ << ":" << __LINE__ << ": " #cond    \
                      << "\n";                                                              \
            std::exit(1);                                                                   \
        }                                                                                   \
    } while (0)

static int g_passed = 0;

static Term* mk_bin(Theory& th, std::string_view op, Term* a, Term* b) {
    Term* args[2] = {a, b};
    return th.term(op, args);
}

// ---------------------------------------------------------------------------
// 1. Multi-theory boundary-biased SygusSampler + partiality guards
// ---------------------------------------------------------------------------
static void test_sampler_multi_theory_and_partiality() {
    Theory th;
    th.set_logic(Logics::all_logic());

    // Declare a recursive List datatype for DT sampling tests.
    SortSymbol* list_sym = th.declare_datatype_symbol("List", 0);
    Sort* list_sort = th.get_sort("List");
    std::vector<DataTypeConstructor> ctors;
    {
        DataTypeConstructor nil_c;
        nil_c.name = th.intern_string("nil");
        ctors.push_back(std::move(nil_c));

        DataTypeConstructor cons_c;
        cons_c.name = th.intern_string("cons");
        cons_c.selectors = {th.intern_string("hd"), th.intern_string("tl")};
        cons_c.selector_sorts = {th.int_sort(), list_sort};
        ctors.push_back(std::move(cons_c));
    }
    th.register_datatype_constructors(list_sym, {}, std::move(ctors));

    Sort* bv4 = th.get_bitvec_sort(4);
    Sort* bv128 = th.get_bitvec_sort(128);
    Sort* fp16 = th.get_fp_sort(5, 11);
    Sort* arr_ii = th.get_array_sort(th.int_sort(), th.int_sort());
    th.declare_sort("U", 0);
    Sort* usort = th.get_sort("U");
    FS_CHECK(usort != nullptr);

    TermVariable* v_bool = th.create_term_variable("b", th.bool_sort());
    TermVariable* v_int = th.create_term_variable("i", th.int_sort());
    TermVariable* v_real = th.create_term_variable("r", th.real_sort());
    TermVariable* v_bv4 = th.create_term_variable("x4", bv4);
    TermVariable* v_bv128 = th.create_term_variable("x128", bv128);
    TermVariable* v_str = th.create_term_variable("s", th.get_string_sort());
    TermVariable* v_fp = th.create_term_variable("f", fp16);
    TermVariable* v_rm = th.create_term_variable("rm", th.rm_sort());
    TermVariable* v_dt = th.create_term_variable("xs", list_sort);
    TermVariable* v_arr = th.create_term_variable("a", arr_ii);
    TermVariable* v_u = th.create_term_variable("u", usort);

    std::vector<TermVariable*> all_vars = {
        v_bool, v_int, v_real, v_bv4, v_bv128, v_str, v_fp, v_rm, v_dt, v_arr, v_u
    };

    SamplerOptions sopts;
    sopts.seed = 42;
    sopts.num_points = 32;
    SygusSampler sampler(th, sopts);
    sampler.initialize(all_vars, 32);
    FS_CHECK(sampler.num_points() == 32);

    // Every generated coordinate across all 11 sorts must be valid.
    for (size_t p = 0; p < sampler.num_points(); ++p) {
        const auto& pt = sampler.samples().point(p);
        FS_CHECK(pt.size() == all_vars.size());
        for (size_t k = 0; k < pt.size(); ++k) {
            FS_CHECK(pt[k].is_valid());
        }
    }

    // Verify key boundary values are present in boundary pools.
    {
        const auto& ib = sampler.boundary_values(th.int_sort());
        bool has0 = false, has1 = false, hasm1 = false;
        for (const auto& v : ib) {
            if (v.is_int64() && v.as_i64() == 0) has0 = true;
            if (v.is_int64() && v.as_i64() == 1) has1 = true;
            if (v.is_int64() && v.as_i64() == -1) hasm1 = true;
        }
        FS_CHECK(has0 && has1 && hasm1);

        const auto& bvb = sampler.boundary_values(bv4);
        bool has_zero = false, has_all1 = false, has_mins = false, has_maxs = false;
        for (const auto& v : bvb) {
            if (v.is_fast_bv() && v.bv_u64() == 0) has_zero = true;
            if (v.is_fast_bv() && v.bv_u64() == 0xF) has_all1 = true;
            if (v.is_fast_bv() && v.bv_u64() == 0x8) has_mins = true;
            if (v.is_fast_bv() && v.bv_u64() == 0x7) has_maxs = true;
        }
        FS_CHECK(has_zero && has_all1 && has_mins && has_maxs);

        const auto& sb = sampler.boundary_values(th.get_string_sort());
        bool has_empty = false, has_a = false, has_0 = false;
        for (const auto& v : sb) {
            if (v.is_string() && v.as_string().empty()) has_empty = true;
            if (v.is_string() && v.as_string() == strings::UString::from_ascii("a")) has_a = true;
            if (v.is_string() && v.as_string() == strings::UString::from_ascii("0")) has_0 = true;
        }
        FS_CHECK(has_empty && has_a && has_0);

        const auto& fpb = sampler.boundary_values(fp16);
        FS_CHECK(fpb.size() >= 10); // NaN, +-0, +-Inf, +-1, min/max normal/subnormal
    }

    // Finite-domain termination: 1 Bool variable has only 2 distinct points.
    {
        SygusSampler bool_sampler(th, sopts);
        TermVariable* b1[1] = {v_bool};
        bool_sampler.initialize(b1, 64);
        FS_CHECK(bool_sampler.num_points() == 2);
    }

    // Partiality guard checks:
    //   div 0, mod 0, / 0.0, fp.min(+0,-0), fp.max(+0,-0), fp.to_sbv(NaN), fp.to_ubv(NaN),
    //   fp.to_real(NaN), and wrong-constructor DT selector hd(nil).
    {
        TermVariable* x = th.create_term_variable("px", th.int_sort());
        TermVariable* y = th.create_term_variable("py", th.int_sort());
        TermVariable* rx = th.create_term_variable("prx", th.real_sort());
        TermVariable* ry = th.create_term_variable("pry", th.real_sort());
        TermVariable* fx = th.create_term_variable("pfx", fp16);
        TermVariable* fy = th.create_term_variable("pfy", fp16);

        SygusSampler ps(th, sopts);
        TermVariable* pvars[6] = {x, y, rx, ry, fx, fy};
        ps.initialize(pvars, 4);

        // Add explicit edge point: y=0, ry=0.0, fx=+0.0, fy=-0.0
        Term* pzero = th.fp_const(fp::FpValue::pos_zero(5, 11).as_ieee_bv(), 5, 11);
        Term* nzero = th.fp_const(fp::FpValue::neg_zero(5, 11).as_ieee_bv(), 5, 11);
        Term* fnan = th.fp_const(fp::FpValue::nan(5, 11).as_ieee_bv(), 5, 11);

        size_t idx_zero = ps.add_point({
            ConcreteValue::from_int(5),
            ConcreteValue::from_int(0),
            ConcreteValue::from_real(3, 1),
            ConcreteValue::from_real(0, 1),
            ConcreteValue::from_term_fallback(pzero),
            ConcreteValue::from_term_fallback(nzero),
        });
        size_t idx_nan = ps.add_point({
            ConcreteValue::from_int(5),
            ConcreteValue::from_int(2),
            ConcreteValue::from_real(3, 1),
            ConcreteValue::from_real(2, 1),
            ConcreteValue::from_term_fallback(fnan),
            ConcreteValue::from_term_fallback(pzero),
        });

        Term* div_xy = mk_bin(th, smtlib::DIV, x, y);
        Term* mod_xy = mk_bin(th, smtlib::MOD, x, y);
        Term* rdiv = mk_bin(th, smtlib::DIVIDE, rx, ry);
        Term* fpmin = mk_bin(th, smtlib::FP_MIN, fx, fy);
        Term* fpmax = mk_bin(th, smtlib::FP_MAX, fx, fy);
        std::string_view bv8_idx[1] = {"8"};
        Term* rm_rne = th.rm_const(fp::RoundingMode::RNE);
        Term* to_sbv_args[2] = {rm_rne, fx};
        Term* to_sbv = th.term(smtlib::FP_TO_SBV, bv8_idx, nullptr, to_sbv_args);
        Term* to_ubv = th.term(smtlib::FP_TO_UBV, bv8_idx, nullptr, to_sbv_args);
        Term* to_real_args[1] = {fx};
        Term* to_real = th.term(smtlib::FP_TO_REAL, {}, nullptr, to_real_args);
        Term* nil_t = th.term("nil");
        Term* hd_nil_args[1] = {nil_t};
        Term* hd_nil = th.term("hd", {}, nullptr, hd_nil_args);

        FS_CHECK(ps.is_partial_at(div_xy, idx_zero));
        FS_CHECK(ps.is_partial_at(mod_xy, idx_zero));
        FS_CHECK(ps.is_partial_at(rdiv, idx_zero));
        FS_CHECK(ps.is_partial_at(fpmin, idx_zero));
        FS_CHECK(ps.is_partial_at(fpmax, idx_zero));
        FS_CHECK(ps.is_partial_at(to_sbv, idx_nan));
        FS_CHECK(ps.is_partial_at(to_ubv, idx_nan));
        FS_CHECK(ps.is_partial_at(to_real, idx_nan));
        FS_CHECK(ps.is_partial_at(hd_nil, idx_nan));

        // Non-partial point evaluates cleanly!
        FS_CHECK(!ps.is_partial_at(div_xy, idx_nan));
        FS_CHECK(ps.evaluate(div_xy, idx_nan) == ConcreteValue::from_int(2));
        FS_CHECK(!ps.is_partial_at(mod_xy, idx_nan));
        FS_CHECK(ps.evaluate(mod_xy, idx_nan) == ConcreteValue::from_int(1));
        FS_CHECK(!ps.is_partial_at(rdiv, idx_nan));
        FS_CHECK(ps.evaluate(rdiv, idx_nan) == ConcreteValue::from_real(3, 2));
        FS_CHECK(!ps.is_partial_at(to_sbv, idx_zero));
    }

    std::cout << "[PASS] test_sampler_multi_theory_and_partiality\n";
    ++g_passed;
}

// ---------------------------------------------------------------------------
// 2. LazyTrie lazy evaluation & collision detection
// ---------------------------------------------------------------------------
static void test_lazy_trie() {
    Theory th;
    th.set_logic(Logics::all_logic());
    TermVariable* x = th.create_term_variable("x", th.int_sort());
    TermVariable* y = th.create_term_variable("y", th.int_sort());

    SygusSampler sampler(th, SamplerOptions{.seed = 7, .num_points = 64});
    TermVariable* vars[2] = {x, y};
    sampler.initialize(vars, 64);

    LazyTrie trie;
    Term* zero = th.numeral("0");
    Term* one = th.numeral("1");
    Term* xp0 = mk_bin(th, smtlib::PLUS, x, zero);
    Term* xpy = mk_bin(th, smtlib::PLUS, x, y);
    Term* ypx = mk_bin(th, smtlib::PLUS, y, x);
    Term* div_by_0 = mk_bin(th, smtlib::DIV, x, zero);

    // First insert needs 0 evaluations!
    auto r0 = trie.add(x, sampler);
    FS_CHECK(r0.is_new && !r0.had_partial && r0.representative == x);
    FS_CHECK(trie.total_evals() == 0);

    // Distinct term `one` splits quickly (far fewer than 64 evals).
    auto r1 = trie.add(one, sampler);
    FS_CHECK(r1.is_new && !r1.had_partial);
    FS_CHECK(trie.total_evals() < 10);

    // Equivalent term `(+ x 0)` collides with `x` across all 64 points.
    auto r2 = trie.add(xp0, sampler);
    FS_CHECK(!r2.is_new && !r2.had_partial && r2.representative == x);

    // `(+ x y)` is new; `(+ y x)` collides with `(+ x y)`.
    auto r3 = trie.add(xpy, sampler);
    FS_CHECK(r3.is_new);
    auto r4 = trie.add(ypx, sampler);
    FS_CHECK(!r4.is_new && r4.representative == xpy);

    // Partial term `(div x 0)` is flagged as partial without corrupting existing classes.
    size_t classes_before = trie.num_classes();
    auto r5 = trie.add(div_by_0, sampler);
    FS_CHECK(r5.had_partial && !r5.is_new);
    FS_CHECK(trie.num_classes() == classes_before);

    std::cout << "[PASS] test_lazy_trie\n";
    ++g_passed;
}

// ---------------------------------------------------------------------------
// 3. FindSynth :enum and :rewrite (+ CandidateRewriteFilter)
// ---------------------------------------------------------------------------
static void test_find_synth_enum_and_rewrite() {
    Theory th;
    th.set_logic(Logics::all_logic());

    // 3a. :enum with declared SMT constant (tests symbol generalization & restoration)
    {
        FunctionSymbol* x_fs = th.declare_fun("x", {}, th.int_sort());
        Term* x_const = th.term(x_fs);

        SygusGrammar g;
        NtId s = g.add_nonterminal("Start", th.int_sort());
        g.start_nt = s;
        g.add_rule(s, GrammarRule::make_var(x_const));
        g.add_rule(s, GrammarRule::make_constant(th.numeral("0")));
        g.add_rule(s, GrammarRule::make_constant(th.numeral("1")));
        g.add_rule(s, GrammarRule::make_op(smtlib::PLUS, {s, s}));

        FindSynthSolver fs(th, FindSynthOptions{.max_size = 3});
        std::unordered_set<std::string> emitted;
        for (Term* t = fs.find_synth(FindSynthTarget::ENUM, &g);
             t != nullptr && emitted.size() < 8;
             t = fs.find_synth_next()) {
            // Returned term must use original `x` constant, never internal fresh vars.
            FS_CHECK(t->free_vars().empty());
            emitted.insert(t->to_string());
        }
        FS_CHECK(emitted.size() >= 4);
        FS_CHECK(emitted.count("x") == 1);
        FS_CHECK(emitted.count("0") == 1);
    }

    // 3b. :rewrite on Int grammar — verifies sound identities & CandidateRewriteFilter
    {
        TermVariable* x = th.create_term_variable("x", th.int_sort());
        TermVariable* y = th.create_term_variable("y", th.int_sort());
        SygusGrammar g;
        g.formal_params = {x, y};
        NtId s = g.add_nonterminal("Start", th.int_sort());
        g.start_nt = s;
        g.add_rule(s, GrammarRule::make_var(x));
        g.add_rule(s, GrammarRule::make_var(y));
        g.add_rule(s, GrammarRule::make_constant(th.numeral("0")));
        g.add_rule(s, GrammarRule::make_op(smtlib::PLUS, {s, s}));
        g.add_rule(s, GrammarRule::make_op(smtlib::MINUS, {s, s}));

        FindSynthOptions fopts;
        fopts.num_samples = 32;
        fopts.max_size = 3;
        fopts.max_candidates = 500;
        fopts.verify_rewrites_smt = true;
        fopts.enable_rewrite_filter = true;

        FindSynthSolver fs(th, fopts);
        std::vector<std::string> rules;
        for (Term* eq = fs.find_synth(FindSynthTarget::REWRITE, &g);
             eq != nullptr && rules.size() < 12;
             eq = fs.find_synth_next()) {
            FS_CHECK(eq->is_application() && eq->as_app()->function()->name() == smtlib::EQUALS);
            rules.push_back(eq->to_string());
        }
        FS_CHECK(!rules.empty());
        FS_CHECK(fs.stats().smt_confirmed >= rules.size());
        // Verify redundant variable-order rewrites like `(= (+ y 0) y)` were filtered out!
        for (const auto& r : rules) {
            FS_CHECK(r != "(= (+ y 0) y)");
            FS_CHECK(r != "(= (- y y) 0)");
        }
        FS_CHECK(fs.stats().filtered_var_order > 0 || fs.stats().filtered_congruence > 0 ||
                 fs.stats().filtered_subsumption > 0);
    }

    // 3c. Direct CandidateRewriteFilter unit test (var order + subsumption + congruence)
    {
        TermVariable* x = th.create_term_variable("x", th.int_sort());
        TermVariable* y = th.create_term_variable("y", th.int_sort());
        Term* zero = th.numeral("0");
        TermVariable* fps[2] = {x, y};
        CandidateRewriteFilter filter(th, fps);

        Term* xp0 = mk_bin(th, smtlib::PLUS, x, zero);
        Term* yp0 = mk_bin(th, smtlib::PLUS, y, zero);
        FS_CHECK(filter.check(xp0, x) == CandidateRewriteFilter::RejectReason::ACCEPTED);
        FS_CHECK(filter.check(yp0, y) == CandidateRewriteFilter::RejectReason::VAR_ORDER);

        filter.add_accepted(xp0, x);
        // Subsumption: `(+ (+ x y) 0) = (+ x y)` is a direct substitution instance of `(+ x 0) = x`.
        Term* xpy = mk_bin(th, smtlib::PLUS, x, y);
        Term* xpy_p0 = mk_bin(th, smtlib::PLUS, xpy, zero);
        FS_CHECK(filter.check(xpy_p0, xpy) == CandidateRewriteFilter::RejectReason::SUBSUMPTION);

        // Congruence: `(+ (+ x 0) y) = (+ x y)` follows by congruence from `(+ x 0) = x`.
        Term* xp0_py = mk_bin(th, smtlib::PLUS, xp0, y);
        FS_CHECK(filter.check(xp0_py, xpy) == CandidateRewriteFilter::RejectReason::CONGRUENCE);
    }

    std::cout << "[PASS] test_find_synth_enum_and_rewrite\n";
    ++g_passed;
}

// ---------------------------------------------------------------------------
// 4. FindSynth :rewrite_unsound self-test against Helix's own SygusRewriter
//    across Bool, Int (incl. partial div/mod), BV, String, and FP (incl. partial
//    fp.min/fp.max/fp.to_sbv/fp.to_real) + true-positive test on buggy rewriter!
// ---------------------------------------------------------------------------
static void test_find_synth_rewrite_unsound() {
    auto run_soundness_audit = [](const char* label, Theory& th, const SygusGrammar& g,
                                  uint32_t max_size, uint64_t max_cands, size_t nsamples,
                                  bool expect_partial = false) {
        FindSynthOptions fopts;
        fopts.seed = 0xCAFEBABE1234ULL;
        fopts.num_samples = nsamples;
        fopts.max_size = max_size;
        fopts.max_candidates = max_cands;
        fopts.rewriter_level = RewriteLevel::EXTENDED;
        fopts.verify_rewrites_smt = true;

        FindSynthSolver fs(th, fopts);
        Term* bad = fs.find_synth(FindSynthTarget::REWRITE_UNSOUND, &g);
        if (bad != nullptr) {
            std::cerr << "UNSOUND REWRITE DETECTED in " << label << ": " << bad->to_string()
                      << "\n";
        }
        FS_CHECK(bad == nullptr);
        FS_CHECK(fs.stats().candidates_enumerated >= 200);
        if (expect_partial) {
            FS_CHECK(fs.stats().partial_skipped > 0);
        }
        std::cout << "  [audit] " << label << ": checked " << fs.stats().candidates_enumerated
                  << " candidates (partial_skipped=" << fs.stats().partial_skipped
                  << "), 0 unsound rewrites\n";
    };

    // 4a. Bool
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        TermVariable* a = th.create_term_variable("a", th.bool_sort());
        TermVariable* b = th.create_term_variable("b", th.bool_sort());
        SygusGrammar g;
        g.formal_params = {a, b};
        NtId s = g.add_nonterminal("B", th.bool_sort());
        g.start_nt = s;
        g.add_rule(s, GrammarRule::make_var(a));
        g.add_rule(s, GrammarRule::make_var(b));
        g.add_rule(s, GrammarRule::make_constant(th.true_term()));
        g.add_rule(s, GrammarRule::make_constant(th.false_term()));
        g.add_rule(s, GrammarRule::make_op(smtlib::NOT, {s}));
        g.add_rule(s, GrammarRule::make_op(smtlib::AND, {s, s}));
        g.add_rule(s, GrammarRule::make_op(smtlib::OR, {s, s}));
        g.add_rule(s, GrammarRule::make_op(smtlib::XOR, {s, s}));
        g.add_rule(s, GrammarRule::make_op(smtlib::IMPLIES, {s, s}));
        g.add_rule(s, GrammarRule::make_op(smtlib::EQUALS, {s, s}));
        g.add_rule(s, GrammarRule::make_op(smtlib::ITE, {s, s, s}));
        run_soundness_audit("Bool", th, g, 5, 1500, 16);
    }

    // 4b. Int (including partial div/mod and comparisons)
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        TermVariable* x = th.create_term_variable("x", th.int_sort());
        TermVariable* y = th.create_term_variable("y", th.int_sort());
        SygusGrammar g;
        g.formal_params = {x, y};
        NtId si = g.add_nonterminal("I", th.int_sort());
        NtId sb = g.add_nonterminal("B", th.bool_sort());
        g.start_nt = si;
        g.add_rule(si, GrammarRule::make_var(x));
        g.add_rule(si, GrammarRule::make_var(y));
        g.add_rule(si, GrammarRule::make_constant(th.numeral("0")));
        g.add_rule(si, GrammarRule::make_constant(th.numeral("1")));
        g.add_rule(si, GrammarRule::make_op(smtlib::MINUS, {si}));
        g.add_rule(si, GrammarRule::make_op(smtlib::PLUS, {si, si}));
        g.add_rule(si, GrammarRule::make_op(smtlib::MINUS, {si, si}));
        g.add_rule(si, GrammarRule::make_op(smtlib::MUL, {si, si}));
        g.add_rule(si, GrammarRule::make_op(smtlib::DIV, {si, si}));
        g.add_rule(si, GrammarRule::make_op(smtlib::MOD, {si, si}));
        g.add_rule(si, GrammarRule::make_op(smtlib::ABS, {si}));
        g.add_rule(si, GrammarRule::make_op(smtlib::ITE, {sb, si, si}));
        g.add_rule(sb, GrammarRule::make_op(smtlib::EQUALS, {si, si}));
        g.add_rule(sb, GrammarRule::make_op(smtlib::LEQ, {si, si}));
        g.add_rule(sb, GrammarRule::make_op(smtlib::LT, {si, si}));
        run_soundness_audit("Int+div/mod", th, g, 5, 1500, 48, /*expect_partial=*/true);
    }

    // 4c. BitVec(4)
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        Sort* bv4 = th.get_bitvec_sort(4);
        TermVariable* x = th.create_term_variable("x", bv4);
        TermVariable* y = th.create_term_variable("y", bv4);
        SygusGrammar g;
        g.formal_params = {x, y};
        NtId s = g.add_nonterminal("BV", bv4);
        g.start_nt = s;
        g.add_rule(s, GrammarRule::make_var(x));
        g.add_rule(s, GrammarRule::make_var(y));
        g.add_rule(s, GrammarRule::make_constant(th.bitvec_const(BigInt(0), 4)));
        g.add_rule(s, GrammarRule::make_constant(th.bitvec_const(BigInt(1), 4)));
        g.add_rule(s, GrammarRule::make_constant(th.bitvec_const(BigInt(15), 4)));
        g.add_rule(s, GrammarRule::make_op(smtlib::BVNOT, {s}));
        g.add_rule(s, GrammarRule::make_op(smtlib::BVNEG, {s}));
        g.add_rule(s, GrammarRule::make_op(smtlib::BVADD, {s, s}));
        g.add_rule(s, GrammarRule::make_op(smtlib::BVSUB, {s, s}));
        g.add_rule(s, GrammarRule::make_op(smtlib::BVMUL, {s, s}));
        g.add_rule(s, GrammarRule::make_op(smtlib::BVAND, {s, s}));
        g.add_rule(s, GrammarRule::make_op(smtlib::BVOR, {s, s}));
        g.add_rule(s, GrammarRule::make_op(smtlib::BVXOR, {s, s}));
        g.add_rule(s, GrammarRule::make_op(smtlib::BVSHL, {s, s}));
        g.add_rule(s, GrammarRule::make_op(smtlib::BVLSHR, {s, s}));
        g.add_rule(s, GrammarRule::make_op(smtlib::BVASHR, {s, s}));
        g.add_rule(s, GrammarRule::make_op(smtlib::BVUDIV, {s, s}));
        g.add_rule(s, GrammarRule::make_op(smtlib::BVUREM, {s, s}));
        run_soundness_audit("BitVec(4)", th, g, 5, 1500, 48);
    }

    // 4d. String
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        Sort* str_s = th.get_string_sort();
        TermVariable* s1 = th.create_term_variable("s1", str_s);
        TermVariable* s2 = th.create_term_variable("s2", str_s);
        TermVariable* n = th.create_term_variable("n", th.int_sort());
        SygusGrammar g;
        g.formal_params = {s1, s2, n};
        NtId ns = g.add_nonterminal("S", str_s);
        NtId ni = g.add_nonterminal("I", th.int_sort());
        g.start_nt = ns;
        g.add_rule(ns, GrammarRule::make_var(s1));
        g.add_rule(ns, GrammarRule::make_var(s2));
        g.add_rule(ns, GrammarRule::make_constant(th.string_lit("")));
        g.add_rule(ns, GrammarRule::make_constant(th.string_lit("a")));
        g.add_rule(ns, GrammarRule::make_op(smtlib::STR_CONCAT, {ns, ns}));
        g.add_rule(ns, GrammarRule::make_op(smtlib::STR_REPLACE, {ns, ns, ns}));
        g.add_rule(ns, GrammarRule::make_op(smtlib::STR_AT, {ns, ni}));
        g.add_rule(ns, GrammarRule::make_op(smtlib::STR_SUBSTR, {ns, ni, ni}));
        g.add_rule(ni, GrammarRule::make_var(n));
        g.add_rule(ni, GrammarRule::make_constant(th.numeral("0")));
        g.add_rule(ni, GrammarRule::make_constant(th.numeral("1")));
        g.add_rule(ni, GrammarRule::make_op(smtlib::STR_LEN, {ns}));
        run_soundness_audit("String", th, g, 5, 1200, 40);
    }

    // 4e. FloatingPoint (Float16, including partial fp.min / fp.max on (+0, -0))
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        Sort* fp16 = th.get_fp_sort(5, 11);
        TermVariable* fx = th.create_term_variable("fx", fp16);
        TermVariable* fy = th.create_term_variable("fy", fp16);
        SygusGrammar g;
        g.formal_params = {fx, fy};
        NtId nf = g.add_nonterminal("F", fp16);
        NtId nr = g.add_nonterminal("RM", th.rm_sort());
        g.start_nt = nf;
        g.add_rule(nf, GrammarRule::make_var(fx));
        g.add_rule(nf, GrammarRule::make_var(fy));
        g.add_rule(nf, GrammarRule::make_constant(th.fp_const(fp::FpValue::pos_zero(5, 11).as_ieee_bv(), 5, 11)));
        g.add_rule(nf, GrammarRule::make_constant(th.fp_const(fp::FpValue::neg_zero(5, 11).as_ieee_bv(), 5, 11)));
        g.add_rule(nf, GrammarRule::make_constant(th.fp_const(fp::FpValue::nan(5, 11).as_ieee_bv(), 5, 11)));
        g.add_rule(nf, GrammarRule::make_op(smtlib::FP_NEG, {nf}));
        g.add_rule(nf, GrammarRule::make_op(smtlib::FP_ABS, {nf}));
        g.add_rule(nf, GrammarRule::make_op(smtlib::FP_MIN, {nf, nf}));
        g.add_rule(nf, GrammarRule::make_op(smtlib::FP_MAX, {nf, nf}));
        g.add_rule(nf, GrammarRule::make_op(smtlib::FP_ADD, {nr, nf, nf}));
        g.add_rule(nf, GrammarRule::make_op(smtlib::FP_SUB, {nr, nf, nf}));
        g.add_rule(nr, GrammarRule::make_constant(th.rm_const(fp::RoundingMode::RNE)));
        run_soundness_audit("Float16", th, g, 5, 1000, 32, /*expect_partial=*/true);
    }

    // 4f. True-positive check: a deliberately buggy rewriter `(- a b) -> (- b a)` MUST be caught!
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        TermVariable* x = th.create_term_variable("x", th.int_sort());
        TermVariable* y = th.create_term_variable("y", th.int_sort());
        SygusGrammar g;
        g.formal_params = {x, y};
        NtId s = g.add_nonterminal("I", th.int_sort());
        g.start_nt = s;
        g.add_rule(s, GrammarRule::make_var(x));
        g.add_rule(s, GrammarRule::make_var(y));
        g.add_rule(s, GrammarRule::make_constant(th.numeral("0")));
        g.add_rule(s, GrammarRule::make_op(smtlib::MINUS, {s, s}));

        FindSynthOptions fopts;
        fopts.num_samples = 32;
        fopts.max_size = 3;
        fopts.verify_rewrites_smt = true;
        fopts.custom_rewriter = [&th](Term* t) -> Term* {
            if (t->is_application() && t->as_app()->function()->name() == smtlib::MINUS &&
                t->as_app()->num_params() == 2) {
                Term* a = t->as_app()->param(0);
                Term* b = t->as_app()->param(1);
                if (a != b) return mk_bin(th, smtlib::MINUS, b, a); // Intentionally unsound!
            }
            return t;
        };

        FindSynthSolver fs(th, fopts);
        Term* caught = fs.find_synth(FindSynthTarget::REWRITE_UNSOUND, &g);
        FS_CHECK(caught != nullptr);
        FS_CHECK(caught->is_application() && caught->as_app()->function()->name() == smtlib::EQUALS);
        FS_CHECK(fs.stats().smt_refuted >= 1);
    }

    std::cout << "[PASS] test_find_synth_rewrite_unsound\n";
    ++g_passed;
}

// ---------------------------------------------------------------------------
// 5. FindSynth :rewrite_input and :query
// ---------------------------------------------------------------------------
static void test_find_synth_rewrite_input_and_query() {
    // 5a. :rewrite_input abstracts subterms from input assertions into per-sort grammars
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        Sort* bv8 = th.get_bitvec_sort(8);
        Term* a = th.term(th.declare_fun("a", {}, bv8));
        Term* b = th.term(th.declare_fun("b", {}, bv8));
        Term* c0 = th.bitvec_const(BigInt(0), 8);
        Term* assert1 = th.mk_eq(mk_bin(th, smtlib::BVXOR, mk_bin(th, smtlib::BVADD, a, c0), b), a);

        FindSynthOptions fopts;
        fopts.num_samples = 32;
        fopts.max_size = 3;
        fopts.max_candidates = 600;
        fopts.verify_rewrites_smt = true;
        fopts.enable_rewrite_filter = true;

        FindSynthSolver fs(th, fopts);
        Term* assertions[1] = {assert1};
        Term* rw = fs.find_synth(FindSynthTarget::REWRITE_INPUT, nullptr, assertions);
        FS_CHECK(rw != nullptr);
        FS_CHECK(rw->is_application() && rw->as_app()->function()->name() == smtlib::EQUALS);
        FS_CHECK(fs.stats().smt_confirmed >= 1);
    }

    // 5b. :query generates distinct non-trivial SAT/UNSAT candidate formulas
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        Term* x = th.term(th.declare_fun("x", {}, th.int_sort()));
        Term* y = th.term(th.declare_fun("y", {}, th.int_sort()));

        SygusGrammar g;
        NtId nb = g.add_nonterminal("B", th.bool_sort());
        NtId ni = g.add_nonterminal("I", th.int_sort());
        g.start_nt = nb;
        g.add_rule(nb, GrammarRule::make_op(smtlib::LT, {ni, ni}));
        g.add_rule(nb, GrammarRule::make_op(smtlib::EQUALS, {ni, ni}));
        g.add_rule(nb, GrammarRule::make_op(smtlib::AND, {nb, nb}));
        g.add_rule(ni, GrammarRule::make_var(x));
        g.add_rule(ni, GrammarRule::make_var(y));
        g.add_rule(ni, GrammarRule::make_constant(th.numeral("0")));

        Term* bg_assert = mk_bin(th, smtlib::GEQ, x, th.numeral("0"));
        Term* bg[1] = {bg_assert};

        FindSynthOptions fopts;
        fopts.num_samples = 32;
        fopts.max_size = 4;
        fopts.max_candidates = 400;
        fopts.verify_rewrites_smt = true;

        FindSynthSolver fs(th, fopts);
        std::unordered_set<std::string> queries;
        for (Term* q = fs.find_synth(FindSynthTarget::QUERY, &g, bg);
             q != nullptr && queries.size() < 4;
             q = fs.find_synth_next()) {
            FS_CHECK(q->sort()->real_sort()->is_bool_sort());
            FS_CHECK(q != th.true_term() && q != th.false_term());
            FS_CHECK(q->free_vars().empty()); // Original declared symbols restored!
            FS_CHECK(queries.insert(q->to_string()).second); // Distinct queries!
        }
        FS_CHECK(queries.size() >= 3);
    }

    // 5c. Target keyword parser helper
    {
        FindSynthTarget t = FindSynthTarget::ENUM;
        FS_CHECK(parse_find_synth_target(":enum", t) && t == FindSynthTarget::ENUM);
        FS_CHECK(parse_find_synth_target(":rewrite", t) && t == FindSynthTarget::REWRITE);
        FS_CHECK(parse_find_synth_target(":rewrite_unsound", t) && t == FindSynthTarget::REWRITE_UNSOUND);
        FS_CHECK(parse_find_synth_target(":rewrite_input", t) && t == FindSynthTarget::REWRITE_INPUT);
        FS_CHECK(parse_find_synth_target(":query", t) && t == FindSynthTarget::QUERY);
        FS_CHECK(!parse_find_synth_target(":invalid", t));
    }

    std::cout << "[PASS] test_find_synth_rewrite_input_and_query\n";
    ++g_passed;
}

int run_find_synth_tests() {
    test_sampler_multi_theory_and_partiality();
    test_lazy_trie();
    test_find_synth_enum_and_rewrite();
    test_find_synth_rewrite_unsound();
    test_find_synth_rewrite_input_and_query();
    std::cout << "All " << g_passed << " find_synth tests passed!\n";
    return 0;
}

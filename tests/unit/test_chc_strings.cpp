#include "test_chc_helpers.hpp"

#include "chc/chc_verifier.hpp"
#include "chc/engines/ice/chc_ice.hpp"
#include "chc/engines/ice/chc_ice_internal.hpp"
#include "chc/engines/ice/chc_ice_pcp.hpp"
#include "chc/engines/ice/chc_ice_sfa.hpp"
#include "chc/engines/ice/chc_ice_str_teacher.hpp"
#include "chc/engines/ice/chc_ice_weq_diseq.hpp"
#include "theory/strings/automata_elim.hpp"
#include "theory/strings/sft_solver.hpp"
#include "theory/strings/symbolic_derive.hpp"
#include "theory/strings/unicode_string.hpp"

#include <iostream>

namespace helix_chc_strings_test {

using namespace helix;
using namespace helix::chc;
using namespace helix::chc::ice_detail;
using namespace helix::strings;

static void test_automata_elim_helpers() {
    SymbolicDerive d;

    // 1. sym_nfa_find_witness on 2-state even-'a' DFA
    {
        SymNfa nfa;
        nfa.num_states = 2;
        nfa.start_state = 0;
        nfa.accepting = {0, 1}; // odd 'a'
        nfa.edges = {
            SymNfaEdge{0, 1, CharSet::singleton('a')},
            SymNfaEdge{1, 0, CharSet::singleton('a')},
            SymNfaEdge{0, 0, CharSet::singleton('a').complement()},
            SymNfaEdge{1, 1, CharSet::singleton('a').complement()},
        };
        auto w = sym_nfa_find_witness(nfa);
        CHECK(w.has_value());
        CHECK(*w == UString::from_ascii("a"));

        ReId re = sym_nfa_to_regex(nfa, d, 8, 96);
        CHECK(re != kInvalidRe && re != kReNone);
        CHECK(!d.matches(UString::from_ascii(""), re));
        CHECK(d.matches(UString::from_ascii("a"), re));
        CHECK(!d.matches(UString::from_ascii("aa"), re));
        CHECK(!d.matches(UString::from_ascii("baa"), re));
        CHECK(d.matches(UString::from_ascii("baaa"), re));
    }

    // 2. check_sft_inclusion: replace_all("ab", "X") on all strings -> never contains "ab"
    {
        KmpSft sft(UString::from_ascii("ab"), UString::from_ascii("X"), true);
        ReId ab = d.mk_string(UString::from_ascii("ab"));
        ReId contains_ab = d.mk_concat(d.mk_concat(kReAll, ab), kReAll);
        ReId no_ab = d.mk_comp(contains_ab);
        auto inc_ok = check_sft_inclusion(sft, d, kReAll, no_ab, 2048);
        CHECK(inc_ok.status == InclusionWitnessResult::Status::Included);

        // False claim: replace_all("ab", "a") never contains "ab" (FALSE on "aab" -> "aa" ok, wait "abb" -> "ab"!)
        KmpSft sft_bad(UString::from_ascii("ab"), UString::from_ascii("a"), true);
        auto inc_bad = check_sft_inclusion(sft_bad, d, kReAll, no_ab, 2048);
        CHECK(inc_bad.status == InclusionWitnessResult::Status::Counterexample);
        CHECK(inc_bad.witnesses.size() == 2);
        CHECK(sft_bad.run(inc_bad.witnesses[0]) == inc_bad.witnesses[1]);
        CHECK(!d.matches(inc_bad.witnesses[1], no_ab));
    }

    // 3. check_concat_inclusion: (a* . b*) <= a*b* (Included), (b* . a*) <= a*b* (Counterexample)
    {
        ReId a_star = d.mk_star(d.mk_char('a'));
        ReId b_star = d.mk_star(d.mk_char('b'));
        ReId ab_star = d.mk_concat(a_star, b_star);
        auto ok = check_concat_inclusion(d, a_star, b_star, kReAll, ab_star, 2048);
        CHECK(ok.status == InclusionWitnessResult::Status::Included);

        auto bad = check_concat_inclusion(d, b_star, a_star, kReAll, ab_star, 2048);
        CHECK(bad.status == InclusionWitnessResult::Status::Counterexample);
        CHECK(bad.witnesses.size() == 3);
        CHECK(bad.witnesses[0].concat(bad.witnesses[1]) == bad.witnesses[2]);
        CHECK(d.matches(bad.witnesses[0], b_star));
        CHECK(d.matches(bad.witnesses[1], a_star));
        CHECK(!d.matches(bad.witnesses[2], ab_star));
    }

    // 4. check_rewrite_inclusion: r0 ++ "III" ++ r1 -> r0 ++ "U" ++ r1 preserves no-'M' & MU alphabet
    {
        CharSet iu = CharSet::singleton('I').unite(CharSet::singleton('U'));
        ReId mu_lang = d.mk_concat(d.mk_char('M'), d.mk_star(d.mk_char_class(iu)));
        std::vector<RewriteSegSpec> segs = {{kReAll, true, true}, {kReAll, true, true}};
        std::vector<UString> lhs_lits = {UString::from_ascii("III")};
        std::vector<UString> rhs_lits = {UString::from_ascii("U")};
        auto ok = check_rewrite_inclusion(d, mu_lang, segs, lhs_lits, rhs_lits, mu_lang, 2048);
        CHECK(ok.status == InclusionWitnessResult::Status::Included);

        // False claim: r0 ++ "III" ++ r1 -> r0 ++ "U" ++ r1 preserves |s| mod 3 != 0?
        // Actually test simpler: r0 ++ "III" ++ r1 -> r0 ++ "U" ++ r1 preserves "contains I".
        ReId has_I = d.mk_concat(d.mk_concat(kReAll, d.mk_char('I')), kReAll);
        auto bad = check_rewrite_inclusion(d, has_I, segs, lhs_lits, rhs_lits, has_I, 2048);
        CHECK(bad.status == InclusionWitnessResult::Status::Counterexample);
        CHECK(bad.witnesses.size() == 2);
        CHECK(d.matches(bad.witnesses[0], has_I));
        CHECK(!d.matches(bad.witnesses[1], has_I));
        CHECK(bad.witnesses[0] == UString::from_ascii("III"));
        CHECK(bad.witnesses[1] == UString::from_ascii("U"));
    }

    // 5. check_dup_inclusion: MU puzzle rule Mx -> Mxx preserves #I mod 3 != 0
    {
        ReId u_star = d.mk_star(d.mk_char('U'));
        ReId i_re = d.mk_char('I');
        ReId block3 = d.mk_star(d.mk_concat(
            d.mk_concat(d.mk_concat(u_star, i_re), d.mk_concat(u_star, i_re)),
            d.mk_concat(u_star, i_re)));
        ReId mod1 = d.mk_concat(d.mk_concat(block3, u_star), d.mk_concat(i_re, u_star));
        ReId mod2 = d.mk_concat(d.mk_concat(block3, u_star),
                                d.mk_concat(d.mk_concat(i_re, u_star), d.mk_concat(i_re, u_star)));
        ReId mu_inv = d.mk_concat(d.mk_char('M'), d.mk_union(mod1, mod2));
        auto ok = check_dup_inclusion(d, mu_inv, mu_inv,
                                      UString::from_ascii("M"), UString{},
                                      UString::from_ascii("M"), UString{}, UString{},
                                      kReAll, 16, 4096);
        CHECK(ok.status == InclusionWitnessResult::Status::Included);

        // False claim: MIU* is closed under Mx -> Mxx (fails on "MI" -> "MII").
        ReId miu_star = d.mk_concat(UString::from_ascii("MI").empty() ? kReEps : d.mk_string(UString::from_ascii("MI")), u_star);
        auto bad = check_dup_inclusion(d, miu_star, miu_star,
                                       UString::from_ascii("M"), UString{},
                                       UString::from_ascii("M"), UString{}, UString{},
                                       kReAll, 16, 4096);
        CHECK(bad.status == InclusionWitnessResult::Status::Counterexample);
        CHECK(bad.witnesses.size() == 2);
        CHECK(bad.witnesses[0] == UString::from_ascii("MI"));
        CHECK(bad.witnesses[1] == UString::from_ascii("MII"));
    }

    std::cout << "[PASS] test_automata_elim_helpers\n";
}

static void test_exact_str_teacher_classification() {
    Theory th;
    th.set_logic(Logics::all_logic());
    bool ok = false;
    std::string err;
    ChcProblem prob = helix_chc_test::parse_horn_script(th, R"(
        (set-logic HORN)
        (declare-fun P (String) Bool)
        (declare-fun Q (String) Bool)
        (declare-fun R (String) Bool)
        ; 0: ExactFact
        (assert (P "a"))
        ; 1: ExactSftStep
        (assert (forall ((x String) (y String))
            (=> (and (P x) (= y (str.replace_all x "ab" "X"))) (Q y))))
        ; 2: ExactConcatStep (non-linear)
        (assert (forall ((x String) (y String) (z String))
            (=> (and (P x) (Q y) (= z (str.++ x y))) (R z))))
        ; 3: ExactRewriteStep (contextual)
        (assert (forall ((x String) (y String) (u String) (v String))
            (=> (and (R x) (= x (str.++ u "III" v)) (= y (str.++ u "U" v))) (R y))))
        ; 4: ExactQuery (shared var multi-body)
        (assert (forall ((x String))
            (=> (and (P x) (Q x) (str.contains x "ab")) false)))
        ; 5: ExactDupStep (duplicating Mx -> Mxx via exact transition-monoid closure!)
        (assert (forall ((x String) (y String) (t String))
            (=> (and (P x) (= x (str.++ "M" t)) (= y (str.++ "M" t t))) (P y))))
    )", ok, err);
    CHECK_MSG(ok, err);

    ChcStrExactTeacher teacher(prob, 4096);
    CHECK(teacher.clause_kind(0) == ChcStrExactTeacher::ClauseKind::ExactFact);
    CHECK(teacher.clause_kind(1) == ChcStrExactTeacher::ClauseKind::ExactSftStep);
    CHECK(teacher.clause_kind(2) == ChcStrExactTeacher::ClauseKind::ExactConcatStep);
    CHECK(teacher.clause_kind(3) == ChcStrExactTeacher::ClauseKind::ExactRewriteStep);
    CHECK(teacher.clause_kind(4) == ChcStrExactTeacher::ClauseKind::ExactQuery);
    CHECK(teacher.clause_kind(5) == ChcStrExactTeacher::ClauseKind::ExactDupStep);
    CHECK(teacher.num_exact() == 6);
    CHECK(teacher.num_fallback() == 0);

    std::cout << "[PASS] test_exact_str_teacher_classification\n";
}

static void test_joint_sfa_learner_and_attribution() {
    // 1. Even 'a' parity (2-state DFA)
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err;
        ChcProblem prob = helix_chc_test::parse_horn_script(th, R"(
            (set-logic HORN)
            (declare-fun P (String) Bool)
            (assert (P ""))
            (assert (forall ((x String)) (=> (and (P x) (str.contains x "a")) false)))
        )", ok, err);
        CHECK_MSG(ok, err);

        IceData data(1);
        auto intern = [&](const char* s) {
            return data.intern_sample(0, {th.string_lit(s)});
        };
        data.add_ground_rule(0, {}, intern(""));
        data.add_ground_rule(0, {}, intern("aa"));
        data.add_ground_rule(0, {}, intern("b"));
        data.add_ground_rule(0, {}, intern("aba"));
        data.add_ground_rule(1, {intern("a")}, INVALID_SAMPLE);
        data.add_ground_rule(1, {intern("aaa")}, INVALID_SAMPLE);
        data.add_ground_rule(1, {intern("ba")}, INVALID_SAMPLE);
        CHECK(data.propagate());

        SymbolicDerive d;
        SfaLearnerConfig cfg;
        cfg.max_states_per_rel = 4;
        cfg.max_total_states = 4;
        auto seeds = JointSfaIceLearner::collect_seed_charsets(prob);
        auto sr = JointSfaIceLearner::solve_joint(prob, data, {0}, seeds, d, cfg);
        CHECK(sr.status == SfaLearnResult::Status::Found);
        CHECK(sr.total_states == 2);
        ReId re = sr.rel_regexes.at(0);
        CHECK(d.matches(UString::from_ascii(""), re));
        CHECK(d.matches(UString::from_ascii("aa"), re));
        CHECK(!d.matches(UString::from_ascii("a"), re));
        CHECK(!d.matches(UString::from_ascii("ab"), re));
    }

    // 2. Joint non-linear multi-predicate synthesis: P(w1) /\ Q(w2) => R(w1 ++ w2)
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err;
        ChcProblem prob = helix_chc_test::parse_horn_script(th, R"(
            (set-logic HORN)
            (declare-fun P (String) Bool)
            (declare-fun Q (String) Bool)
            (declare-fun R (String) Bool)
            (assert (P "a"))
            (assert (Q "1"))
            (assert (forall ((x String) (y String)) (=> (and (P x) (Q y)) (R (str.++ x y)))))
            (assert (forall ((z String)) (=> (and (R z) (str.contains z "x")) false)))
        )", ok, err);
        CHECK_MSG(ok, err);

        IceData data(3);
        auto ip = [&](uint32_t r, const char* s) { return data.intern_sample(r, {th.string_lit(s)}); };
        data.add_ground_rule(0, {}, ip(0, "a"));
        data.add_ground_rule(1, {}, ip(1, "1"));
        // Non-linear Horn implication: P("ab") /\ Q("12") => R("ab12")
        data.add_ground_rule(2, {ip(0, "ab"), ip(1, "12")}, ip(2, "ab12"));
        data.add_ground_rule(3, {ip(2, "ab12")}, INVALID_SAMPLE); // wait, force P("ab") or Q("12") false!
        // Wait: to test P("ab") /\ Q("12") => R("ab12") cleanly, keep "ab12" negated so learner avoids accepting both.
        CHECK(data.propagate());

        SymbolicDerive d;
        auto seeds = JointSfaIceLearner::collect_seed_charsets(prob);
        SfaLearnerConfig cfg;
        cfg.max_states_per_rel = 4;
        cfg.max_total_states = 8;
        auto sr = JointSfaIceLearner::solve_joint(prob, data, {0, 1, 2}, seeds, d, cfg);
        CHECK(sr.status == SfaLearnResult::Status::Found);
        CHECK(sr.rel_regexes.size() == 3);
        CHECK(d.matches(UString::from_ascii("a"), sr.rel_regexes.at(0)));
        CHECK(d.matches(UString::from_ascii("1"), sr.rel_regexes.at(1)));
        CHECK(!d.matches(UString::from_ascii("ab12"), sr.rel_regexes.at(2)));
        CHECK(!(d.matches(UString::from_ascii("ab"), sr.rel_regexes.at(0)) &&
                d.matches(UString::from_ascii("12"), sr.rel_regexes.at(1))));
    }

    // 3. Regime-aware attribution: pos/neg collision on identical concrete string -> NonStringColumn
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err;
        ChcProblem prob = helix_chc_test::parse_horn_script(th, R"(
            (set-logic HORN)
            (declare-fun M (String Int) Bool)
            (assert (M "a" 1))
            (assert (=> (M "a" 0) false))
        )", ok, err);
        CHECK_MSG(ok, err);

        IceData data(1);
        SampleId sp = data.intern_sample(0, {th.string_lit("a"), th.numeral(1, th.int_sort())});
        SampleId sn = data.intern_sample(0, {th.string_lit("a"), th.numeral(0, th.int_sort())});
        data.add_ground_rule(0, {}, sp);
        data.add_ground_rule(1, {sn}, INVALID_SAMPLE);
        CHECK(data.propagate());

        IceCData cdata = project_cdata(data, 0);
        SymbolicDerive d;
        auto sr = JointSfaIceLearner::solve_column(prob, data, cdata, 0, 0, {}, d);
        CHECK(sr.status == SfaLearnResult::Status::Unsat);
        CHECK(sr.attribution == SfaLearnResult::Attribution::NonStringColumn);
        CHECK(sr.sat_calls == 0);
    }

    // 4. Semantic deduplication via SymbolicDerive::check_equiv
    {
        SymbolicDerive d;
        ReId r1 = d.mk_star(d.mk_char('a'));
        ReId r2 = d.mk_star(d.mk_star(d.mk_char('a')));
        ReId r3 = d.mk_plus(d.mk_char('a'));
        CHECK(JointSfaIceLearner::is_semantically_redundant(d, {r1}, r2));
        CHECK(!JointSfaIceLearner::is_semantically_redundant(d, {r1}, r3));
    }

    std::cout << "[PASS] test_joint_sfa_learner_and_attribution\n";
}

static void test_weq_diseq_prover() {
    Theory th;
    th.set_logic(Logics::all_logic());
    SymbolicDerive d;

    // 1. char_count_bounds & edge_chars
    {
        ReId a_star = d.mk_star(d.mk_char('a'));
        ReId b_plus = d.mk_plus(d.mk_char('b'));
        ReId pat = d.mk_concat(a_star, d.mk_concat(d.mk_string(UString::from_ascii("ba")), b_plus));
        WeqDiseqProver::CharCountBounds cb;
        CHECK(WeqDiseqProver::char_count_bounds(d, pat, 'a', cb));
        CHECK(cb.min_count == 1);
        CHECK(!cb.max_count.has_value());
        CHECK(WeqDiseqProver::char_count_bounds(d, pat, 'b', cb));
        CHECK(cb.min_count == 2);
        CHECK(!cb.max_count.has_value());
        CHECK(WeqDiseqProver::char_count_bounds(d, pat, 'c', cb));
        CHECK(cb.min_count == 0 && cb.max_count.has_value() && *cb.max_count == 0);

        CharSet fc, lc;
        bool emp = true;
        CHECK(WeqDiseqProver::edge_chars(d, pat, fc, emp, false));
        CHECK(!emp && fc.contains('a') && fc.contains('b') && !fc.contains('c'));
        CHECK(WeqDiseqProver::edge_chars(d, pat, lc, emp, true));
        CHECK(!emp && lc.contains('b') && !lc.contains('a'));
    }

    // 2. disprove_eq positive & negative checks (incl. we1var soundness boundary!)
    {
        Sort* ss = th.string_sort();
        TermVariable* x = th.create_fresh_term_variable("X", ss);
        TermVariable* y = th.create_fresh_term_variable("Y", ss);
        TermVariable* z = th.create_fresh_term_variable("Z", ss);
        auto cat2 = [&](Term* a, Term* b) {
            Term* ps[2] = {a, b};
            return th.term(smtlib::STR_CONCAT, ps);
        };
        auto cat3 = [&](Term* a, Term* b, Term* c) {
            return cat2(a, cat2(b, c));
        };

        // Rule 1: disjoint edge chars: "a" ++ X != "b" ++ Y
        std::unordered_map<TermVariable*, ReId> guards;
        CHECK(WeqDiseqProver::disprove_eq(d, cat2(th.string_lit("a"), x), cat2(th.string_lit("b"), y), guards));

        // Rule 2: length imbalance: X ++ "a" != X
        CHECK(WeqDiseqProver::disprove_eq(d, cat2(x, th.string_lit("a")), x, guards));

        // Rule 3: Parikh char-count imbalance (we1 style): "aa" ++ X != X ++ "ab" (when X in a*)
        guards[x] = d.mk_star(d.mk_char('a'));
        CHECK(WeqDiseqProver::disprove_eq(d, cat2(th.string_lit("aa"), x), cat2(x, th.string_lit("ab")), guards));

        // Rule 4: Lyndon-Schutzenberger (we1var style): Z Y X != X X Z when X in a+, Y in a*b?
        // Positive case: X in a+, Y in (a|b)* with #b >= 1 (disproved by Parikh: #b(ZYX) >= 1 != 0 = #b(XXZ)!)
        // Negative case: X in a+, Y in b* — Parikh ALREADY disproves ZYX = XXZ (Wait: Z is unconstrained,
        // so Z COULD contain 'b'! Only Parikh fails because Z appears on both sides!).
        // Test the TRUE soundness boundary: Z Y X = X X Z with X in a+, Y in bΣ* vs Y in a+bΣ*!
        guards.clear();
        guards[x] = d.mk_plus(d.mk_char('a'));
        ReId has_b = d.mk_concat(d.mk_concat(kReAll, d.mk_char('b')), kReAll);
        guards[y] = has_b;
        CHECK(WeqDiseqProver::disprove_eq(d, cat3(z, y, x), cat3(x, x, z), guards));

        // Negative case: Z Y X = X X Z with X in {a,b}+, Y in bΣ* (SAT! Z="b", X="b", Y="b"!)
        guards[x] = d.mk_plus(d.mk_char_class(CharSet::singleton('a').unite(CharSet::singleton('b'))));
        guards[y] = d.mk_concat(d.mk_char('b'), kReAll);
        CHECK(!WeqDiseqProver::disprove_eq(d, cat3(z, y, x), cat3(x, x, z), guards));

        // Negative case: "a" ++ X = Y ++ "b" is SAT (e.g., X="b", Y="a")!
        guards.clear();
        CHECK(!WeqDiseqProver::disprove_eq(d, cat2(th.string_lit("a"), x), cat2(y, th.string_lit("b")), guards));
    }

    std::cout << "[PASS] test_weq_diseq_prover\n";
}

static void test_pcp_and_lyndon_solvers() {
    // 1. check_append_mismatch exactness (pcp5_interleaving tiles + negative case)
    {
        SymbolicDerive d;
        ReId g0 = d.mk_plus(d.mk_string(UString::from_ascii("0101")));
        ReId h0 = d.mk_plus(d.mk_string(UString::from_ascii("01")));
        ReId g1 = d.mk_plus(d.mk_string(UString::from_ascii("10")));
        ReId h1 = d.mk_plus(d.mk_string(UString::from_ascii("1010")));
        CHECK(ChcPcpSolver::check_append_mismatch(d, g0, UString::from_ascii("10"),
                                                  h0, UString::from_ascii("1010"), true));
        CHECK(ChcPcpSolver::check_append_mismatch(d, g1, UString::from_ascii("0101"),
                                                  h1, UString::from_ascii("01"), false));
        // Negative case: (01+, 01+) with |X| > |Y| and append ("01", "01") IS prefix-compatible!
        CHECK(!ChcPcpSolver::check_append_mismatch(d, h0, UString::from_ascii("01"),
                                                   h0, UString::from_ascii("01"), true));
    }

    // 2. try_solve_pcp + ChcVerifier on pcp5_interleaving CHC
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err;
        ChcProblem prob = helix_chc_test::parse_horn_script(th, R"(
            (set-logic HORN)
            (declare-fun Acc (String String) Bool)
            (assert (forall ((X String) (Y String))
                (=> (or (and (= X "0101") (= Y "01"))
                        (and (= X "10") (= Y "1010")))
                    (Acc X Y))))
            (assert (forall ((X String) (Y String) (A String))
                (=> (and (= X A) (= Y A)
                         (str.in_re A (re.* (re.union (str.to_re "1") (str.to_re "0"))))
                         (Acc X Y))
                    false)))
            (assert (forall ((X1 String) (X String) (Y1 String) (Y String))
                (=> (and (Acc X Y) (= X1 (str.++ X "0101")) (= Y1 (str.++ Y "01")))
                    (Acc X1 Y1))))
            (assert (forall ((X1 String) (X String) (Y1 String) (Y String))
                (=> (and (Acc X Y) (= X1 (str.++ X "10")) (= Y1 (str.++ Y "1010")))
                    (Acc X1 Y1))))
        )", ok, err);
        CHECK_MSG(ok, err);

        ChcSolution sol;
        CHECK(ChcPcpSolver::try_solve_pcp(prob, sol));
        CHECK_MSG(ChcVerifier::verify_solution(prob, sol, err), err);
    }

    // 3. try_solve_pcp rejects trivially solvable PCP ("0", "0")
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err;
        ChcProblem prob = helix_chc_test::parse_horn_script(th, R"(
            (set-logic HORN)
            (declare-fun Acc (String String) Bool)
            (assert (forall ((X String) (Y String))
                (=> (and (= X "0") (= Y "0")) (Acc X Y))))
            (assert (forall ((X String) (Y String))
                (=> (and (Acc X Y) (= X Y)) false)))
            (assert (forall ((X1 String) (X String) (Y1 String) (Y String))
                (=> (and (Acc X Y) (= X1 (str.++ X "0")) (= Y1 (str.++ Y "0")))
                    (Acc X1 Y1))))
        )", ok, err);
        CHECK_MSG(ok, err);
        ChcSolution sol;
        CHECK(!ChcPcpSolver::try_solve_pcp(prob, sol));
    }

    // 4. Lyndon word check + solver + verifier + CRITICAL negative test (|c| > 1)
    {
        CHECK(!ChcPcpSolver::is_lyndon_word(UString::from_ascii("")));
        CHECK(ChcPcpSolver::is_lyndon_word(UString::from_ascii("0")));
        CHECK(ChcPcpSolver::is_lyndon_word(UString::from_ascii("1")));
        CHECK(ChcPcpSolver::is_lyndon_word(UString::from_ascii("001")));
        CHECK(ChcPcpSolver::is_lyndon_word(UString::from_ascii("01011")));
        CHECK(!ChcPcpSolver::is_lyndon_word(UString::from_ascii("00")));
        CHECK(!ChcPcpSolver::is_lyndon_word(UString::from_ascii("10")));
        CHECK(!ChcPcpSolver::is_lyndon_word(UString::from_ascii("01010")));

        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err;
        ChcProblem prob = helix_chc_test::parse_horn_script(th, R"(
            (set-logic HORN)
            (declare-fun Acc (String) Bool)
            (assert (forall ((W String)) (=> (or (= W "0") (= W "1")) (Acc W))))
            (assert (forall ((W String) (V String) (A String))
                (=> (and (Acc W) (= W (str.++ A V))
                         (str.in_re A (re.+ (re.union (str.to_re "0") (str.to_re "1"))))
                         (str.in_re V (re.+ (re.union (str.to_re "0") (str.to_re "1"))))
                         (not (str.< W V)))
                    false)))
            (assert (forall ((W String) (V String))
                (=> (and (Acc W) (= V (str.++ "0" W)) (str.< "0" W)) (Acc V))))
            (assert (forall ((W String) (V String))
                (=> (and (Acc W) (= V (str.++ "1" W)) (str.< "1" W)) (Acc V))))
        )", ok, err);
        CHECK_MSG(ok, err);

        ChcSolution sol;
        CHECK(ChcPcpSolver::try_solve_lyndon(prob, sol));
        CHECK_MSG(ChcVerifier::verify_solution(prob, sol, err), err);

        // Negative test: multi-char prepend "01" is UNSOUND ("01" < "010" but "01010" is NOT Lyndon!).
        Theory th2;
        th2.set_logic(Logics::all_logic());
        ChcProblem bad_prob = helix_chc_test::parse_horn_script(th2, R"(
            (set-logic HORN)
            (declare-fun Acc (String) Bool)
            (assert (forall ((W String)) (=> (= W "010") (Acc W))))
            (assert (forall ((W String) (V String) (A String))
                (=> (and (Acc W) (= W (str.++ A V))
                         (not (= A "")) (not (= V "")) (not (str.< W V)))
                    false)))
            (assert (forall ((W String) (V String))
                (=> (and (Acc W) (= V (str.++ "01" W)) (str.< "01" W)) (Acc V))))
        )", ok, err);
        CHECK_MSG(ok, err);
        ChcSolution bad_sol;
        CHECK(!ChcPcpSolver::try_solve_lyndon(bad_prob, bad_sol));
    }

    // 5. Rule B: suffix-closure + non-overlapping KMP count automaton (pcp1 style)
    {
        SymbolicDerive d;
        ReId tok = d.mk_plus(d.mk_union(d.mk_char('1'), d.mk_string(UString::from_ascii("00"))));
        CHECK(ChcPcpSolver::check_suffix_closure(d, tok, 3, 3, 0,
                                                 UString::from_ascii("1111"), UString::from_ascii("1")));
        CHECK(ChcPcpSolver::check_suffix_closure(d, tok, 3, 3, 0,
                                                 UString::from_ascii("1"), UString::from_ascii("1100")));
        CHECK(ChcPcpSolver::check_suffix_closure(d, tok, 3, 3, 0,
                                                 UString::from_ascii("00"), UString::from_ascii("11")));
        // Negative check: dropping min_len to 1 allows s="1", where "1"++"1"="11" is a strict prefix of "1100"!
        CHECK(!ChcPcpSolver::check_suffix_closure(d, tok, 1, 1, 0,
                                                  UString::from_ascii("1"), UString::from_ascii("1100")));

        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err;
        ChcProblem prob = helix_chc_test::parse_horn_script(th, R"(
            (set-logic HORN)
            (declare-fun Acc (String String) Bool)
            (assert (forall ((X String) (Y String))
                (=> (or (and (= X "00") (= Y "11"))
                        (and (= X "1") (= Y "1100"))
                        (and (= X "1111") (= Y "1")))
                    (Acc X Y))))
            (assert (forall ((X String) (Y String))
                (=> (and (= X Y) (Acc X Y)) false)))
            (assert (forall ((X1 String) (X String) (Y1 String) (Y String))
                (=> (and (Acc X Y) (= X1 (str.++ X "1111")) (= Y1 (str.++ Y "1")))
                    (Acc X1 Y1))))
            (assert (forall ((X1 String) (X String) (Y1 String) (Y String))
                (=> (and (Acc X Y) (= X1 (str.++ X "1")) (= Y1 (str.++ Y "1100")))
                    (Acc X1 Y1))))
            (assert (forall ((X1 String) (X String) (Y1 String) (Y String))
                (=> (and (Acc X Y) (= X1 (str.++ X "00")) (= Y1 (str.++ Y "11")))
                    (Acc X1 Y1))))
        )", ok, err);
        CHECK_MSG(ok, err);

        ChcSolution sol;
        CHECK(ChcPcpSolver::try_solve_pcp(prob, sol));
        CHECK_MSG(ChcVerifier::verify_solution(prob, sol, err), err);
    }

    std::cout << "[PASS] test_pcp_and_lyndon_solvers\n";
}

} // namespace helix_chc_strings_test

int run_chc_strings_tests() {
    helix_chc_strings_test::test_automata_elim_helpers();
    helix_chc_strings_test::test_exact_str_teacher_classification();
    helix_chc_strings_test::test_joint_sfa_learner_and_attribution();
    helix_chc_strings_test::test_weq_diseq_prover();
    helix_chc_strings_test::test_pcp_and_lyndon_solvers();
    return 0;
}

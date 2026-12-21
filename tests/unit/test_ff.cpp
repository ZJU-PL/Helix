#include "test_helpers.hpp"
#include "theory/ff/ff_poly.hpp"

#include <iostream>
#include <random>
#include <string>
#include <vector>

using namespace helix;
using namespace helix::ff;
using namespace helix_test;

namespace {

const char* kBn254Prime =
    "21888242871839275222246405745257275088548364400416034343698204186575808495617";

BigInt find_non_residue(const BigInt& p) {
    BigInt half = (p - BigInt::one()) >> 1;
    for (int64_t a = 2; a < 1000; ++a) {
        BigInt ba(a);
        if (ff_pow(ba, half, p) == p - BigInt::one()) {
            return ba;
        }
    }
    return BigInt(2);
}

void test_ff_poly_and_roots() {
    // 1. Modular arithmetic over F_7 and BN254
    {
        BigInt p7(7);
        CHECK(ff_norm(BigInt(-1), p7) == BigInt(6));
        CHECK(ff_add(BigInt(5), BigInt(4), p7) == BigInt(2));
        CHECK(ff_sub(BigInt(2), BigInt(5), p7) == BigInt(4));
        CHECK(ff_mul(BigInt(3), BigInt(5), p7) == BigInt(1));
        BigInt inv;
        CHECK(ff_try_inv(BigInt(3), p7, inv) && inv == BigInt(5));
        CHECK(!ff_try_inv(BigInt(0), p7, inv));
        CHECK(ff_pow(BigInt(3), BigInt(6), p7) == BigInt(1));
    }

    // 2. Monomial ordering (grevlex vs lex, x0 > x1)
    {
        Monomial x0_2{{{0, 2}}};
        Monomial x0x1{{{0, 1}, {1, 1}}};
        Monomial x1_2{{{1, 2}}};
        CHECK(Monomial::compare(x0_2, x0x1, MonomialOrder::Grevlex) > 0);
        CHECK(Monomial::compare(x0x1, x1_2, MonomialOrder::Grevlex) > 0);
        CHECK(Monomial::compare(x0_2, x1_2, MonomialOrder::Lex) > 0);
        CHECK(Monomial::compare(x0x1, x1_2, MonomialOrder::Lex) > 0);
        Monomial x0{{{0, 1}}};
        CHECK(Monomial::compare(x0, x1_2, MonomialOrder::Lex) > 0);
        CHECK(Monomial::compare(x1_2, x0, MonomialOrder::Grevlex) > 0);
        CHECK(Monomial::divides(x0, x0x1));
        CHECK(!Monomial::divides(x0_2, x0x1));
        CHECK(Monomial::coprime(x0, x1_2));
    }

    // 3. Univariate root finding: small primes & 255-bit BN254 prime
    {
        std::mt19937_64 rng(42);
        bool trunc = false;

        // x^2 + 1 over F_2 -> {1}
        BigInt p2(2);
        auto r2 = FfUniPoly::distinct_roots(FfUniPoly({BigInt(1), BigInt(0), BigInt(1)}, p2), p2, rng, 64, trunc);
        CHECK(!trunc && r2.size() == 1 && r2[0] == BigInt(1));

        // x^2 + x + 1 over F_2 -> {}
        auto r2b = FfUniPoly::distinct_roots(FfUniPoly({BigInt(1), BigInt(1), BigInt(1)}, p2), p2, rng, 64, trunc);
        CHECK(!trunc && r2b.empty());

        // x^2 + 1 over F_3 -> {}
        BigInt p3(3);
        auto r3 = FfUniPoly::distinct_roots(FfUniPoly({BigInt(1), BigInt(0), BigInt(1)}, p3), p3, rng, 64, trunc);
        CHECK(!trunc && r3.empty());

        // x^2 + 1 over F_5 -> {2, 3}
        BigInt p5(5);
        auto r5 = FfUniPoly::distinct_roots(FfUniPoly({BigInt(1), BigInt(0), BigInt(1)}, p5), p5, rng, 64, trunc);
        CHECK(!trunc && r5.size() == 2 && r5[0] == BigInt(2) && r5[1] == BigInt(3));

        // (x - 13)(x - 101)(x - 123456789) over BN254 via Cantor-Zassenhaus
        BigInt pbn(kBn254Prime);
        BigInt a(13), b(101), c(123456789);
        FfUniPoly f1({ff_neg(a, pbn), BigInt(1)}, pbn);
        FfUniPoly f2({ff_neg(b, pbn), BigInt(1)}, pbn);
        FfUniPoly f3({ff_neg(c, pbn), BigInt(1)}, pbn);
        FfUniPoly prod = FfUniPoly::mul(FfUniPoly::mul(f1, f2, pbn), f3, pbn);
        auto rbn = FfUniPoly::distinct_roots(prod, pbn, rng, 64, trunc);
        CHECK(!trunc && rbn.size() == 3);
        CHECK(rbn[0] == a && rbn[1] == b && rbn[2] == c);

        // Non-residue quadratic over BN254 -> exact empty root set
        BigInt nres = find_non_residue(pbn);
        FfUniPoly irred({ff_neg(nres, pbn), BigInt(0), BigInt(1)}, pbn);
        auto rir = FfUniPoly::distinct_roots(irred, pbn, rng, 64, trunc);
        CHECK(!trunc && rir.empty());
    }

    // 4. Grobner basis: inconsistent system with provenance & elimination
    {
        BigInt p7(7);
        FfPoly x = FfPoly::variable(0, p7);
        FfPoly y = FfPoly::variable(1, p7);
        // x*y - 1 = 0, x - y = 0, x^2 - 2 = 0 (2 IS a QR mod 7: 3^2=2), wait make it x^2 - 3 = 0 -> inconsistent
        // Even simpler GB-only UNSAT over algebraic closure: x*y - 1 = 0, x = 0
        std::vector<TaggedPoly> gens = {
            TaggedPoly{x.mul(y, p7)->sub(FfPoly::constant(BigInt(1), p7), p7), ReasonSet{{0}, false}, 2},
            TaggedPoly{x, ReasonSet{{1}, false}, 1},
            TaggedPoly{FfPoly::variable(2, p7), ReasonSet{{2}, false}, 1},
        };
        GbConfig cfg;
        GbResult gbr = compute_groebner_basis(gens, p7, MonomialOrder::Grevlex, cfg);
        CHECK(gbr.status == GbStatus::UNSAT);
        // Provenance should NOT blame unrelated constraint 2
        CHECK(!gbr.unsat_reasons.all);
        CHECK(gbr.unsat_reasons.ids.size() == 2);
        CHECK(gbr.unsat_reasons.ids[0] == 0 && gbr.unsat_reasons.ids[1] == 1);
    }
}

void test_ff_smtlib_basic_and_gb() {
    // F_3: x^2 + 1 = 0 is UNSAT
    CHECK(trim(run_smt2(R"(
        (set-logic QF_FF)
        (declare-const x (_ FiniteField 3))
        (assert (= (ff.add (ff.mul x x) (_ ff1 3)) (_ ff0 3)))
        (check-sat)
    )")) == "unsat");

    // F_5: x^2 + 1 = 0 is SAT (model-check-mode verifies x^2 + 1 == 0)
    {
        std::string out = trim(run_smt2(R"(
            (set-logic QF_FF)
            (set-option :produce-models true)
            (set-option :model-check-mode true)
            (declare-const x (_ FiniteField 5))
            (assert (= (ff.add (ff.mul x x) (_ ff1 5)) (_ ff0 5)))
            (check-sat)
            (get-value (x))
        )"));
        CHECK(out.find("sat") == 0);
        CHECK(out.find("(_ ff2 5)") != std::string::npos || out.find("(_ ff3 5)") != std::string::npos);
    }

    // F_5: Rabinowitsch disequalities ruling out both roots -> UNSAT
    CHECK(trim(run_smt2(R"(
        (set-logic QF_FF)
        (declare-const x (_ FiniteField 5))
        (assert (= (ff.add (ff.mul x x) #f1m5) #f0m5))
        (assert (distinct x #f2m5))
        (assert (distinct x #f3m5))
        (check-sat)
    )")) == "unsat");

    // F_7: x*y = 1 and x + y = 1 => y^2 - y + 1 = 0 (roots 3 and 5 mod 7) => SAT
    CHECK(trim(run_smt2(R"(
        (set-logic QF_FF)
        (set-option :model-check-mode true)
        (declare-const x (_ FiniteField 7))
        (declare-const y (_ FiniteField 7))
        (assert (= (ff.mul x y) (_ ff1 7)))
        (assert (= (ff.add x y) (_ ff1 7)))
        (check-sat)
    )")) == "sat");

    // F_7: x*y = 1 and x + y = 3 => y^2 - 3y + 1 = 0 (disc=5, non-residue mod 7) => UNSAT
    CHECK(trim(run_smt2(R"(
        (set-logic QF_FF)
        (declare-const x (_ FiniteField 7))
        (declare-const y (_ FiniteField 7))
        (assert (= (ff.mul x y) (_ ff1 7)))
        (assert (= (ff.add x y) (_ ff3 7)))
        (check-sat)
    )")) == "unsat");

    // F_2: Pigeonhole distinct(x, y, z) => UNSAT
    CHECK(trim(run_smt2(R"(
        (set-logic QF_FF)
        (declare-const x (_ FiniteField 2))
        (declare-const y (_ FiniteField 2))
        (declare-const z (_ FiniteField 2))
        (assert (distinct x y z))
        (check-sat)
    )")) == "unsat");

    // F_2: x*y = 1 and x + y = 1 => UNSAT (no F_2 root of t^2 + t + 1)
    CHECK(trim(run_smt2(R"(
        (set-logic QF_FF)
        (declare-const x (_ FiniteField 2))
        (declare-const y (_ FiniteField 2))
        (assert (= (ff.mul x y) #f1m2))
        (assert (= (ff.add x y) #f1m2))
        (check-sat)
    )")) == "unsat");
}

void test_ff_syntax_bool_ite_and_crypto_prime() {
    // Operators: ff.sub, ff.neg, variadic ff.add/ff.mul, ff.bitsum, #f-1m7, let, define-fun, ite
    CHECK(trim(run_smt2(R"(
        (set-logic QF_FF)
        (set-option :model-check-mode true)
        (define-fun is_bit ((b (_ FiniteField 7))) Bool
            (= (ff.mul b (ff.sub b #f1m7)) #f0m7))
        (declare-const b0 (_ FiniteField 7))
        (declare-const b1 (_ FiniteField 7))
        (declare-const b2 (_ FiniteField 7))
        (declare-const flag Bool)
        (declare-const y (_ FiniteField 7))
        (assert (is_bit b0))
        (assert (is_bit b1))
        (assert (is_bit b2))
        (assert (= (ff.bitsum b0 b1 b2) #f5m7))
        (assert (= (ff.neg #f1m7) #f-1m7))
        (assert (= y (ite flag (ff.add b0 b1 b2) (ff.mul #f2m7 b2))))
        (assert (let ((s (ff.sub y #f2m7))) (= s #f0m7)))
        (check-sat)
    )")) == "sat");

    // 255-bit BN254 R1CS-like circuit: SAT with model check
    {
        std::string q = std::string(R"(
            (set-logic QF_FF)
            (set-option :produce-models true)
            (set-option :model-check-mode true)
            (define-sort F () (_ FiniteField )") + kBn254Prime + R"())
            (declare-const a F)
            (declare-const b F)
            (declare-const c F)
            (declare-const bit F)
            (assert (= (ff.mul bit (ff.sub bit (_ ff1 )" + kBn254Prime + R"())) (_ ff0 )" + kBn254Prime + R"()))
            (assert (= (ff.mul a b) c))
            (assert (= (ff.add a b) (_ ff10 )" + kBn254Prime + R"()))
            (assert (= c (_ ff21 )" + kBn254Prime + R"()))
            (assert (distinct bit (_ ff0 )" + kBn254Prime + R"()))
            (check-sat)
        )";
        CHECK(trim(run_smt2(q)) == "sat");
    }

    // 255-bit BN254 quadratic non-residue: UNSAT
    {
        BigInt pbn(kBn254Prime);
        BigInt nres = find_non_residue(pbn);
        std::string q = std::string(R"(
            (set-logic QF_FF)
            (declare-const x (_ FiniteField )") + kBn254Prime + R"())
            (assert (= (ff.mul x x) (_ ff)" + nres.to_string() + " " + kBn254Prime + R"()))
            (check-sat)
        )";
        CHECK(trim(run_smt2(q)) == "unsat");
    }

    // 255-bit BN254 zero-divisor splitting
    {
        std::string q = std::string(R"(
            (set-logic QF_FF)
            (set-option :model-check-mode true)
            (define-sort F () (_ FiniteField )") + kBn254Prime + R"())
            (declare-const x F)
            (declare-const y F)
            (assert (= (ff.mul x y) (_ ff0 )" + kBn254Prime + R"()))
            (assert (distinct x (_ ff0 )" + kBn254Prime + R"()))
            (assert (distinct y (_ ff0 )" + kBn254Prime + R"()))
            (check-sat)
        )";
        CHECK(trim(run_smt2(q)) == "unsat");
    }

    // Multiple distinct prime fields in one script
    CHECK(trim(run_smt2(R"(
        (set-logic QF_FF)
        (set-option :model-check-mode true)
        (declare-const x (_ FiniteField 3))
        (declare-const y (_ FiniteField 5))
        (assert (= (ff.add x #f1m3) #f0m3))
        (assert (= (ff.add (ff.mul y y) #f1m5) #f0m5))
        (check-sat)
    )")) == "sat");

    // ALL logic dispatch + push/pop + get-assignment
    CHECK(trim(run_smt2(R"(
        (set-logic ALL)
        (set-option :produce-assignments true)
        (declare-const x (_ FiniteField 5))
        (assert (! (= (ff.mul x x) #f4m5) :named a1))
        (push 1)
        (assert (distinct x #f2m5))
        (assert (distinct x #f3m5))
        (check-sat)
        (pop 1)
        (check-sat)
        (get-assignment)
    )")) == "unsat\nsat\n((a1 true))");

    // Composite order rejected cleanly
    {
        std::string err = run_smt2(R"(
            (set-logic QF_FF)
            (declare-const x (_ FiniteField 9))
            (check-sat)
        )", {{":continue-on-error", "true"}});
        CHECK(err.find("error") != std::string::npos);
    }
    {
        std::string err = run_smt2(R"(
            (set-logic QF_FF)
            (declare-const x (_ FiniteField 1))
            (check-sat)
        )", {{":continue-on-error", "true"}});
        CHECK(err.find("error") != std::string::npos);
    }

    // Proof mode on QF_FF returns unknown honestly rather than treating ff.* as UF
    CHECK(trim(run_smt2(R"(
        (set-logic QF_FF)
        (set-option :produce-proofs true)
        (declare-const x (_ FiniteField 3))
        (assert (= (ff.add (ff.mul x x) #f1m3) #f0m3))
        (check-sat)
    )")) == "unknown");
}

} // namespace

int main() {
    test_ff_poly_and_roots();
    test_ff_smtlib_basic_and_gb();
    test_ff_syntax_bool_ite_and_crypto_prime();
    std::cout << "All QF_FF tests passed!\n";
    return 0;
}

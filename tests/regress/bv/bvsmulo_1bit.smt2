; 1-bit signed bvsmulo: #b1 is -1, so (-1) * (-1) overflows [-1, 0].
(set-logic QF_BV)
(declare-const x (_ BitVec 1))
(assert (bvsmulo x #b1))
(set-info :status sat)
(check-sat)
(assert (distinct x #b1))
(set-info :status unsat)
(check-sat)

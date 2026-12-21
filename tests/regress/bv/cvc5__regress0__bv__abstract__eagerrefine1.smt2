(set-logic QF_BV)
(set-info :status unsat)
(declare-const x (_ BitVec 1))
(check-sat-assuming ((bvuaddo ((_ zero_extend 99) x) (bvsdiv (_ bv1 100) ((_ zero_extend 99) x)))))

(set-logic QF_BV)
(set-info :status unsat)
(declare-const x (_ BitVec 1))
(check-sat-assuming ((bvsaddo (_ bv0 62) (ite (= x #b1) (_ bv2 62) (_ bv1 62)))))

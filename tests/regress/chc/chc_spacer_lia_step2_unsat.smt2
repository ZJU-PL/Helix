; @args: chc.engine=spacer chc.preprocess=false
(set-logic HORN)
(set-info :status unsat)
(declare-fun P (Int) Bool)
(assert (P 0))
(assert (forall ((x Int)) (=> (P x) (P (+ x 2)))))
(assert (forall ((x Int)) (=> (and (P x) (= x 6)) false)))
(check-sat)

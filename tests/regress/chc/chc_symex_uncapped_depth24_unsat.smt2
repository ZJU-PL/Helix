; @args: chc.engine=symex chc.preprocess=false chc.accel=false
(set-logic HORN)
(set-info :status unsat)
(declare-fun P (Int) Bool)
(assert (P 0))
(assert (forall ((x Int)) (=> (P x) (P (+ x 1)))))
(assert (forall ((x Int)) (=> (and (P x) (= x 24)) false)))
(check-sat)

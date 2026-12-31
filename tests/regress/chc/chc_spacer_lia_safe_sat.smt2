; @args: chc.engine=spacer chc.preprocess=false
(set-logic HORN)
(set-info :status sat)
(declare-fun P (Int) Bool)
(assert (P 0))
(assert (forall ((x Int)) (=> (and (P x) (< x 100)) (P (+ x 1)))))
(assert (forall ((x Int)) (=> (and (P x) (< x 0)) false)))
(check-sat)

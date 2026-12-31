; @args: chc.engine=cegar chc.accel=true chc.preprocess=false
(set-logic HORN)
(set-info :status sat)
(declare-fun P (Int) Bool)
(assert (P 0))
(assert (forall ((x Int)) (=> (and (P x) (or (<= x 2) (>= x 8))) (P (+ x 1)))))
(assert (forall ((x Int)) (=> (and (P x) (= x 9)) false)))
(check-sat)

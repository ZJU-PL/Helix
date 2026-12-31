; @args: chc.engine=cegar chc.accel=true chc.preprocess=false
(set-logic HORN)
(set-info :status sat)
(declare-fun P (Int Int) Bool)
(assert (P 0 10))
(assert (forall ((x Int) (y Int)) (=> (and (P x y) (< x 50) (>= y 8)) (P (+ x 1) 5))))
(assert (forall ((x Int) (y Int)) (=> (and (P x y) (= x 2)) false)))
(check-sat)

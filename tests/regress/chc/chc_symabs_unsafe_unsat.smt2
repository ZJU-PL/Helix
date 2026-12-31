; @args: chc.engine=symabs chc.preprocess=false
(set-logic HORN)
(declare-fun Inv (Int) Bool)
(assert (Inv 0))
(assert (forall ((x Int)) (=> (and (Inv x) (< x 10)) (Inv (+ x 1)))))
(assert (forall ((x Int)) (=> (and (Inv x) (= x 5)) false)))
(check-sat)

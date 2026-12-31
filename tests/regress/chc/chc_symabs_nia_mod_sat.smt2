; @args: chc.engine=symabs chc.symabs_domain=interval chc.preprocess=false
(set-logic HORN)
(declare-fun Inv (Int Int) Bool)
(assert (Inv 0 0))
(assert (forall ((x Int) (r Int))
    (=> (and (Inv x r) (< x 100)) (Inv (+ x 1) (mod (+ x 1) 4)))))
(assert (forall ((x Int) (r Int))
    (=> (and (Inv x r) (or (< r 0) (>= r 4) (< x 0))) false)))
(check-sat)

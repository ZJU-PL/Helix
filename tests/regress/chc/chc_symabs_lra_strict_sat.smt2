; @args: chc.engine=symabs chc.symabs_domain=interval chc.preprocess=false
(set-logic HORN)
(declare-fun Inv (Real) Bool)
(assert (Inv 0.0))
(assert (forall ((x Real))
    (=> (and (Inv x) (< x 1.5)) (Inv (/ (+ x 1.5) 2.0)))))
(assert (forall ((x Real))
    (=> (and (Inv x) (or (< x 0.0) (>= x 1.5))) false)))
(check-sat)

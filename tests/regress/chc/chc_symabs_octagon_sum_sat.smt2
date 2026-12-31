; @args: chc.engine=symabs chc.symabs_domain=octagon chc.preprocess=false
(set-logic HORN)
(declare-fun Inv (Int Int) Bool)
(assert (Inv 0 100))
(assert (forall ((x Int) (y Int))
    (=> (and (Inv x y) (< x 100)) (Inv (+ x 1) (- y 1)))))
(assert (forall ((x Int) (y Int))
    (=> (and (Inv x y) (or (< x 0) (< y 0) (not (= (+ x y) 100)))) false)))
(check-sat)

; @args: chc.engine=symabs chc.symabs_domain=poly chc.preprocess=false
(set-logic HORN)
(declare-fun Inv (Int Int) Bool)
(assert (Inv 0 0))
(assert (forall ((x Int) (y Int))
    (=> (and (Inv x y) (< x 50)) (Inv (+ x 1) (+ y 2)))))
(assert (forall ((x Int) (y Int))
    (=> (and (Inv x y) (or (< x 0) (not (= (- (* 2 x) y) 0)))) false)))
(check-sat)

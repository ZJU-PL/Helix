; @args: chc.engine=spacer chc.preprocess=false
(set-logic HORN)
(set-info :status sat)
(declare-fun Inv (Int Int) Bool)
(assert (Inv 5 1))
(assert (forall ((x Int) (y Int)) (=> (Inv x y) (Inv x (* x y)))))
(assert (forall ((x Int) (y Int)) (=> (and (Inv x y) (<= y 0)) false)))
(check-sat)

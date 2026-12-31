; @args: chc.engine=kind chc.preprocess=false
(set-logic HORN)
(set-info :status sat)
(declare-fun Inv (Int) Bool)
(assert (Inv 1))
(assert (forall ((x Int)) (=> (Inv x) (Inv (+ x 2)))))
(assert (forall ((x Int)) (=> (and (Inv x) (<= x 0)) false)))
(check-sat)

; @args: chc.engine=kind chc.preprocess=false
(set-logic HORN)
(set-info :status sat)
(declare-fun Inv (Int Int) Bool)
(assert (Inv 0 0))
(assert (forall ((s Int) (x Int)) (=> (Inv s x) (Inv 1 s))))
(assert (forall ((s Int) (x Int)) (=> (and (Inv s x) (< x 0)) false)))
(check-sat)

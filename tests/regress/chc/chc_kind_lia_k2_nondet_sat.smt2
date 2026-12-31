; @args: chc.engine=kind chc.preprocess=false
(set-logic HORN)
(set-info :status sat)
(declare-fun Inv (Int Int) Bool)
(assert (Inv 0 0))
(assert (forall ((s Int) (x Int) (sp Int) (xp Int))
  (=> (and (Inv s x) (>= sp 1) (>= xp s)) (Inv sp xp))))
(assert (forall ((s Int) (x Int)) (=> (and (Inv s x) (< x 0)) false)))
(check-sat)

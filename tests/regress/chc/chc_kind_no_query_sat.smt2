; @args: chc.engine=kind chc.preprocess=false
(set-logic HORN)
(set-info :status sat)
(declare-fun PNQ (Int) Bool)
(assert (PNQ 0))
(assert (forall ((x Int)) (=> (PNQ x) (PNQ (+ x 1)))))
(check-sat)

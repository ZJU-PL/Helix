; @args: chc.engine=ice chc.preprocess=false
(set-logic HORN)
(set-info :status sat)
(declare-fun Even (Int) Bool)
(assert (Even 0))
(assert (forall ((x Int)) (=> (Even x) (Even (+ x 2)))))
(assert (forall ((x Int)) (=> (and (Even x) (= (mod x 2) 1)) false)))
(check-sat)

; @args: chc.engine=symex chc.preprocess=false
(set-logic HORN)
(set-info :status unsat)
(declare-fun R (Int) Bool)
(assert (R 1))
(assert (forall ((a Int) (b Int)) (=> (and (R a) (R b)) (R (+ a b)))))
(assert (forall ((x Int)) (=> (and (R x) (= x 4)) false)))
(check-sat)

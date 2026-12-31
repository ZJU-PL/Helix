; @args: chc.engine=ice chc.preprocess=false
(set-logic HORN)
(set-info :status unsat)
(declare-fun R (Real) Bool)
(assert (R 0.0))
(assert (forall ((x Real)) (=> (R x) (R (+ x 0.5)))))
(assert (forall ((x Real)) (=> (and (R x) (= x 1.5)) false)))
(check-sat)

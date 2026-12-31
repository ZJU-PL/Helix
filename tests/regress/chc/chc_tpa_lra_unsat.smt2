; @args: chc.engine=tpa chc.preprocess=false
(set-logic HORN)
(set-info :status unsat)
(declare-fun InvRU (Real) Bool)
(assert (InvRU 0.0))
(assert (forall ((x Real)) (=> (InvRU x) (InvRU (+ x 0.5)))))
(assert (forall ((x Real)) (=> (and (InvRU x) (>= x 2.0)) false)))
(check-sat)

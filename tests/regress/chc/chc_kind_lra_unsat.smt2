; @args: chc.engine=kind chc.preprocess=false
(set-logic HORN)
(set-info :status unsat)
(declare-fun InvU (Real) Bool)
(assert (InvU 0.0))
(assert (forall ((x Real)) (=> (InvU x) (InvU (+ x 0.5)))))
(assert (forall ((x Real)) (=> (and (InvU x) (>= x 2.0)) false)))
(check-sat)

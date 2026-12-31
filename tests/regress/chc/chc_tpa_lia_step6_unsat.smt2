; @args: chc.engine=tpa chc.preprocess=false
(set-logic HORN)
(set-info :status unsat)
(declare-fun InvU (Int) Bool)
(assert (InvU 0))
(assert (forall ((x Int)) (=> (InvU x) (InvU (+ x 1)))))
(assert (forall ((x Int)) (=> (and (InvU x) (= x 6)) false)))
(check-sat)

; @args: chc.engine=tpa
(set-logic HORN)
(set-info :status unsat)
(declare-fun U (Int) Bool)
(assert (U 0))
(assert (forall ((x Int)) (=> (U x) (U (+ x 1)))))
(assert (forall ((x Int)) (=> (and (U x) (= x 12)) false)))
(check-sat)

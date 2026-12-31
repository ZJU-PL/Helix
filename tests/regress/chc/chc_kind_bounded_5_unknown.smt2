; @args: chc.engine=kind chc.preprocess=false chc.max_iterations=5
(set-logic HORN)
(set-info :status unknown)
(declare-fun C (Int) Bool)
(assert (C 0))
(assert (forall ((x Int)) (=> (C x) (C (+ x 1)))))
(assert (forall ((x Int)) (=> (and (C x) (= x 70)) false)))
(check-sat)

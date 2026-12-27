(set-logic FP)
(set-info :status unsat)
(assert (forall ((x Float16)) (not (fp.isNaN x))))
(check-sat)

(set-logic NIA)
(set-info :status unsat)
(assert (forall ((x Int)) (> (* x x) 0)))
(check-sat)

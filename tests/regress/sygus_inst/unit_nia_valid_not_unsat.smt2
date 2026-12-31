(set-logic NIA)
(set-option :sygus-inst "only")
(assert (forall ((x Int)) (>= (* x x) 0)))
(check-sat)

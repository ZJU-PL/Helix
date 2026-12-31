(set-logic NIA)
(assert (forall ((x Int)) (forall ((y Int)) (>= (+ (* x x) (* y y)) 0))))
(set-info :status sat)
(check-sat)

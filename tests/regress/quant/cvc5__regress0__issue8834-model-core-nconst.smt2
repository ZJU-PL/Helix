(set-logic ALL)
(assert (exists ((x Int)) (= (div 1 x x) 0)))
(check-sat)

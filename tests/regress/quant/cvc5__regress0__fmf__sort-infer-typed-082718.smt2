(set-logic ALL)
(assert (not (exists ((X Int)) (not (= X 12)) )))
(check-sat)

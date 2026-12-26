(set-logic ALL)
(set-info :status unsat)
(assert (= (str.to_int "0007") (- 1)))
(check-sat)

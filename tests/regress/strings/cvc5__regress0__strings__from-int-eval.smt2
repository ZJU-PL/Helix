(set-logic ALL)
(set-info :status unsat)
(assert (= (str.from_int 123) "124"))
(check-sat)

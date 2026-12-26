(set-logic ALL)
(set-info :status unsat)
(assert (= (re.union (str.to_re "A") (str.to_re "B")) (str.to_re "C")))
(check-sat)

(set-logic ALL)
(set-info :status sat)
(assert (= (re.union (str.to_re "A") (str.to_re "B")) (re.union (str.to_re "B") (str.to_re "A"))))
(check-sat)

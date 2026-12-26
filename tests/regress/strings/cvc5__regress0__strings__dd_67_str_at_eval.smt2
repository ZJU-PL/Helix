(set-logic ALL)
(set-info :status unsat)
(assert (>= (ite (str.prefixof "" (str.at "" 0)) 0 0) 1))
(check-sat)

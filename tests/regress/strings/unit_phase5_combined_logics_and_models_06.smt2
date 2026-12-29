(set-logic QF_S)
(assert (str.in_re "a" (re.comp (re.++ (re.* re.allchar) (re.range "a" "z")))))
(set-info :status unsat)
(check-sat)

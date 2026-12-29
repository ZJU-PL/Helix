(set-logic QF_S)
(assert (= (re.inter   (re.++ re.all re.allchar re.all (str.to_re "ab") re.all (str.to_re "cd") re.all)   (re.++ re.all (str.to_re "xy") re.all re.allchar re.all (str.to_re "z"))) re.none))
(set-info :status unsat)
(check-sat)

; Tests the evaluate proof rule on str.replace_all whose arguments are
; constant but not literals.
(set-logic QF_SLIA)
(set-info :status unsat)
(assert (not (= (= "2" (str.replace_all (str.++ "a" "b") "x" "y")) false)))
(check-sat)

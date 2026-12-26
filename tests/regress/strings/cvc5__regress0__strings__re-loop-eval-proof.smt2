; Ensures that evaluating membership in a non-rewritten re.loop does not
; crash during proof reconstruction.
(set-logic QF_S)
(set-info :status unsat)
(assert (not (= (and (str.in_re "b" ((_ re.loop 2 2) re.allchar)) false) false)))
(check-sat)

(set-logic QF_LIRA)
(declare-fun r () Real)
(assert (> (to_int r) r))
(check-sat)

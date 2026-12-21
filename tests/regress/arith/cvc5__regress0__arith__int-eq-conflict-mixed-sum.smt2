(set-logic QF_LIRA)
(declare-fun x () Int)
(assert (= (- 0.5 (to_real x)) (* 0.5 (to_real x))))
(check-sat)

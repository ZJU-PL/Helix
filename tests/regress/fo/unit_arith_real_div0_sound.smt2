; @args: -t 400
(set-logic UFLRA)
(set-option :fo-sup-mode "only")
(declare-fun P (Real) Bool)
(assert (forall ((x Real)) (P x)))
(assert (= (/ 6.0 0.0) 5.0))
(set-info :status unknown)
(check-sat)

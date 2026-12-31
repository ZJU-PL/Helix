; @args: -t 400
(set-logic UFLIA)
(set-option :fo-sup-mode "only")
(assert (forall ((x Int)) (or (< (* 2 x) 1) (< 1 (* 2 x)))))
(set-info :status unknown)
(check-sat)

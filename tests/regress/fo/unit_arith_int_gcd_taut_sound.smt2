; @args: -t 400
(set-logic UFLIA)
(set-option :fo-sup-mode "only")
(assert (forall ((x Int)) (not (= (* 2 x) 3))))
(set-info :status unknown)
(check-sat)

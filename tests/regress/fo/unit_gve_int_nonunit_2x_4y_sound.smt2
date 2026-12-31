; @args: -t 400
(set-logic UFLIA)
(set-option :fo-sup-mode "only")
(assert (forall ((x Int) (y Int)) (not (= (+ (* 2 x) (* 4 y)) 1))))
(set-info :status unknown)
(check-sat)

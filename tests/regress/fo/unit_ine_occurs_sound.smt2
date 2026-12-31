; @args: -t 400
(set-logic UFLIA)
(set-option :fo-sup-mode "only")
(declare-fun f (Int) Int)
(assert (forall ((x Int)) (< x (f x))))
(set-info :status unknown)
(check-sat)

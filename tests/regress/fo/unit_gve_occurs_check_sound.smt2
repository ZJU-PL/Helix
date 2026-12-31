; @args: -t 400
(set-logic UFLIA)
(set-option :fo-sup-mode "only")
(declare-fun f (Int) Int)
(assert (forall ((x Int)) (not (= (+ x (f x)) 5))))
(set-info :status unknown)
(check-sat)

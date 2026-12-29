(set-logic UFLIA)
(set-option :induct-mode "only")
(define-fun-rec rem_r ((x Int) (y Int)) Int
    (ite (<= x y) x (rem_r (- x y) y)))
(assert (not (forall ((x Int) (y Int)) (=> (>= y 1) (<= (rem_r x y) y)))))
(set-info :status unsat)
(check-sat)

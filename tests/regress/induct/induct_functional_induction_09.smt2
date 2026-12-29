(set-logic UFLIA)
(set-option :induct-mode "only")
(define-fun-rec sum_r ((x Int)) Int
    (ite (<= x 0) 0 (+ x (sum_r (- x 1)))))
(assert (not (forall ((x Int)) (>= (sum_r x) 1))))
(set-info :status unknown)
(check-sat)

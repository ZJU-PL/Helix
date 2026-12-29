(set-logic UFLIA)
(set-option :induct-mode "only")
(define-fun-rec bad ((x Int)) Int
    (ite (= x 0) 0 (+ 1 (bad (- x 1)))))
(assert (not (forall ((x Int)) (>= x 0))))
(set-info :status unknown)
(check-sat)

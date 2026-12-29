(set-logic HORN)
(define-fun-rec rsum ((x Real)) Real
  (ite (<= x 0.0) 0.0 (+ x (rsum (- x 1.0)))))
(assert (forall ((x Real)) (=> (< (rsum x) 0.0) false)))
(set-info :status sat)
(check-sat)

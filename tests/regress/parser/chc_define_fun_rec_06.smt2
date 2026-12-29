(set-logic HORN)
(define-fun dec ((x Int)) Int (- x 1))
(define-fun-rec f ((n Int)) Int
  (+ 1 (ite (<= n 0) 0 (let ((p (f (dec n)))) p))))
(assert (forall ((n Int)) (=> (< (f n) 1) false)))
(set-info :status sat)
(check-sat)

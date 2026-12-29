(set-logic HORN)
(define-fun-rec mc91 ((n Int)) Int
  (ite (> n 100) (- n 10) (mc91 (mc91 (+ n 11)))))
(assert (forall ((n Int)) (=> (and (<= n 100) (not (= (mc91 n) 91))) false)))
(set-info :status sat)
(check-sat)

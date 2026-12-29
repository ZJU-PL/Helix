(set-logic HORN)
(define-fun-rec sum ((n Int)) Int
  (ite (<= n 0) 0 (+ n (sum (- n 1)))))
(assert (forall ((n Int)) (=> (= (sum n) 6) false)))
(set-info :status unsat)
(check-sat)

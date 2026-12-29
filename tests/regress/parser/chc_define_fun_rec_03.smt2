(set-logic HORN)
(define-fun-rec fact ((n Int)) Int
  (ite (<= n 0) 1 (* n (fact (- n 1)))))
(assert (forall ((n Int)) (=> (< (fact n) 1) false)))
(set-info :status sat)
(check-sat)

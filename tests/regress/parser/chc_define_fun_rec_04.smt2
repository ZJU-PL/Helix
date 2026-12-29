(set-logic HORN)
(define-fun-rec fact ((n Int)) Int
  (ite (<= n 0) 1 (* n (fact (- n 1)))))
(assert (=> (= (fact 4) 24) false))
(set-info :status unsat)
(check-sat)

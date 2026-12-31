(set-logic HORN)
(define-fun-rec sum ((n Int)) Int
  (ite (<= n 0) 0 (+ n (sum (- n 1)))))
(declare-fun P (Int) Bool)
(assert (forall ((n Int)) (=> (= n (sum 3)) (P n))))
(assert (forall ((x Int)) (=> (P x) (P (+ x 1)))))
(assert (forall ((x Int)) (=> (and (P x) (< x 0)) false)))
(check-sat)
(get-model)

(set-option :chc.engine portfolio)
(set-logic HORN)
(set-info :status sat)
(define-fun-rec sum_up ((n Int)) Int
  (ite (<= n 0) 0 (+ n (sum_up (- n 1)))))
(declare-fun Inv (Int) Bool)
(assert (forall ((n Int)) (=> (>= n 0) (Inv n))))
(assert (forall ((n Int)) (=> (and (Inv n) (< (sum_up n) 0)) false)))
(check-sat)

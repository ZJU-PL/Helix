(set-logic HORN)
(define-funs-rec
  ((is_even ((n Int)) Bool)
   (is_odd ((n Int)) Bool))
  ((ite (<= n 0) true (is_odd (- n 1)))
   (ite (<= n 0) false (is_even (- n 1)))))
(assert (=> (not (is_odd 4)) false))
(set-info :status unsat)
(check-sat)

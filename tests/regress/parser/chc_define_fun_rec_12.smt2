(set-logic HORN)
(define-funs-rec
  ((is_even ((n Int)) Bool)
   (is_odd ((n Int)) Bool))
  ((or (= n 0) (and (> n 0) (is_odd (- n 1))))
   (and (> n 0) (is_even (- n 1)))))
(assert (=> (is_even 4) false))
(set-info :status unsat)
(check-sat)

(set-logic UFLIA)
(define-funs-rec
  ((ev ((x Int)) Bool) (od ((x Int)) Bool))
  ((ite (<= x 0) true (od (- x 1)))
   (ite (<= x 0) false (ev (- x 1)))))
(assert (not (ev 2)))
(set-info :status unsat)
(check-sat)

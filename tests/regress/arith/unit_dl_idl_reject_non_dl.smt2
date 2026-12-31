; @args: -o diff-logic-fast=true
(set-logic QF_IDL)
(declare-const x Int) (declare-const y Int)
(assert (<= (+ (* 2 x) y) 10))
(check-sat)

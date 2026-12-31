; @args: -o diff-logic-fast=false
(set-logic QF_IDL)
(declare-const x Int) (declare-const y Int) (declare-const z Int)
(assert (< x y)) (assert (< y z)) (assert (<= z x))
(set-info :status unsat)
(check-sat)

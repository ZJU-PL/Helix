; @args: -o diff-logic-fast=true
(set-logic QF_IDL)
(set-option :produce-unsat-cores true)
(declare-const x Int) (declare-const y Int)
(assert (! (< x y) :named a1))
(assert (! (< y x) :named a2))
(assert (! (> x 0) :named a3))
(check-sat)
(get-unsat-core)

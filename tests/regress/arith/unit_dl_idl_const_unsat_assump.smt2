; @args: -o diff-logic-fast=true
(set-logic QF_IDL)
(set-option :produce-unsat-assumptions true)
(declare-const x Int)
(assert (< 1 0))
(check-sat-assuming ((<= x 5)))
(get-unsat-assumptions)

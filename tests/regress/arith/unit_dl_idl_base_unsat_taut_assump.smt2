; @args: -o diff-logic-fast=true
(set-logic QF_IDL)
(set-option :produce-unsat-assumptions true)
(set-option :core.minimize true)
(declare-const x0 Int) (declare-const e0 Int)
(assert (not (= x0 x0)))
(check-sat-assuming ((< (- x0 x0) (- 2)) (= e0 e0 e0)))
(get-unsat-assumptions)

; @args: -o diff-logic-fast=true
(set-logic QF_RDL)
(set-option :produce-models true)
(set-option :model-check-mode true)
(declare-const x Real) (declare-const y Real)
(assert (= x 3.0)) (assert (= y 7.0))
(check-sat)
(get-value ((ite true x y) (ite false x y)))

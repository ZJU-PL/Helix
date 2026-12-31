; @args: -o diff-logic-fast=true -o theory-aware-branching=false
(set-logic QF_RDL)
(set-option :produce-models true)
(set-option :model-check-mode true)
(declare-const a Real) (declare-const b Real) (declare-const c Real)
(assert (or (< (- a b) 1.5) (<= (- b c) 2.5)))
(assert (or (< (- c a) (- 1.0)) (<= (- a c) 0.5)))
(assert (<= (- b a) 3.0))
(set-info :status sat) (check-sat)

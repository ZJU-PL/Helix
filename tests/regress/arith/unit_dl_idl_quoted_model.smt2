; @args: -o diff-logic-fast=true
(set-logic QF_IDL)
(set-option :produce-models true)
(declare-const |a b| Int)
(assert (= |a b| (- 5)))
(check-sat)
(get-model)

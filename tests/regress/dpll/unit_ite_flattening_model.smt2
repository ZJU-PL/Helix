; @args: -o ite-flattening=true
(set-logic QF_LIA)
(set-option :produce-models true)
(set-option :model-check-mode true)
(declare-const a Bool) (declare-const b Bool) (declare-const x Int)
(assert (= x (ite a (ite b 10 (ite a 20 99)) (ite a 88 30))))
(assert (= x 20))
(check-sat)
(get-value (a b x))

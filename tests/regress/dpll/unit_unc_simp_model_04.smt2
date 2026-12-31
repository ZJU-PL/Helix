(set-option :produce-models true)
(set-option :model-check-mode true)

(set-logic QF_UFLIA)
(declare-fun f (Int) Int) (declare-fun x () Int) (declare-fun y () Int)
(assert (= y (+ (f x) 3)))
(assert (= y 20))
(check-sat)
(get-model)

; @args: -o core-preproc=true
(set-logic QF_LIA)
(set-option :produce-models true)
(set-option :model-check-mode true)
(declare-const x Int) (declare-const y Int) (declare-const z Int)
(assert (= x (+ y 2))) (assert (= y (* 3 z))) (assert (= z 4))
(check-sat)
(get-value (x y z))

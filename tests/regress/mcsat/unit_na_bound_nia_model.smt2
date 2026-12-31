; @args: -o mcsat=on -o mcsat-na-bound=true
(set-logic QF_NIA)
(set-option :produce-models true)
(set-option :model-check-mode true)
(declare-const x Int) (declare-const y Int) (declare-const z Int)
(assert (> x 0)) (assert (> y 0)) (assert (> z 0))
(assert (= (+ (* x x) (* y y)) (* z z)))
(check-sat)
(get-model)

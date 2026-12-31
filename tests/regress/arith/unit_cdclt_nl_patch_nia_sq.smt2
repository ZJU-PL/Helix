; @args: -o mcsat=off -o produce-models=true -o model-check-mode=true

(set-logic QF_NIA)
(declare-const x Int) (declare-const y Int) (declare-const z Int)
(assert (= (* x y) z))
(assert (= (* x x) 9))
(assert (not (= x 0)))
(assert (>= y 2))
(set-info :status sat) (check-sat)

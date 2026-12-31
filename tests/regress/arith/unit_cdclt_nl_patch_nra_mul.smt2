; @args: -o mcsat=off -o produce-models=true -o model-check-mode=true

(set-logic QF_NRA)
(declare-const x Real) (declare-const y Real) (declare-const z Real)
(assert (= (* x y) z))
(assert (>= x 2.0)) (assert (>= y 3.0)) (assert (>= z 10.0))
(set-info :status sat) (check-sat)

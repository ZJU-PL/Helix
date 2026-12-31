; @args: -o mcsat=off -o produce-models=true -o model-check-mode=true

(set-logic QF_NRA)
(declare-const x Real) (declare-const y Real) (declare-const z Real)
(assert (= y (+ (* x x) 1.0)))
(assert (= z (+ (* y y) 1.0)))
(assert (<= z 1.0))
(set-info :status unsat) (check-sat)

; @args: -o mcsat=off -o produce-models=true -o model-check-mode=true

(set-logic QF_NRA)
(declare-const x Real) (declare-const y Real)
(assert (<= (+ (* x x) (* y y) 1.0) 0.0))
(set-info :status unsat) (check-sat)

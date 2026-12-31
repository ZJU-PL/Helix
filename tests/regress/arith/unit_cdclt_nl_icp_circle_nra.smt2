; @args: -o mcsat=off -o produce-models=true -o model-check-mode=true

(set-logic QF_NRA)
(declare-const x Real) (declare-const y Real)
(assert (<= (+ (* x x) (* y y)) 4.0))
(assert (>= x 3.0))
(set-info :status unsat) (check-sat)

; @args: -o mcsat=off -o produce-models=true -o model-check-mode=true

(set-logic QF_NIA)
(declare-const x Int) (declare-const y Int)
(assert (<= (+ (* x x) (* y y)) 2))
(assert (>= x 2))
(set-info :status unsat) (check-sat)

; @args: -o mcsat=off -o produce-models=true -o model-check-mode=true

(set-logic QF_NRA)
(declare-const x Real)
(assert (= (* x x) 4.0))
(assert (< x 0.0))
(set-info :status sat) (check-sat)

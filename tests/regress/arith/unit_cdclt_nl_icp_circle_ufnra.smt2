; @args: -o mcsat=off -o produce-models=true -o model-check-mode=true

(set-logic QF_UFNRA)
(declare-fun f (Real) Real)
(declare-const a Real) (declare-const b Real)
(assert (<= (+ (* (f a) (f a)) (* b b)) 4.0))
(assert (>= (f a) 3.0))
(set-info :status unsat) (check-sat)

; @args: -o mcsat=off -o produce-models=true -o model-check-mode=true

(set-logic QF_UFNRA)
(declare-fun f (Real) Real)
(declare-const x Real) (declare-const y Real) (declare-const z Real)
(assert (= (* x y) z))
(assert (= (f x) 1.0))
(assert (not (= (f y) 1.0)))
(set-info :status sat) (check-sat)

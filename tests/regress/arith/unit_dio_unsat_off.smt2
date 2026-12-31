; @args: -o la-diophantine=false
(set-logic QF_LIA)
(declare-const x Int) (declare-const y Int) (declare-const z Int)
(assert (= (+ (* 2 x) (* 4 y)) 1))
(assert (= (+ x y z) 10))
(set-info :status unsat)
(check-sat)

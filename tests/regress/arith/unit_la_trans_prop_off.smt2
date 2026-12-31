; @args: -o la-transitive-prop=false
(set-logic QF_LIA)
(declare-const x Int) (declare-const y Int) (declare-const z Int)
(assert (<= 0 x)) (assert (<= x 5))
(assert (= y (+ x 1))) (assert (= z (+ y 2)))
(assert (or (> z 8) (< z 3)))
(set-info :status unsat)
(check-sat)

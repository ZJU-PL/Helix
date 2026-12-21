(set-logic QF_LIRA)
(declare-fun x () Real)
(declare-fun n () Int)
(assert
    (and
        (>= (+ x (to_real n)) 1.0)
        (<= n 0)
        (<= x 0.0)
    )
)
(check-sat)

(set-logic ALL)
(declare-const x1 Real)
(assert (< (* x1 x1) 0.0))
(check-sat)

(set-logic ALL)
(declare-fun a () Int)
(assert (= (mod 0 a) 0))
(get-abduct A (= a 1))

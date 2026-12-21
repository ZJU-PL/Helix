(set-logic ALL)
(declare-fun n () Int)
(assert (= (mod n n) 1))
(check-sat)

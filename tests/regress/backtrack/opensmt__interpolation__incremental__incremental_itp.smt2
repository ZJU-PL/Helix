(set-logic QF_LRA)
(declare-fun b () Bool)
(assert (!
b
 :named p1))
(push 1)
(assert (! 
(not b)
 :named p2))
(check-sat)

; Proof of CTN_CONCAT_COM_NON_CTN where the non-contained component is a
; string constant of length > 1.
(set-logic QF_SLIA)
(set-info :status unsat)
(declare-const x String)
(declare-const n Int)
(assert (str.contains (str.++ "a" (str.substr "b" n 1)) (str.++ x "ba")))
(check-sat)

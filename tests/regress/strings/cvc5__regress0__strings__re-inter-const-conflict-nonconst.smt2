; Proof of re.inter constant elimination to re.none, where the intersection
; also contains a non-constant regular expression.
(set-logic QF_SLIA)
(set-info :status unsat)
(declare-const x String)
(declare-const y String)
(assert (str.in_re x (re.inter (str.to_re "b") (str.to_re y) (re.range "c" "d"))))
(check-sat)

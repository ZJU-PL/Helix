; @args: -o theory-aware-branching=false
(set-logic QF_LIA)
(set-option :produce-proofs true)
(set-option :proof-check-mode true)
(declare-const x Int) (declare-const y Int)
(assert (<= x 1))
(assert (>= x 3))
(assert (or (<= y 0) (<= y 5)))
(set-info :status unsat) (check-sat)

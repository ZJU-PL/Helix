(set-logic ALL)
(declare-const x (_ BitVec 1))
(assert (bvult (_ bv0 10) (bvxor ((_ zero_extend 9) x) ((_ zero_extend 9) x))))
(check-sat)

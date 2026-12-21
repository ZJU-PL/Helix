(set-logic ALL)
(declare-const __ (_ BitVec 1))
(assert (ite (bvuge (_ bv0 74) (bvsdiv ((_ zero_extend 73) __) (_ bv9444732965739290427392 74))) false true))
(check-sat)

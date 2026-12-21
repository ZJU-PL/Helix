(set-logic ALL)
(set-info :status unsat)
(assert (= (bvredxor (_ bv0 3)) (bvmul (bvnot (bvredxor (_ bv0 3))) (bvnot (bvredxor (_ bv0 3))))))
(check-sat)

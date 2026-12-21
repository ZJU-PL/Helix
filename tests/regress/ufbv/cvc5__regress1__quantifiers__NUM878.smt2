(set-logic BV)
(set-info :status unsat)
(assert (not (exists ((?X (_ BitVec 32))) (= (bvmul ?X ?X) ?X))))
(check-sat)

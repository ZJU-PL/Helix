(set-logic BV)
(assert (forall ((x (_ BitVec 8))) (distinct x #x00)))
(set-info :status unsat)
(check-sat)

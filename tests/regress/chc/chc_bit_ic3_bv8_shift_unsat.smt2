; @args: chc.engine=bit-ic3
(set-logic HORN)
(set-info :status unsat)
(declare-fun Shift ((_ BitVec 8)) Bool)
(assert (Shift #x01))
(assert (forall ((x (_ BitVec 8))) (=> (Shift x) (Shift (bvshl x #x01)))))
(assert (forall ((x (_ BitVec 8))) (=> (and (Shift x) (= x #x80)) false)))
(check-sat)

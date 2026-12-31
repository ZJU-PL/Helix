; @args: chc.engine=spacer
(set-logic HORN)
(set-info :status unsat)
(declare-fun P ((_ BitVec 8)) Bool)
(assert (P #x7e))
(assert (forall ((x (_ BitVec 8))) (=> (P x) (P (bvadd x #x01)))))
(assert (forall ((x (_ BitVec 8))) (=> (and (P x) (bvslt x #x00)) false)))
(check-sat)

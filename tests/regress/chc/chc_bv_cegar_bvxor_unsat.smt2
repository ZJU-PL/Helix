; @args: chc.engine=cegar
(set-logic HORN)
(set-info :status unsat)
(declare-fun B ((_ BitVec 8)) Bool)
(assert (B (_ bv5 8)))
(assert (forall ((x (_ BitVec 8))) (=> (B x) (B (bvxor x (_ bv3 8))))))
(assert (forall ((x (_ BitVec 8))) (=> (and (B x) (= x (_ bv6 8))) false)))
(check-sat)

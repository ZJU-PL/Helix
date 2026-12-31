; @args: chc.engine=spacer
(set-option :produce-models true)
(set-logic HORN)
(declare-fun Even ((_ BitVec 8)) Bool)
(assert (forall ((x (_ BitVec 8))) (Even (bvand x (_ bv254 8)))))
(assert (forall ((x (_ BitVec 8))) (=> (and (Even x) (= (bvand x (_ bv1 8)) (_ bv1 8))) false)))
(check-sat)
(get-model)

; @args: chc.engine=symex chc.preprocess=false
(set-logic HORN)
(set-info :status unsat)
(declare-fun S ((_ BitVec 8)) Bool)
(assert (S (_ bv253 8)))
(assert (forall ((x (_ BitVec 8))) (=> (S x) (S (bvadd x (_ bv1 8))))))
(assert (forall ((x (_ BitVec 8))) (=> (and (S x) (= x (_ bv0 8))) false)))
(check-sat)

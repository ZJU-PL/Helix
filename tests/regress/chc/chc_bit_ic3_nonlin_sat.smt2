; @args: chc.engine=bit-ic3 chc.preprocess=false
(set-logic HORN)
(set-info :status sat)
(declare-fun N ((_ BitVec 8)) Bool)
(assert (N #x00))
(assert (forall ((x (_ BitVec 8)) (y (_ BitVec 8)))
  (=> (and (N x) (N y)) (N (bvadd x y)))))
(assert (forall ((x (_ BitVec 8))) (=> (and (N x) (= x #x01)) false)))
(check-sat)

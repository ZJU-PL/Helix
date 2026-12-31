; @args: chc.engine=bit-ic3 chc.preprocess=false
(set-logic HORN)
(set-info :status unsat)
(declare-fun U ((_ BitVec 8)) Bool)
(assert (U #x01))
(assert (forall ((x (_ BitVec 8)) (y (_ BitVec 8)))
  (=> (and (U x) (U y)) (U (bvadd x y)))))
(assert (forall ((x (_ BitVec 8))) (=> (and (U x) (= x #x03)) false)))
(check-sat)

; @args: chc.engine=bit-ic3 chc.preprocess=false
(set-logic HORN)
(set-info :status unsat)
(declare-fun Q ((_ BitVec 8) Bool) Bool)
(assert (Q #x05 true))
(assert (forall ((x (_ BitVec 8)) (b Bool))
  (=> (and (Q x b) b (= (bvand x #x01) #x01)) false)))
(check-sat)

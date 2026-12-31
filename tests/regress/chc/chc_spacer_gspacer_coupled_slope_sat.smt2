; @args: chc.engine=spacer chc.preprocess=false chc.global_guidance=true
(set-logic HORN)
(set-info :status sat)
(declare-fun itp (Int Int) Bool)
(assert (forall ((a Int) (b Int)) (=> (and (= a 0) (> b a)) (itp a b))))
(assert (forall ((a Int) (b Int) (c Int) (d Int))
  (=> (and (itp a b) (= c (+ a 1)) (= d (+ b 2))) (itp c d))))
(assert (forall ((a Int) (b Int)) (=> (and (itp a b) (> a 1000) (<= b 2000)) false)))
(check-sat)

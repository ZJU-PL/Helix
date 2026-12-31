; @args: chc.engine=symabs chc.symabs_domain=interval chc.symabs_partition_bits=0 chc.preprocess=false
(set-logic HORN)
(declare-fun Inv (Int Int) Bool)
(assert (Inv 0 0))
(assert (forall ((x Int) (y Int)) (=> (and (Inv x y) (< x 100)) (Inv (+ x 1) (+ y 1)))))
(assert (forall ((x Int) (y Int)) (=> (and (Inv x y) (not (= x y))) false)))
(check-sat)

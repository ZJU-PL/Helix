; @args: chc.engine=symabs chc.symabs_domain=interval chc.preprocess=false
(set-logic HORN)
(declare-fun Inv (Int) Bool)
(assert (Inv 0))
(assert (forall ((i Int)) (=> (and (Inv i) (< i 1000000)) (Inv (+ i 1)))))
(assert (forall ((i Int)) (=> (and (Inv i) (or (< i 0) (> i 1000000))) false)))
(check-sat)

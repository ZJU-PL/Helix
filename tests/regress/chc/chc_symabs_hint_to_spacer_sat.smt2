; @args: chc.engine=portfolio chc.symabs=true chc.preprocess=false
(set-logic HORN)
(declare-fun Inv (Int Int) Bool)
(assert (Inv 0 0))
(assert (forall ((i Int) (s Int))
    (=> (and (Inv i s) (< i 10000)) (Inv (+ i 1) (+ s 2)))))
(assert (forall ((i Int) (s Int))
    (=> (and (Inv i s) (or (< i 0) (> i 10000) (< s 0) (not (= s (* 2 i))))) false)))
(check-sat)

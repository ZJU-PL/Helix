; @args: chc.engine=kind chc.preprocess=false
(set-logic HORN)
(set-info :status sat)
(declare-fun SB (Bool Bool) Bool)
(assert (SB true false))
(assert (forall ((a Bool) (b Bool)) (=> (SB a b) (SB (not a) (not b)))))
(assert (forall ((a Bool) (b Bool)) (=> (and (SB a b) (= a b)) false)))
(check-sat)

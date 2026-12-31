; @args: chc.engine=ice chc.preprocess=false
(set-logic HORN)
(set-info :status sat)
(declare-fun S (Bool Bool) Bool)
(assert (S true true))
(assert (forall ((a Bool) (b Bool)) (=> (S a b) (S (not a) (not b)))))
(assert (forall ((a Bool) (b Bool)) (=> (and (S a b) (distinct a b)) false)))
(check-sat)

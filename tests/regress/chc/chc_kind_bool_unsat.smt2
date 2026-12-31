; @args: chc.engine=kind chc.preprocess=false
(set-logic HORN)
(set-info :status unsat)
(declare-fun SU (Bool Bool) Bool)
(assert (SU false false))
(assert (forall ((a Bool) (b Bool)) (=> (SU a b) (SU true a))))
(assert (forall ((a Bool) (b Bool)) (=> (and (SU a b) a b) false)))
(check-sat)

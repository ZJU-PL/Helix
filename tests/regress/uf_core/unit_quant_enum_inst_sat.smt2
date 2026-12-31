; @args: -o quant-enum-inst=true
(set-logic UF)
(declare-sort U 0)
(declare-const a U)
(declare-const b U)
(declare-fun P (U) Bool)
(assert (P a))
(assert (forall ((x U)) (or (P x) (= x b))))
(check-sat)

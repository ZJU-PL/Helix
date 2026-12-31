; @args: -o quant-rl-order=false
(set-logic UFLIA)
(declare-fun P (Int) Bool)
(declare-fun Q (Int) Bool)
(assert (forall ((x Int)) (! (=> (P x) (Q x)) :pattern ((P x)))))
(assert (forall ((x Int)) (! (=> (Q x) (not (P x))) :pattern ((Q x)))))
(assert (P 7))
(set-info :status unsat)
(check-sat)

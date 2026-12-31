; @args: chc.engine=cegar chc.template_interp=true chc.max_iterations=20 chc.preprocess=false
(set-logic HORN)
(set-info :status sat)
(declare-fun L (Int) Bool)
(assert (L 0))
(assert (forall ((i Int)) (=> (and (L i) (< i 100000)) (L (+ i 1)))))
(assert (forall ((i Int)) (=> (and (L i) (or (< i 0) (> i 100000))) false)))
(check-sat)

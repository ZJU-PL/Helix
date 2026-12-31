; @args: chc.engine=tpa chc.preprocess=false
(set-logic HORN)
(set-info :status unsat)
(declare-fun PZ (Int) Bool)
(assert (PZ 0))
(assert (not (= 42 42)))
(check-sat)

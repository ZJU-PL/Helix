(set-logic FP)
(set-option :sygus-inst "only")
(assert (forall ((x Float16)) (=> (not (fp.isNaN x)) (fp.eq x x))))
(check-sat)

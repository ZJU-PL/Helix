; Commuting stores passed as arguments to an uninterpreted function.
(set-logic QF_AUFBV)
(declare-const a (Array (_ BitVec 4) (_ BitVec 4)))
(declare-fun f ((Array (_ BitVec 4) (_ BitVec 4))) Bool)
(assert (f (store (store a #x0 #x1) #x1 #x2)))
(assert (not (f (store (store a #x1 #x2) #x0 #x1))))
(set-info :status unsat)
(check-sat)

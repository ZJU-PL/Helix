(set-logic QF_BV)
(declare-fun _substvar_1171_ () (_ BitVec 32))
(assert (bvsge ((_ sign_extend 0) _substvar_1171_) (_ bv0 32)))
(check-sat)

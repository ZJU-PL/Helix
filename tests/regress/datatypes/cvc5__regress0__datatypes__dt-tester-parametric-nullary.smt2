(set-logic QF_DT)
(declare-datatypes ((Opt 1)) ((par (T) ((none) (some (val T))))))
(assert (not ((_ is none) (as none (Opt Bool)))))
(check-sat)

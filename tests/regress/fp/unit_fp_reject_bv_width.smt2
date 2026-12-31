(set-logic QF_BVFP)
(declare-const b (_ BitVec 8))
(assert (fp.isZero ((_ to_fp 5 11) b)))

; @args: -o opt.validate=true
(set-option :model-check-mode true)

(set-logic QF_BVFP)
(declare-const b (_ BitVec 8))
(assert (fp.lt ((_ to_fp_unsigned 5 11) RNE b) ((_ to_fp 5 11) RNE 10.0)))
(maximize b)
(check-sat)
(get-objectives)

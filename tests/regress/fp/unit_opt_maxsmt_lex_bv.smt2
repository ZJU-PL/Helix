; @args: -o opt.validate=true
(set-option :model-check-mode true)

(set-logic QF_BVFP)
(declare-const b (_ BitVec 4))
(declare-const x Float16)
(assert (= x ((_ to_fp_unsigned 5 11) RNE b)))
(assert-soft (fp.lt x ((_ to_fp 5 11) RNE 5.0)) :weight 2 :id c)
(assert-soft (fp.gt x ((_ to_fp 5 11) RNE 10.0)) :weight 1 :id c)
(maximize b)
(check-sat)
(get-objectives)

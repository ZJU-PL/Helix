; @args: -o opt.validate=true
(set-option :model-check-mode true)

(set-option :opt.maxsat_engine maxres)
(set-logic QF_BVFP)
(declare-const x Float16)
(declare-const y Float16)
(assert (fp.isNormal x))
(assert (fp.isNormal y))
(assert-soft (fp.lt x y) :weight 3 :id c)
(assert-soft (fp.gt x y) :weight 5 :id c)
(check-sat)
(get-objectives)

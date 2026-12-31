; @args: -o opt.validate=true
(set-option :model-check-mode true)

(set-option :opt.maxsat_engine linear)
(set-logic QF_BVFP)
(declare-const x Float16)
(declare-const y Float16)
(assert (fp.isNormal x))
(assert (fp.isNormal y))
(assert-soft (fp.lt x y) :weight 1.5 :id c)
(assert-soft (fp.gt x y) :weight 2.5 :id c)
(assert-soft (fp.eq x y) :weight 0.5 :id c)
(check-sat)
(get-objectives)

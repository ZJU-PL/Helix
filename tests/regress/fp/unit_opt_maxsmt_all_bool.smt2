; @args: -o opt.validate=true
(set-option :model-check-mode true)

(set-logic ALL)
(declare-const p Bool)
(declare-const x Float16)
(declare-const y Float16)
(assert p)
(assert-soft (fp.lt x y) :weight 3 :id c)
(assert-soft (fp.gt x y) :weight 5 :id c)
(check-sat)
(get-objectives)

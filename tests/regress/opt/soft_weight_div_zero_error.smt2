(declare-const p Bool)
(assert (not p))
(assert-soft p :weight (/ 1 0))
(check-sat)

(set-logic ALL)
(declare-datatypes ((d 0)) (((c))))
(declare-const x d)
(check-sat-assuming ((distinct c x)))

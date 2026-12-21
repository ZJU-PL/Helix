(set-logic ALL)
(declare-const x Real)
(check-sat-assuming ((and (= x (/ 0.0 x)) (= 1.0 (/ 0.0 0.0)))))

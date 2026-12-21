(set-logic ALL)
(declare-fun x1 () Int)
(declare-fun x0 () Int)
(check-sat-assuming ( (= (+ (* x0 6) (* x1 32)) 1) ))

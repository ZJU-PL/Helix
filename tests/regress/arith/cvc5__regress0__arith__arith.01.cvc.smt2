(set-logic ALL)
(declare-fun x () Real)
(declare-fun y () Real)
(check-sat-assuming ( (not (= (* x y) (* y x))) ))

(set-logic ALL)
(declare-fun x () (_ BitVec 10))
(check-sat-assuming ( (= x (bvnot x)) ))

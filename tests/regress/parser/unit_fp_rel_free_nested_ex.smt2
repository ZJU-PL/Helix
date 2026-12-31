(declare-rel P (Int))
(declare-var x Int)
(rule (P 0))
(query (exists ((y Int)) (and (= x 2) (= y (+ x 1)))))

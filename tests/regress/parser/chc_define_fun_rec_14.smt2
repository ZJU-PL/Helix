(set-logic HORN)
(declare-datatypes ((List 0)) (((nil) (cons (hd Int) (tl List)))))
(define-fun-rec len ((xs List)) Int
  (match xs ((nil 0) ((cons h t) (+ 1 (len t))))))
(assert (=> (= (len (cons 1 (cons 2 nil))) 2) false))
(set-info :status unsat)
(check-sat)

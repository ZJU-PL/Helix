(set-logic HORN)
(declare-datatypes ((List 0)) (((nil) (cons (hd Int) (tl List)))))
(define-fun-rec len ((xs List)) Int
  (match xs ((nil 0) ((cons h t) (+ 1 (len t))))))
(assert (forall ((xs List)) (=> (< (len xs) 0) false)))
(set-info :status sat)
(check-sat)

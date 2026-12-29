(set-logic UFDTLIA)
(set-option :induct-mode "only")
(declare-datatype List ((nil) (cons (hd Int) (tl List))))
(define-fun-rec app ((xs List) (ys List)) List
    (match xs ((nil ys) ((cons h t) (cons h (app t ys))))))
(define-fun-rec rev ((xs List)) List
    (match xs ((nil nil) ((cons h t) (app (rev t) (cons h nil))))))
(assert (not (forall ((xs List) (ys List))
    (= (rev (app xs ys)) (app (rev ys) (rev xs))))))
(set-info :status unsat)
(check-sat)

(set-logic UFDTLIA)
(set-option :induct-mode "only")
(declare-datatype List ((nil) (cons (head Int) (tail List))))
(define-fun-rec app ((xs List) (ys List)) List
    (match xs ((nil ys) ((cons h t) (cons h (app t ys))))))
(define-fun-rec rev ((xs List)) List
    (match xs ((nil nil) ((cons h t) (app (rev t) (cons h nil))))))
(define-fun-rec rev_acc ((xs List) (acc List)) List
    (match xs ((nil acc) ((cons h t) (rev_acc t (cons h acc))))))
; Assume append associativity as background lemma
(assert (forall ((a List) (b List) (c List))
    (= (app (app a b) c) (app a (app b c)))))
(declare-const xs List)
(declare-const ys List)
(assert (not (= (rev_acc xs ys) (app (rev xs) ys))))
(set-info :status unsat)
(check-sat)

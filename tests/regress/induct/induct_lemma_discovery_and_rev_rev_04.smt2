(set-logic UFDTLIA)
(set-option :induct-mode "only")
(declare-datatype List (par (T) ((nil) (cons (head T) (tail (List T))))))
(define-fun-rec lenI ((xs (List Int))) Int
    (match xs ((nil 0) ((cons h t) (+ 1 (lenI t))))))
(define-fun-rec lenB ((xs (List Bool))) Int
    (match xs ((nil 0) ((cons h t) (+ 1 (lenB t))))))
(assert (not (forall ((xs (List Int))) (>= (lenI xs) 0))))
(set-info :status unsat)
(check-sat)

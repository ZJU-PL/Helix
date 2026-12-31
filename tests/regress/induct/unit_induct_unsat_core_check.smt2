; Regression: HelixSolver::clone_declarations_to + define-fun-rec + unsat-core-check-mode + --induct=only
(set-logic UFDTLIA)
(set-option :induct-mode "only")
(set-option :produce-unsat-cores true)
(set-option :unsat-core-check-mode true)
(declare-datatype Lst ((nil) (cons (hd Int) (tl Lst))))
(define-fun-rec app ((xs Lst) (ys Lst)) Lst
    (match xs ((nil ys) ((cons h t) (cons h (app t ys))))))
(define-fun-rec rev ((xs Lst)) Lst
    (match xs ((nil nil) ((cons h t) (app (rev t) (cons h nil))))))
(define-fun-rec len ((xs Lst)) Int
    (match xs ((nil 0) ((cons h t) (+ 1 (len t))))))
(assert (! (not (forall ((xs Lst)) (= (len (rev xs)) (len xs)))) :named ax_0))
(check-sat)
(get-unsat-core)

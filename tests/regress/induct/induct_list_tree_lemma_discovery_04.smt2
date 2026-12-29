(set-logic UFDTLIA)
(set-option :induct-mode "only")
(declare-datatype Tree ((leaf) (node (val Int) (left Tree) (right Tree))))
(define-fun-rec mirror ((t Tree)) Tree
    (match t ((leaf leaf) ((node v l r) (node v (mirror r) (mirror l))))))
(assert (not (forall ((t Tree)) (= (mirror t) t))))
(set-info :status unknown)
(check-sat)

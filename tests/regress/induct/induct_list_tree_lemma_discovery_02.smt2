(set-logic UFDTLIA)
(set-option :induct-mode "only")
(declare-datatype Tree ((leaf) (node (val Int) (left Tree) (right Tree))))
(define-fun-rec mirror ((t Tree)) Tree
    (match t ((leaf leaf) ((node v l r) (node v (mirror r) (mirror l))))))
(define-fun-rec tsize ((t Tree)) Int
    (match t ((leaf 0) ((node v l r) (+ 1 (+ (tsize l) (tsize r)))))))
(assert (not (forall ((t Tree))
    (and (= (mirror (mirror t)) t) (= (tsize (mirror t)) (tsize t))))))
(set-info :status unsat)
(check-sat)

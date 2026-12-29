(set-logic UFDT)
(set-option :induct-mode "only")
(declare-datatype Nat ((zero) (succ (p Nat))))
(declare-datatype Signed ((P (pos Nat)) (N (neg Nat))))
(define-fun-rec add ((x Nat) (y Nat)) Nat
    (match x ((zero y) ((succ x1) (succ (add x1 y))))))
(define-fun abs_n ((s Signed)) Nat
    (match s (((P a) a) ((N a) a))))
(assert (not (forall ((s Signed)) (= (add (abs_n s) (succ zero)) (abs_n s)))))
(set-info :status unknown)
(check-sat)

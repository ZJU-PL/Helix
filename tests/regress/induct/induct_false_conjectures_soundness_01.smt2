(set-logic UFDT)
(set-option :induct-mode "only")
(declare-datatype Nat ((zero) (succ (pred Nat))))
(define-fun-rec add ((x Nat) (y Nat)) Nat
    (match x ((zero y) ((succ x1) (succ (add x1 y))))))
(declare-const n Nat)
(assert (not (= (add n (succ zero)) n)))
(set-info :status unknown)
(check-sat)

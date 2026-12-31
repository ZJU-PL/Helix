; @args: -o core-preproc=true
(set-logic UFDT)
(set-option :produce-unsat-cores true)
(set-option :unsat-core-check-mode true)
(declare-datatype Nat ((zero) (succ (pred Nat))))
(declare-const a Nat)
(assert (! (not (not (= (succ a) zero))) :named ax_6))
(check-sat)
(get-unsat-core)

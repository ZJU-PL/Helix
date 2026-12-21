(set-logic ALL)
(define-fun-rec five () Int 5)
(assert (= five 6))
(check-sat)

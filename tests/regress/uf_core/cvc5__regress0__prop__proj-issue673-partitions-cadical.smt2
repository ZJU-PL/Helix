(set-logic ALL)
(set-option :produce-unsat-assumptions true)
(define-fun f () Bool false)
(check-sat)

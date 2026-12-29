(set-logic UFDTLIA)
(set-option :induct-mode "only")
(declare-datatype List ((nil) (cons (head Int) (tail List))))
(define-fun-rec len ((xs List)) Int
    (ite (= xs nil) 0 (+ 1 (len (tail xs)))))
(declare-const l List)
(assert (not (>= (len l) 0)))
(set-info :status unsat)
(check-sat)

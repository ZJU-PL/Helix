(set-logic QF_DT)
(declare-datatypes ((nat 0)(list 0)(tree 0)) (
  ((succ (pred nat)) (zero))
  ((cons (car tree) (cdr list)) (null))
  ((node (children list)) (leaf (data nat)))))
(declare-fun x2 () list)
(declare-fun x3 () tree)
(assert (= (cons (car x2) null) (cons x3 (cons x3 (children (car null))))))
(check-sat)

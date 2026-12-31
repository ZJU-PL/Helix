; @args: chc.engine=spacer chc.preprocess=false
(set-logic HORN)
(set-info :status unsat)
(declare-fun T (Int) Bool)
(assert (T 1))
(assert (forall ((a Int) (b Int))
  (=> (and (T a) (T b) (< a 10) (< b 10)) (T (+ a b)))))
(assert (forall ((x Int)) (=> (and (T x) (= x 4)) false)))
(check-sat)

; @args: chc.engine=spacer chc.preprocess=false chc.global_guidance=true
(set-logic HORN)
(set-info :status sat)
(declare-fun avg (Real Real) Bool)
(assert (forall ((x Real) (y Real)) (=> (and (< x y) (= y 10.0)) (avg x y))))
(assert (forall ((x Real) (y Real) (nx Real))
  (=> (and (avg x y) (= nx (* 0.5 (+ x y)))) (avg nx y))))
(assert (forall ((x Real) (y Real)) (=> (and (avg x y) (> x y)) false)))
(check-sat)

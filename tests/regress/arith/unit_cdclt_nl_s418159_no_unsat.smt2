; @args: -o mcsat=off -o produce-models=true -o model-check-mode=true -t 800

(set-logic UFNIA)
(declare-const i0 Int) (declare-const i4 Int) (declare-const i5 Int)
(declare-const i6 Int) (declare-const i8 Int) (declare-const i9 Int)
(declare-const i10 Int)
(assert (> (* (* 84 (abs i5))
              (* i10 (+ i8 i0 (* i5 5) (* i5 5) (+ i10 94 i6 5 i9)) i4)
              i6 (- (+ i10 94 i6 5 i9)) (abs i5)) 40))
(assert (>= (* i10 (+ i8 i0 (* i5 5) (* i5 5) (+ i10 94 i6 5 i9)) i4) (* i5 5)))
(check-sat)

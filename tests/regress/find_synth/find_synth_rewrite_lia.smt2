(set-logic QF_LIA)
(declare-const x Int)
(declare-const y Int)
(find-synth :rewrite
  ((I Int))
  ((I Int (x y 0 (+ I I) (- I I)))))
(find-synth-next)

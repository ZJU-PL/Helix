(set-logic QF_LIA)
(declare-const x Int)
(declare-const y Int)
(find-synth :query
  ((B Bool) (I Int))
  ((B Bool ((= I I) (<= I I) (not B)))
   (I Int (x y 0 1))))
(find-synth-next)

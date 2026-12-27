(set-logic QF_LIA)
(declare-const x Int)
(find-synth :enum
  ((I Int))
  ((I Int (x 0 1 (+ I I)))))
(find-synth-next)
(find-synth-next)

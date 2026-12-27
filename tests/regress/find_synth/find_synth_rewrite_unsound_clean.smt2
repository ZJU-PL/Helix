(set-logic QF_LIA)
(set-option :sygus-max-size 3)
(declare-const x Int)
(find-synth :rewrite_unsound
  ((I Int))
  ((I Int (x 0 1 (+ I I) (- I I)))))

(set-logic QF_BV)
(declare-const x (_ BitVec 8))
(declare-const y (_ BitVec 8))
(find-synth :rewrite
  ((V (_ BitVec 8)))
  ((V (_ BitVec 8) (x y #x00 (bvand V V) (bvor V V) (bvxor V V)))))
(find-synth-next)

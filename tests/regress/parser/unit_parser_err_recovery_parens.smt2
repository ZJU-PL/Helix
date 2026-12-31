(set-option :continue-on-error true)
(set-logic QF_LIA)
(declare-const x Int)
(assert (bad "paren ) inside str" |paren ) in sym| ; paren ) in comment
    :bad))
(assert (()))
(assert (= x 42))
(check-sat)

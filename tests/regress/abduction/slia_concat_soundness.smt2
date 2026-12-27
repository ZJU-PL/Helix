(set-logic QF_SLIA)
(set-option :produce-abducts true)
(declare-const s String)
(get-abduct A (= (str.++ s "a") "ba"))

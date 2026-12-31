(set-logic QF_S)
(declare-const x String)
(assert (= (str.replace_re x (re.range "0" "9") "#") "a#b0"))
(check-sat)

(set-logic QF_S)
(declare-const x String)
(assert (str.in_re (str.replace_re_all x (re.range "0" "9") "X") (re.++ re.all (re.range "0" "9") re.all)))
(check-sat)

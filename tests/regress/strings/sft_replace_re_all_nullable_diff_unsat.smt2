(set-logic QF_S)
(declare-const x String)
(assert (str.in_re (str.replace_re_all x (re.union (str.to_re "") (re.range "a" "c")) "Z") (re.++ re.all (str.to_re "b") re.all)))
(check-sat)

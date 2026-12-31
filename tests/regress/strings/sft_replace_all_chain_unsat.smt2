(set-logic QF_S)
(declare-const x String)
(assert (str.in_re (str.replace_all (str.replace_all (str.replace_all x "aa" "bb") "bb" "cc") "cc" "dd") (re.++ re.all (str.to_re "aa") re.all)))
(check-sat)

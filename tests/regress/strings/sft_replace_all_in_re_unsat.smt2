(set-logic QF_S)
(declare-const x String)
(assert (str.in_re (str.replace_all x "ab" "cd") (re.++ re.all (str.to_re "ab") re.all)))
(check-sat)

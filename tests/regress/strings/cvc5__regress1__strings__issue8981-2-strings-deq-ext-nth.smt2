(set-logic QF_S)
(set-info :status sat)
(declare-fun s () String)
(assert (xor 
            (str.<= (str.replace_all "FCBEDAC" s s) (str.replace_re "EBDCFAB" re.allchar s)) 
            (str.in_re (str.replace s "EBDCFAB" "EBDCFAB") (re.union re.allchar re.allchar))
        )
)
(check-sat)

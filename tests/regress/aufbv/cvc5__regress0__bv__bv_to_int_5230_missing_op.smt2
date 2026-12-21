(set-logic ABV)
(assert (! (exists ((q4 (_ BitVec 6))) true) :named IP_2))
(check-sat)

(set-logic ALL)
(declare-const x Bool)
(set-option :produce-unsat-assumptions true)
(check-sat-assuming (x false))

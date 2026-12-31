(set-logic QF_BV)
(declare-fun x () (_ BitVec 64))
(define-fun base () (_ BitVec 64) (_ bv140133954569888 64))
(define-fun ptr () (_ BitVec 64) (bvadd base (bvmul (_ bv2 64) ((_ zero_extend 56) ((_ extract 7 0) x)))))
(assert (bvule (_ bv140133954569900 64) ptr))
(assert (bvule ptr (_ bv140133954569920 64)))
(assert (ite (bvult ptr (_ bv140133954569890 64)) true
        (ite (bvugt ptr (_ bv140133954569930 64)) true
        (bvugt ((_ extract 7 0) x) (_ bv16 8)))))
(set-info :status unsat)
(check-sat)

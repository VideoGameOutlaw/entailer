; Verification condition: a branch-free max over 32-bit signed integers equals the branching one.
(set-logic QF_BV)
(declare-const a (_ BitVec 32))
(declare-const b (_ BitVec 32))
(define-fun mask () (_ BitVec 32) (bvneg (ite (bvslt a b) #x00000001 #x00000000)))
(define-fun fast () (_ BitVec 32) (bvxor a (bvand (bvxor a b) mask)))
(assert (not (= fast (ite (bvslt a b) b a))))
(check-sat) ; expect unsat

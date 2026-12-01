; A macro used inside its own argument binds one variable twice.
(declare-fun f ((_ BitVec 2)) Bool)
(declare-const d (_ BitVec 2))
(define-fun g ((p Bool)) Bool (forall ((y (_ BitVec 2))) (or p (f y))))
(assert (g (g (= d #b01))))
(assert (not (f d)))
(check-sat) ; expect sat
(assert (not (= d #b01)))
(check-sat) ; expect unsat
(reset)
(declare-fun f (Int) Int)
(define-fun g ((p Bool)) Bool (forall ((y Int)) (or p (> (f y) 0))))
(assert (g (g false)))
(assert (< (f 3) 0))
(check-sat) ; expect unsat
(reset)
; Quantifiers that differ only in the name of the bound variable are one atom to the checker.
(declare-const c Bool)
(assert (ite c (ite (forall ((q2 (_ BitVec 1))) c) false true) (forall ((q0 (_ BitVec 1))) c)))
(check-sat) ; expect unsat
(reset)
(declare-datatypes ((E 0)) (((A0) (A1) (A2))))
(declare-const c2 (Array E Bool))
(assert (select (store c2 A0 (exists ((q0 (_ BitVec 1))) false)) (ite (forall ((q2 (_ BitVec 1))) true) A0 A2)))
(check-sat) ; expect unsat
(reset)
; Equalities between Booleans and negations as arguments in congruence steps.
(declare-const c Bool)
(assert (= c (= (= c c) (= c false))))
(check-sat) ; expect unsat
(reset)
(declare-datatypes ((D 0)) (((nil) (one (ob Bool)) (two (te Bool)))))
(declare-const a Bool)
(assert (= (one (not a)) (one a)))
(check-sat) ; expect unsat

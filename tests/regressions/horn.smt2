; Each block once received a wrong verdict.
(set-logic HORN)
(declare-fun p () Bool) ; a predicate without arguments is still a predicate
(assert (=> p false))
(check-sat) ; expect sat
(reset)
(set-logic HORN)
(declare-const n Int) ; a counterexample under one value of n refutes nothing
(declare-fun q (Int) Bool)
(assert (q 0))
(assert (forall ((x Int)) (=> (and (q x) (> n 3)) false)))
(check-sat) ; expect unknown
(reset)
(set-logic HORN)
(declare-fun q (Int) Bool)
(declare-fun f (Int) Int)
(assert (q 0))
(assert (forall ((x Int)) (=> (and (q x) (> (f x) 0)) false)))
(check-sat) ; expect unknown
(reset)
(set-logic HORN)
(declare-fun q (Int) Bool)
(assert (q 0))
(assert (forall ((x Int)) (=> (and (q x) (= (div 5 x) 7)) false)))
(check-sat) ; expect unknown
(reset)
(set-logic HORN)
(declare-fun r (Int Int) Bool) ; (10, 10) is reachable: a repeated argument in the query is an equation
(assert (r 0 20))
(assert (forall ((x Int) (y Int) (u Int) (v Int)) (=> (and (r x y) (= u (+ x 1)) (= v (- y 1))) (r u v))))
(assert (forall ((x Int)) (=> (r x x) false)))
(check-sat) ; expect unsat
(reset)
(set-logic HORN)
(declare-fun q (Int) Bool)
(assert (q 0))
(check-sat) ; expect sat
(check-sat-assuming ((not (q 0)))) ; expect unsat

; The same loop with a wrong update: the bad state is reachable.
(set-logic HORN)
(declare-fun Inv (Int Int) Bool)
(assert (forall ((x Int) (y Int)) (=> (and (= x 0) (= y 0)) (Inv x y))))
(assert (forall ((x Int) (y Int)) (=> (and (Inv x y) (< x 100)) (Inv (+ x 2) (+ y 1)))))
(assert (forall ((x Int) (y Int)) (=> (and (Inv x y) (= x (+ y 3))) false)))
(check-sat) ; expect unsat

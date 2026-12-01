; Safety of a loop as Horn clauses: x and y move together, so x = y + 1 is unreachable.
(set-logic HORN)
(declare-fun Inv (Int Int) Bool)
(assert (forall ((x Int) (y Int)) (=> (and (= x 0) (= y 0)) (Inv x y))))
(assert (forall ((x Int) (y Int)) (=> (and (Inv x y) (< x 100)) (Inv (+ x 1) (+ y 1)))))
(assert (forall ((x Int) (y Int)) (=> (and (Inv x y) (= x (+ y 1))) false)))
(check-sat) ; expect sat

; Loop body of binary search: the invariant lo <= hi is preserved and the midpoint stays in range.
(set-logic QF_AUFLIA)
(declare-const a (Array Int Int))
(declare-const lo Int) (declare-const hi Int) (declare-const n Int) (declare-const key Int)
(define-fun mid () Int (+ lo (div (- hi lo) 2)))
(assert (and (<= 0 lo) (< lo hi) (<= hi n)))
(push) (assert (not (and (<= lo mid) (< mid hi)))) (check-sat) (pop)                          ; expect unsat
(push) (assert (< (select a mid) key)) (assert (not (<= (+ mid 1) hi))) (check-sat) (pop)     ; expect unsat
; Writing at mid leaves other cells alone.
(push)
(declare-const k Int)
(assert (and (<= 0 k) (< k n) (not (= k mid))))
(assert (not (= (select (store a mid key) k) (select a k))))
(check-sat)                                                                                   ; expect unsat
(pop)

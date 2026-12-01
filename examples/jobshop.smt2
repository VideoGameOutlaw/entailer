; Two machines, three jobs, two tasks each: minimise the makespan.
(set-logic QF_LIA)
(declare-const a1 Int) (declare-const a2 Int) (declare-const b1 Int) (declare-const b2 Int)
(declare-const c1 Int) (declare-const c2 Int) (declare-const end Int)
(assert (and (>= a1 0) (>= b1 0) (>= c1 0)))
(assert (and (>= a2 (+ a1 2)) (>= b2 (+ b1 3)) (>= c2 (+ c1 2))))
; machine one runs the first tasks, machine two the second tasks
(assert (or (>= a1 (+ b1 3)) (>= b1 (+ a1 2))))
(assert (or (>= a1 (+ c1 2)) (>= c1 (+ a1 2))))
(assert (or (>= b1 (+ c1 2)) (>= c1 (+ b1 3))))
(assert (or (>= a2 (+ b2 1)) (>= b2 (+ a2 1))))
(assert (or (>= a2 (+ c2 3)) (>= c2 (+ a2 1))))
(assert (or (>= b2 (+ c2 3)) (>= c2 (+ b2 1))))
(assert (and (>= end (+ a2 1)) (>= end (+ b2 1)) (>= end (+ c2 3))))
(minimize end)
(check-sat) ; expect sat
(get-objectives)

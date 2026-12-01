; A minimal explanation of a scheduling conflict.
(set-option :produce-unsat-cores true)
(set-option :minimal-unsat-cores true)
(set-logic QF_LIA)
(declare-const design Int) (declare-const build Int) (declare-const test Int) (declare-const ship Int)
(assert (! (>= design 0) :named start))
(assert (! (>= build (+ design 5)) :named build-after-design))
(assert (! (>= test (+ build 4)) :named test-after-build))
(assert (! (>= ship (+ test 2)) :named ship-after-test))
(assert (! (<= ship 10) :named deadline))
(assert (! (<= design 3) :named design-window))
(check-sat) ; expect unsat
(get-unsat-core)

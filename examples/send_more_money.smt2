; SEND + MORE = MONEY over the integers.
(declare-const S Int)(declare-const E Int)(declare-const N Int)(declare-const D Int)
(declare-const M Int)(declare-const O Int)(declare-const R Int)(declare-const Y Int)
(assert (and (<= 1 S 9) (<= 0 E 9) (<= 0 N 9) (<= 0 D 9) (<= 1 M 9) (<= 0 O 9) (<= 0 R 9) (<= 0 Y 9)))
(assert (distinct S E N D M O R Y))
(assert (= (+ (* 1000 S) (* 100 E) (* 10 N) D (* 1000 M) (* 100 O) (* 10 R) E) (+ (* 10000 M) (* 1000 O) (* 100 N) (* 10 E) Y)))
(check-sat) ; expect sat
(get-value (S E N D M O R Y))

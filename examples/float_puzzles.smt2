; Floating-point questions at half precision.
(set-logic QF_FP)
(declare-const x Float16)
(declare-const y Float16)
(declare-const z Float16)
; Is there x != 0 with x + 1 = 1?
(push)
(assert (not (fp.isZero x)))
(assert (fp.eq (fp.add RNE x ((_ to_fp 5 11) RNE 1.0)) ((_ to_fp 5 11) RNE 1.0)))
(check-sat) ; expect sat
(get-value (x))
(pop)
; Addition is not associative.
(push)
(assert (not (or (fp.isNaN x) (fp.isNaN y) (fp.isNaN z) (fp.isInfinite x) (fp.isInfinite y) (fp.isInfinite z))))
(assert (not (fp.eq (fp.add RNE (fp.add RNE x y) z) (fp.add RNE x (fp.add RNE y z)))))
(assert (not (fp.isNaN (fp.add RNE (fp.add RNE x y) z))))
(check-sat) ; expect sat
(get-value (x y z))
(pop)
; x - x is zero for every finite x.
(push)
(assert (not (or (fp.isNaN x) (fp.isInfinite x))))
(assert (not (fp.isZero (fp.sub RNE x x))))
(check-sat) ; expect unsat
(pop)
; A value different from itself is NaN.
(push)
(assert (not (fp.eq x x)))
(assert (not (fp.isNaN x)))
(check-sat) ; expect unsat
(pop)

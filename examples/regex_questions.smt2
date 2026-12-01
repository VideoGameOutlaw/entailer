; Regular-expression questions.
(set-logic QF_SLIA)
(declare-const s String)
(define-fun digit () RegLan (re.range "0" "9"))
(define-fun octet () RegLan (re.union digit (re.++ (re.range "1" "9") digit) (re.++ (str.to_re "1") digit digit)
  (re.++ (str.to_re "2") (re.range "0" "4") digit) (re.++ (str.to_re "25") (re.range "0" "5"))))
; A three-digit octet that starts with 2 and is not below 250.
(push)
(assert (str.in_re s octet))
(assert (str.prefixof "25" s))
(assert (= (str.len s) 3))
(check-sat) ; expect sat
(get-value (s))
(pop)
; No octet has four digits.
(push) (assert (str.in_re s octet)) (assert (>= (str.len s) 4)) (check-sat) (pop) ; expect unsat
; (ab)* and a(ba)*b differ only on the empty string.
(push)
(assert (str.in_re s (re.* (str.to_re "ab"))))
(assert (not (str.in_re s (re.++ (str.to_re "a") (re.* (str.to_re "ba")) (str.to_re "b")))))
(assert (not (= s "")))
(check-sat) ; expect unsat
(pop)
; A word that contains "aba" but is not a palindrome start: first and last letters differ.
(push)
(assert (str.in_re s (re.+ (re.union (str.to_re "a") (str.to_re "b")))))
(assert (str.contains s "aba"))
(assert (not (= (str.at s 0) (str.at s (- (str.len s) 1)))))
(check-sat) ; expect sat
(get-value (s))
(pop)

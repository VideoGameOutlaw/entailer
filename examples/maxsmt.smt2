; Seating: soft preferences with weights.
(declare-const ann Int) (declare-const bob Int) (declare-const cyd Int)
(assert (distinct ann bob cyd))
(assert (and (<= 1 ann 3) (<= 1 bob 3) (<= 1 cyd 3)))
(assert-soft (= ann 1) :weight 3 :id seats)
(assert-soft (= bob 1) :weight 2 :id seats)
(assert-soft (= (+ cyd 1) bob) :weight 2 :id seats)
(assert-soft (< cyd ann) :weight 1 :id seats)
(check-sat) ; expect sat
(get-objectives)
(get-value (ann bob cyd))

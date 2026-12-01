; The classic (lo + hi) / 2 overflow on 32-bit signed integers: find a bad pair.
(set-logic QF_BV)
(declare-const lo (_ BitVec 32))
(declare-const hi (_ BitVec 32))
(assert (bvsle #x00000000 lo))
(assert (bvslt lo hi))
(assert (bvslt (bvsdiv (bvadd lo hi) #x00000002) lo))
(check-sat) ; expect sat
(get-value (lo hi))

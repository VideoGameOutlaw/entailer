; Trees: structural facts about an algebraic datatype.
(declare-datatypes ((Tree 0)) (((leaf) (node (left Tree) (val Int) (right Tree)))))
(declare-const t Tree)
(declare-const u Tree)
(push) (assert (= t (node t 1 u))) (check-sat) (pop)                                        ; expect unsat
(push) (assert (= t (node u 1 leaf))) (assert (= u (node leaf 2 t))) (check-sat) (pop)       ; expect unsat
(push)
(assert (match t ((leaf false) ((node l v r) (and (= l r) (> v 3) (not (= l leaf)))))))
(check-sat)                                                                                  ; expect sat
(get-value (t))
(pop)

; Compiler peephole rewrites. Each check asks for an input on which the rewrite is wrong.
(set-logic QF_BV)
(declare-const x (_ BitVec 32))
(declare-const y (_ BitVec 32))
(push) (assert (not (= (bvmul x #x00000007) (bvsub (bvshl x #x00000003) x)))) (check-sat) (pop)       ; expect unsat
(push) (assert (not (= (bvadd x x) (bvshl x #x00000001)))) (check-sat) (pop)                           ; expect unsat
(push) (assert (not (= (bvadd (bvand x y) (bvor x y)) (bvadd x y)))) (check-sat) (pop)                 ; expect unsat
(push) (assert (not (= (bvand x (bvsub x #x00000001)) (bvxor x (bvand x (bvneg x)))))) (check-sat) (pop) ; expect unsat
; Signed division by 2 is not an arithmetic shift: negative odd values round differently.
(push) (assert (not (= (bvsdiv x #x00000002) (bvashr x #x00000001)))) (check-sat) (pop)                ; expect sat
; Adding the sign bit first repairs it.
(push) (assert (not (= (bvsdiv x #x00000002) (bvashr (bvadd x (bvlshr x #x0000001f)) #x00000001)))) (check-sat) (pop) ; expect unsat

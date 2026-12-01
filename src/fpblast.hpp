// IEEE 754 operators expressed as bit-vector terms.
#pragma once
#include <map>

#include "term.hpp"

namespace entailer {

class FpExpander {
 public:
  explicit FpExpander(TermTable& t) : T(t) {}
  // Equivalent bit-vector/Boolean term for a floating-point operator term, or -1 for leaves and other sorts.
  Term expand(Term t);
  bool unsupported = false;

 private:
  struct Un { Term nan, inf, zero, sign, exp, sig; int ew; };  // sign: Bool; exp signed; sig normalised
  TermTable& T;
  std::map<Term, Term> cache_;
  std::map<Term, Un> un_;
  Term compute(Term t);
  Term bitsOf(Term fp);
  Un unpack(Term fp);
  Term round(Term rm, Term sign, Term exp, Term sig, int eb, int sb);
  Term incr(Term rm, Term sign, Term lsb, Term guard, Term sticky);
  struct Sum { Term sign, exp, sig, zero; };
  Sum addCore(Term rm, Term sa, Term ea, Term ma, Term sb, Term eb, Term mb);
  Term lt(Term a, Term b, bool orEq);
  // Term shorthands
  Term C(int64_t v, int w) { return T.bvT(BigInt(v), w); }
  Term NOT(Term a) { return T.mkNot(a); }
  Term AND(Term a, Term b);
  Term OR(Term a, Term b) { return NOT(AND(NOT(a), NOT(b))); }
  Term XOR(Term a, Term b) { return T.mk(Op::Xor, T.boolS, {a, b}); }
  Term ITE(Term c, Term a, Term b) { return a == b || c == T.t_ ? a : c == T.f_ ? b : T.mkIte(c, a, b); }
  Term EQ(Term a, Term b) { return a == b ? T.t_ : T.mkEq(a, b); }
  Term isZ(Term a) { return EQ(a, C(0, T.width(a))); }
  Term bitB(Term a, int i) { return EQ(T.extract(a, i, i), C(1, 1)); }
  Term b1(Term b) { return ITE(b, C(1, 1), C(0, 1)); }
  Term add(Term a, Term b) { return T.bvOp(Op::BvAdd, a, b); }
  Term sub(Term a, Term b) { return T.bvOp(Op::BvSub, a, b); }
  Term slt(Term a, Term b) { return T.bvPred(Op::BvSlt, a, b); }
  Term ult(Term a, Term b) { return T.bvPred(Op::BvUlt, a, b); }
  Term padLow(Term a, int n) { return n == 0 ? a : T.concat(a, C(0, n)); }
  Term shrSticky(Term a, Term amount);
  void normalise(Term& sig, Term& exp);
  Term special(int eb, int sb, int kind, Term sign);  // 0 zero, 1 infinity, 2 NaN
  Term rmIs(Term rm, int k) { return EQ(T.op(rm) == Op::RmConst ? C(T[rm].p0, 3) : T.mk(Op::RmBits, T.bv(3), {rm}), C(k, 3)); }
};

}  // namespace entailer

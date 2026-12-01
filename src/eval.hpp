// Reference evaluator: computes the value of a term under a model. It shares no code with the
// decision procedures and is used to check every model before "sat" is reported.
#pragma once
#include <map>
#include <unordered_map>

#include "term.hpp"

namespace entailer {

struct FuncInterp {
  std::map<Terms, Term> table;
  Term def = -1;
};
struct Model {
  std::map<int, FuncInterp> funcs;           // function id -> interpretation
  std::unordered_map<Term, Term> leaf;       // direct values for particular terms (bound variables, opaque leaves)
  std::map<Sort, Terms> domain;              // finite universes of uninterpreted sorts
};
struct CannotEval : Error {
  using Error::Error;
};

class Evaluator {
  TermTable& T;
  const Model& M;
  std::unordered_map<Term, Term> cache_;
  long steps_ = 0;
  Term compute(Term t);
  Term evalBv(Term t, const Terms& a);
  Term evalFp(Term t, const Terms& a);
  Term evalStr(Term t, const Terms& a);
  Term evalForall(Term t);

 public:
  long stepLimit = 20000000;
  Evaluator(TermTable& tt, const Model& m) : T(tt), M(m) {}
  Term eval(Term t);
  bool isTrue(Term t) { return eval(t) == T.t_; }
};

Term normalizeStore(TermTable& T, Term arr, Term idx, Term val);
Term arraySelect(TermTable& T, Term arr, Term idx);
// Number of values of a sort, or 0 when infinite or larger than the cap.
int64_t cardinality(const TermTable& T, Sort s, int64_t cap);
Terms allValues(TermTable& T, Sort s);
bool reMatch(const TermTable& T, Term re, const std::vector<uint32_t>& s);

// Floating-point reference arithmetic on exact rationals.
struct FpVal {
  enum { Nan, Inf, Zero, Fin } k = Nan;
  bool neg = false;
  Rat v;  // signed value for Fin
};
FpVal fpDecode(const BigInt& bits, int eb, int sb);
BigInt fpRound(int rm, bool zeroNeg, const Rat& v, int eb, int sb);
BigInt rat2int(int rm, const Rat& v);

}  // namespace entailer

// Bit-vector circuits over SAT literals with structural hashing.
#pragma once
#include <functional>
#include <map>

#include "sat.hpp"

namespace entailer {

using Bits = std::vector<Lit>;  // least significant first

class BitBlaster {
 public:
  BitBlaster(TermTable& t, Sat& s, Proof& p) : T(t), S(s), P(p) {}
  Lit trueLit = 0;
  // Supplied by the solver: literal of a Boolean term, fresh literal for bit k of a leaf,
  // and an optional equivalent term for floating-point operators.
  std::function<Lit(Term)> litOf;
  std::function<Lit(Term, int)> leafBit;
  std::function<Term(Term)> expand;
  const Bits& bits(Term t);
  bool has(Term t) const { return cache_.count(t) > 0; }
  const std::map<Term, Bits>& all() const { return cache_; }
  Lit pred(Term t);  // bit-vector predicate or equality
  Lit andG(Lit a, Lit b);
  Lit orG(Lit a, Lit b) { return neg(andG(neg(a), neg(b))); }
  Lit xorG(Lit a, Lit b);
  Lit iteG(Lit c, Lit a, Lit b);
  Lit majG(Lit a, Lit b, Lit c);
  Lit orAll(const Bits& b);

 private:
  TermTable& T;
  Sat& S;
  Proof& P;
  std::map<Term, Bits> cache_;
  std::map<std::vector<int>, Lit> gates_;
  std::map<std::pair<Term, Term>, std::pair<Bits, Bits>> divs_;
  std::map<std::pair<Bits, Bits>, std::pair<Bits, Bits>> bitDivs_;
  Lit gate(int kind, std::vector<Lit> in);
  Bits compute(Term t);
  Bits add(const Bits& a, const Bits& b, Lit carry);
  Bits negate(const Bits& a);
  Bits mux(Lit c, const Bits& a, const Bits& b);
  Bits mul(const Bits& a, const Bits& b);
  std::pair<Bits, Bits> divmod(const Bits& a, const Bits& b);
  Bits shift(const Bits& a, const Bits& b, int kind, Lit fill);
  Lit ult(const Bits& a, const Bits& b, bool orEqual);
  Lit eq(const Bits& a, const Bits& b);
  Lit falseLit() const { return neg(trueLit); }
};

}  // namespace entailer

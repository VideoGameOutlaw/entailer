// Equivalence-preserving simplification applied before solving (disabled when proofs are produced).
#pragma once
#include <unordered_map>

#include "eval.hpp"

namespace entailer {

class Rewriter {
 public:
  explicit Rewriter(TermTable& t) : T(t) {}
  Term simplify(Term t);

 private:
  TermTable& T;
  std::unordered_map<Term, Term> cache_;
  Term step(Term t);
  Term boolStep(Term t);
  Term bvStep(Term t);
};

}  // namespace entailer

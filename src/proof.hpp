// Proof log. Every clause the solver uses is a step; learnt clauses list their antecedents.
#pragma once
#include <iosfwd>
#include <string>
#include <vector>

#include "term.hpp"

namespace entailer {

using Lit = int;  // 2*variable + sign
inline Lit mkLit(int v, bool neg = false) { return 2 * v + int(neg); }
inline Lit neg(Lit l) { return l ^ 1; }
inline int var(Lit l) { return l >> 1; }
inline bool sign(Lit l) { return l & 1; }

struct ProofStep {
  std::string rule;
  std::vector<Lit> lits;
  std::vector<int> hints;   // rup: antecedent step ids
  std::vector<Rat> coefs;   // la, cg
  Terms terms;              // axiom parameters
};
struct GateDef {
  int out;
  int kind;  // 0 and, 1 xor, 2 ite, 3 majority
  std::vector<Lit> in;
};
struct BlastDef {
  Term t;
  std::vector<Lit> bits;  // least significant first; one literal for a predicate
};

class Proof {
 public:
  bool on = false;
  std::vector<ProofStep> steps;
  std::vector<GateDef> gates;
  std::vector<BlastDef> blasts;
  int add(std::string rule, std::vector<Lit> lits, Terms terms = {}, std::vector<Rat> coefs = {}) {
    if (!on) return -1;
    steps.push_back({std::move(rule), std::move(lits), {}, std::move(coefs), std::move(terms)});
    return int(steps.size()) - 1;
  }
  int addRup(std::vector<Lit> lits, std::vector<int> hints) {
    if (!on) return -1;
    steps.push_back({"rup", std::move(lits), std::move(hints), {}, {}});
    return int(steps.size()) - 1;
  }
};

// Writes the part of the proof that the final step depends on.
void writeProof(std::ostream& o, const TermTable& T, const Proof& p, int finalStep, const std::vector<Term>& atomOf,
                const std::vector<char>& isSelector, int checkIndex);

}  // namespace entailer

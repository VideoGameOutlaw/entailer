// Independent proof checker. It shares the reader, the term table and the reference evaluator with
// the solver, and none of the decision procedures.
#pragma once
#include <map>
#include <set>
#include <string>
#include <vector>

#include "eval.hpp"
#include "parser.hpp"

namespace entailer::check {

using Lit = int;  // as printed: +-(variable + 1)
using Clause = std::vector<Lit>;

struct Reject : Error {
  using Error::Error;
};

// Polynomials over opaque leaves, used for every arithmetic rule.
using Mono = std::vector<Term>;
using Poly = std::map<Mono, Rat>;
Poly polyOf(TermTable& T, Term t);
Poly mulPoly(const Poly& a, const Poly& b);
void addScaled(Poly& a, const Poly& b, const Rat& k);

struct Ineq {  // p <= 0, or p < 0 when strict, or p = 0 when eq
  Poly p;
  bool strict = false, eq = false;
};

class Congruence {
  TermTable& T;
  std::map<Term, Term> up_;
  std::vector<Term> terms_;

 public:
  explicit Congruence(TermTable& t) : T(t) {}
  void add(Term t);
  Term find(Term t);
  void merge(Term a, Term b);
  void close();
  const std::vector<Term>& terms() const { return terms_; }
};

class Checker {
  TermTable& T;
  Elab& E;
  std::set<Term> inputs_;
  std::map<int, Term> atom_;       // variable -> term
  std::map<Term, Lit> atomLit_;
  std::map<int, Lit> alias_;       // variable -> literal of the first variable with the same term
  struct Gate { int kind; std::vector<Lit> in; };
  std::map<int, Gate> gates_;
  std::map<Term, std::vector<Lit>> blast_;
  std::map<long, Clause> clauses_;
  std::set<Term> skolems_, usedSkolems_, skolemScope_;
  std::map<Term, Term> canon_;
  std::map<std::pair<int, Sort>, Terms> canonVars_;
  std::map<Term, int> level_;
  std::map<Term, Term> norm_;

  int levelOf(Term t);
  Term norm(Term t);
  Lit litOf(Term t);
  Lit tryLit(Term t);  // 0 when the proof gives the term no literal
  int value3(Lit l, const std::map<int, bool>& m);
  bool evalTerm3(Term t, const std::map<int, bool>& m, int& out);
  int gate3(const Gate& g, const std::map<int, bool>& m);
  std::map<int, bool> falsify(const Clause& c, bool& contradictory);
  void ruleCnf(const Clause& c, Term t);
  void ruleGate(const Clause& c);
  void ruleRup(const Clause& c, const std::vector<long>& hints);
  Ineq inequality(Lit l);  // the literal read as an assumption
  void tighten(Ineq& q);
  void ruleLa(const Clause& c, const std::vector<Rat>& k, bool cut);
  void ruleEuf(const Clause& c);
  void ruleCycle(const Clause& c, const Terms& ctors);
  void axiomClause(const Clause& c, Term f);
  void ruleAxiom(const std::string& rule, Term f, const Terms& p);
  void ruleProduct(Term f);
  void sample(Term f);
  void simulate();
  void collectLeaves(Term t, std::set<Term>& out, std::set<Term>& seen);
  Term randomValue(Sort s, unsigned& seed);
  Ineq fromAtom(Term t, bool positive);

 public:
  long steps = 0, blastChecks = 0, sampled = 0;
  std::map<std::string, long> byRule;
  Checker(TermTable& t, Elab& e) : T(t), E(e) {}
  Term canon(Term t);
  void addInput(Term f) { inputs_.insert(canon(f)); }
  void run(const std::vector<std::string>& lines);
};

}  // namespace entailer::check

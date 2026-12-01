// The SMT engine: internalisation, theory combination and model construction.
#pragma once
#include <functional>
#include <optional>
#include <set>

#include "bitblast.hpp"
#include "euf.hpp"
#include "eval.hpp"
#include "fpblast.hpp"
#include "simplex.hpp"

namespace entailer {

enum class Result { Sat, Unsat, Unknown };
const char* resultName(Result r);

struct Options {
  long timeoutMs = 0;
  bool proofs = false;
  int maxInst = 20000;       // quantifier instances before giving up
  int maxNlRounds = 60;
  int maxIntRounds = 4000;
  bool mbqi = true;
  int depth = 0;             // nesting of auxiliary solvers
};

class Smt : public TheoryHook {
 public:
  Smt(TermTable& t, Options o);
  // Scopes: each pushed scope owns a selector literal.
  void push();
  void pop();
  // Adds a formula. With `track` it gets its own selector so that it can appear in a core.
  void assertTerm(Term f, bool track);
  Result check(const Terms& assumptions);
  // After Unsat: tracked formulas and assumptions in the conflict.
  Terms core;
  // After Sat: a model that satisfies every assertion under the reference evaluator.
  const Model& model() const { return model_; }
  std::string reason;  // why the answer is unknown
  Proof proof;
  int finalStep() const { return sat_.finalStep; }
  void emitProof(std::ostream& o, int index) {
    atomOf_.resize(size_t(sat_.nVars()), -1);
    selector_.resize(size_t(sat_.nVars()), 0);
    writeProof(o, T, proof, sat_.finalStep, atomOf_, selector_, index); }
  std::map<std::string, long> stats() const;
  // Simplex optimum of a linear objective under the bounds of the last satisfying assignment.
  void registerObjective(Term t);
  struct Hint { bool known = false, unbounded = false; DRat value; };
  Hint improveHint(Term objective);
  long modelFailures = 0;
  long lemmas = 0;

  // TheoryHook
  void onAssign(Lit l) override;
  void onNewLevel() override;
  void onBacktrack(int level) override;
  void propagate() override;
  std::vector<Lit> explain(Lit l, int data, int& pid) override { return euf_.explainLit(l, data, pid); }
  Final finalCheck() override;

 private:
  TermTable& T;
  Options opt_;
  Budget budget_;
  Sat sat_;
  Euf euf_;
  Simplex lra_;
  BitBlaster bb_;
  FpExpander fp_;
  Model model_;
  std::vector<Term> atomOf_;       // variable -> Boolean term or -1
  std::vector<char> selector_;     // variable is an assertion selector
  std::unordered_map<Term, Lit> lits_;
  Lit trueLit_ = 0;
  struct Scope { Lit sel; size_t nAsserts; };
  std::vector<Scope> scopes_;
  struct Assertion { Term f; Lit sel; };
  std::vector<Assertion> asserts_;
  std::vector<std::pair<std::string, std::pair<Term, Terms>>> queue_;  // pending axioms
  bool draining_ = false;
  Terms leafNodes_;  // opaque bit-vector leaves awaiting registration

  // Internalisation
  int newVar(Term atom);
  Lit lit(Term t);
  Lit atomLit(Term t);
  void clause(std::vector<Lit> c, const std::string& rule, Terms terms = {}, std::vector<Rat> coefs = {});
  void axiom(const std::string& rule, Term f, Terms params = {});
  void drain();
  void enqueueAxiom(const std::string& rule, Term f, Terms params = {}) { queue_.push_back({rule, {f, std::move(params)}}); }
  std::set<std::pair<std::string, Terms>> axiomSeen_;
  bool onceAxiom(const std::string& rule, Term f, Terms key);

  // Equality atoms by theory
  std::vector<Term> eqAtoms_;
  bool eufUsed_ = false;
  void enableEuf();
  void registerEq(Term eq);
  bool needsEuf(Term t);
  std::unordered_map<Term, char> eufScan_;
  void registerNode(Term t);
  std::unordered_map<Term, char> nodeSeen_;
  Terms arrayTerms_, dataTerms_, storeTerms_, selectTerms_, constArrTerms_, sharedTerms_, funcTerms_;

  // Arithmetic
  std::unordered_map<Term, int> arithVar_;
  std::vector<Term> arithTerm_;
  Terms nlTerms_;
  int arithVarOf(Term t);
  Lin linearize(Term t);
  Lit arithAtom(Term t);
  void arithEq(Term t, Lit a);
  Term linTerm(const Lin& l);  // over leaf terms, without the constant
  int intRound_ = 0, nlRound_ = 0;
  Final checkIntegers();
  Final checkNonlinear();
  Rat arithValue(Term t);
  bool nlLemma(Term m);
  Terms fixGuess_;
  Terms extra_;  // assumptions of the current check

  // Other theories
  bool checkArrays();
  std::set<int> smallIndex_;
  bool checkData();
  Final checkInterface();
  Term bvValue(Term t);
  std::optional<Term> theoryValue(Term t);

  // Quantifiers
  Terms foralls_;
  std::map<Term, Term> skolemInst_;
  long instances_ = 0;
  int mbqiRound_ = 0, genLimit_ = 1;
  std::unordered_map<Term, int> gen_;  // instantiation depth of terms
  int genOf(Term t) const { auto it = gen_.find(t); return it == gen_.end() ? 0 : it->second; }
  bool splitDomain();
  bool finiteQuant(Term q);
  std::set<std::pair<Term, Terms>> instSeen_;
  std::unordered_map<Term, std::vector<Terms>> triggers_;
  Final checkQuantifiers();
  bool ematch(Term q);
  int modelCheck(Term q, Model& m, std::vector<Terms>& cex);
  Term modelTerm(Term t, const Model& m, std::unordered_map<Term, Term>& cache);
  bool instantiate(Term q, const Terms& vals);
  const std::vector<Terms>& triggersOf(Term q);
  void matchPattern(const Terms& pats, size_t i, std::unordered_map<Term, Term>& b, const Terms& vars, std::vector<Terms>& out);
  void matchTerm(Term p, int node, std::unordered_map<Term, Term>& b, const std::function<void()>& k);

  // Strings (strings.cpp)
  Terms strVars_;
  std::unordered_map<Term, char> strSeen_;
  std::set<std::pair<Term, Term>> regexSeen_;
  Terms strAtoms_;
  bool strUnsupported_ = false;
  void collectStrings(Term t);
  bool encodeStrings(int bound);
  struct StrRep { Terms ch; Term len; int cap = 0; };
  std::map<std::pair<int, Term>, StrRep> strRep_;
  const StrRep& rep(Term s, int bound);
  void strLeaves(Term t, std::set<Term>& out);
  Term strDef(Term t, int bound);
  Term chAt(const StrRep& r, int i);
  Term occursAt(const StrRep& p, const StrRep& s, int k);
  Term regexTerm(const StrRep& r, Term re);
  void regexLemmas();
  std::set<std::pair<int, Term>> strDone_;
  Result checkWithStrings(std::vector<Lit> as, const Terms& assumptions);

  // Models
  bool buildModel(Model& m, bool forQuant);
  Term valueOfClass(int root);
  std::unordered_map<int, Term> classVal_;
  std::unordered_map<int, int> classBusy_;
  std::map<Sort, int> freshCount_;
  std::map<int, Term> arrDefault_;
  bool quantModelSet_ = false;
  std::map<Sort, Term> elems_;
  std::map<Term, bool> verifiedForalls_;
  Result verifyModel(const Terms& assumptions);
  bool incomplete_ = false;
  Result finish(int r, const Terms& assumptions);
};

}  // namespace entailer

// SMT-LIB command interpreter.
#pragma once
#include <iosfwd>
#include <memory>

#include "parser.hpp"
#include "rewrite.hpp"
#include "smt.hpp"

namespace entailer {

struct CliOptions {
  long timeoutMs = 0;
  bool proofs = false;
  bool interactive = false;
  bool stats = false;
  bool noRewrite = false;
  std::string proofFile;
};

class Commands {
 public:
  Commands(std::ostream& out, CliOptions o);
  // Runs every command in the text. Returns false after (exit).
  bool run(Reader& r);
  bool hadError = false;
  void printStats(std::ostream& o) const;

 private:
  struct Soft { Term f; Rat w; std::string id; };
  struct Objective { Term t; bool maximize; std::string label; bool soft; };
  struct Named { std::string name; Term f; };
  struct Level { size_t symbols, asserts, objectives, softs, named; };
  struct Fact { Term f; bool tracked; };
  std::ostream& out_;
  CliOptions cli_;
  std::unique_ptr<TermTable> T_;
  std::unique_ptr<Elab> E_;
  std::unique_ptr<Rewriter> R_;
  std::unique_ptr<Smt> S_;
  std::vector<Fact> facts_;
  std::vector<Named> named_;
  std::vector<Level> levels_;
  std::vector<Soft> softs_;
  std::vector<Objective> objectives_;
  std::vector<std::string> objResults_;
  Result last_ = Result::Unknown;
  bool haveResult_ = false;
  Terms lastAssumptions_;
  Model model_;
  Terms core_;
  std::string reason_, logic_;
  int checkIndex_ = 0;
  bool dirty_ = false;  // scopes were popped since the engine was built
  bool optCores_ = false, optProofs_ = false, minimalCores_ = false, printSuccess_ = false;
  std::string proofText_;
  bool exec(const SExpr& e);
  void resetAll();
  void resetSolver();
  void assertFact(Term f, bool named);
  Term prep(Term f);
  Result solve(const Terms& assumptions);
  Result optimize();
  Result solveOne(Term obj, std::string& result, Terms& fixed);
  void checkSat(const Terms& assumptions);
  void printModel();
  void printCore();
  Terms minimizeCore(Terms core);
  Options engineOptions() const;
  void report(const std::string& m);
};

// Constrained Horn clauses (logic HORN). Returns the verdict and a certificate description.
Result solveHorn(TermTable& T, const Terms& clauses, long timeoutMs, std::ostream& info);

}  // namespace entailer

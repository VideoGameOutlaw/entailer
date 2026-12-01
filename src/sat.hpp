// CDCL search with a theory hook, assumptions and resolution hints for proofs.
#pragma once
#include <chrono>

#include "proof.hpp"

namespace entailer {

struct Budget {
  std::chrono::steady_clock::time_point deadline = std::chrono::steady_clock::time_point::max();
  bool expired() const { return std::chrono::steady_clock::now() > deadline; }
};

enum class Final { Ok, Continue, GiveUp };

class TheoryHook {
 public:
  virtual ~TheoryHook() = default;
  virtual void onAssign(Lit l) = 0;        // theory literal became true
  virtual void onNewLevel() = 0;
  virtual void onBacktrack(int level) = 0;
  virtual void propagate() = 0;            // may enqueue literals or queue clauses
  virtual std::vector<Lit> explain(Lit l, int data, int& pid) = 0;
  virtual Final finalCheck() = 0;
};

class Sat {
 public:
  explicit Sat(Proof& p) : proof_(p) {}
  TheoryHook* theory = nullptr;
  Budget* budget = nullptr;
  int newVar();
  int nVars() const { return int(assign_.size()); }
  void setTheoryVar(int v) { theoryVar_[size_t(v)] = 1; }
  void setPhase(int v, bool b) { phase_[size_t(v)] = b; }
  void bump(int v) { bumpVar(v); }
  // Queues a clause; safe at any time. pid is its proof step.
  void addClause(std::vector<Lit> c, int pid);
  bool hasPending() const { return !pending_.empty(); }
  // Theory propagation with a lazily computed reason.
  void enqueueLazy(Lit l, int data);
  int value(Lit l) const { int a = assign_[size_t(var(l))]; return a < 0 ? -1 : a ^ int(sign(l)); }
  int levelOf(int v) const { return level_[size_t(v)]; }
  int trailPos(int v) const { return tpos_[size_t(v)]; }
  int decisionLevel() const { return int(trailLim_.size()); }
  // 1 satisfiable, 0 unsatisfiable, -1 unknown.
  int solve(const std::vector<Lit>& assumptions);
  std::vector<Lit> finalConflict;  // clause over negated assumptions after an unsat answer
  int finalStep = -1;
  bool ok = true;
  void cancelUntil(int level);
  long conflicts = 0, decisions = 0, propagations = 0, restarts = 0, learnts = 0;
  const std::vector<Lit>& trail() const { return trail_; }

 private:
  static constexpr int kHeader = 4;
  struct Watch { int cref; Lit blocker; };
  Proof& proof_;
  std::vector<int> mem_;
  std::vector<int> clauses_, learnt_, temps_;
  std::vector<std::vector<Watch>> watches_;
  std::vector<signed char> assign_;
  std::vector<char> phase_, seen_, theoryVar_, seen0_;
  std::vector<int> level_, reason_, tpos_;
  std::vector<double> activity_;
  std::vector<Lit> trail_;
  std::vector<int> trailLim_;
  size_t qhead_ = 0, thead_ = 0;
  std::vector<int> heap_, heapPos_;
  double inc_ = 1;
  long wasted_ = 0;
  std::vector<std::pair<std::vector<Lit>, int>> pending_;
  // Clause layout: size, lbd (-1 original, -2 reason only, -3 deleted), activity counter, proof id, literals.
  int alloc(const std::vector<Lit>& c, int lbd, int pid);
  Lit* lits(int c) { return &mem_[size_t(c + kHeader)]; }
  int size(int c) const { return mem_[size_t(c)]; }
  void attach(int c);
  void enqueue(Lit l, int reason);
  int propagateBool();
  int propagateAll();
  int flushPending();
  int reasonClause(int v);
  void analyze(int confl, std::vector<Lit>& out, int& back, std::vector<int>& hints);
  bool redundant(Lit l, std::vector<int>& resolved);
  void collect0(int v, std::vector<int>& used);
  std::vector<int> hintsFor(std::vector<int> vars, int confl);
  void analyzeFinal(Lit p);
  void refuteAtRoot(int confl);
  void bumpVar(int v);
  void reduceDb();
  void gc();
  void heapUp(int i);
  void heapDown(int i);
  void heapInsert(int v);
  int heapPop();
};

}  // namespace entailer

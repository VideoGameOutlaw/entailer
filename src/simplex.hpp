// General simplex over delta-rationals with backtrackable bounds, branch and cut for integers.
#pragma once
#include <map>
#include <set>

#include "sat.hpp"

namespace entailer {

struct DRat {
  Rat r, d;  // r + d*delta
  friend DRat operator+(const DRat& a, const DRat& b) { return {a.r + b.r, a.d + b.d}; }
  friend DRat operator-(const DRat& a, const DRat& b) { return {a.r - b.r, a.d - b.d}; }
  friend DRat operator*(const DRat& a, const Rat& k) { return {a.r * k, a.d * k}; }
  static int cmp(const DRat& a, const DRat& b) { int c = Rat::cmp(a.r, b.r); return c ? c : Rat::cmp(a.d, b.d); }
  friend bool operator<(const DRat& a, const DRat& b) { return cmp(a, b) < 0; }
  friend bool operator<=(const DRat& a, const DRat& b) { return cmp(a, b) <= 0; }
  friend bool operator>(const DRat& a, const DRat& b) { return cmp(a, b) > 0; }
  friend bool operator==(const DRat& a, const DRat& b) { return cmp(a, b) == 0; }
};

// Linear form: variable -> coefficient, plus a constant.
struct Lin {
  std::map<int, Rat> c;
  Rat k;
  void add(int v, const Rat& r) {
    auto it = c.emplace(v, Rat()).first;
    it->second += r;
    if (it->second.isZero()) c.erase(it);
  }
  void add(const Lin& o, const Rat& f) {
    for (auto& [v, r] : o.c) add(v, r * f);
    k += o.k * f;
  }
};

class Simplex {
 public:
  Simplex(Sat& s, Proof& p) : S(s), P(p) {}
  Budget* budget = nullptr;
  int newVar(bool isInt);
  int nVars() const { return int(vars_.size()); }
  bool isInt(int v) const { return vars_[size_t(v)].isInt; }
  // Variable equal to the linear form (no constant); introduces a row when needed.
  int slack(const Lin& l);
  // Literal l means x <= b; its negation means x >= b+1 (integers) or x > b.
  void addAtom(Lit l, int x, const DRat& b);
  void onAssign(Lit l);
  void propagate();
  void newLevel() { levels_.push_back(trail_.size()); }
  void backtrack(int level);
  // Integer phase: returns true when the assignment is integral; otherwise queues a lemma request.
  struct Branch { int x; BigInt floor; };
  // form >= lo follows from the premises; with `both`, premises2 also give form <= lo-1 (a refutation).
  struct Cut { Lin form; BigInt lo; std::vector<Lit> premises, premises2; std::vector<Rat> coefs; bool both = false; };
  enum class IntResult { Integral, Branch, Cut };
  IntResult integerCheck(Branch& b, Cut& c, int round);
  void computeDelta();
  Rat value(int v) const { return vars_[size_t(v)].beta.r + vars_[size_t(v)].beta.d * delta_; }
  DRat dvalue(int v) const { return vars_[size_t(v)].beta; }
  const Lin& formOf(int v) const { return vars_[size_t(v)].form; }  // over original variables
  // Minimise a variable under the current bounds. Returns false when unbounded below.
  bool minimize(int v, DRat& out);
  long pivots = 0, conflictsFound = 0;
  bool hasLower(int v) const { return vars_[size_t(v)].lo.lit != -1; }
  bool hasUpper(int v) const { return vars_[size_t(v)].hi.lit != -1; }
  DRat lower(int v) const { return vars_[size_t(v)].lo.b; }
  DRat upper(int v) const { return vars_[size_t(v)].hi.b; }

 private:
  struct Bound { DRat b; Lit lit = -1; };  // lit == -1: no bound
  struct Var {
    bool isInt = false;
    int row = -1;  // row index when basic
    DRat beta;
    Bound lo, hi;
    Lin form;
    std::set<int> cols;  // rows that mention this nonbasic variable
  };
  struct AtomInfo { int x; Lit l; DRat b; };
  struct Row { int basic; std::map<int, Rat> c; };  // basic = sum c_i x_i
  struct Undo { int x; bool upper; Bound old; };
  Sat& S;
  Proof& P;
  std::vector<Var> vars_;
  std::vector<Row> rows_;
  std::map<std::vector<std::pair<int, Rat>>, int> slackIndex_;
  std::unordered_map<int, AtomInfo> atoms_;
  std::map<int, std::vector<std::pair<DRat, Lit>>> byVar_;
  std::vector<Undo> trail_;
  std::vector<size_t> levels_;
  std::vector<Lit> incoming_;
  std::set<int> dirty_;
  Rat delta_ = 1;
  void update(int x, const DRat& v);
  void pivot(int row, int x);
  void pivotUpdate(int row, int x, const DRat& v);
  bool assertBound(int x, bool upper, const DRat& b, Lit l);
  bool check();
  void conflict(std::vector<std::pair<Lit, Rat>> parts);
  bool equalityCut(Cut& c);
};

}  // namespace entailer

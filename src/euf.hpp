// Backtrackable congruence closure with a proof forest.
#pragma once
#include <map>

#include "sat.hpp"

namespace entailer {

class Euf {
 public:
  Euf(TermTable& t, Sat& s, Proof& p);
  // Registration happens at decision level 0 only.
  int node(Term t);
  bool has(Term t) const { return ids_.count(t) > 0; }
  int idOf(Term t) const { return ids_.at(t); }
  void addEqAtom(Term eq, Lit l);
  void addPred(Term t, Lit l);  // Bool-sorted node tied to a literal
  void onAssign(Lit l);
  void propagate();
  void newLevel();
  void backtrack(int level);
  std::vector<Lit> explainLit(Lit l, int data, int& pid);
  int find(int n) const { return nodes_[size_t(n)].root; }
  int rootOf(Term t) const { return find(idOf(t)); }
  bool same(Term a, Term b) const { return rootOf(a) == rootOf(b); }
  const std::vector<Term>& terms() const { return terms_; }
  Term term(int n) const { return terms_[size_t(n)]; }
  std::vector<int> members(int root) const;
  bool isEqAtom(int v) const { return atoms_.count(v) > 0; }
  int trueNode() const { return 0; }
  int falseNode() const { return 1; }
  std::vector<Lit> explainTerms(Term a, Term b);  // literals implying a = b
  long merges = 0;

 private:
  struct Node {
    std::vector<int> args;
    long key = -1;  // function identity, -1 for leaves
    int root, next, size = 1;
    int pparent = -1;      // proof forest
    int preason = -1;      // literal, or -2 for congruence
    Lit lit = -1;          // Bool nodes
    std::vector<int> parents;  // on roots
    std::vector<int> eqs;      // on roots: indices into eqList_
  };
  struct EqAtom { int a, b; Lit l; };
  struct Undo { int type; int x, y; size_t n1, n2; std::vector<long> sig; };
  struct Lazy { int kind; int a, b, c, d; Lit dl; };
  struct Pending { int a, b; int reason; };
  TermTable& T;
  Sat& S;
  Proof& P;
  std::vector<Node> nodes_;
  std::vector<Term> terms_;
  std::unordered_map<Term, int> ids_;
  std::vector<EqAtom> eqList_;
  std::unordered_map<int, int> atoms_;  // variable -> eqList index
  std::unordered_map<int, int> preds_;  // variable -> node
  std::map<std::vector<long>, int> sigs_;
  std::vector<Undo> undo_;
  std::vector<size_t> levels_, lazyLevels_;
  std::vector<Lazy> lazy_;
  std::vector<Pending> queue_;
  std::vector<Lit> incoming_;
  bool conflict_ = false;
  std::vector<long> sigOf(int n) const;
  void insertSig(int n);
  void mergeLoop();
  void merge(int a, int b, int reason);
  void explain(int a, int b, std::vector<Lit>& out);
  void raise(std::vector<Lit> reasons, Lit implied);
  void implied(Lit l, Lazy z);
};

}  // namespace entailer

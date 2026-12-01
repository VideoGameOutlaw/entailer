#include "euf.hpp"

#include <set>

namespace entailer {

Euf::Euf(TermTable& t, Sat& s, Proof& p) : T(t), S(s), P(p) {
  node(T.t_);
  node(T.f_);
}

std::vector<long> Euf::sigOf(int n) const {
  std::vector<long> r{nodes_[size_t(n)].key};
  for (int a : nodes_[size_t(n)].args) r.push_back(nodes_[size_t(a)].root);
  return r;
}

int Euf::node(Term t) {
  auto it = ids_.find(t);
  if (it != ids_.end()) return it->second;
  Op o = T.op(t);
  bool fn = o == Op::App || o == Op::Ctor || o == Op::Sel || o == Op::Test || o == Op::Select || o == Op::Store ||
            o == Op::ConstArr || o == Op::ArrDiff || o == Op::FpBits;
  std::vector<int> args;
  if (fn)
    for (Term a : Terms(T[t].args)) args.push_back(node(a));
  int n = int(nodes_.size());
  ids_[t] = n;
  terms_.push_back(t);
  nodes_.emplace_back();
  Node& d = nodes_.back();
  d.root = d.next = n;
  if (fn && !args.empty()) {
    d.key = long(o) * 1000000L + (o == Op::App || o == Op::Ctor || o == Op::Sel || o == Op::Test ? T[t].p0 : T.sort(t));
    d.args = args;
    std::sort(args.begin(), args.end());
    args.erase(std::unique(args.begin(), args.end()), args.end());
    for (int a : args) nodes_[size_t(nodes_[size_t(a)].root)].parents.push_back(n);
    insertSig(n);
  }
  return n;
}

void Euf::insertSig(int n) {
  auto s = sigOf(n);
  auto r = sigs_.emplace(s, n);
  if (r.second) undo_.push_back({1, n, 0, 0, 0, s});
  else queue_.push_back({n, r.first->second, -2});
}

void Euf::addEqAtom(Term eq, Lit l) {
  if (atoms_.count(var(l))) return;
  int a = node(T.arg(eq, 0)), b = node(T.arg(eq, 1));
  int i = int(eqList_.size());
  eqList_.push_back({a, b, l});
  atoms_[var(l)] = i;
  S.setTheoryVar(var(l));
  nodes_[size_t(find(a))].eqs.push_back(i);
  if (find(b) != find(a)) nodes_[size_t(find(b))].eqs.push_back(i);
  else implied(l, {0, a, b, 0, 0, -1});
  if (S.value(l) >= 0) incoming_.push_back(S.value(l) ? l : neg(l));
}
void Euf::addPred(Term t, Lit l) {
  int n = node(t);
  if (nodes_[size_t(n)].lit >= 0) return;
  nodes_[size_t(n)].lit = l;
  preds_[var(l)] = n;
  S.setTheoryVar(var(l));
  for (int k = 0; k < 2; k++)
    if (find(n) == find(k)) implied(k == 0 ? l : neg(l), {2, n, k, 0, 0, -1});
  if (S.value(l) >= 0) incoming_.push_back(S.value(l) ? l : neg(l));
}

std::vector<int> Euf::members(int root) const {
  std::vector<int> r;
  int x = root;
  do { r.push_back(x); x = nodes_[size_t(x)].next; } while (x != root);
  return r;
}

void Euf::onAssign(Lit l) { incoming_.push_back(l); }

void Euf::raise(std::vector<Lit> reasons, Lit impl) {
  std::vector<Lit> c;
  for (Lit l : reasons) c.push_back(neg(l));
  if (impl >= 0) c.push_back(impl);
  std::sort(c.begin(), c.end());
  c.erase(std::unique(c.begin(), c.end()), c.end());
  int pid = P.add("euf", c);
  S.addClause(c, pid);
  conflict_ = true;
}

void Euf::implied(Lit l, Lazy z) {
  int v = S.value(l);
  if (v == 1) return;
  if (v == -1) {
    lazy_.push_back(z);
    S.enqueueLazy(l, int(lazy_.size()) - 1);
    return;
  }
  std::vector<Lit> r;
  lazy_.push_back(z);
  int pid;
  std::vector<Lit> c = explainLit(l, int(lazy_.size()) - 1, pid);
  S.addClause(c, pid);
  conflict_ = true;
}

std::vector<Lit> Euf::explainLit(Lit l, int data, int& pid) {
  Lazy z = lazy_[size_t(data)];
  std::vector<Lit> r;
  explain(z.a, z.b, r);
  if (z.kind == 1) { explain(z.c, z.d, r); r.push_back(z.dl); }
  std::sort(r.begin(), r.end());
  r.erase(std::unique(r.begin(), r.end()), r.end());
  std::vector<Lit> c{l};
  for (Lit x : r) c.push_back(neg(x));
  pid = P.add("euf", c);
  return c;
}

void Euf::propagate() {
  conflict_ = false;
  for (size_t i = 0; i < incoming_.size() && !conflict_; i++) {
    Lit l = incoming_[i];
    auto e = atoms_.find(var(l));
    if (e != atoms_.end()) {
      EqAtom q = eqList_[size_t(e->second)];
      if (l == q.l) { queue_.push_back({q.a, q.b, l}); mergeLoop(); }
      else {
        int ra = find(q.a), rb = find(q.b);
        if (ra == rb) {
          std::vector<Lit> r;
          explain(q.a, q.b, r);
          r.push_back(l);
          raise(r, -1);
        } else {
          auto& list = nodes_[size_t(ra)].eqs.size() < nodes_[size_t(rb)].eqs.size() ? nodes_[size_t(ra)].eqs : nodes_[size_t(rb)].eqs;
          for (int k : std::vector<int>(list)) {
            EqAtom o = eqList_[size_t(k)];
            if (S.value(o.l) == 0) continue;
            int x = find(o.a), y = find(o.b);
            if (x == ra && y == rb) implied(neg(o.l), {1, o.a, q.a, o.b, q.b, l});
            else if (x == rb && y == ra) implied(neg(o.l), {1, o.a, q.b, o.b, q.a, l});
          }
        }
      }
    }
    auto p = preds_.find(var(l));
    if (p != preds_.end() && !conflict_) {
      int n = p->second;
      queue_.push_back({n, l == nodes_[size_t(n)].lit ? 0 : 1, l});
      mergeLoop();
    }
  }
  incoming_.clear();
  if (!conflict_) mergeLoop();
  queue_.clear();
}

void Euf::mergeLoop() {
  for (size_t i = 0; i < queue_.size() && !conflict_; i++) {
    Pending p = queue_[i];
    merge(p.a, p.b, p.reason);
  }
  queue_.clear();
}

void Euf::merge(int a, int b, int reason) {
  int ra = find(a), rb = find(b);
  if (ra == rb) return;
  merges++;
  if (nodes_[size_t(ra)].size > nodes_[size_t(rb)].size) { std::swap(a, b); std::swap(ra, rb); }
  // Class of a (smaller) joins the class of b. Reverse the proof path so that a becomes its tree root.
  int prev = -1, prevReason = -1;
  for (int x = a; x != -1;) {
    Node& n = nodes_[size_t(x)];
    int nx = n.pparent, nr = n.preason;
    n.pparent = prev;
    n.preason = prevReason;
    prev = x;
    prevReason = nr;
    x = nx;
  }
  nodes_[size_t(a)].pparent = b;
  nodes_[size_t(a)].preason = reason;
  // Remove the old signatures of the parents that change.
  std::vector<int> par = nodes_[size_t(ra)].parents;
  for (int p : par) {
    auto s = sigOf(p);
    auto it = sigs_.find(s);
    if (it != sigs_.end() && it->second == p) { sigs_.erase(it); undo_.push_back({2, p, 0, 0, 0, s}); }
  }
  undo_.push_back({0, ra, rb, nodes_[size_t(rb)].parents.size(), nodes_[size_t(rb)].eqs.size(), {long(a), long(b)}});
  std::vector<int> mem = members(ra);
  for (int x : mem) nodes_[size_t(x)].root = rb;
  std::swap(nodes_[size_t(ra)].next, nodes_[size_t(rb)].next);
  nodes_[size_t(rb)].size += nodes_[size_t(ra)].size;
  nodes_[size_t(rb)].parents.insert(nodes_[size_t(rb)].parents.end(), par.begin(), par.end());
  std::vector<int> eqs = nodes_[size_t(ra)].eqs;
  nodes_[size_t(rb)].eqs.insert(nodes_[size_t(rb)].eqs.end(), eqs.begin(), eqs.end());
  for (int p : par) insertSig(p);
  if (find(0) == find(1)) {
    std::vector<Lit> r;
    explain(0, 1, r);
    raise(r, -1);
    return;
  }
  for (int k : eqs) {
    EqAtom q = eqList_[size_t(k)];
    if (find(q.a) != find(q.b) || S.value(q.l) == 1) continue;
    implied(q.l, {0, q.a, q.b, 0, 0, -1});
    if (conflict_) return;
  }
  for (int k = 0; k < 2; k++)
    if (find(k) == rb) {
      // Either side may hold Bool nodes whose literals are not yet assigned.
      for (int x : members(rb)) {
        Lit l = nodes_[size_t(x)].lit;
        if (l < 0) continue;
        Lit want = k == 0 ? l : neg(l);
        if (S.value(want) != 1) { implied(want, {2, x, k, 0, 0, -1}); if (conflict_) return; }
      }
    }
}

void Euf::newLevel() {
  levels_.push_back(undo_.size());
  lazyLevels_.push_back(lazy_.size());
}

void Euf::backtrack(int level) {
  if (int(levels_.size()) <= level) return;
  size_t to = levels_[size_t(level)];
  lazy_.resize(lazyLevels_[size_t(level)]);
  levels_.resize(size_t(level));
  lazyLevels_.resize(size_t(level));
  while (undo_.size() > to) {
    Undo u = std::move(undo_.back());
    undo_.pop_back();
    if (u.type == 1) {
      auto it = sigs_.find(u.sig);
      if (it != sigs_.end() && it->second == u.x) sigs_.erase(it);
    } else if (u.type == 2) sigs_[u.sig] = u.x;
    else {
      int ra = u.x, rb = u.y;
      nodes_[size_t(rb)].parents.resize(u.n1);
      nodes_[size_t(rb)].eqs.resize(u.n2);
      nodes_[size_t(rb)].size -= nodes_[size_t(ra)].size;
      std::swap(nodes_[size_t(ra)].next, nodes_[size_t(rb)].next);
      for (int x : members(ra)) nodes_[size_t(x)].root = ra;
      // Later merges may have reversed the edge a-b; cut whichever direction it has now.
      int a = int(u.sig[0]), b = int(u.sig[1]);
      int cut = nodes_[size_t(a)].pparent == b ? a : b;
      nodes_[size_t(cut)].pparent = -1;
      nodes_[size_t(cut)].preason = -1;
    }
  }
  incoming_.clear();
  queue_.clear();
}

void Euf::explain(int a0, int b0, std::vector<Lit>& out) {
  std::vector<std::pair<int, int>> todo{{a0, b0}};
  std::set<std::pair<int, int>> done;
  std::set<int> edges;
  while (!todo.empty()) {
    auto [a, b] = todo.back();
    todo.pop_back();
    if (a == b || !done.insert({std::min(a, b), std::max(a, b)}).second) continue;
    std::set<int> anc;
    for (int x = a; x != -1; x = nodes_[size_t(x)].pparent) anc.insert(x);
    int lca = b;
    while (lca != -1 && !anc.count(lca)) lca = nodes_[size_t(lca)].pparent;
    if (lca == -1) throw std::logic_error("explanation requested for unequal terms");
    for (int s : {a, b})
      for (int x = s; x != lca; x = nodes_[size_t(x)].pparent) {
        if (!edges.insert(x).second) continue;
        int r = nodes_[size_t(x)].preason;
        if (r >= 0) out.push_back(r);
        else {
          const auto &p = nodes_[size_t(x)].args, &q = nodes_[size_t(nodes_[size_t(x)].pparent)].args;
          for (size_t i = 0; i < p.size(); i++) todo.push_back({p[i], q[i]});
        }
      }
  }
}

std::vector<Lit> Euf::explainTerms(Term a, Term b) {
  std::vector<Lit> r;
  explain(idOf(a), idOf(b), r);
  std::sort(r.begin(), r.end());
  r.erase(std::unique(r.begin(), r.end()), r.end());
  return r;
}

}  // namespace entailer

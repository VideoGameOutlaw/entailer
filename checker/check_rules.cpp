// Propositional, congruence and axiom-schema rules.
#include <cstdlib>
#include <functional>

#include "check.hpp"

namespace entailer::check {

void Congruence::add(Term t) {
  if (up_.count(t)) return;
  up_[t] = t;
  if (T.op(t) != Op::Forall)
    for (Term a : Terms(T[t].args)) add(a);
  terms_.push_back(t);
}
Term Congruence::find(Term t) {
  while (up_[t] != t) t = up_[t] = up_[up_[t]];
  return t;
}
void Congruence::merge(Term a, Term b) {
  add(a);
  add(b);
  up_[find(a)] = find(b);
}
void Congruence::close() {
  for (bool ch = true; ch;) {
    ch = false;
    std::map<std::vector<long>, Term> sig;
    for (Term t : terms_) {
      if (T[t].args.empty() || T.op(t) == Op::Forall) continue;
      std::vector<long> k{long(T.op(t)), long(T[t].p0), long(T[t].p1), long(T.sort(t))};
      for (Term a : T[t].args) k.push_back(find(a));
      auto r = sig.emplace(k, t);
      if (!r.second && find(t) != find(r.first->second)) { merge(t, r.first->second); ch = true; }
    }
  }
}

void Checker::ruleEuf(const Clause& c) {
  Congruence cc(T);
  cc.add(T.t_);
  cc.add(T.f_);
  std::vector<std::pair<Term, Term>> diff{{T.t_, T.f_}};
  for (Lit l : c) {
    auto it = atom_.find(std::abs(l) - 1);
    if (it == atom_.end()) throw Reject("literal without an atom in a congruence step");
    Term t = it->second;
    bool assume = l < 0;  // the clause literal is false
    cc.add(t);
    if (T.op(t) == Op::Eq) {
      if (assume) cc.merge(T.arg(t, 0), T.arg(t, 1));
      else diff.push_back({T.arg(t, 0), T.arg(t, 1)});
    }
    cc.merge(t, assume ? T.t_ : T.f_);
    cc.merge(T.mkNot(t), assume ? T.f_ : T.t_);  // a negation may be an argument
  }
  cc.close();
  for (auto& [a, b] : diff) if (cc.find(a) == cc.find(b)) return;
  throw Reject("congruence step is not contradictory");
}

void Checker::ruleCycle(const Clause& c, const Terms& ctors) {
  Congruence cc(T);
  for (Term t : ctors) {
    if (T.op(t) != Op::Ctor) throw Reject("cycle over a non-constructor");
    cc.add(t);
  }
  for (Lit l : c) {
    auto it = atom_.find(std::abs(l) - 1);
    if (it == atom_.end() || l > 0) throw Reject("malformed cycle step");
    Term t = it->second;
    if (T.op(t) == Op::Eq) cc.merge(T.arg(t, 0), T.arg(t, 1));
    cc.merge(t, T.t_);
  }
  cc.close();
  std::map<Term, std::set<Term>> edge;
  for (Term t : ctors)
    for (Term a : Terms(T[t].args))
      if (T.kind(a) == SK::Data) edge[cc.find(t)].insert(cc.find(a));
  std::map<Term, int> color;
  std::function<bool(Term)> dfs = [&](Term t) {
    color[t] = 1;
    for (Term n : edge[t]) {
      if (color[n] == 1) return true;
      if (color[n] == 0 && dfs(n)) return true;
    }
    color[t] = 2;
    return false;
  };
  for (auto& [t, e] : std::map<Term, std::set<Term>>(edge)) if (color[t] == 0 && dfs(t)) return;
  throw Reject("no constructor cycle");
}

int Checker::value3(Lit l, const std::map<int, bool>& m) {
  auto it = m.find(std::abs(l) - 1);
  if (it == m.end()) return -1;
  return it->second == (l > 0);
}

std::map<int, bool> Checker::falsify(const Clause& c, bool& contradictory) {
  std::map<int, bool> m;
  contradictory = false;
  for (Lit l : c) {
    auto r = m.emplace(std::abs(l) - 1, l < 0);
    if (!r.second && r.first->second != (l < 0)) contradictory = true;
  }
  if (m.count(0) && !m[0]) contradictory = true;  // variable 0 is the constant true
  m[0] = true;
  return m;
}

bool Checker::evalTerm3(Term t, const std::map<int, bool>& m, int& out) {
  // Children that occur in no other step have no literal and stay unknown.
  auto V = [&](int i) { Lit l = tryLit(T.arg(t, i)); return l ? value3(l, m) : -1; };
  int n = int(T[t].args.size());
  out = -1;
  switch (T.op(t)) {
    case Op::And: case Op::Or: {
      int z = T.op(t) == Op::Or;
      bool all = true;
      for (int i = 0; i < n; i++) {
        int v = V(i);
        if (v == z) { out = z; return true; }
        all = all && v == 1 - z;
      }
      if (all) out = 1 - z;
      return true;
    }
    case Op::Xor: case Op::Eq: {
      if (T.op(t) == Op::Eq && T.kind(T.arg(t, 0)) != SK::Bool) return false;
      int a = V(0), b = V(1);
      if (a >= 0 && b >= 0) out = T.op(t) == Op::Xor ? a != b : a == b;
      return true;
    }
    case Op::Ite: {
      int c = V(0), a = V(1), b = V(2);
      if (c == 1) out = a;
      else if (c == 0) out = b;
      else if (a == b) out = a;
      return true;
    }
    default: return false;
  }
}

void Checker::ruleCnf(const Clause& c, Term t) {
  bool bad;
  auto m = falsify(c, bad);
  if (bad) return;
  int v;
  if (!evalTerm3(t, m, v)) throw Reject("not a Boolean connective");
  int self = value3(litOf(t), m);
  if (v < 0 || self < 0 || v == self) throw Reject("clause does not follow from its connective");
}

int Checker::gate3(const Gate& g, const std::map<int, bool>& m) {
  auto V = [&](size_t i) { return value3(g.in[i], m); };
  if (g.kind == 0) { int a = V(0), b = V(1); return a == 0 || b == 0 ? 0 : a == 1 && b == 1 ? 1 : -1; }
  if (g.kind == 1) { int a = V(0), b = V(1); return a < 0 || b < 0 ? -1 : a != b; }
  if (g.kind == 2) { int c = V(0), a = V(1), b = V(2); return c == 1 ? a : c == 0 ? b : a == b ? a : -1; }
  int n[2] = {0, 0};
  for (size_t i = 0; i < 3; i++) { int v = V(i); if (v >= 0) n[v]++; }
  return n[1] >= 2 ? 1 : n[0] >= 2 ? 0 : -1;
}

void Checker::ruleGate(const Clause& c) {
  bool bad;
  auto m = falsify(c, bad);
  if (bad) return;
  for (Lit l : c) {
    auto g = gates_.find(std::abs(l) - 1);
    if (g == gates_.end()) continue;
    int v = gate3(g->second, m), self = value3(std::abs(l), m);
    if (v >= 0 && self >= 0 && v != self) return;
  }
  throw Reject("clause does not follow from a gate");
}

void Checker::ruleRup(const Clause& c, const std::vector<long>& hints) {
  bool bad;
  auto m = falsify(c, bad);
  if (bad) return;
  for (long h : hints) {
    auto it = clauses_.find(h);
    if (it == clauses_.end()) throw Reject("hint refers to an unknown step");
    Lit unit = 0;
    int open = 0;
    bool sat = false;
    for (Lit l : it->second) {
      int v = value3(l, m);
      if (v == 1) { sat = true; break; }
      if (v == -1 && l != unit) { open++; unit = l; }
    }
    if (sat) continue;
    if (open == 0) return;
    if (open == 1) m[std::abs(unit) - 1] = unit > 0;
    else throw Reject("hint clause is not unit");
  }
  throw Reject("resolution chain does not close");
}

void Checker::axiomClause(const Clause& c, Term f) {
  std::set<Lit> want, got(c.begin(), c.end());
  if (T.op(f) == Op::Or) for (Term a : Terms(T[f].args)) want.insert(litOf(a));
  else want.insert(litOf(f));
  if (want != got) throw Reject("clause differs from its axiom");
}

// Equality arguments are ordered so that schemas match either orientation.
Term Checker::norm(Term t) {
  auto it = norm_.find(t);
  if (it != norm_.end()) return it->second;
  Terms a = T[t].args;
  for (Term& x : a) x = norm(x);
  if (T.op(t) == Op::Eq && a[0] > a[1]) std::swap(a[0], a[1]);
  Term r = T.rebuild(t, a);
  norm_[t] = r;
  return r;
}

void Checker::ruleAxiom(const std::string& rule, Term f, const Terms& p) {
  auto expect = [&](std::initializer_list<Term> alts) {
    for (Term a : alts) if (norm(a) == norm(f)) return;
    throw Reject("axiom does not match schema " + rule + ": " + T.str(f));
  };
  auto need = [&](size_t n) { if (p.size() < n) throw Reject("missing parameter for " + rule); };
  auto N = [&](Term t) { return T.mkNot(t); };
  auto Or = [&](Terms a) { return T.mkOr(std::move(a)); };
  need(1);
  Term t = p[0];
  auto A = [&](int i) { if (size_t(i) >= T[t].args.size()) throw Reject("bad parameter for " + rule); return T.arg(t, i); };
  if (rule == "ite") {
    if (T.op(t) != Op::Ite) throw Reject("ite expected");
    expect({Or({N(A(0)), T.mkEq(t, A(1))}), Or({A(0), T.mkEq(t, A(2))})});
  } else if (rule == "row1") {
    if (T.op(t) != Op::Store) throw Reject("store expected");
    expect({T.mkEq(T.select(t, A(1)), A(2))});
  } else if (rule == "row2") {
    need(2);
    if (T.op(t) != Op::Store || T.sort(p[1]) != T.sort(A(1))) throw Reject("store expected");
    expect({Or({T.mkEq(A(1), p[1]), T.mkEq(T.select(t, p[1]), T.select(A(0), p[1]))})});
  } else if (rule == "const-array") {
    need(2);
    if (T.op(t) != Op::ConstArr || T.sort(p[1]) != T.sortData(T.sort(t)).a) throw Reject("constant array expected");
    expect({T.mkEq(T.select(t, p[1]), A(0))});
  } else if (rule == "array-ext") {
    need(2);
    if (T.kind(t) != SK::Array || T.sort(p[1]) != T.sort(t)) throw Reject("arrays expected");
    Term k = T.mk(Op::ArrDiff, T.sortData(T.sort(t)).a, {t, p[1]});
    expect({Or({T.mkEq(t, p[1]), N(T.mkEq(T.select(t, k), T.select(p[1], k)))})});
  } else if (rule.compare(0, 3, "dt-") == 0) {
    if (T.kind(t) != SK::Data) throw Reject("datatype term expected");
    const Datatype D = T.dt(T.sort(t));
    Terms ok, tests;
    for (int x : D.testers) tests.push_back(T.app(x, {t}));
    size_t own = T.op(t) == Op::Ctor ? size_t(T.func(T[t].p0).index) : D.ctors.size();
    if (rule == "dt-exh") ok.push_back(Or(tests));
    for (size_t i = 0; i < tests.size(); i++) {
      if (rule == "dt-excl") for (size_t j = 0; j < tests.size(); j++) if (i != j) ok.push_back(Or({N(tests[i]), N(tests[j])}));
      if (rule == "dt-is" && own < D.ctors.size()) ok.push_back(i == own ? tests[i] : N(tests[i]));
      if (rule == "dt-eta") {
        Terms a;
        for (int s : D.sels[i]) a.push_back(T.app(s, {t}));
        ok.push_back(Or({N(tests[i]), T.mkEq(t, T.app(D.ctors[i], a))}));
      }
    }
    if (rule == "dt-sel" && own < D.ctors.size())
      for (size_t i = 0; i < D.sels[own].size(); i++) ok.push_back(T.mkEq(T.app(D.sels[own][i], {t}), A(int(i))));
    for (Term o : ok) if (norm(o) == norm(f)) return;
    throw Reject("axiom does not match schema " + rule);
  } else if (rule == "div") {
    Op o = T.op(t);
    if (o != Op::IDiv && o != Op::Mod && o != Op::RDiv && o != Op::ToInt) throw Reject("division expected");
    Term x = A(0);
    if (o == Op::ToInt) {
      Term r = T.mk(Op::ToReal, T.realS, {t});
      expect({T.mkAnd({T.mkLe(r, x), T.mkLt(x, T.mkAdd(r, T.num(Rat(1), T.realS)))})});
      return;
    }
    Term y = A(1), z = T.num(Rat(), T.sort(y));
    const char* nm = o == Op::IDiv ? "@div0" : o == Op::Mod ? "@mod0" : "@rdiv0";
    Term zero = T.app(T.internalFunc(nm, {T.sort(x)}, T.sort(x)), {x});
    Term def;
    bool cst = T.op(y) == Op::Num && !T[y].num.isZero();
    if (o == Op::RDiv) def = T.mkEq(x, T.mk(Op::Mul, T.realS, {y, t}));
    else if (o == Op::Mod) def = T.mkEq(t, T.mkSub(x, T.mk(Op::Mul, T.intS, {y, T.mk(Op::IDiv, T.intS, {x, y})})));
    else {
      Term yq = T.mk(Op::Mul, T.intS, {y, t});
      Term ab = T.op(y) == Op::Num ? T.intT(T[y].num.num().abs()) : T.mkIte(T.mkLt(y, z), T.mkNeg(y), y);
      def = T.mkAnd({T.mkLe(yq, x), T.mkLt(x, T.mkAdd(yq, ab))});
    }
    if (cst) expect({def, Or({T.mkEq(y, z), def})});
    else expect({Or({T.mkEq(y, z), def}), Or({N(T.mkEq(y, z)), T.mkEq(t, zero)})});
  } else if (rule == "inst" || rule == "skolem") {
    if (T.op(t) != Op::Forall || p.size() != T[t].args.size()) throw Reject("malformed quantifier step");
    std::unordered_map<Term, Term> m, c;
    for (size_t i = 0; i + 1 < p.size(); i++) {
      if (T.sort(p[i + 1]) != T.sort(A(int(i)))) throw Reject("instance has the wrong sort");
      m[A(int(i))] = p[i + 1];
    }
    Term body = canon(T.subst(T[t].args.back(), m, c));
    if (rule == "inst") { expect({Or({N(t), body})}); return; }
    // A witness must not occur in its own formula or in that of an earlier step, so definitions are acyclic.
    std::function<void(Term)> scan = [&](Term x) { if (skolemScope_.insert(x).second) for (Term a : T[x].args) scan(a); };
    scan(t);
    for (size_t i = 1; i < p.size(); i++) {
      if (!skolems_.count(p[i]) || skolemScope_.count(p[i])) throw Reject("witness is not a fresh constant");
      if (!usedSkolems_.insert(p[i]).second) throw Reject("witness used twice");
    }
    expect({Or({t, N(body)})});
  } else if (rule == "nl-zero") {
    need(2);
    if (T.op(t) != Op::Mul) throw Reject("product expected");
    Terms fs = T[t].args, ws = T.op(p[1]) == Op::Mul ? T[p[1]].args : Terms{p[1]};
    for (Term w : ws) {
      auto it = std::find(fs.begin(), fs.end(), w);
      if (it == fs.end()) throw Reject("not a factor");
      fs.erase(it);
    }
    Term z = T.num(Rat(), T.sort(t));
    expect({Or({N(T.mkEq(p[1], z)), T.mkEq(t, z)})});
  } else if (rule == "nl-fix") {
    need(3);
    Poly d = mulPoly(polyOf(T, p[1]), polyOf(T, p[2]));
    addScaled(d, polyOf(T, t), -1);
    if (!d.empty()) throw Reject("not a factorisation");
    if (T.op(f) != Op::Or || T.op(T.arg(f, 0)) != Op::Not) throw Reject("malformed lemma");
    Term n = T.arg(T.arg(T.arg(f, 0), 0), 1);
    if (T.op(n) != Op::Num) throw Reject("value expected");
    expect({Or({N(T.mkEq(p[1], n)), T.mkEq(t, T.mk(Op::Mul, T.sort(t), {n, p[2]}))})});
  } else throw Reject("unknown rule " + rule);
}

}  // namespace entailer::check

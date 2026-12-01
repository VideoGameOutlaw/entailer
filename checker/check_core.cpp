// Proof reading, literal lookup, quantifier canonicalisation and the evaluated rules.
#include "check.hpp"

#include <cstdlib>
#include <functional>
#include <sstream>

namespace entailer::check {

int Checker::levelOf(Term t) {
  auto it = level_.find(t);
  if (it != level_.end()) return it->second;
  int m = 0;
  for (Term a : Terms(T[t].args)) m = std::max(m, levelOf(a));
  if (T.op(t) == Op::Forall) m++;
  return level_[t] = m;
}

// Alpha-equivalent quantified terms become identical: bound variables are named by binder height.
Term Checker::canon(Term t) {
  auto it = canon_.find(t);
  if (it != canon_.end()) return it->second;
  Terms a = T[t].args;
  Term r;
  if (T.op(t) == Op::Forall) {
    int lv = levelOf(t);
    std::unordered_map<Term, Term> m, c;
    std::map<Sort, size_t> used;
    Terms vars;
    for (size_t i = 0; i + 1 < a.size(); i++) {
      Sort s = T.sort(a[i]);
      auto& pool = canonVars_[{lv, s}];
      size_t k = used[s]++;
      while (pool.size() <= k) pool.push_back(T.newBVar("v", s));
      m[a[i]] = pool[k];
      vars.push_back(pool[k]);
    }
    r = T.mkForall(vars, T.subst(canon(a.back()), m, c));
  } else {
    for (Term& x : a) x = canon(x);
    r = T.op(t) == Op::Not ? T.mkNot(a[0]) : T.rebuild(t, a);
  }
  canon_[t] = r;
  canon_[r] = r;
  return r;
}

Lit Checker::litOf(Term t) {
  Lit l = tryLit(t);
  if (!l) throw Reject("no literal for term " + T.str(t));
  return l;
}

Lit Checker::tryLit(Term t) {
  if (T.op(t) == Op::Not) return -tryLit(T.arg(t, 0));
  if (t == T.t_) return 1;
  if (t == T.f_) return -1;
  auto a = atomLit_.find(t);
  if (a != atomLit_.end()) return a->second;
  auto b = blast_.find(t);
  if (b != blast_.end() && b->second.size() == 1 && T.sort(t) == T.boolS) return b->second[0];
  if (T.op(t) == Op::BvBit) {
    auto c = blast_.find(T.arg(t, 0));
    if (c != blast_.end()) return c->second[size_t(T[t].p0)];
  }
  return 0;
}

static unsigned rnd(unsigned& s) {
  s ^= s << 13;
  s ^= s >> 17;
  s ^= s << 5;
  return s;
}

Term Checker::randomValue(Sort s, unsigned& seed) {
  SortData d = T.sortData(s);
  auto bits = [&](int w) {
    BigInt v;
    unsigned mode = rnd(seed) % 6;
    for (int i = 0; i < w; i++) {
      unsigned b = mode == 0 ? 0 : mode == 1 ? 1 : mode == 2 ? rnd(seed) % 8 == 0 : mode == 3 ? rnd(seed) % 8 != 0 : rnd(seed) & 1;
      v = v + v + BigInt(int(b));
    }
    return v;
  };
  switch (d.kind) {
    case SK::Bool: return T.boolT(rnd(seed) & 1);
    case SK::Int: return T.intT(rnd(seed) % 5 ? int(rnd(seed) % 14) - 3 : int(rnd(seed) % 300000) - 1000);
    case SK::Real: return T.num(Rat(BigInt(int(rnd(seed) % 41) - 20), BigInt(1 + int(rnd(seed) % 4))), s);
    case SK::BV: return T.bvT(bits(d.a), d.a);
    case SK::FP: {
      if (rnd(seed) % 3 == 0) return T.fpBitsT(bits(d.a + d.b), s);
      BigInt e = BigInt::pow2(unsigned(d.a - 1)) - BigInt(1) + BigInt(int(rnd(seed) % 7) - 3);
      BigInt man = bits(d.b - 1);
      return T.fpBitsT((BigInt(int(rnd(seed) & 1)) * BigInt::pow2(unsigned(d.a)) + BigInt::floorMod(e, BigInt::pow2(unsigned(d.a)))) * BigInt::pow2(unsigned(d.b - 1)) + man, s);
    }
    case SK::RM: return T.mk(Op::RmConst, T.rmS, {}, int(rnd(seed) % 5));
    case SK::String: {
      std::vector<uint32_t> v;
      static const uint32_t al[] = {'a', 'b', 'c', '0', '7', 0x2FFFF, 0};
      for (unsigned n = rnd(seed) % 7; n-- > 0;) v.push_back(al[rnd(seed) % 7]);
      return T.strT(v);
    }
    default: return T.defaultValue(s);
  }
}

void Checker::collectLeaves(Term t, std::set<Term>& out, std::set<Term>& seen) {
  if (!seen.insert(t).second) return;
  Op o = T.op(t);
  if (o == Op::App || o == Op::Select || o == Op::Sel || o == Op::Test || o == Op::ArrDiff || o == Op::Forall || o == Op::BVar ||
      (T.kind(t) == SK::Data) || (T.kind(t) == SK::Array) || T.kind(t) == SK::Uninterp) {
    out.insert(t);
    return;
  }
  // Equalities over sorts without an evaluator-independent value are opaque too.
  if (o == Op::Eq && (T.kind(T.arg(t, 0)) == SK::Uninterp || T.kind(T.arg(t, 0)) == SK::Data || T.kind(T.arg(t, 0)) == SK::Array)) {
    out.insert(t);
    return;
  }
  for (Term a : Terms(T[t].args)) collectLeaves(a, out, seen);
}

void Checker::sample(Term f) {
  sampled++;
  std::set<Term> leaves, seen;
  collectLeaves(f, leaves, seen);
  unsigned seed = 2463534242u + unsigned(f) * 7919u;
  for (int i = 0; i < 120; i++) {
    Model m;
    for (Term l : leaves) m.leaf[l] = randomValue(T.sort(l), seed);
    Evaluator e(T, m);
    if (e.eval(f) != T.t_) throw Reject("evaluated lemma fails: " + T.str(f));
  }
}

// Evaluates the gate network on concrete inputs and compares every blasted term with the evaluator.
void Checker::simulate() {
  if (blast_.empty()) return;
  std::set<Term> leaves, seen;
  for (auto& [t, b] : blast_) collectLeaves(t, leaves, seen);
  for (auto& [v, g] : gates_)
    for (Lit l : g.in) {
      auto a = atom_.find(std::abs(l) - 1);
      if (a != atom_.end()) collectLeaves(a->second, leaves, seen);
    }
  for (auto& [t, b] : blast_)
    for (Lit l : b) {
      auto a = atom_.find(std::abs(l) - 1);
      if (a != atom_.end()) collectLeaves(a->second, leaves, seen);
    }
  // Enumerate all inputs when they are few, otherwise sample.
  int64_t total = 1;
  std::vector<std::pair<Term, Terms>> doms;
  for (Term l : leaves) {
    int64_t c = cardinality(T, T.sort(l), 4096);
    if (!c) { total = 0; break; }
    total *= c;
    if (total > 4096) { total = 0; break; }
    doms.push_back({l, allValues(T, T.sort(l))});
  }
  int64_t rounds = total ? total : gates_.size() > 60000 ? 12 : gates_.size() > 8000 ? 48 : 160;
  unsigned seed = 88172645u;
  for (int64_t r = 0; r < rounds; r++) {
    Model m;
    if (total) {
      int64_t k = r;
      for (auto& [l, d] : doms) { m.leaf[l] = d[size_t(k % int64_t(d.size()))]; k /= int64_t(d.size()); }
    } else
      for (Term l : leaves) m.leaf[l] = randomValue(T.sort(l), seed);
    Evaluator e(T, m);
    e.stepLimit = 1L << 40;
    std::map<int, bool> val;
    val[0] = true;
    auto lit = [&](Lit l) {
      int v = std::abs(l) - 1;
      auto it = val.find(v);
      if (it == val.end()) {
        auto a = atom_.find(v);
        if (a == atom_.end()) throw Reject("undefined variable in a circuit");
        it = val.emplace(v, e.eval(a->second) == T.t_).first;
      }
      return it->second == (l > 0);
    };
    for (auto& [v, g] : gates_) {  // ascending order; inputs precede outputs
      for (Lit l : g.in) (void)lit(l);
      val[v] = gate3(g, val) == 1;
    }
    for (auto& [t, b] : blast_) {
      Term x = e.eval(t);
      if (T.sort(t) == T.boolS) {
        if (lit(b[0]) != (x == T.t_)) throw Reject("circuit disagrees with the evaluator on " + T.str(t));
      } else
        for (size_t i = 0; i < b.size(); i++)
          if (lit(b[i]) != T[x].num.num().bit(unsigned(i))) throw Reject("circuit disagrees with the evaluator on " + T.str(t));
      blastChecks++;
    }
  }
}

void Checker::run(const std::vector<std::string>& lines) {
  E.allowInternal = true;
  std::map<long, Term> ref;
  std::set<Term> inputSubs;
  std::function<void(Term)> scan = [&](Term x) { if (inputSubs.insert(x).second) for (Term a : T[x].args) scan(a); };
  for (Term f : inputs_) scan(f);
  long concluded = -1;
  bool simulated = false;
  for (const std::string& line : lines) {
    std::istringstream in(line);
    std::string k;
    in >> k;
    auto number = [&](const std::string& s) -> long {
      if (s.empty() || s.size() > 12) throw Reject("malformed number in proof");
      for (size_t i = 0; i < s.size(); i++) if (!isdigit(static_cast<unsigned char>(s[i])) && !(i == 0 && s[i] == '-' && s.size() > 1)) throw Reject("malformed number in proof");
      return std::stol(s);
    };
    auto word = [&] { std::string s; if (!(in >> s)) throw Reject("truncated line: " + line); return s; };
    auto term = [&](long id) { auto it = ref.find(id); if (it == ref.end()) throw Reject("unknown term reference"); return it->second; };
    auto knownLit = [&](long l) -> Lit {
      int v = int(std::abs(l)) - 1;
      if (l == 0 || (!atom_.count(v) && !gates_.count(v))) throw Reject("literal of an undeclared variable");
      // Atoms that differ only in the names of bound variables are one atom here.
      auto same = alias_.find(v);
      if (same != alias_.end()) return l < 0 ? -same->second : same->second;
      return int(l);
    };
    if (k == "p" || k.empty()) continue;
    if (k == "s") {
      std::string n = word(), rest;
      std::getline(in, rest);
      if (n[0] != '@') throw Reject("witness name must start with @");
      Reader rd(rest), rn(n);
      SExpr s, ne;
      if (!rd.next(s) || !rn.next(ne)) throw Reject("malformed witness");
      Func f;
      f.name = n;
      f.res = E.sort(s);
      f.internal = true;
      Term c = T.app(T.internalFunc(n, {}, f.res), {});
      E.setRef(n, c);
      if (inputSubs.count(c)) throw Reject("witness occurs in the input");
      skolems_.insert(c);
    } else if (k == "d") {
      long id = number(word());
      std::string rest;
      std::getline(in, rest);
      Reader rd(rest);
      SExpr e;
      if (!rd.next(e)) throw Reject("missing term");
      Term t = canon(E.term(e));
      ref[id] = t;
      E.setRef("?" + std::to_string(id), t);
    } else if (k == "a") {
      int v = int(number(word()));
      Term t = term(number(word()));
      if (v < 0 || T.sort(t) != T.boolS) throw Reject("atom must be Boolean");
      if (atom_.count(v) || gates_.count(v)) throw Reject("variable defined twice");
      if (v == 0 && t != T.t_) throw Reject("variable 0 must be true");
      atom_[v] = t;
      auto first = atomLit_.emplace(t, v + 1);
      if (!first.second) alias_[v] = first.first->second;
    } else if (k == "g") {
      int v = int(number(word()));
      std::string kind = word();
      static const char* names[] = {"and", "xor", "ite", "maj"};
      Gate g;
      g.kind = -1;
      for (int i = 0; i < 4; i++) if (kind == names[i]) g.kind = i;
      std::string s;
      while (in >> s) {
        Lit l = knownLit(number(s));
        if (std::abs(l) - 1 >= v) throw Reject("gate inputs must precede the gate");
        g.in.push_back(l);
      }
      if (g.kind < 0 || g.in.size() != (g.kind < 2 ? 2u : 3u)) throw Reject("malformed gate");
      if (v == 0 || atom_.count(v) || gates_.count(v)) throw Reject("variable defined twice");
      gates_[v] = g;
    } else if (k == "b") {
      Term t = term(number(word()));
      std::vector<Lit> b;
      std::string s;
      while (in >> s) b.push_back(knownLit(number(s)));
      size_t want = T.sort(t) == T.boolS ? 1 : T.kind(t) == SK::BV ? size_t(T.width(t)) : 0;
      if (b.size() != want || want == 0) throw Reject("malformed circuit line");
      if (!blast_.emplace(t, b).second) throw Reject("term blasted twice");
    } else if (k == "c") {
      if (!simulated) { simulate(); simulated = true; }
      long id = number(word());
      std::string rule = word();
      Clause c;
      for (;;) {
        long l = number(word());
        if (l == 0) break;
        c.push_back(knownLit(l));
      }
      steps++;
      byRule[rule]++;
      std::vector<std::string> args;
      std::string s;
      while (in >> s) args.push_back(s);
      Terms ts;
      std::vector<Rat> coefs;
      std::vector<long> hints;
      for (auto& a : args) {
        if (a[0] == '?') ts.push_back(term(number(a.substr(1))));
        else if (rule == "rup") hints.push_back(number(a));
        else {
          size_t q = a.find('/');
          for (char ch : a) if (!isdigit(static_cast<unsigned char>(ch)) && ch != '/' && ch != '-') throw Reject("malformed coefficient");
          BigInt n = BigInt::parse(a.substr(0, q)), d = q == std::string::npos ? BigInt(1) : BigInt::parse(a.substr(q + 1));
          if (d.isZero()) throw Reject("zero denominator");
          coefs.push_back(Rat(n, d));
        }
      }
      auto needTerm = [&] { if (ts.empty()) throw Reject("missing term argument"); return ts[0]; };
      if (rule == "true") { if (c != Clause{1} || atom_.at(0) != T.t_) throw Reject("malformed truth step"); }
      else if (rule == "input") {
        Term f = needTerm();
        if (!inputs_.count(f)) throw Reject("not an assertion of this check: " + T.str(f));
        if (c != Clause{litOf(f)}) throw Reject("input clause mismatch");
      } else if (rule == "cnf") ruleCnf(c, needTerm());
      else if (rule == "gate") ruleGate(c);
      else if (rule == "blast") {
        Term t = needTerm();
        auto a = atomLit_.find(t);
        auto b = blast_.find(t);
        if (a == atomLit_.end() || b == blast_.end()) throw Reject("missing circuit");
        Lit x = a->second, y = b->second[0];
        std::set<Lit> got(c.begin(), c.end());
        if (got != std::set<Lit>{-x, y} && got != std::set<Lit>{x, -y}) throw Reject("clause does not link atom and circuit");
      } else if (rule == "rup") ruleRup(c, hints);
      else if (rule == "la") ruleLa(c, coefs, false);
      else if (rule == "cg") ruleLa(c, coefs, true);
      else if (rule == "euf") ruleEuf(c);
      else if (rule == "dt-cycle") ruleCycle(c, ts);
      else if (rule == "trich") {
        Term e = needTerm();
        Term x = T.arg(e, 0), y = T.arg(e, 1);
        if (T.op(e) != Op::Eq || (T.kind(x) != SK::Int && T.kind(x) != SK::Real)) throw Reject("arithmetic equality expected");
        std::set<Lit> got(c.begin(), c.end()), want{litOf(e), -litOf(T.mkLe(x, y)), -litOf(T.mkLe(y, x))};
        if (got != want) throw Reject("trichotomy clause mismatch");
      } else {
        Term f = needTerm();
        axiomClause(c, f);
        Terms params(ts.begin() + 1, ts.end());
        if (rule == "sampled" || rule == "fp-leaf" || rule == "nat2bv" || rule == "bv2nat") sample(f);
        else if (rule == "nl-prod") ruleProduct(f);
        else ruleAxiom(rule, f, params);
      }
      if (!clauses_.emplace(id, c).second) throw Reject("step number used twice");
    } else if (k == "q") {
      concluded = number(word());
      auto it = clauses_.find(concluded);
      if (it == clauses_.end() || !it->second.empty()) throw Reject("conclusion is not the empty clause");
    } else throw Reject("unknown line kind " + k);
  }
  if (concluded < 0) throw Reject("proof has no conclusion");
}

}  // namespace entailer::check

// Constrained Horn clauses: bounded unfolding for counterexamples, Houdini over template
// candidates and k-induction for safety. Every inductive claim is discharged by the SMT engine.
#include <algorithm>
#include <chrono>
#include <functional>
#include <ostream>
#include <set>

#include "commands.hpp"

namespace entailer {

namespace {

struct Clause {
  Terms vars;
  Terms preds;       // body predicate applications
  Term constraint;
  Term head = -1;    // predicate application or -1 for a query
};

class Horn {
  TermTable& T;
  std::vector<Clause> cl_;
  std::set<int> preds_;
  std::map<int, Terms> formal_;                 // canonical parameters
  std::map<int, Terms> cand_;                   // candidate conjuncts over the parameters
  std::chrono::steady_clock::time_point end_;
  Options opt_;
  bool freeSymbols_ = false;

 public:
  std::string error;
  Horn(TermTable& t, long ms) : T(t), end_(std::chrono::steady_clock::now() + std::chrono::milliseconds(ms)) { opt_.timeoutMs = std::max(1000L, ms / 10); }
  bool late() const { return std::chrono::steady_clock::now() > end_; }
  bool isPred(Term t) const { return T.op(t) == Op::App && T.sort(t) == T.boolS; }
  Term fresh(Sort s, const char* n) {
    Func f;
    f.name = std::string("@") + n + std::to_string(T.funcCount());
    f.res = s;
    f.internal = true;
    return T.app(T.newFunc(f), {});
  }
  bool hasPred(Term t) {
    if (isPred(t)) return true;
    for (Term a : Terms(T[t].args)) if (hasPred(a)) return true;
    return false;
  }
  // Free constants, uninterpreted functions and partial operators have no fixed meaning. A derivation found under
  // one interpretation does not refute the clauses then, while an invariant holds under all of them.
  bool usesFreeSymbols(Term t, std::set<Term>& seen) const {
    if (!seen.insert(t).second) return false;
    Op o = T.op(t);
    if (o == Op::App || o == Op::Sel) return true;
    if ((o == Op::IDiv || o == Op::Mod || o == Op::RDiv) && (T.op(T.arg(t, 1)) != Op::Num || T[T.arg(t, 1)].num.isZero())) return true;
    for (Term a : T[t].args) if (usesFreeSymbols(a, seen)) return true;
    return false;
  }
  bool parse(Term f) {
    Clause c;
    while (T.op(f) == Op::Forall) {
      Terms a = T[f].args;
      c.vars.insert(c.vars.end(), a.begin(), a.end() - 1);
      f = a.back();
    }
    std::vector<Term> lits, cons;
    std::function<void(Term)> split = [&](Term t) {
      if (T.op(t) == Op::Or) for (Term a : Terms(T[t].args)) split(a);
      else if (T.op(t) == Op::Not && T.op(T.arg(t, 0)) == Op::And)
        for (Term a : Terms(T[T.arg(t, 0)].args)) split(T.mkNot(a));
      else lits.push_back(t);
    };
    split(f);
    for (Term l : lits) {
      if (isPred(l)) {
        if (c.head >= 0) return false;
        c.head = l;
      } else if (T.op(l) == Op::Not && isPred(T.arg(l, 0))) c.preds.push_back(T.arg(l, 0));
      else {
        if (hasPred(l)) return false;
        cons.push_back(T.mkNot(l));
      }
    }
    c.constraint = T.mkAnd(cons);
    std::set<Term> seen;
    auto scanFree = [&](Term t) { freeSymbols_ = usesFreeSymbols(t, seen) || freeSymbols_; };
    scanFree(c.constraint);
    for (Term p : c.preds) for (Term a : T[p].args) scanFree(a);
    if (c.head >= 0) for (Term a : T[c.head].args) scanFree(a);
    for (Term p : c.preds) preds_.insert(T[p].p0);
    if (c.head >= 0) preds_.insert(T[c.head].p0);
    cl_.push_back(c);
    return true;
  }
  void setup() {
    for (int p : preds_) {
      Terms f;
      for (Sort s : std::vector<Sort>(T.func(p).args)) f.push_back(fresh(s, "v"));
      formal_[p] = f;
    }
  }
  Result solveF(const Terms& fs) {
    Smt s(T, opt_);
    Rewriter R(T);
    for (Term f : fs) s.assertTerm(R.simplify(f), false);
    Result r = s.check({});
    if (r == Result::Sat) lastModel = s.model();
    return r;
  }
  Model lastModel;
  // Clause with its variables renamed to fresh constants.
  Clause rename(const Clause& c) {
    std::unordered_map<Term, Term> m, k;
    Clause r;
    for (Term v : c.vars) m[v] = fresh(T.sort(v), "x");
    auto S = [&](Term t) { return T.subst(t, m, k); };
    r.constraint = S(c.constraint);
    for (Term p : c.preds) r.preds.push_back(S(p));
    if (c.head >= 0) r.head = S(c.head);
    return r;
  }
  // Formula stating that pred(args) is derivable within `depth` steps.
  Term unfold(Term app, int depth, long& budget) {
    if (depth == 0 || budget < 0) return T.f_;
    Terms alts;
    for (const Clause& c : cl_) {
      if (c.head < 0 || T[c.head].p0 != T[app].p0) continue;
      budget -= 1;
      Clause r = rename(c);
      Terms parts{r.constraint};
      for (size_t i = 0; i < T[app].args.size(); i++) parts.push_back(T.mkEq(T.arg(app, int(i)), T.arg(r.head, int(i))));
      for (Term p : r.preds) parts.push_back(unfold(p, depth - 1, budget));
      alts.push_back(T.mkAnd(parts));
    }
    return T.mkOr(alts);
  }
  Result bmc(int depth, long& budget) {
    bool unk = false;
    for (const Clause& c : cl_) {
      if (c.head >= 0) continue;
      Clause r = rename(c);
      Terms parts{r.constraint};
      for (Term p : r.preds) parts.push_back(unfold(p, depth, budget));
      Result x = solveF(parts);
      if (x == Result::Sat) return Result::Sat;
      if (x == Result::Unknown) unk = true;
    }
    return unk || budget < 0 ? Result::Unknown : Result::Unsat;
  }
  void candidates() {
    std::set<BigInt> consts{BigInt(0), BigInt(1), BigInt(-1)};
    std::set<Term> seen;
    std::function<void(Term)> scan = [&](Term t) {
      if (!seen.insert(t).second) return;
      if (T.op(t) == Op::Num && T[t].num.isInt()) {
        consts.insert(T[t].num.num());
        consts.insert(-T[t].num.num());
        consts.insert(T[t].num.num() + BigInt(1));
        consts.insert(T[t].num.num() - BigInt(1));
      }
      for (Term a : Terms(T[t].args)) scan(a);
    };
    for (auto& c : cl_) {
      scan(c.constraint);
      for (Term p : c.preds) scan(p);
      if (c.head >= 0) scan(c.head);
    }
    while (consts.size() > 14) {  // keep the constants closest to zero
      auto far = consts.begin()->abs() > consts.rbegin()->abs() ? consts.begin() : std::prev(consts.end());
      consts.erase(far);
    }
    for (int p : preds_) {
      Terms& f = formal_[p];
      Terms cs, ar;
      if (f.empty()) cs.push_back(T.f_);
      for (Term v : f) {
        if (T.kind(v) == SK::Bool) { cs.push_back(v); cs.push_back(T.mkNot(v)); }
        if (T.kind(v) == SK::Int || T.kind(v) == SK::Real) ar.push_back(v);
      }
      auto N = [&](const BigInt& b, Term v) { return T.num(Rat(b), T.sort(v)); };
      for (Term v : ar) {
        for (auto& k : consts) { cs.push_back(T.mkLe(N(k, v), v)); cs.push_back(T.mkLe(v, N(k, v))); }
        if (T.sort(v) == T.intS)
          for (int m : {2, 3, 4})
            for (int r = 0; r < m; r++) cs.push_back(T.mkEq(T.mk(Op::Mod, T.intS, {v, T.intT(m)}), T.intT(r)));
      }
      for (size_t i = 0; i < ar.size(); i++)
        for (size_t j = 0; j < ar.size(); j++) {
          if (i == j || T.sort(ar[i]) != T.sort(ar[j])) continue;
          Term d = T.mkSub(ar[i], ar[j]);
          for (int k : {-1, 0, 1}) cs.push_back(T.mkLe(d, T.num(Rat(k), T.sort(d))));
          if (i < j)
            for (auto& k : consts) {
              Term s = T.mkAdd(ar[i], ar[j]);
              cs.push_back(T.mkLe(s, N(k, s)));
              cs.push_back(T.mkLe(N(k, s), s));
            }
          for (int m : {2, 3}) {
            Term e = T.mkSub(ar[i], T.mk(Op::Mul, T.sort(ar[j]), {T.num(Rat(m), T.sort(ar[j])), ar[j]}));
            cs.push_back(T.mkLe(e, T.num(Rat(), T.sort(e))));
            cs.push_back(T.mkLe(T.num(Rat(), T.sort(e)), e));
          }
        }
      for (size_t i = 0; i < ar.size(); i++)
        for (size_t j = i + 1; j < ar.size(); j++)
          for (size_t k = 0; k < ar.size(); k++)
            if (k != i && k != j) {
              Term s = T.mkSub(T.mkAdd(ar[i], ar[j]), ar[k]);
              cs.push_back(T.mkLe(s, T.num(Rat(), T.sort(s))));
              cs.push_back(T.mkLe(T.num(Rat(), T.sort(s)), s));
            }
      if (cs.size() > 600) cs.resize(600);
      cand_[p] = cs;
    }
  }
  Term instance(int p, Term conj, Term app) {
    std::unordered_map<Term, Term> m, k;
    for (size_t i = 0; i < formal_[p].size(); i++) m[formal_[p][i]] = T.arg(app, int(i));
    return T.subst(conj, m, k);
  }
  // Houdini: weakens candidate sets until every rule preserves them.
  bool houdini() {
    for (bool ch = true; ch;) {
      ch = false;
      for (const Clause& c : cl_) {
        if (c.head < 0) continue;
        if (late()) return false;
        Clause r = rename(c);
        Terms base{r.constraint};
        for (Term p : r.preds)
          for (Term k : cand_[T[p].p0]) base.push_back(instance(T[p].p0, k, p));
        int hp = T[r.head].p0;
        for (;;) {
          Terms& hc = cand_[hp];
          if (hc.empty()) break;
          Terms negs;
          for (Term k : hc) negs.push_back(T.mkNot(instance(hp, k, r.head)));
          Terms q = base;
          q.push_back(T.mkOr(negs));
          Result x = solveF(q);
          if (x == Result::Unsat) break;
          if (x == Result::Unknown) return false;
          Evaluator ev(T, lastModel);
          Terms keep;
          for (Term k : hc) if (ev.isTrue(instance(hp, k, r.head))) keep.push_back(k);
          if (keep.size() == hc.size()) return false;
          hc = keep;
          ch = true;
        }
      }
    }
    return true;
  }
  bool queriesHold() {
    for (const Clause& c : cl_) {
      if (c.head >= 0) continue;
      Clause r = rename(c);
      Terms q{r.constraint};
      for (Term p : r.preds) for (Term k : cand_[T[p].p0]) q.push_back(instance(T[p].p0, k, p));
      if (solveF(q) != Result::Unsat) return false;
    }
    return true;
  }
  void printInvariant(std::ostream& o) {
    Rewriter R(T);
    for (int p : preds_) {
      // Drop conjuncts implied by the rest to keep the certificate readable.
      Terms keep = cand_[p];
      for (size_t i = 0; i < keep.size() && !late();) {
        Terms q;
        for (size_t j = 0; j < keep.size(); j++) if (j != i) q.push_back(keep[j]);
        q.push_back(T.mkNot(keep[i]));
        if (solveF(q) == Result::Unsat) keep.erase(keep.begin() + long(i));
        else i++;
      }
      o << "; invariant " << T.func(p).name << "(";
      for (size_t i = 0; i < formal_[p].size(); i++) o << (i ? " " : "") << "x" << i;
      o << ") := ";
      std::unordered_map<Term, Term> m, k;
      for (size_t i = 0; i < formal_[p].size(); i++) {
        Func f;
        f.name = "x" + std::to_string(i);
        f.res = T.sort(formal_[p][i]);
        f.internal = true;
        m[formal_[p][i]] = T.app(T.newFunc(f), {});
      }
      o << T.str(T.subst(T.mkAnd(keep), m, k)) << "\n";
    }
  }
  // k-induction for one linear predicate, strengthened by the Houdini invariant.
  bool kInduction(int k) {
    if (preds_.size() != 1) return false;
    int p = *preds_.begin();
    std::vector<const Clause*> steps;
    for (auto& c : cl_) {
      if (c.preds.size() > 1) return false;
      if (c.head >= 0 && c.preds.size() == 1) steps.push_back(&c);
    }
    // The induction hypothesis needs "query does not fire", a universal over the query's own variables; it is
    // expressible without quantifiers only when those variables are determined by the state.
    // Each query must be a predicate applied to exactly its variables, once each: a repeated argument is an equation.
    for (auto& c : cl_)
      if (c.head < 0 && !c.preds.empty()) {
        Terms args = T[c.preds[0]].args, vars = c.vars;
        std::sort(args.begin(), args.end());
        std::sort(vars.begin(), vars.end());
        if (args != vars || std::adjacent_find(args.begin(), args.end()) != args.end()) return false;
      }
    std::vector<Terms> states;
    Terms q;
    for (int i = 0; i <= k; i++) {
      Terms st;
      for (Sort s : std::vector<Sort>(T.func(p).args)) st.push_back(fresh(s, "k"));
      states.push_back(st);
      for (Term c : cand_[p]) {
        std::unordered_map<Term, Term> m, kk;
        for (size_t j = 0; j < st.size(); j++) m[formal_[p][j]] = st[j];
        q.push_back(T.subst(c, m, kk));
      }
      if (i > 0) {
        Terms alts;
        for (auto* c : steps) {
          Clause r = rename(*c);
          Terms e{r.constraint};
          for (size_t j = 0; j < st.size(); j++) {
            e.push_back(T.mkEq(T.arg(r.preds[0], int(j)), states[size_t(i) - 1][j]));
            e.push_back(T.mkEq(T.arg(r.head, int(j)), st[j]));
          }
          alts.push_back(T.mkAnd(e));
        }
        q.push_back(T.mkOr(alts));
        for (int b = 0; b < i; b++) {
          Terms same;
          for (size_t j = 0; j < st.size(); j++) same.push_back(T.mkEq(states[size_t(b)][j], st[j]));
          q.push_back(T.mkNot(T.mkAnd(same)));
        }
      }
      Terms bad;
      for (auto& c : cl_) {
        if (c.head >= 0 || c.preds.empty()) continue;
        std::unordered_map<Term, Term> m, kk;
        for (size_t j = 0; j < st.size(); j++) m[T.arg(c.preds[0], int(j))] = st[j];
        bad.push_back(T.subst(c.constraint, m, kk));
      }
      Term b = T.mkOr(bad);
      q.push_back(i < k ? T.mkNot(b) : b);
    }
    return solveF(q) == Result::Unsat;
  }
  Result refuted(std::ostream& o, int depth) const {
    if (freeSymbols_) { o << "; a counterexample exists only under some interpretation of the free symbols\n"; return Result::Unknown; }
    o << "; counterexample with derivation depth " << depth << "\n";
    return Result::Unsat;
  }
  Result run(std::ostream& o) {
    setup();
    candidates();
    long budget = 20000;
    for (int d = 1; d <= 3; d++)
      if (bmc(d, budget) == Result::Sat) return refuted(o, d);
    bool ind = houdini();
    if (ind && queriesHold()) { o << "; proved by an inductive invariant\n"; printInvariant(o); return Result::Sat; }
    if (!ind) for (auto& c : cand_) c.second.clear();
    for (int d = 4; d <= 40 && !late() && budget > 0; d++) {
      Result b = bmc(d, budget);
      if (b == Result::Sat) return refuted(o, d);
      if (b == Result::Unsat && d <= 14 && kInduction(d - 2)) {
        o << "; proved by " << d - 2 << "-induction" << (ind ? " with an auxiliary invariant" : "") << "\n";
        return Result::Sat;
      }
    }
    return Result::Unknown;
  }
};

}  // namespace

Result solveHorn(TermTable& T, const Terms& clauses, long timeoutMs, std::ostream& info) {
  Horn h(T, timeoutMs);
  for (Term c : clauses)
    if (!h.parse(c)) { info << "; a clause is outside the Horn fragment\n"; return Result::Unknown; }
  return h.run(info);
}

}  // namespace entailer

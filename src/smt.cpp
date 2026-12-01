// Construction, scopes, internalisation of formulas and the search entry points.
#include "smt.hpp"

#include <functional>

namespace entailer {

const char* resultName(Result r) { return r == Result::Sat ? "sat" : r == Result::Unsat ? "unsat" : "unknown"; }

Smt::Smt(TermTable& t, Options o)
    : T(t), opt_(o), sat_(proof), euf_(t, sat_, proof), lra_(sat_, proof), bb_(t, sat_, proof), fp_(t) {
  proof.on = o.proofs;
  sat_.theory = this;
  sat_.budget = &budget_;
  lra_.budget = &budget_;
  int v = newVar(T.t_);
  trueLit_ = mkLit(v);
  lits_[T.t_] = trueLit_;
  lits_[T.f_] = neg(trueLit_);
  clause({trueLit_}, "true");
  bb_.trueLit = trueLit_;
  bb_.litOf = [this](Term x) { return lit(x); };
  bb_.leafBit = [this](Term x, int i) {
    if (i == 0) leafNodes_.push_back(x);
    return mkLit(newVar(T.mk(Op::BvBit, T.boolS, {x}, i)));
  };
  bb_.expand = [this](Term x) { return fp_.expand(x); };
}

int Smt::newVar(Term atom) {
  int v = sat_.newVar();
  atomOf_.resize(size_t(v) + 1, -1);
  selector_.resize(size_t(v) + 1, 0);
  atomOf_[size_t(v)] = atom;
  return v;
}

void Smt::clause(std::vector<Lit> c, const std::string& rule, Terms terms, std::vector<Rat> coefs) {
  int pid = proof.add(rule, c, std::move(terms), std::move(coefs));
  sat_.addClause(std::move(c), pid);
}

void Smt::axiom(const std::string& rule, Term f, Terms params) {
  lemmas++;
  std::vector<Lit> c;
  if (T.op(f) == Op::Or) {
    for (Term a : Terms(T[f].args)) c.push_back(lit(a));
  } else c.push_back(lit(f));
  params.insert(params.begin(), f);
  clause(c, rule, params);
}

bool Smt::onceAxiom(const std::string& rule, Term f, Terms key) {
  if (!axiomSeen_.insert({rule, key}).second) return false;
  enqueueAxiom(rule, f, key);
  return true;
}

void Smt::drain() {
  if (draining_) return;
  draining_ = true;
  while (!queue_.empty() || !leafNodes_.empty()) {
    if (!leafNodes_.empty()) {
      Term x = leafNodes_.back();
      leafNodes_.pop_back();
      registerNode(x);
      continue;
    }
    auto q = std::move(queue_.back());
    queue_.pop_back();
    axiom(q.first, q.second.first, q.second.second);
  }
  draining_ = false;
}

Lit Smt::lit(Term t) {
  auto it = lits_.find(t);
  if (it != lits_.end()) return it->second;
  if (T.op(t) == Op::Not) return lits_[t] = neg(lit(T.arg(t, 0)));
  Lit l = atomLit(t);
  return lits_[t] = l;
}

Lit Smt::atomLit(Term t) {
  TermData d = T[t];
  switch (d.op) {
    case Op::And: case Op::Or: {
      std::vector<Lit> k;
      for (Term a : d.args) k.push_back(lit(a));
      Lit o = mkLit(newVar(t));
      bool isAnd = d.op == Op::And;
      std::vector<Lit> big{isAnd ? o : neg(o)};
      for (Lit x : k) {
        clause(isAnd ? std::vector<Lit>{neg(o), x} : std::vector<Lit>{o, neg(x)}, "cnf", {t});
        big.push_back(isAnd ? neg(x) : x);
      }
      clause(big, "cnf", {t});
      return o;
    }
    case Op::Xor: {
      Lit a = lit(d.args[0]), b = lit(d.args[1]), o = mkLit(newVar(t));
      clause({neg(o), a, b}, "cnf", {t});
      clause({neg(o), neg(a), neg(b)}, "cnf", {t});
      clause({o, neg(a), b}, "cnf", {t});
      clause({o, a, neg(b)}, "cnf", {t});
      return o;
    }
    case Op::Ite: {
      Lit c = lit(d.args[0]), a = lit(d.args[1]), b = lit(d.args[2]), o = mkLit(newVar(t));
      clause({neg(o), neg(c), a}, "cnf", {t});
      clause({neg(o), c, b}, "cnf", {t});
      clause({o, neg(c), neg(a)}, "cnf", {t});
      clause({o, c, neg(b)}, "cnf", {t});
      return o;
    }
    case Op::Eq: {
      if (d.args[0] == d.args[1]) { Lit o = mkLit(newVar(t)); clause({o}, "euf"); return o; }
      switch (T.kind(d.args[0])) {
        case SK::Bool: {
          Lit a = lit(d.args[0]), b = lit(d.args[1]), o = mkLit(newVar(t));
          clause({neg(o), neg(a), b}, "cnf", {t});
          clause({neg(o), a, neg(b)}, "cnf", {t});
          clause({o, a, b}, "cnf", {t});
          clause({o, neg(a), neg(b)}, "cnf", {t});
          return o;
        }
        case SK::Int: case SK::Real: {
          Lit o = mkLit(newVar(t));
          lits_[t] = o;
          arithEq(t, o);
          eqAtoms_.push_back(t);
          if (eufUsed_) registerEq(t);
          return o;
        }
        case SK::BV: case SK::FP: case SK::RM: {
          Term e = T.kind(d.args[0]) == SK::BV ? -1 : fp_.expand(t);
          Lit g;
          if (e < 0) g = bb_.pred(t);
          else { g = lit(e); if (proof.on) proof.blasts.push_back({t, {g}}); }
          Lit o = mkLit(newVar(t));
          clause({neg(o), g}, "blast", {t});
          clause({o, neg(g)}, "blast", {t});
          lits_[t] = o;
          eqAtoms_.push_back(t);
          if (eufUsed_) registerEq(t);
          return o;
        }
        case SK::String: { Lit o = mkLit(newVar(t)); collectStrings(t); return o; }
        default: {
          enableEuf();
          Lit o = mkLit(newVar(t));
          lits_[t] = o;
          registerEq(t);
          // Guess that a list-like value is its shallowest constructor.
          for (Term x : {d.args[0], d.args[1]})
            if (T.op(x) == Op::Ctor && T[x].args.empty() && T.dt(T.sort(x)).baseOrder[0] == T[x].p0) sat_.setPhase(var(o), true);
          return o;
        }
      }
    }
    case Op::Le: case Op::Lt: return arithAtom(t);
    case Op::BvUlt: case Op::BvUle: case Op::BvSlt: case Op::BvSle: return bb_.pred(t);
    case Op::BvBit: return bb_.bits(d.args[0])[size_t(d.p0)];
    case Op::FpLt: case Op::FpLeq: case Op::FpEq: case Op::FpIs: {
      Lit g = lit(fp_.expand(t));
      if (proof.on) proof.blasts.push_back({t, {g}});
      return g;
    }
    case Op::App: case Op::Select: case Op::Sel: case Op::Test: {
      Lit o = mkLit(newVar(t));
      lits_[t] = o;
      if (!d.args.empty()) {
        enableEuf();
        registerNode(t);
        euf_.addPred(t, o);
      } else if (nodeSeen_.count(t)) euf_.addPred(t, o);
      return o;
    }
    case Op::Forall: {
      Lit o = mkLit(newVar(t));
      foralls_.push_back(t);
      // A false universal has a counterexample: a fresh witness per bound variable.
      std::unordered_map<Term, Term> m, c;
      Terms w;
      for (size_t i = 0; i + 1 < d.args.size(); i++) {
        Func f;
        f.name = "@sk" + std::to_string(T.funcCount());
        f.res = T.sort(d.args[i]);
        f.internal = true;
        Term s = T.app(T.newFunc(f), {});
        m[d.args[i]] = s;
        w.push_back(s);
      }
      Term inst = T.subst(d.args.back(), m, c);
      w.insert(w.begin(), t);
      skolemInst_[t] = inst;
      enqueueAxiom("skolem", T.mkOr({t, T.mkNot(inst)}), w);
      return o;
    }
    case Op::BVar: throw Error("free bound variable");
    default: {
      Lit o = mkLit(newVar(t));
      collectStrings(t);
      return o;
    }
  }
}

// ---- Equality with uninterpreted structure ----

void Smt::enableEuf() {
  if (eufUsed_) return;
  eufUsed_ = true;
  for (Term e : Terms(eqAtoms_)) registerEq(e);
}

void Smt::registerEq(Term eq) {
  registerNode(T.arg(eq, 0));
  registerNode(T.arg(eq, 1));
  euf_.addEqAtom(eq, lits_.at(eq));
}

// Adds a term and its arguments to the congruence closure and to the per-theory lists.
void Smt::registerNode(Term t) {
  if (nodeSeen_.count(t)) return;
  nodeSeen_[t] = 1;
  TermData d = T[t];
  bool fn = d.op == Op::App || d.op == Op::Ctor || d.op == Op::Sel || d.op == Op::Test || d.op == Op::Select ||
            d.op == Op::Store || d.op == Op::ConstArr || d.op == Op::ArrDiff || d.op == Op::FpBits;
  if (fn)
    for (Term a : d.args) registerNode(a);
  euf_.node(t);
  SK k = T.kind(t);
  if (fn && !d.args.empty()) {
    for (Term a : d.args) {
      SK ak = T.kind(a);
      if (ak != SK::Uninterp && ak != SK::Data) sharedTerms_.push_back(a);
    }
    if (d.op == Op::App || d.op == Op::Sel || d.op == Op::Select) funcTerms_.push_back(t);
  }
  switch (k) {
    case SK::Bool: {
      Lit l = lit(t);
      euf_.addPred(t, l);
      break;
    }
    case SK::Int: case SK::Real: (void)linearize(t); arithTerm_.resize(size_t(lra_.nVars()), -1); break;
    case SK::BV: bb_.bits(t); break;
    case SK::FP: case SK::RM: {
      Term b = k == SK::FP ? T.mk(Op::FpBits, T.bv(T.sortData(d.sort).a + T.sortData(d.sort).b), {t}) : T.mk(Op::RmBits, T.bv(3), {t});
      bb_.bits(b);
      break;
    }
    case SK::Array: arrayTerms_.push_back(t); break;
    case SK::Data: dataTerms_.push_back(t); break;
    case SK::String: collectStrings(t); strUnsupported_ = true; break;
    default: break;
  }
  if (d.op == Op::Ite && k != SK::Bool && k != SK::BV && k != SK::FP && k != SK::RM && k != SK::Int && k != SK::Real && k != SK::String) {
    enqueueAxiom("ite", T.mkOr({T.mkNot(d.args[0]), T.mkEq(t, d.args[1])}), {t});
    enqueueAxiom("ite", T.mkOr({d.args[0], T.mkEq(t, d.args[2])}), {t});
  }
  if (d.op == Op::Store) {
    storeTerms_.push_back(t);
    enqueueAxiom("row1", T.mkEq(T.select(t, d.args[1]), d.args[2]), {t});
  }
  if (d.op == Op::ConstArr) constArrTerms_.push_back(t);
  if (d.op == Op::Select) selectTerms_.push_back(t);
  if (k == SK::Data) {
    const Datatype& D = T.dt(d.sort);
    if (d.op == Op::Ctor) {
      for (size_t i = 0; i < d.args.size(); i++)
        enqueueAxiom("dt-sel", T.mkEq(T.app(D.sels[size_t(T.func(d.p0).index)][i], {t}), d.args[i]), {t});
      for (size_t i = 0; i < D.ctors.size(); i++) {
        Term is = T.app(D.testers[i], {t});
        enqueueAxiom("dt-is", D.ctors[i] == d.p0 ? is : T.mkNot(is), {t});
      }
    } else {
      Terms cases;
      for (size_t i = 0; i < D.ctors.size(); i++) {
        cases.push_back(T.app(D.testers[i], {t}));
        for (size_t j = 0; j < i; j++)
          enqueueAxiom("dt-excl", T.mkOr({T.mkNot(cases[i]), T.mkNot(cases[j])}), {t});
        if (D.sels[i].empty()) enqueueAxiom("dt-eta", T.mkOr({T.mkNot(cases[i]), T.mkEq(t, T.app(D.ctors[i], {}))}), {t});
      }
      enqueueAxiom("dt-exh", T.mkOr(cases), {t});
    }
  }
  if (d.op == Op::Test && T.op(d.args[0]) != Op::Ctor) {
    // Prefer shallow constructors when splitting.
    const Datatype& D = T.dt(T.sort(d.args[0]));
    sat_.setPhase(var(lits_.at(t)), T.func(d.p0).ctor == D.baseOrder[0]);
  }
  if (d.op == Op::FpBits) { (void)bb_.bits(t); }
  if (d.op == Op::RmBits && fp_.expand(t) < 0) {
    Term f = T.bvPred(Op::BvUle, t, T.bvT(4, 3));
    enqueueAxiom("fp-leaf", f, {t});
  }
  if (d.op == Op::FpBits && fp_.expand(t) < 0) {
    int eb = T.sortData(T.sort(d.args[0])).a, sb = T.sortData(T.sort(d.args[0])).b;
    Term e = T.extract(t, eb + sb - 2, sb - 1), m = T.extract(t, sb - 2, 0);
    Term nan = T.bvT((BigInt::pow2(unsigned(eb + 1)) - BigInt(1)) * BigInt::pow2(unsigned(sb - 2)), eb + sb);
    enqueueAxiom("fp-leaf", T.mkOr({T.mkNot(T.mkEq(e, T.bvT(BigInt(-1), eb))), T.mkEq(m, T.bvT(0, sb - 1)), T.mkEq(t, nan)}), {t});
  }
  if (d.op == Op::Nat2Bv)
    enqueueAxiom("nat2bv", T.mkEq(T.mk(Op::Bv2Nat, T.intS, {t}), T.mk(Op::Mod, T.intS, {d.args[0], T.intT(BigInt::pow2(unsigned(T.width(t))))})), {t});
}

bool Smt::needsEuf(Term t) {
  auto it = eufScan_.find(t);
  if (it != eufScan_.end()) return it->second;
  Op o = T.op(t);
  bool r = ((o == Op::App || o == Op::Sel || o == Op::Test || o == Op::Select) && !T[t].args.empty()) || o == Op::Forall;
  for (Term a : Terms(T[t].args)) r = needsEuf(a) || r;
  eufScan_[t] = r;
  return r;
}

// ---- Assertions and checking ----

void Smt::push() {
  sat_.cancelUntil(0);
  int v = newVar(-1);
  selector_[size_t(v)] = 1;
  scopes_.push_back({mkLit(v), asserts_.size()});
}
void Smt::pop() {
  sat_.cancelUntil(0);
  clause({neg(scopes_.back().sel)}, "pop");
  for (size_t i = scopes_.back().nAsserts; i < asserts_.size(); i++)
    if (asserts_[i].sel >= 0) clause({neg(asserts_[i].sel)}, "pop");
  asserts_.resize(scopes_.back().nAsserts);
  scopes_.pop_back();
}

void Smt::assertTerm(Term f, bool track) {
  sat_.cancelUntil(0);
  if (needsEuf(f)) enableEuf();
  Lit sel = -1;
  if (track) {
    int v = newVar(-1);
    selector_[size_t(v)] = 1;
    sel = mkLit(v);
  }
  asserts_.push_back({f, sel});
  Term g = f;
  std::vector<Lit> c;
  // Top-level conjunctions become separate inputs unless they are tracked.
  if (T.op(g) == Op::And && !track && !proof.on) {
    asserts_.pop_back();
    for (Term a : Terms(T[g].args)) assertTerm(a, false);
    return;
  }
  if (T.op(g) == Op::Or && !proof.on)
    for (Term a : Terms(T[g].args)) c.push_back(lit(a));
  else c.push_back(lit(g));
  if (track) c.push_back(neg(sel));
  else if (!scopes_.empty()) c.push_back(neg(scopes_.back().sel));
  clause(c, "input", {f});
  drain();
}

Result Smt::check(const Terms& assumptions) {
  core.clear();
  reason.clear();
  incomplete_ = false;
  intRound_ = nlRound_ = mbqiRound_ = 0;
  genLimit_ = 1;
  instances_ = 0;
  extra_ = assumptions;
  quantModelSet_ = false;
  verifiedForalls_.clear();
  budget_.deadline = opt_.timeoutMs > 0 ? std::chrono::steady_clock::now() + std::chrono::milliseconds(opt_.timeoutMs)
                                        : std::chrono::steady_clock::time_point::max();
  sat_.cancelUntil(0);
  std::vector<Lit> as;
  for (auto& s : scopes_) as.push_back(s.sel);
  for (auto& a : asserts_)
    if (a.sel >= 0) as.push_back(a.sel);
  for (Term t : assumptions) {
    if (needsEuf(t)) enableEuf();
    as.push_back(lit(t));
    if (proof.on) proof.add("input", {lit(t)}, {t});
  }
  drain();
  if (!strAtoms_.empty() || !strVars_.empty()) return checkWithStrings(as, assumptions);
  return finish(sat_.solve(as), assumptions);
}

Result Smt::finish(int r, const Terms& assumptions) {
  if (r == 1) return verifyModel(assumptions);
  if (r == 0) {
    std::set<Lit> cl(sat_.finalConflict.begin(), sat_.finalConflict.end());
    for (auto& a : asserts_)
      if (a.sel >= 0 && cl.count(neg(a.sel))) core.push_back(a.f);
    for (Term t : assumptions)
      if (cl.count(neg(lit(t)))) core.push_back(t);
    return Result::Unsat;
  }
  if (reason.empty()) reason = budget_.expired() ? "timeout" : "incomplete";
  return Result::Unknown;
}

// ---- Theory hook ----

void Smt::onAssign(Lit l) {
  euf_.onAssign(l);
  lra_.onAssign(l);
}
void Smt::onNewLevel() {
  euf_.newLevel();
  lra_.newLevel();
}
void Smt::onBacktrack(int level) {
  euf_.backtrack(level);
  lra_.backtrack(level);
}
void Smt::propagate() {
  if (eufUsed_) euf_.propagate();
  if (sat_.hasPending()) return;
  lra_.propagate();
}

Final Smt::finalCheck() {
  if (budget_.expired()) { reason = "timeout"; return Final::GiveUp; }
  Final f = checkIntegers();
  if (f != Final::Ok) return f;
  if (eufUsed_) {
    if (checkArrays() || checkData()) { drain(); return Final::Continue; }
    f = checkInterface();
    if (f != Final::Ok) return f;
  }
  f = checkNonlinear();
  if (f != Final::Ok) return f;
  if (!foralls_.empty()) {
    f = checkQuantifiers();
    if (f != Final::Ok) return f;
  }
  return Final::Ok;
}

std::map<std::string, long> Smt::stats() const {
  return {{"conflicts", sat_.conflicts}, {"decisions", sat_.decisions}, {"propagations", sat_.propagations},
          {"restarts", sat_.restarts}, {"pivots", lra_.pivots}, {"merges", euf_.merges}, {"lemmas", lemmas},
          {"variables", sat_.nVars()}, {"arith-conflicts", lra_.conflictsFound}, {"instances", instances_}};
}

}  // namespace entailer

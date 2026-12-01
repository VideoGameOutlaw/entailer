// Arithmetic internalisation, integer reasoning and incremental linearisation of products.
#include "smt.hpp"

namespace entailer {

int Smt::arithVarOf(Term t) {
  auto it = arithVar_.find(t);
  if (it != arithVar_.end()) return it->second;
  bool isInt = T.sort(t) == T.intS;
  int v = lra_.newVar(isInt);
  arithVar_[t] = v;
  arithTerm_.resize(size_t(v) + 1, -1);
  arithTerm_[size_t(v)] = t;
  TermData d = T[t];
  auto A = [&](int i) { return d.args[size_t(i)]; };
  switch (d.op) {
    case Op::Ite:
      enqueueAxiom("ite", T.mkOr({T.mkNot(A(0)), T.mkEq(t, A(1))}), {t});
      enqueueAxiom("ite", T.mkOr({A(0), T.mkEq(t, A(2))}), {t});
      break;
    case Op::IDiv: case Op::Mod: {
      Term x = A(0), y = A(1), z = T.intT(0);
      Term q = T.mk(Op::IDiv, T.intS, {x, y});
      Term zero = T.app(T.internalFunc(d.op == Op::IDiv ? "@div0" : "@mod0", {T.intS}, T.intS), {x});
      bool constY = T.op(y) == Op::Num;
      Term def;
      if (d.op == Op::Mod) def = T.mkEq(t, T.mkSub(x, T.mk(Op::Mul, T.intS, {y, q})));
      else {
        Term yq = T.mk(Op::Mul, T.intS, {y, t});
        Term ab = constY ? T.intT(T[y].num.num().abs()) : T.mkIte(T.mkLt(y, z), T.mkNeg(y), y);
        def = T.mkAnd({T.mkLe(yq, x), T.mkLt(x, T.mkAdd(yq, ab))});
      }
      if (!constY || T[y].num.isZero()) {
        enqueueAxiom("div", T.mkOr({T.mkNot(T.mkEq(y, z)), T.mkEq(t, zero)}), {t});
        enqueueAxiom("div", T.mkOr({T.mkEq(y, z), def}), {t});
      } else enqueueAxiom("div", def, {t});
      break;
    }
    case Op::RDiv: {
      Term x = A(0), y = A(1), z = T.num(Rat(0), T.realS);
      Term zero = T.app(T.internalFunc("@rdiv0", {T.realS}, T.realS), {x});
      enqueueAxiom("div", T.mkOr({T.mkNot(T.mkEq(y, z)), T.mkEq(t, zero)}), {t});
      enqueueAxiom("div", T.mkOr({T.mkEq(y, z), T.mkEq(x, T.mk(Op::Mul, T.realS, {y, t}))}), {t});
      break;
    }
    case Op::ToInt: {
      Term r = T.mk(Op::ToReal, T.realS, {t});
      enqueueAxiom("div", T.mkAnd({T.mkLe(r, A(0)), T.mkLt(A(0), T.mkAdd(r, T.num(Rat(1), T.realS)))}), {t});
      break;
    }
    case Op::Mul:
      nlTerms_.push_back(t);
      break;
    case Op::Bv2Nat: {
      Terms sum;
      for (int i = 0; i < T.width(A(0)); i++)
        sum.push_back(T.mkIte(T.mk(Op::BvBit, T.boolS, {A(0)}, i), T.intT(BigInt::pow2(unsigned(i))), T.intT(0)));
      enqueueAxiom("bv2nat", T.mkEq(t, sum.size() == 1 ? sum[0] : T.mk(Op::Add, T.intS, sum)), {t});
      (void)bb_.bits(A(0));
      break;
    }
    case Op::App: case Op::Sel: case Op::Select:
      if (!d.args.empty()) { enableEuf(); registerNode(t); }
      break;
    case Op::FpToReal: incomplete_ = true; break;
    case Op::StrLen: case Op::StrIndexOf: case Op::StrToCode: case Op::StrToInt: collectStrings(t); break;
    default: break;
  }
  return v;
}

// Product of two linear forms over leaves and monomials.
static void factorsOf(const TermTable& T, Term t, Terms& out) {
  if (T.op(t) == Op::Mul) for (Term a : T[t].args) out.push_back(a);
  else out.push_back(t);
}

Lin Smt::linearize(Term t) {
  Lin r;
  TermData d = T[t];
  switch (d.op) {
    case Op::Num: r.k = d.num; return r;
    case Op::Add: for (Term a : d.args) r.add(linearize(a), 1); return r;
    case Op::ToReal: return linearize(d.args[0]);
    case Op::RDiv:
      if (T.op(d.args[1]) == Op::Num && !T[d.args[1]].num.isZero()) { r.add(linearize(d.args[0]), Rat(1) / T[d.args[1]].num); return r; }
      break;
    case Op::Mul: {
      // A canonical monomial (sorted leaf factors) is its own leaf.
      auto known = arithVar_.find(t);
      if (known != arithVar_.end()) { r.add(known->second, 1); return r; }
      r.k = 1;
      for (Term a : d.args) {
        Lin b = linearize(a), p;
        p.add(b, r.k);
        for (auto& [u, cu] : r.c) {
          p.add(u, cu * b.k);
          for (auto& [v, cv] : b.c) {
            Terms f;
            factorsOf(T, arithTerm_[size_t(u)], f);
            factorsOf(T, arithTerm_[size_t(v)], f);
            // Mixed products are formed over Real.
            Sort s = T.intS;
            for (Term x : f) if (T.sort(x) == T.realS) s = T.realS;
            if (s == T.realS) for (Term& x : f) if (T.sort(x) == T.intS) x = T.mk(Op::ToReal, T.realS, {x});
            std::sort(f.begin(), f.end());
            Term m = T.mk(Op::Mul, s, f);
            p.add(arithVarOf(m), cu * cv);
          }
        }
        r = p;
      }
      return r;
    }
    default: break;
  }
  r.add(arithVarOf(t), 1);
  return r;
}

Lit Smt::arithAtom(Term t) {
  bool strict = T.op(t) == Op::Lt;
  Lin l = linearize(T.arg(t, 0));
  l.add(linearize(T.arg(t, 1)), -1);
  arithTerm_.resize(size_t(lra_.nVars()), -1);
  Lit o = mkLit(newVar(t));
  if (l.c.empty()) {
    bool holds = strict ? l.k.sgn() < 0 : l.k.sgn() <= 0;
    clause({holds ? o : neg(o)}, "la", {}, {Rat(1)});
    return o;
  }
  BigInt g, den = 1;
  bool allInt = true;
  for (auto& [v, c] : l.c) {
    den = den / BigInt::gcd(den, c.den()) * c.den();
    allInt = allInt && lra_.isInt(v);
  }
  for (auto& [v, c] : l.c) g = BigInt::gcd(g, (c * Rat(den)).num());
  Rat f = Rat(den, g);
  bool flip = l.c.begin()->second.sgn() < 0;
  Lin form;
  form.add(l, flip ? -f : f);
  Rat k = l.k * f;  // scaled constant of "form' + k <= 0" before flipping
  form.k = 0;
  int x = lra_.slack(form);
  arithTerm_.resize(size_t(lra_.nVars()), -1);
  if (!flip) {
    DRat b = allInt ? DRat{strict ? Rat((-k).ceil() - BigInt(1)) : Rat((-k).floor()), Rat()} : DRat{-k, strict ? Rat(-1) : Rat()};
    lra_.addAtom(o, x, b);
    return o;
  }
  // x >= k (or >): the literal is the negation of an upper bound.
  DRat b = allInt ? DRat{strict ? Rat(k.floor()) : Rat(k.ceil() - BigInt(1)), Rat()} : DRat{k, strict ? Rat() : Rat(-1)};
  lra_.addAtom(neg(o), x, b);
  return o;
}

void Smt::arithEq(Term t, Lit a) {
  Term x = T.arg(t, 0), y = T.arg(t, 1);
  Lit p = lit(T.mkLe(x, y)), q = lit(T.mkLe(y, x));
  clause({neg(a), p}, "la", {}, {Rat(1), Rat(1)});
  clause({neg(a), q}, "la", {}, {Rat(1), Rat(1)});
  clause({a, neg(p), neg(q)}, "trich", {t});
}

Term Smt::linTerm(const Lin& l) {
  bool real = false;
  for (auto& [v, c] : l.c) real = real || !lra_.isInt(v) || !c.isInt();
  Sort s = real ? T.realS : T.intS;
  Terms sum;
  for (auto& [v, c] : l.c) {
    Term x = arithTerm_[size_t(v)];
    if (real && T.sort(x) == T.intS) x = T.mk(Op::ToReal, T.realS, {x});
    sum.push_back(c == Rat(1) ? x : T.mk(Op::Mul, s, {T.num(c, s), x}));
  }
  return sum.size() == 1 ? sum[0] : T.mk(Op::Add, s, sum);
}

Final Smt::checkIntegers() {
  Simplex::Branch b;
  Simplex::Cut c;
  auto r = lra_.integerCheck(b, c, intRound_);
  if (r == Simplex::IntResult::Integral) return Final::Ok;
  if (++intRound_ > opt_.maxIntRounds) { reason = "integer search limit"; return Final::GiveUp; }
  sat_.cancelUntil(0);
  if (r == Simplex::IntResult::Branch) {
    if (b.floor.bits() > 200) { reason = "integer values too large"; return Final::GiveUp; }
    Lit l = lit(T.mkLe(arithTerm_[size_t(b.x)], T.intT(b.floor)));
    sat_.bump(var(l));
  } else {
    Lit a = lit(T.mkLe(T.intT(c.lo), linTerm(c.form)));
    auto add = [&](const std::vector<Lit>& prem, Lit concl) {
      std::vector<Lit> cl;
      std::map<Lit, Rat> m;  // premises may repeat
      for (size_t i = 0; i < prem.size(); i++) m[prem[i]] += c.coefs[i];
      std::vector<Rat> k;
      for (auto& [l, f] : m) { cl.push_back(neg(l)); k.push_back(f); }
      cl.push_back(concl);
      clause(cl, "cg", {}, k);
    };
    add(c.premises, a);
    if (c.both) add(c.premises2, neg(a));
  }
  drain();
  return Final::Continue;
}

Rat Smt::arithValue(Term t) {
  switch (T.op(t)) {
    case Op::Num: return T[t].num;
    case Op::ToReal: return arithValue(T.arg(t, 0));
    default: break;
  }
  auto it = arithVar_.find(t);
  if (it != arithVar_.end()) return lra_.value(it->second);
  switch (T.op(t)) {
    case Op::Add: { Rat r; for (Term a : Terms(T[t].args)) r += arithValue(a); return r; }
    case Op::Mul: { Rat r = 1; for (Term a : Terms(T[t].args)) r = r * arithValue(a); return r; }
    case Op::RDiv: if (T.op(T.arg(t, 1)) == Op::Num && !T[T.arg(t, 1)].num.isZero()) return arithValue(T.arg(t, 0)) / T[T.arg(t, 1)].num; return Rat();
    default: return Rat();
  }
}

// One round of lemmas for a product whose value disagrees with its factors.
bool Smt::nlLemma(Term m) {
  Terms f = T[m].args;
  Term u = f[0];
  Term v = f.size() == 2 ? f[1] : T.mk(Op::Mul, T.sort(m), Terms(f.begin() + 1, f.end()));
  Rat a = arithValue(u), b = arithValue(v), c = arithValue(m);
  if (a * b == c) return false;
  Sort s = T.sort(m);
  auto N = [&](const Rat& r) { return T.num(r, s); };
  Term z = N(Rat(0));
  bool isNew = false;
  auto once = [&](const std::string& rule, Term fm, Terms key) { isNew = onceAxiom(rule, fm, key) || isNew; };
  // Sign and zero lemmas.
  if (a.isZero() || b.isZero()) {
    Term w = a.isZero() ? u : v;
    once("nl-zero", T.mkOr({T.mkNot(T.mkEq(w, z)), T.mkEq(m, z)}), {m, w});
  }
  if (c.sgn() != a.sgn() * b.sgn()) {
    Term hu = a.sgn() >= 0 ? T.mkLe(z, u) : T.mkLe(u, z), hv = b.sgn() >= 0 ? T.mkLe(z, v) : T.mkLe(v, z);
    bool pos = (a.sgn() >= 0) == (b.sgn() >= 0);
    once("nl-prod", T.mkOr({T.mkNot(hu), T.mkNot(hv), pos ? T.mkLe(z, m) : T.mkLe(m, z)}), {hu, hv});
    Term su = a.sgn() >= 0 ? T.mkLt(z, u) : T.mkLt(u, z), sv = b.sgn() >= 0 ? T.mkLt(z, v) : T.mkLt(v, z);
    if (a.sgn() && b.sgn()) once("nl-prod", T.mkOr({T.mkNot(su), T.mkNot(sv), pos ? T.mkLt(z, m) : T.mkLt(m, z)}), {su, sv});
  }
  // After a few rounds, try fixing a factor to a simple value near its current one.
  if (nlRound_ > 2 && nlRound_ % 3 == 0) {
    Rat r = a;
    if (r.den().bits() > 6) r = Rat((r * Rat(16)).floor(), BigInt(16));
    Term eq = T.mkEq(u, N(r));
    once("nl-fix", T.mkOr({T.mkNot(eq), T.mkEq(m, T.mk(Op::Mul, s, {N(r), v}))}), {m, u, v});
    if (isNew) fixGuess_.push_back(eq);
  }
  // Tangent planes at (a, b): each is the product of two bounds.
  auto tangent = [&](Term hu, Term hv, bool below) {
    Term rhs = T.mkAdd(T.mkAdd(T.mk(Op::Mul, s, {N(b), u}), T.mk(Op::Mul, s, {N(a), v})), N(-(a * b)));
    once("nl-prod", T.mkOr({T.mkNot(hu), T.mkNot(hv), below ? T.mkLe(m, rhs) : T.mkLe(rhs, m)}), {hu, hv});
  };
  if (a.num().bits() + a.den().bits() > 80 || b.num().bits() + b.den().bits() > 80) return isNew;
  Term ul = T.mkLe(u, N(a)), ug = T.mkLe(N(a), u), vl = T.mkLe(v, N(b)), vg = T.mkLe(N(b), v);
  if (c > a * b) { tangent(ul, vg, true); tangent(ug, vl, true); }
  else { tangent(ul, vl, false); tangent(ug, vg, false); }
  return isNew;
}

Final Smt::checkNonlinear() {
  if (nlTerms_.empty()) return Final::Ok;
  Terms bad;
  lra_.computeDelta();
  for (Term m : Terms(nlTerms_)) {
    Rat p = 1;
    for (Term f : Terms(T[m].args)) p = p * arithValue(f);
    if (p != arithValue(m)) bad.push_back(m);
  }
  if (bad.empty()) return Final::Ok;
  // The linear relaxation may already give a true model.
  if (foralls_.empty()) {
    Model m;
    if (buildModel(m, false)) {
      bool ok = true;
      try {
        Evaluator e(T, m);
        for (auto& a : asserts_) if (!e.isTrue(a.f)) { ok = false; break; }
      } catch (Error&) { ok = false; }
      for (size_t i = 0; ok && i < extra_.size(); i++) {
        Evaluator e(T, m);
        ok = e.isTrue(extra_[i]);
      }
      if (ok) return Final::Ok;
    }
  }
  if (++nlRound_ > opt_.maxNlRounds) { reason = "nonlinear arithmetic"; return Final::GiveUp; }
  bool any = false;
  // Register partial products first so that their values exist.
  std::vector<Term> todo = bad;
  int made = 0;
  for (Term m : todo) {
    Terms f = T[m].args;
    if (f.size() > 2) {
      Term v = T.mk(Op::Mul, T.sort(m), Terms(f.begin() + 1, f.end()));
      if (!arithVar_.count(v)) { sat_.cancelUntil(0); arithVarOf(v); any = true; made++; }
    }
  }
  if (!any)
    for (Term m : todo) {
      if (nlLemma(m)) { any = true; if (++made >= 6) break; }
    }
  if (!any) { reason = "nonlinear arithmetic"; return Final::GiveUp; }
  sat_.cancelUntil(0);
  drain();
  for (Term e : fixGuess_) { sat_.setPhase(var(lit(e)), true); sat_.bump(var(lit(e))); }
  fixGuess_.clear();
  return Final::Continue;
}

}  // namespace entailer

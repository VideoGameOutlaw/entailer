// Arithmetic rules: Farkas combinations, rounded cuts and products of bounds.
#include <cstdlib>

#include "check.hpp"

namespace entailer::check {

void addScaled(Poly& a, const Poly& b, const Rat& k) {
  for (auto& [m, c] : b) {
    Rat& r = a[m];
    r += c * k;
    if (r.isZero()) a.erase(m);
  }
}
Poly mulPoly(const Poly& a, const Poly& b) {
  Poly r;
  for (auto& [m, c] : a)
    for (auto& [n, d] : b) {
      Mono x = m;
      x.insert(x.end(), n.begin(), n.end());
      std::sort(x.begin(), x.end());
      Rat& z = r[x];
      z += c * d;
      if (z.isZero()) r.erase(x);
    }
  return r;
}
Poly polyOf(TermTable& T, Term t) {
  const TermData d = T[t];
  Poly r;
  switch (d.op) {
    case Op::Num: if (!d.num.isZero()) r[{}] = d.num; return r;
    case Op::Add: for (Term a : d.args) addScaled(r, polyOf(T, a), 1); return r;
    case Op::Mul:
      r[{}] = 1;
      for (Term a : d.args) r = mulPoly(r, polyOf(T, a));
      return r;
    case Op::ToReal: return polyOf(T, d.args[0]);
    case Op::RDiv:
      if (T.op(d.args[1]) == Op::Num && !T[d.args[1]].num.isZero()) {
        addScaled(r, polyOf(T, d.args[0]), Rat(1) / T[d.args[1]].num);
        return r;
      }
      break;
    default: break;
  }
  r[{t}] = 1;
  return r;
}

Ineq Checker::fromAtom(Term t, bool pos) {
  Ineq q;
  Op o = T.op(t);
  if (o != Op::Le && o != Op::Lt && o != Op::Eq) throw Reject("arithmetic rule on a non-arithmetic literal");
  if (o == Op::Eq && T.kind(T.arg(t, 0)) != SK::Int && T.kind(T.arg(t, 0)) != SK::Real) throw Reject("arithmetic rule on a non-arithmetic equality");
  q.p = polyOf(T, T.arg(t, 0));
  addScaled(q.p, polyOf(T, T.arg(t, 1)), -1);
  if (o == Op::Eq) {
    if (!pos) throw Reject("disequality in an arithmetic rule");
    q.eq = true;
    return q;
  }
  q.strict = o == Op::Lt;
  if (!pos) {
    Poly n;
    addScaled(n, q.p, -1);
    q.p = n;
    q.strict = !q.strict;
  }
  return q;
}

// Scales to coprime integer coefficients and, when every leaf is an integer, rounds the constant.
void Checker::tighten(Ineq& q) {
  BigInt den = 1, g;
  bool allInt = true, any = false;
  for (auto& [m, c] : q.p) {
    if (m.empty()) continue;
    any = true;
    den = den / BigInt::gcd(den, c.den()) * c.den();
    for (Term x : m) allInt = allInt && T.sort(x) == T.intS;
  }
  if (!any) return;
  for (auto& [m, c] : q.p) if (!m.empty()) g = BigInt::gcd(g, (c * Rat(den)).num());
  Poly r;
  addScaled(r, q.p, Rat(den, g));
  q.p = r;
  if (!allInt || q.eq) return;
  Rat k = q.p.count({}) ? q.p[{}] : Rat();
  Rat n = q.strict ? Rat(k.floor() + BigInt(1)) : Rat(k.ceil());
  q.strict = false;
  q.p.erase(Mono());
  if (!n.isZero()) q.p[{}] = n;
}

Ineq Checker::inequality(Lit l) {
  int v = std::abs(l) - 1;
  auto it = atom_.find(v);
  if (it == atom_.end()) throw Reject("literal without an atom in an arithmetic rule");
  return fromAtom(it->second, l > 0);
}

// The negated clause gives premises; a nonnegative combination must be contradictory.
// For a cut the last literal is the conclusion: the combination is rounded before it is used.
void Checker::ruleLa(const Clause& c, const std::vector<Rat>& k, bool cut) {
  if (k.size() != c.size() - (cut ? 1 : 0)) throw Reject("wrong number of coefficients");
  auto sum = [&](bool flip) {
    Ineq s;
    for (size_t i = 0; i < k.size(); i++) {
      Ineq q = inequality(-c[i]);
      tighten(q);
      if (k[i].sgn() < 0) throw Reject("negative coefficient");
      addScaled(s.p, q.p, q.eq && flip ? -k[i] : k[i]);
      s.strict = s.strict || (q.strict && k[i].sgn() > 0);
    }
    return s;
  };
  auto contradictory = [](const Ineq& s) {
    if (s.p.empty()) return s.strict;
    if (s.p.size() != 1 || !s.p.begin()->first.empty()) return false;
    int sg = s.p.begin()->second.sgn();
    return sg > 0;
  };
  for (int flip = 0; flip < 2; flip++) {
    Ineq s = sum(flip);
    if (cut) {
      tighten(s);
      Ineq q = inequality(-c.back());
      tighten(q);
      addScaled(s.p, q.p, 1);
      s.strict = s.strict || q.strict;
    }
    if (contradictory(s)) return;
  }
  throw Reject(cut ? "cut does not follow" : "Farkas combination is not contradictory");
}

void Checker::ruleProduct(Term f) {
  if (T.op(f) != Op::Or || T[f].args.size() != 3) throw Reject("malformed product lemma");
  auto nonneg = [&](Term t, bool negated) {  // p >= 0 or p > 0
    if (negated) {
      if (T.op(t) != Op::Not) throw Reject("malformed product lemma");
      t = T.arg(t, 0);
    }
    Ineq q = fromAtom(t, true);
    Poly n;
    addScaled(n, q.p, -1);
    q.p = n;
    return q;
  };
  Ineq a = nonneg(T.arg(f, 0), true), b = nonneg(T.arg(f, 1), true), c = nonneg(T.arg(f, 2), false);
  if (a.eq || b.eq || c.eq) throw Reject("equality in a product lemma");
  Poly p = mulPoly(a.p, b.p);
  addScaled(p, c.p, -1);
  if (!p.empty()) throw Reject("product lemma does not match");
  if (c.strict && !(a.strict && b.strict)) throw Reject("strictness in a product lemma");
}

}  // namespace entailer::check

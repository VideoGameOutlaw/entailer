#include "rewrite.hpp"

#include <set>

namespace entailer {

Term Rewriter::simplify(Term t) {
  auto it = cache_.find(t);
  if (it != cache_.end()) return it->second;
  Term r = t;
  if (T.op(t) == Op::Forall) {
    Terms a = T[t].args;
    a.back() = simplify(a.back());
    if (a.back() == T.t_ || a.back() == T.f_) r = a.back();  // sorts are nonempty
    else if (a.back() != T[t].args.back()) {
      r = T.rebuild(t, a);
      T.setPatterns(r, T.patterns(t));
    }
  } else {
    Terms a = T[t].args;
    for (Term& x : a) x = simplify(x);
    r = T.op(t) == Op::Not ? T.mkNot(a[0]) : T.rebuild(t, a);
    for (int i = 0; i < 10; i++) {
      Term n = step(r);
      if (n == r) break;
      r = n;
    }
  }
  cache_[t] = r;
  cache_[r] = r;
  return r;
}

static bool isConst(const TermTable& T, Term t) {
  Op o = T.op(t);
  return o == Op::True || o == Op::False || o == Op::Num || o == Op::BvConst || o == Op::FpConst || o == Op::RmConst || o == Op::StrConst;
}

Term Rewriter::step(Term t) {
  TermData d = T[t];
  // Ground folding of interpreted operators.
  bool foldable = !d.args.empty() && d.op != Op::App && d.op != Op::Ctor && d.op != Op::Sel && d.op != Op::Test && d.op != Op::Store &&
                  d.op != Op::ConstArr && d.op != Op::Select && d.op != Op::Forall && T.sort(t) != T.reS;
  if (foldable && (d.op == Op::IDiv || d.op == Op::Mod || d.op == Op::RDiv) && T.op(d.args[1]) == Op::Num && T[d.args[1]].num.isZero()) foldable = false;
  for (Term a : d.args) foldable = foldable && (isConst(T, a) || (d.op == Op::InRe && a == d.args[1]));
  if (foldable) {
    try {
      Model m;
      Evaluator e(T, m);
      return e.eval(t);
    } catch (CannotEval&) {}
  }
  switch (d.op) {
    case Op::Not: case Op::And: case Op::Or: case Op::Xor: case Op::Ite: case Op::Eq: return boolStep(t);
    case Op::Add: {
      Rat k;
      Terms r;
      for (Term a : d.args) {
        if (T.op(a) == Op::Num) k += T[a].num;
        else if (T.op(a) == Op::Add) r.insert(r.end(), T[a].args.begin(), T[a].args.end());
        else r.push_back(a);
      }
      if (!k.isZero() || r.empty()) r.push_back(T.num(k, d.sort));
      return r.size() == 1 ? r[0] : T.mk(Op::Add, d.sort, r);
    }
    case Op::Mul: {
      Rat k = 1;
      Terms r;
      for (Term a : d.args) {
        if (T.op(a) == Op::Num) k = k * T[a].num;
        else if (T.op(a) == Op::Mul) r.insert(r.end(), T[a].args.begin(), T[a].args.end());
        else r.push_back(a);
      }
      if (k.isZero()) return T.num(Rat(), d.sort);
      if (!(k == Rat(1)) || r.empty()) r.insert(r.begin(), T.num(k, d.sort));
      return r.size() == 1 ? r[0] : T.mk(Op::Mul, d.sort, r);
    }
    case Op::Le: case Op::Lt: return d.args[0] == d.args[1] ? T.boolT(d.op == Op::Le) : t;
    case Op::Select: {
      Term a = d.args[0];
      if (T.op(a) == Op::ConstArr) return T.arg(a, 0);
      if (T.op(a) == Op::Store) {
        Term i = T.arg(a, 1);
        if (i == d.args[1]) return T.arg(a, 2);
        if (isConst(T, i) && isConst(T, d.args[1])) return simplify(T.select(T.arg(a, 0), d.args[1]));
      }
      return t;
    }
    case Op::Sel:
      if (T.op(d.args[0]) == Op::Ctor && T[d.args[0]].p0 == T.func(d.p0).ctor) return T.arg(d.args[0], T.func(d.p0).index);
      return t;
    case Op::Test:
      if (T.op(d.args[0]) == Op::Ctor) return T.boolT(T[d.args[0]].p0 == T.func(d.p0).ctor);
      return t;
    default: break;
  }
  if (d.op >= Op::BvNot && d.op <= Op::BvSle) return bvStep(t);
  return t;
}

Term Rewriter::boolStep(Term t) {
  TermData d = T[t];
  switch (d.op) {
    case Op::And: case Op::Or: {
      bool isAnd = d.op == Op::And;
      Term unit = T.boolT(isAnd), zero = T.boolT(!isAnd);
      Terms r;
      std::set<Term> seen;
      for (Term a : d.args) {
        Terms parts{a};
        if (T.op(a) == d.op) parts = T[a].args;
        for (Term p : parts) {
          if (p == unit || !seen.insert(p).second) continue;
          if (p == zero || seen.count(T.mkNot(p))) return zero;
          r.push_back(p);
        }
      }
      return isAnd ? T.mkAnd(r) : T.mkOr(r);
    }
    case Op::Xor:
      for (int i = 0; i < 2; i++) {
        if (d.args[size_t(i)] == T.f_) return d.args[size_t(1 - i)];
        if (d.args[size_t(i)] == T.t_) return T.mkNot(d.args[size_t(1 - i)]);
      }
      if (d.args[0] == d.args[1]) return T.f_;
      return t;
    case Op::Eq: {
      Term a = d.args[0], b = d.args[1];
      if (a == b) return T.t_;
      if (T.sort(a) == T.boolS) {
        for (int i = 0; i < 2; i++) {
          if (d.args[size_t(i)] == T.t_) return d.args[size_t(1 - i)];
          if (d.args[size_t(i)] == T.f_) return T.mkNot(d.args[size_t(1 - i)]);
        }
        if (a == T.mkNot(b)) return T.f_;
      }
      if (isConst(T, a) && isConst(T, b)) return T.f_;
      if (T.op(a) == Op::Ctor && T.op(b) == Op::Ctor) {
        if (T[a].p0 != T[b].p0) return T.f_;
        Terms c;
        for (size_t i = 0; i < T[a].args.size(); i++) c.push_back(simplify(T.mkEq(T.arg(a, int(i)), T.arg(b, int(i)))));
        return simplify(T.mkAnd(c));
      }
      return t;
    }
    case Op::Ite: {
      Term c = d.args[0], a = d.args[1], b = d.args[2];
      if (c == T.t_ || a == b) return a;
      if (c == T.f_) return b;
      if (T.op(c) == Op::Not) return T.mkIte(T.arg(c, 0), b, a);
      if (T.sort(a) == T.boolS) {
        if (a == T.t_ && b == T.f_) return c;
        if (a == T.f_ && b == T.t_) return T.mkNot(c);
        if (a == T.t_) return T.mkOr({c, b});
        if (a == T.f_) return T.mkAnd({T.mkNot(c), b});
        if (b == T.t_) return T.mkOr({T.mkNot(c), a});
        if (b == T.f_) return T.mkAnd({c, a});
      }
      return t;
    }
    default: return t;
  }
}

Term Rewriter::bvStep(Term t) {
  TermData d = T[t];
  Term a = d.args[0], b = d.args.size() > 1 ? d.args[1] : -1;
  int w = T.kind(a) == SK::BV ? T.width(a) : 0;
  if (w == 0) return t;
  BigInt ones = BigInt::pow2(unsigned(w)) - BigInt(1);
  auto cst = [&](Term x) { return x >= 0 && T.op(x) == Op::BvConst; };
  auto val = [&](Term x) { return T[x].num.num(); };
  auto is = [&](Term x, const BigInt& v) { return cst(x) && val(x) == v; };
  Term zero = T.bvT(0, w);
  // Constants to the right for commutative operators.
  bool comm = d.op == Op::BvAnd || d.op == Op::BvOr || d.op == Op::BvXor || d.op == Op::BvAdd || d.op == Op::BvMul;
  if (comm && cst(a) && !cst(b)) return T.bvOp(d.op, b, a);
  switch (d.op) {
    case Op::BvNot: if (T.op(a) == Op::BvNot) return T.arg(a, 0); break;
    case Op::BvNeg: if (T.op(a) == Op::BvNeg) return T.arg(a, 0); break;
    case Op::BvAnd: if (a == b || is(b, ones)) return a; if (is(b, 0)) return b; break;
    case Op::BvOr: if (a == b || is(b, 0)) return a; if (is(b, ones)) return b; break;
    case Op::BvXor: if (a == b) return zero; if (is(b, 0)) return a; if (is(b, ones)) return T.mk(Op::BvNot, d.sort, {a}); break;
    case Op::BvAdd: if (is(b, 0)) return a; break;
    case Op::BvSub: if (a == b) return zero; if (is(b, 0)) return a; break;
    case Op::BvMul:
      if (is(b, 0)) return b;
      if (is(b, 1)) return a;
      if (cst(b) && w > 1) {
        int k = int(val(b).bits()) - 1;
        if (val(b) == BigInt::pow2(unsigned(k)) && k > 0) return T.concat(T.extract(a, w - k - 1, 0), T.bvT(0, k));
      }
      break;
    case Op::BvUdiv:
      if (is(b, 1)) return a;
      if (cst(b) && !val(b).isZero()) {
        int k = int(val(b).bits()) - 1;
        if (k > 0 && val(b) == BigInt::pow2(unsigned(k))) return T.zext(T.extract(a, w - 1, k), k);
      }
      break;
    case Op::BvUrem:
      if (is(b, 1)) return zero;
      if (cst(b) && !val(b).isZero()) {
        int k = int(val(b).bits()) - 1;
        if (k > 0 && val(b) == BigInt::pow2(unsigned(k))) return T.zext(T.extract(a, k - 1, 0), w - k);
      }
      break;
    case Op::BvShl: case Op::BvLshr:
      if (is(b, 0)) return a;
      if (cst(b)) {
        if (val(b) >= BigInt(w)) return zero;
        int k = int(val(b).i64());
        return d.op == Op::BvShl ? T.concat(T.extract(a, w - k - 1, 0), T.bvT(0, k)) : T.zext(T.extract(a, w - 1, k), k);
      }
      break;
    case Op::BvAshr: if (is(b, 0)) return a; break;
    case Op::BvUlt: if (a == b || is(b, 0)) return T.f_; if (is(a, 0)) return T.mkNot(T.mkEq(b, zero)); break;
    case Op::BvUle: if (a == b || is(a, 0) || is(b, ones)) return T.t_; if (is(b, 0)) return T.mkEq(a, zero); break;
    case Op::BvSlt: if (a == b) return T.f_; break;
    case Op::BvSle: if (a == b) return T.t_; break;
    case Op::Extract: {
      if (T.op(a) == Op::Extract) return T.extract(T.arg(a, 0), d.p0 + T[a].p1, d.p1 + T[a].p1);
      if (T.op(a) == Op::Concat) {
        Term lo = T.arg(a, 1), hi = T.arg(a, 0);
        int lw = T.width(lo);
        if (d.p0 < lw) return T.extract(lo, d.p0, d.p1);
        if (d.p1 >= lw) return T.extract(hi, d.p0 - lw, d.p1 - lw);
      }
      if (T.op(a) == Op::Zext) {
        int iw = T.width(T.arg(a, 0));
        if (d.p0 < iw) return T.extract(T.arg(a, 0), d.p0, d.p1);
        if (d.p1 >= iw) return T.bvT(0, d.p0 - d.p1 + 1);
      }
      break;
    }
    default: break;
  }
  return t;
}

}  // namespace entailer

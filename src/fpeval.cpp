// Floating-point evaluation by exact rational arithmetic and explicit rounding.
#include "eval.hpp"

namespace entailer {

FpVal fpDecode(const BigInt& bits, int eb, int sb) {
  BigInt man = BigInt::floorMod(bits, BigInt::pow2(unsigned(sb - 1)));
  BigInt ex = BigInt::floorMod(bits / BigInt::pow2(unsigned(sb - 1)), BigInt::pow2(unsigned(eb)));
  FpVal r;
  r.neg = bits.bit(unsigned(eb + sb - 1));
  if (ex == BigInt::pow2(unsigned(eb)) - BigInt(1)) {
    r.k = man.isZero() ? FpVal::Inf : FpVal::Nan;
    if (r.k == FpVal::Nan) r.neg = false;
    return r;
  }
  if (ex.isZero() && man.isZero()) { r.k = FpVal::Zero; return r; }
  r.k = FpVal::Fin;
  int64_t bias = (int64_t(1) << (eb - 1)) - 1;
  int64_t e = (ex.isZero() ? 1 : ex.i64()) - bias - (sb - 1);
  BigInt m = ex.isZero() ? man : man + BigInt::pow2(unsigned(sb - 1));
  r.v = e >= 0 ? Rat(m * BigInt::pow2(unsigned(e))) : Rat(m, BigInt::pow2(unsigned(-e)));
  if (r.neg) r.v = -r.v;
  return r;
}

static bool roundUp(int rm, bool neg, bool odd, int half, bool exact) {
  // half compares the discarded part with one half; the magnitude is what gets incremented.
  if (exact) return false;
  switch (rm) {
    case 0: return half > 0 || (half == 0 && odd);
    case 1: return half >= 0;
    case 2: return !neg;
    case 3: return neg;
    default: return false;
  }
}

static Rat pow2r(int64_t e) { return e >= 0 ? Rat(BigInt::pow2(unsigned(e))) : Rat(BigInt(1), BigInt::pow2(unsigned(-e))); }

static BigInt packRounded(bool neg, BigInt q, int64_t e, int rm, int eb, int sb) {
  // Value is q * 2^(e-sb+1) with q < 2^sb after the caller's rounding, or exactly 2^sb.
  int64_t bias = (int64_t(1) << (eb - 1)) - 1;
  if (q == BigInt::pow2(unsigned(sb))) { q = BigInt::pow2(unsigned(sb - 1)); e++; }
  BigInt sign = neg ? BigInt::pow2(unsigned(eb + sb - 1)) : BigInt();
  if (e > bias) {
    bool toInf = rm == 0 || rm == 1 || (rm == 2 && !neg) || (rm == 3 && neg);
    BigInt inf = (BigInt::pow2(unsigned(eb)) - BigInt(1)) * BigInt::pow2(unsigned(sb - 1));
    return sign + (toInf ? inf : inf - BigInt(1));
  }
  if (q < BigInt::pow2(unsigned(sb - 1))) return sign + q;  // subnormal or zero
  return sign + BigInt(e + bias) * BigInt::pow2(unsigned(sb - 1)) + (q - BigInt::pow2(unsigned(sb - 1)));
}

static int64_t floorLog2(const Rat& v) {  // v > 0
  int64_t e = int64_t(v.num().bits()) - int64_t(v.den().bits());
  if (v < pow2r(e)) e--;
  return e;
}

BigInt fpRound(int rm, bool zeroNeg, const Rat& v, int eb, int sb) {
  if (v.isZero()) return zeroNeg ? BigInt::pow2(unsigned(eb + sb - 1)) : BigInt();
  bool neg = v.sgn() < 0;
  Rat a = v.abs();
  int64_t emin = 2 - (int64_t(1) << (eb - 1));
  int64_t e = std::max(floorLog2(a), emin);
  Rat u = a / pow2r(e - (sb - 1));
  BigInt q = u.floor();
  Rat f = u - Rat(q);
  int half = Rat::cmp(f, Rat(BigInt(1), BigInt(2)));
  if (roundUp(rm, neg, q.odd(), half, f.isZero())) q = q + BigInt(1);
  return packRounded(neg, q, e, rm, eb, sb);
}

static BigInt isqrt(const BigInt& n) {
  if (n.isZero()) return n;
  BigInt x = BigInt::pow2((n.bits() + 1) / 2);
  for (;;) {
    BigInt y = (x + n / x) / BigInt(2);
    if (y >= x) return x;
    x = y;
  }
}

static BigInt fpSqrt(int rm, const Rat& v, int eb, int sb) {
  int64_t l = floorLog2(v);
  int64_t e = l >= 0 ? l / 2 : -((1 - l) / 2);  // floor(l/2)
  Rat u = v / pow2r(2 * (e - (sb - 1)));        // sqrt(u) in [2^(sb-1), 2^sb)
  BigInt q = isqrt(u.floor());
  Rat h = Rat(q) + Rat(BigInt(1), BigInt(2));
  bool exact = Rat(q) * Rat(q) == u;
  if (roundUp(rm, false, q.odd(), Rat::cmp(u, h * h), exact)) q = q + BigInt(1);
  return packRounded(false, q, e, rm, eb, sb);
}

BigInt rat2int(int rm, const Rat& v) {
  bool neg = v.sgn() < 0;
  Rat a = v.abs();
  BigInt q = a.floor();
  Rat f = a - Rat(q);
  if (roundUp(rm, neg, q.odd(), Rat::cmp(f, Rat(BigInt(1), BigInt(2))), f.isZero())) q = q + BigInt(1);
  return neg ? -q : q;
}

Term Evaluator::evalFp(Term t, const Terms& a) {
  TermData d = T[t];
  Sort s = d.sort;
  int eb = T.sortData(s).a, sb = T.sortData(s).b;
  auto V = [&](size_t i) {
    const SortData& sd = T.sortData(T.sort(a[i]));
    return fpDecode(T[a[i]].num.num(), sd.a, sd.b);
  };
  auto bits = [&](size_t i) { return T[a[i]].num.num(); };
  auto mk = [&](const BigInt& b) { return T.fpBitsT(b, s); };
  BigInt sign = T.kind(t) == SK::FP ? BigInt::pow2(unsigned(eb + sb - 1)) : BigInt();
  BigInt infB = T.kind(t) == SK::FP ? (BigInt::pow2(unsigned(eb)) - BigInt(1)) * BigInt::pow2(unsigned(sb - 1)) : BigInt();
  auto nan = [&] { return mk(infB + BigInt(1)); };
  auto inf = [&](bool n) { return mk(n ? infB + sign : infB); };
  auto zero = [&](bool n) { return mk(n ? sign : BigInt()); };
  int rm = T.kind(a[0]) == SK::RM ? T[a[0]].p0 : 0;
  auto rnd = [&](bool zn, const Rat& v) { return mk(fpRound(rm, zn, v, eb, sb)); };
  auto cmpOk = [](const FpVal& x, const FpVal& y) { return x.k != FpVal::Nan && y.k != FpVal::Nan; };
  auto lt = [](const FpVal& x, const FpVal& y) {
    auto rank = [](const FpVal& v) { return v.k == FpVal::Inf ? (v.neg ? -1 : 1) : 0; };
    if (rank(x) != rank(y)) return rank(x) < rank(y);
    if (rank(x)) return false;
    Rat p = x.k == FpVal::Fin ? x.v : Rat(), q = y.k == FpVal::Fin ? y.v : Rat();
    return p < q;
  };
  auto addV = [&](const FpVal& x, const FpVal& y) {
    if (x.k == FpVal::Nan || y.k == FpVal::Nan) return nan();
    if (x.k == FpVal::Inf && y.k == FpVal::Inf) return x.neg == y.neg ? inf(x.neg) : nan();
    if (x.k == FpVal::Inf) return inf(x.neg);
    if (y.k == FpVal::Inf) return inf(y.neg);
    if (x.k == FpVal::Zero && y.k == FpVal::Zero) return zero(x.neg == y.neg ? x.neg : rm == 3);
    return rnd(rm == 3, x.v + y.v);
  };
  switch (d.op) {
    case Op::FpMk: {
      const SortData& m = T.sortData(T.sort(a[2]));
      return mk((bits(0) * BigInt::pow2(unsigned(eb)) + bits(1)) * BigInt::pow2(unsigned(m.a)) + bits(2));
    }
    case Op::FpOfBv: return mk(bits(0));
    case Op::FpBits: return T.bvT(bits(0), T.sortData(s).a);
    case Op::RmBits: return T.bvT(BigInt(T[a[0]].p0), 3);
    case Op::FpAbs: { FpVal x = V(0); return x.k == FpVal::Nan ? a[0] : mk(x.neg ? bits(0) - sign : bits(0)); }
    case Op::FpNeg: { FpVal x = V(0); return x.k == FpVal::Nan ? a[0] : mk(x.neg ? bits(0) - sign : bits(0) + sign); }
    case Op::FpAdd: return addV(V(1), V(2));
    case Op::FpSub: {
      FpVal y = V(2);
      if (y.k != FpVal::Nan) { y.neg = !y.neg; y.v = -y.v; }
      return addV(V(1), y);
    }
    case Op::FpMul: {
      FpVal x = V(1), y = V(2);
      bool n = x.neg != y.neg;
      if (!cmpOk(x, y)) return nan();
      if (x.k == FpVal::Inf || y.k == FpVal::Inf) return x.k == FpVal::Zero || y.k == FpVal::Zero ? nan() : inf(n);
      if (x.k == FpVal::Zero || y.k == FpVal::Zero) return zero(n);
      return rnd(n, x.v * y.v);
    }
    case Op::FpDiv: {
      FpVal x = V(1), y = V(2);
      bool n = x.neg != y.neg;
      if (!cmpOk(x, y)) return nan();
      if (x.k == FpVal::Inf) return y.k == FpVal::Inf ? nan() : inf(n);
      if (y.k == FpVal::Inf) return zero(n);
      if (y.k == FpVal::Zero) return x.k == FpVal::Zero ? nan() : inf(n);
      if (x.k == FpVal::Zero) return zero(n);
      return rnd(n, x.v / y.v);
    }
    case Op::FpFma: {
      FpVal x = V(1), y = V(2), z = V(3);
      bool n = x.neg != y.neg;
      if (!cmpOk(x, y) || z.k == FpVal::Nan) return nan();
      if (x.k == FpVal::Inf || y.k == FpVal::Inf) {
        if (x.k == FpVal::Zero || y.k == FpVal::Zero) return nan();
        if (z.k == FpVal::Inf && z.neg != n) return nan();
        return inf(n);
      }
      if (z.k == FpVal::Inf) return inf(z.neg);
      bool pz = x.k == FpVal::Zero || y.k == FpVal::Zero;
      if (pz && z.k == FpVal::Zero) return zero(n == z.neg ? n : rm == 3);
      Rat p = pz ? Rat() : x.v * y.v;
      return rnd(rm == 3, p + (z.k == FpVal::Fin ? z.v : Rat()));
    }
    case Op::FpSqrt: {
      FpVal x = V(1);
      if (x.k == FpVal::Nan || (x.neg && x.k != FpVal::Zero)) return nan();
      if (x.k != FpVal::Fin) return a[1];
      return mk(fpSqrt(rm, x.v, eb, sb));
    }
    case Op::FpRem: {
      FpVal x = V(0), y = V(1);
      if (!cmpOk(x, y) || x.k == FpVal::Inf || y.k == FpVal::Zero) return nan();
      if (y.k == FpVal::Inf || x.k == FpVal::Zero) return a[0];
      BigInt n = rat2int(0, x.v / y.v);
      return mk(fpRound(0, x.neg, x.v - y.v * Rat(n), eb, sb));
    }
    case Op::FpRti: {
      FpVal x = V(1);
      if (x.k != FpVal::Fin) return a[1];
      return mk(fpRound(0, x.neg, Rat(rat2int(rm, x.v)), eb, sb));
    }
    case Op::FpMin: case Op::FpMax: {
      FpVal x = V(0), y = V(1);
      if (x.k == FpVal::Nan) return a[1];
      if (y.k == FpVal::Nan) return a[0];
      return (d.op == Op::FpMin ? lt(x, y) : lt(y, x)) ? a[0] : a[1];
    }
    case Op::FpLt: { FpVal x = V(0), y = V(1); return T.boolT(cmpOk(x, y) && lt(x, y)); }
    case Op::FpLeq: { FpVal x = V(0), y = V(1); return T.boolT(cmpOk(x, y) && !lt(y, x)); }
    case Op::FpEq: { FpVal x = V(0), y = V(1); return T.boolT(cmpOk(x, y) && !lt(x, y) && !lt(y, x)); }
    case Op::FpIs: {
      FpVal x = V(0);
      const SortData& sd = T.sortData(T.sort(a[0]));
      BigInt ex = BigInt::floorMod(bits(0) / BigInt::pow2(unsigned(sd.b - 1)), BigInt::pow2(unsigned(sd.a)));
      switch (d.p0) {
        case 0: return T.boolT(x.k == FpVal::Fin && !ex.isZero());
        case 1: return T.boolT(x.k == FpVal::Fin && ex.isZero());
        case 2: return T.boolT(x.k == FpVal::Zero);
        case 3: return T.boolT(x.k == FpVal::Inf);
        case 4: return T.boolT(x.k == FpVal::Nan);
        case 5: return T.boolT(x.k != FpVal::Nan && x.neg);
        default: return T.boolT(x.k != FpVal::Nan && !x.neg);
      }
    }
    case Op::FpOfFp: {
      FpVal x = V(1);
      if (x.k == FpVal::Nan) return nan();
      if (x.k == FpVal::Inf) return inf(x.neg);
      if (x.k == FpVal::Zero) return zero(x.neg);
      return rnd(x.neg, x.v);
    }
    case Op::FpOfReal: return rnd(false, T[a[1]].num);
    case Op::FpOfUbv: return rnd(false, Rat(bits(1)));
    case Op::FpOfSbv: {
      int w = T.width(a[1]);
      BigInt v = bits(1);
      if (v.bit(unsigned(w - 1))) v = v - BigInt::pow2(unsigned(w));
      return rnd(false, Rat(v));
    }
    case Op::FpToReal: { FpVal x = V(0); return T.num(x.k == FpVal::Fin ? x.v : Rat(), T.realS); }
    case Op::FpToUbv: case Op::FpToSbv: {
      int w = T.sortData(s).a;
      FpVal x = V(1);
      Term bad = T.bvT(BigInt(-1), w);
      if (x.k == FpVal::Nan || x.k == FpVal::Inf) return bad;
      BigInt v = x.k == FpVal::Zero ? BigInt() : rat2int(rm, x.v);
      bool sgn = d.op == Op::FpToSbv;
      BigInt hi = BigInt::pow2(unsigned(sgn ? w - 1 : w)), lo = sgn ? -hi : BigInt();
      return v < lo || v >= hi ? bad : T.bvT(v, w);
    }
    default: throw CannotEval("unsupported floating-point operator");
  }
}

}  // namespace entailer

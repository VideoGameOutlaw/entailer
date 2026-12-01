#include "fpblast.hpp"

#include "eval.hpp"

namespace entailer {

Term FpExpander::AND(Term a, Term b) {
  if (a == T.f_ || b == T.f_) return T.f_;
  if (a == T.t_ || a == b) return b;
  if (b == T.t_) return a;
  return T.mk(Op::And, T.boolS, {a, b});
}

Term FpExpander::special(int eb, int sb, int kind, Term sign) {
  if (kind == 2) return T.bvT((BigInt::pow2(unsigned(eb + 1)) - BigInt(1)) * BigInt::pow2(unsigned(sb - 2)), eb + sb);
  Term e = kind == 1 ? T.bvT(BigInt(-1), eb) : C(0, eb);
  return T.concat(b1(sign), T.concat(e, C(0, sb - 1)));
}

Term FpExpander::bitsOf(Term fp) { return T.mk(Op::FpBits, T.bv(T.sortData(T.sort(fp)).a + T.sortData(T.sort(fp)).b), {fp}); }

static int bitsFor(int n) { int b = 0; while ((1 << b) <= n) b++; return b; }

// Shifts the leading one of sig to the top, adjusting exp. sig is assumed nonzero.
void FpExpander::normalise(Term& sig, Term& exp) {
  int w = T.width(sig), ew = T.width(exp);
  for (int k = bitsFor(w - 1) - 1; k >= 0; k--) {
    int d = 1 << k;
    if (d >= w) continue;
    Term z = isZ(T.extract(sig, w - 1, w - d));
    sig = ITE(z, T.concat(T.extract(sig, w - d - 1, 0), C(0, d)), sig);
    exp = ITE(z, sub(exp, C(d, ew)), exp);
  }
}

FpExpander::Un FpExpander::unpack(Term fp) {
  auto it = un_.find(fp);
  if (it != un_.end()) return it->second;
  int eb = T.sortData(T.sort(fp)).a, sb = T.sortData(T.sort(fp)).b;
  Term b = bitsOf(fp);
  Term e = T.extract(b, eb + sb - 2, sb - 1), m = T.extract(b, sb - 2, 0);
  Un u;
  u.ew = std::max(eb, bitsFor(sb)) + 3;
  Term ones = EQ(e, T.bvT(BigInt(-1), eb)), ez = isZ(e), mz = isZ(m);
  u.sign = bitB(b, eb + sb - 1);
  u.nan = AND(ones, NOT(mz));
  u.inf = AND(ones, mz);
  u.zero = AND(ez, mz);
  int64_t bias = (int64_t(1) << (eb - 1)) - 1;
  Term normE = sub(T.zext(e, u.ew - eb), C(bias, u.ew));
  Term sSig = T.concat(C(0, 1), m), sExp = C(1 - bias, u.ew);
  normalise(sSig, sExp);
  u.exp = ITE(ez, sExp, normE);
  u.sig = ITE(ez, sSig, T.concat(C(1, 1), m));
  return un_[fp] = u;
}

// Right shift that ORs the lost bits into the least significant bit.
Term FpExpander::shrSticky(Term a, Term amount) {
  int w = T.width(a);
  Term amt = amount;
  int aw = T.width(amount);
  if (aw < w) amt = T.zext(amount, w - aw);
  Term wide = a;
  Term lost;
  if (aw > w) {  // saturate
    Term big = NOT(ult(amount, C(w, aw)));
    amt = T.extract(amount, w - 1, 0);
    Term r = T.bvOp(Op::BvLshr, wide, amt);
    lost = NOT(EQ(T.bvOp(Op::BvShl, r, amt), wide));
    Term s = T.bvOp(Op::BvOr, r, T.zext(b1(lost), w - 1));
    return ITE(big, T.zext(b1(NOT(isZ(a))), w - 1), s);
  }
  Term r = T.bvOp(Op::BvLshr, wide, amt);
  lost = NOT(EQ(T.bvOp(Op::BvShl, r, amt), wide));
  return T.bvOp(Op::BvOr, r, w > 1 ? T.zext(b1(lost), w - 1) : b1(lost));
}

Term FpExpander::incr(Term rm, Term sign, Term lsb, Term guard, Term sticky) {
  Term inexact = OR(guard, sticky);
  Term rne = AND(guard, OR(sticky, lsb));
  return ITE(rmIs(rm, 0), rne, ITE(rmIs(rm, 1), guard, ITE(rmIs(rm, 2), AND(NOT(sign), inexact), AND(rmIs(rm, 3), AND(sign, inexact)))));
}

// Rounds sig * 2^(exp-(W-1)), sig nonzero, to a packed (eb,sb) value.
Term FpExpander::round(Term rm, Term sign, Term exp, Term sig, int eb, int sb) {
  if (T.width(sig) < sb + 2) sig = padLow(sig, sb + 2 - T.width(sig));
  int ew = std::max(std::max(T.width(exp), eb + 2), bitsFor(T.width(sig)) + 2) + 2;
  exp = T.sext(exp, ew - T.width(exp));
  normalise(sig, exp);
  int W = T.width(sig);
  int64_t bias = (int64_t(1) << (eb - 1)) - 1, emin = 1 - bias;
  Term low = slt(exp, C(emin, ew));
  Term shifted = shrSticky(sig, sub(C(emin, ew), exp));
  sig = ITE(low, shifted, sig);
  exp = ITE(low, C(emin, ew), exp);
  Term q = T.extract(sig, W - 1, W - sb);
  Term guard = bitB(sig, W - sb - 1), sticky = NOT(isZ(T.extract(sig, W - sb - 2, 0)));
  Term inc = incr(rm, sign, bitB(q, 0), guard, sticky);
  Term r = add(T.zext(q, 1), T.zext(b1(inc), sb));
  Term carry = bitB(r, sb);
  Term man = ITE(carry, C(0, sb - 1), T.extract(r, sb - 2, 0));
  Term e2 = ITE(carry, add(exp, C(1, ew)), exp);
  Term norm = OR(carry, bitB(r, sb - 1));
  Term field = ITE(norm, T.extract(add(e2, C(bias, ew)), eb - 1, 0), C(0, eb));
  Term over = slt(C(bias, ew), e2);
  Term toInf = OR(OR(rmIs(rm, 0), rmIs(rm, 1)), ITE(sign, rmIs(rm, 3), rmIs(rm, 2)));
  Term maxF = T.concat(T.bvT(BigInt::pow2(unsigned(eb)) - BigInt(2), eb), T.bvT(BigInt(-1), sb - 1));
  Term infF = T.concat(T.bvT(BigInt(-1), eb), C(0, sb - 1));
  return T.concat(b1(sign), ITE(over, ITE(toInf, infF, maxF), T.concat(field, man)));
}

// Exact-enough sum of two nonzero values with n-bit normalised significands.
FpExpander::Sum FpExpander::addCore(Term rm, Term sa, Term ea, Term ma, Term sb, Term eb, Term mb) {
  int ew = T.width(ea);
  Term sw = slt(ea, eb);
  Term e1 = ITE(sw, eb, ea), e2 = ITE(sw, ea, eb), m1 = ITE(sw, mb, ma), m2 = ITE(sw, ma, mb);
  Term s1 = ITE(sw, sb, sa), s2 = ITE(sw, sa, sb);
  Term x = T.zext(padLow(m1, 3), 1), y = T.zext(shrSticky(padLow(m2, 3), sub(e1, e2)), 1);
  Term diff = XOR(s1, s2);
  Term r = ITE(diff, sub(x, y), add(x, y));
  Term negv = AND(diff, ult(x, y));
  Term mag = ITE(negv, sub(y, x), r);
  Sum s;
  s.zero = isZ(mag);
  s.sign = ITE(s.zero, rmIs(rm, 3), XOR(s1, negv));
  s.exp = add(e1, C(1, ew));
  s.sig = mag;
  return s;
}

Term FpExpander::lt(Term a, Term b, bool orEq) {
  Un x = unpack(a), y = unpack(b);
  Term p = bitsOf(a), q = bitsOf(b);
  Term bothZero = AND(x.zero, y.zero), ordered = AND(NOT(x.nan), NOT(y.nan));
  Term less = ITE(x.sign, ITE(y.sign, ult(q, p), T.t_), ITE(y.sign, T.f_, ult(p, q)));
  Term r = orEq ? OR(bothZero, OR(less, EQ(p, q))) : AND(NOT(bothZero), less);
  return AND(ordered, r);
}

Term FpExpander::expand(Term t) {
  auto it = cache_.find(t);
  if (it != cache_.end()) return it->second;
  Term r = compute(t);
  return cache_[t] = r;
}

Term FpExpander::compute(Term t) {
  TermData d = T[t];
  if (d.op == Op::Eq && T.kind(d.args[0]) == SK::FP) return EQ(bitsOf(d.args[0]), bitsOf(d.args[1]));
  if (d.op == Op::Eq && T.kind(d.args[0]) == SK::RM) {
    Terms b;
    for (Term x : d.args) b.push_back(T.op(x) == Op::RmConst ? C(T[x].p0, 3) : T.mk(Op::RmBits, T.bv(3), {x}));
    return EQ(b[0], b[1]);
  }
  if (d.op == Op::FpLt) return lt(d.args[0], d.args[1], false);
  if (d.op == Op::FpLeq) return lt(d.args[0], d.args[1], true);
  if (d.op == Op::FpEq) {
    Un x = unpack(d.args[0]), y = unpack(d.args[1]);
    return AND(AND(NOT(x.nan), NOT(y.nan)), OR(AND(x.zero, y.zero), EQ(bitsOf(d.args[0]), bitsOf(d.args[1]))));
  }
  if (d.op == Op::FpIs) {
    int eb = T.sortData(T.sort(d.args[0])).a, sb = T.sortData(T.sort(d.args[0])).b;
    Un x = unpack(d.args[0]);
    Term ez = isZ(T.extract(bitsOf(d.args[0]), eb + sb - 2, sb - 1));
    switch (d.p0) {
      case 0: return AND(NOT(ez), AND(NOT(x.inf), NOT(x.nan)));
      case 1: return AND(ez, NOT(x.zero));
      case 2: return x.zero;
      case 3: return x.inf;
      case 4: return x.nan;
      case 5: return AND(x.sign, NOT(x.nan));
      default: return AND(NOT(x.sign), NOT(x.nan));
    }
  }
  if (d.op == Op::RmBits) {
    Term x = d.args[0];
    if (T.op(x) == Op::RmConst) return C(T[x].p0, 3);
    if (T.op(x) == Op::Ite) return ITE(T.arg(x, 0), T.mk(Op::RmBits, T.bv(3), {T.arg(x, 1)}), T.mk(Op::RmBits, T.bv(3), {T.arg(x, 2)}));
    return -1;
  }
  if (d.op == Op::FpToUbv || d.op == Op::FpToSbv) {
    Term rm = d.args[0];
    Un x = unpack(d.args[1]);
    int w = T.sortData(d.sort).a, sb = T.width(x.sig), F = sb + 1;
    int W = w + 2 + F;
    int ew = std::max(x.ew, bitsFor(w) + 3);
    Term e = T.sext(x.exp, ew - x.ew);
    Term tooBig = slt(C(w, ew), e), tiny = slt(e, C(-1, ew));
    Term amt = add(e, C(2, ew));
    Term wide = T.zext(x.sig, W - sb);
    Term amtW = ew < W ? T.zext(amt, W - ew) : T.extract(amt, W - 1, 0);
    Term V = T.bvOp(Op::BvShl, wide, amtW);
    Term I = ITE(tiny, C(0, w + 2), T.extract(V, W - 1, F));
    Term guard = AND(NOT(tiny), bitB(V, F - 1));
    Term sticky = OR(tiny, NOT(isZ(T.extract(V, F - 2, 0))));
    Term inc = incr(rm, x.sign, bitB(I, 0), guard, sticky);
    Term J = add(I, T.zext(b1(inc), w + 1));
    Term val = ITE(x.sign, T.mk(Op::BvNeg, T.sort(J), {J}), J);
    Term ok;
    if (d.op == Op::FpToUbv) ok = ITE(x.sign, isZ(J), ult(J, T.bvT(BigInt::pow2(unsigned(w)), w + 2)));
    else ok = ITE(x.sign, NOT(ult(T.bvT(BigInt::pow2(unsigned(w - 1)), w + 2), J)), ult(J, T.bvT(BigInt::pow2(unsigned(w - 1)), w + 2)));
    Term bad = OR(OR(x.nan, x.inf), AND(NOT(x.zero), OR(tooBig, NOT(ok))));
    return ITE(bad, T.bvT(BigInt(-1), w), ITE(x.zero, C(0, w), T.extract(val, w - 1, 0)));
  }
  if (d.op != Op::FpBits) return -1;
  Term f = d.args[0];
  TermData g = T[f];
  int eb = T.sortData(g.sort).a, sb = T.sortData(g.sort).b;
  auto nan = [&] { return special(eb, sb, 2, T.f_); };
  auto inf = [&](Term s) { return special(eb, sb, 1, s); };
  auto zero = [&](Term s) { return special(eb, sb, 0, s); };
  auto canon = [&](Term b) {
    Term e = T.extract(b, eb + sb - 2, sb - 1), m = T.extract(b, sb - 2, 0);
    return ITE(AND(EQ(e, T.bvT(BigInt(-1), eb)), NOT(isZ(m))), nan(), b);
  };
  switch (g.op) {
    case Op::FpConst: return T.bvT(g.num.num(), eb + sb);
    case Op::Ite: return ITE(g.args[0], bitsOf(g.args[1]), bitsOf(g.args[2]));
    case Op::FpMk: return canon(T.concat(g.args[0], T.concat(g.args[1], g.args[2])));
    case Op::FpOfBv: return canon(g.args[0]);
    case Op::FpAbs: case Op::FpNeg: {
      Un x = unpack(g.args[0]);
      Term b = bitsOf(g.args[0]);
      Term s = g.op == Op::FpAbs ? C(0, 1) : T.mk(Op::BvNot, T.bv(1), {T.extract(b, eb + sb - 1, eb + sb - 1)});
      return ITE(x.nan, b, T.concat(s, T.extract(b, eb + sb - 2, 0)));
    }
    case Op::FpMin: {
      Term a = g.args[0], b = g.args[1];
      return ITE(unpack(a).nan, bitsOf(b), ITE(unpack(b).nan, bitsOf(a), ITE(lt(a, b, false), bitsOf(a), bitsOf(b))));
    }
    case Op::FpMax: {
      Term a = g.args[0], b = g.args[1];
      return ITE(unpack(a).nan, bitsOf(b), ITE(unpack(b).nan, bitsOf(a), ITE(lt(b, a, false), bitsOf(a), bitsOf(b))));
    }
    case Op::FpAdd: case Op::FpSub: {
      Term rm = g.args[0];
      Un x = unpack(g.args[1]), y = unpack(g.args[2]);
      Term ys = g.op == Op::FpSub ? NOT(y.sign) : y.sign;
      Sum s = addCore(rm, x.sign, x.exp, x.sig, ys, y.exp, y.sig);
      Term fin = ITE(s.zero, zero(s.sign), round(rm, s.sign, s.exp, s.sig, eb, sb));
      Term yb = T.concat(b1(ys), T.extract(bitsOf(g.args[2]), eb + sb - 2, 0));
      Term zz = zero(ITE(XOR(x.sign, ys), rmIs(rm, 3), x.sign));
      Term r = ITE(x.zero, ITE(y.zero, zz, yb), ITE(y.zero, bitsOf(g.args[1]), fin));
      r = ITE(x.inf, inf(x.sign), ITE(y.inf, inf(ys), r));
      return ITE(OR(OR(x.nan, y.nan), AND(AND(x.inf, y.inf), XOR(x.sign, ys))), nan(), r);
    }
    case Op::FpMul: {
      Un x = unpack(g.args[1]), y = unpack(g.args[2]);
      Term s = XOR(x.sign, y.sign);
      Term p = T.bvOp(Op::BvMul, T.zext(x.sig, sb), T.zext(y.sig, sb));
      Term e = add(T.sext(add(T.sext(x.exp, 1), T.sext(y.exp, 1)), 1), C(1, x.ew + 2));
      Term r = ITE(OR(x.zero, y.zero), zero(s), round(g.args[0], s, e, p, eb, sb));
      r = ITE(OR(x.inf, y.inf), inf(s), r);
      return ITE(OR(OR(x.nan, y.nan), OR(AND(x.inf, y.zero), AND(x.zero, y.inf))), nan(), r);
    }
    case Op::FpDiv: {
      Un x = unpack(g.args[1]), y = unpack(g.args[2]);
      Term s = XOR(x.sign, y.sign);
      int W = 2 * sb + 2;
      Term num = padLow(x.sig, sb + 2), den = T.zext(y.sig, W - sb);
      Term q = T.extract(T.bvOp(Op::BvUdiv, num, den), sb + 2, 0);
      Term st = NOT(isZ(T.bvOp(Op::BvUrem, num, den)));
      Term e = sub(T.sext(x.exp, 1), T.sext(y.exp, 1));
      Term r = round(g.args[0], s, e, T.concat(q, b1(st)), eb, sb);
      r = ITE(OR(x.zero, y.inf), zero(s), r);
      r = ITE(OR(x.inf, y.zero), inf(s), r);
      return ITE(OR(OR(x.nan, y.nan), OR(AND(x.inf, y.inf), AND(x.zero, y.zero))), nan(), r);
    }
    case Op::FpFma: {
      Term rm = g.args[0];
      Un x = unpack(g.args[1]), y = unpack(g.args[2]), z = unpack(g.args[3]);
      Term s = XOR(x.sign, y.sign);
      Term p = T.bvOp(Op::BvMul, T.zext(x.sig, sb), T.zext(y.sig, sb));
      int ew = x.ew + 2;
      Term e = add(add(T.sext(x.exp, 2), T.sext(y.exp, 2)), C(1, ew));
      Term top = bitB(p, 2 * sb - 1);
      Term ps = ITE(top, p, T.concat(T.extract(p, 2 * sb - 2, 0), C(0, 1)));
      e = ITE(top, e, sub(e, C(1, ew)));
      Sum u = addCore(rm, s, e, ps, z.sign, T.sext(z.exp, 2), padLow(z.sig, sb));
      Term fin = ITE(u.zero, zero(u.sign), round(rm, u.sign, u.exp, u.sig, eb, sb));
      Term prod = round(rm, s, e, ps, eb, sb);
      Term pz = OR(x.zero, y.zero);
      Term zz = zero(ITE(XOR(s, z.sign), rmIs(rm, 3), s));
      Term r = ITE(pz, ITE(z.zero, zz, bitsOf(g.args[3])), ITE(z.zero, prod, fin));
      Term pi = OR(x.inf, y.inf);
      r = ITE(pi, inf(s), ITE(z.inf, inf(z.sign), r));
      Term bad = OR(OR(x.nan, OR(y.nan, z.nan)), OR(OR(AND(x.inf, y.zero), AND(x.zero, y.inf)), AND(AND(pi, z.inf), XOR(s, z.sign))));
      return ITE(bad, nan(), r);
    }
    case Op::FpSqrt: {
      Un x = unpack(g.args[1]);
      Term odd = bitB(x.exp, 0);
      int W = 2 * sb + 4, R = sb + 5;
      Term base = padLow(T.zext(x.sig, W - sb - (sb + 3)), sb + 3);
      Term X = ITE(odd, T.concat(T.extract(base, W - 2, 0), C(0, 1)), base);
      Term rem = C(0, R), res = C(0, R);
      for (int i = W / 2 - 1; i >= 0; i--) {
        rem = T.concat(T.extract(rem, R - 3, 0), T.extract(X, 2 * i + 1, 2 * i));
        Term tr = T.concat(T.extract(res, R - 3, 0), C(1, 2));
        Term ge = NOT(ult(rem, tr));
        rem = ITE(ge, sub(rem, tr), rem);
        res = T.concat(T.extract(res, R - 2, 0), b1(ge));
      }
      Term sig = T.concat(T.extract(res, sb + 1, 0), b1(NOT(isZ(rem))));
      Term e = T.bvOp(Op::BvAshr, x.exp, C(1, x.ew));
      Term r = round(g.args[0], T.f_, e, sig, eb, sb);
      r = ITE(OR(x.zero, AND(x.inf, NOT(x.sign))), bitsOf(g.args[1]), r);
      return ITE(OR(x.nan, AND(x.sign, NOT(x.zero))), nan(), r);
    }
    case Op::FpRem: {
      if (eb > 8) { unsupported = true; return -1; }
      Un x = unpack(g.args[0]), y = unpack(g.args[1]);
      int ew = x.ew + 1, R = sb + 1;
      Term D = sub(T.sext(x.exp, 1), T.sext(y.exp, 1));
      Term Y = T.zext(y.sig, 1), X = T.zext(x.sig, 1), r = C(0, R), q = T.f_;
      int dmax = (1 << eb) - 3 + sb;
      for (int i = dmax; i >= 0; i--) {
        Term start = EQ(D, C(i, ew)), active = NOT(slt(D, C(i, ew)));
        Term n = ITE(start, X, T.concat(T.extract(r, R - 2, 0), C(0, 1)));
        Term ge = NOT(ult(n, Y));
        r = ITE(active, ITE(ge, sub(n, Y), n), r);
        q = ITE(active, ge, q);
      }
      Term neg1 = slt(D, C(0, ew));
      Term r2 = T.zext(ITE(neg1, X, T.concat(T.extract(r, R - 2, 0), C(0, 1))), 1), y2 = T.zext(Y, 1);
      Term flip = OR(ult(y2, r2), AND(EQ(y2, r2), AND(NOT(neg1), q)));
      Term mag = ITE(flip, sub(T.concat(T.extract(y2, R - 1, 0), C(0, 1)), r2), r2);
      Term s = XOR(x.sign, flip);
      Term e = add(sub(T.sext(y.exp, 1), C(sb, ew)), C(R, ew));
      Term res = ITE(isZ(mag), zero(x.sign), round(T.mk(Op::RmConst, T.rmS, {}, 0), s, e, mag, eb, sb));
      res = ITE(slt(D, C(-1, ew)), bitsOf(g.args[0]), res);
      res = ITE(OR(y.inf, x.zero), bitsOf(g.args[0]), res);
      return ITE(OR(OR(x.nan, y.nan), OR(x.inf, y.zero)), nan(), res);
    }
    case Op::FpRti: {
      Term rm = g.args[0];
      Un x = unpack(g.args[1]);
      Term big = NOT(slt(x.exp, C(sb - 1, x.ew)));
      Term sh = sub(C(sb - 1, x.ew), x.exp);
      Term v = shrSticky(padLow(x.sig, 2), sh);
      Term I = T.extract(v, sb + 1, 2);
      Term inc = incr(rm, x.sign, bitB(I, 0), bitB(v, 1), bitB(v, 0));
      Term J = add(T.zext(I, 1), T.zext(b1(inc), sb));
      Term r = ITE(isZ(J), zero(x.sign), round(rm, x.sign, C(sb, std::max(x.ew, bitsFor(sb) + 2)), J, eb, sb));
      return ITE(OR(OR(x.zero, x.inf), big), bitsOf(g.args[1]), ITE(x.nan, nan(), r));
    }
    case Op::FpOfFp: {
      Un x = unpack(g.args[1]);
      Term r = round(g.args[0], x.sign, x.exp, x.sig, eb, sb);
      return ITE(x.nan, nan(), ITE(x.inf, inf(x.sign), ITE(x.zero, zero(x.sign), r)));
    }
    case Op::FpOfUbv: case Op::FpOfSbv: {
      Term v = g.args[1];
      int w = T.width(v);
      Term s = g.op == Op::FpOfSbv ? bitB(v, w - 1) : T.f_;
      Term mag = ITE(s, T.mk(Op::BvNeg, T.sort(v), {v}), v);
      return ITE(isZ(v), zero(T.f_), round(g.args[0], s, C(w - 1, bitsFor(w) + 2), mag, eb, sb));
    }
    case Op::FpOfReal: {
      if (T.op(g.args[1]) != Op::Num) {
        Model m;
        Evaluator ev(T, m);
        Term v = -1;
        try { v = ev.eval(g.args[1]); } catch (Error&) {}
        std::vector<Term> st{g.args[1]};
        while (!st.empty()) {
          Term u = st.back();
          st.pop_back();
          Op o = T.op(u);
          if (!(o == Op::Num || o == Op::Add || o == Op::Mul || o == Op::ToReal || (o == Op::RDiv && T.op(T.arg(u, 1)) == Op::Num && !T[T.arg(u, 1)].num.isZero()))) v = -1;
          for (Term a : T[u].args) st.push_back(a);
        }
        if (v < 0) { unsupported = true; return -1; }
        return bitsOf(T.mk(Op::FpOfReal, g.sort, {g.args[0], v}));
      }
      Term r = -1;
      for (int k = 4; k >= 0; k--) {
        BigInt b = fpRound(k, false, T[g.args[1]].num, eb, sb);
        Term c = T.bvT(b, eb + sb);
        r = r < 0 ? c : ITE(rmIs(g.args[0], k), c, r);
      }
      return r;
    }
    default: return -1;
  }
}

}  // namespace entailer

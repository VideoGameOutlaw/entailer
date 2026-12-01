#include "bitblast.hpp"

namespace entailer {

Lit BitBlaster::gate(int kind, std::vector<Lit> in) {
  std::vector<int> key{kind};
  key.insert(key.end(), in.begin(), in.end());
  auto it = gates_.find(key);
  if (it != gates_.end()) return it->second;
  int v = S.newVar();
  Lit o = mkLit(v);
  gates_[key] = o;
  if (P.on) P.gates.push_back({v, kind, in});
  auto cl = [&](std::vector<Lit> c) { int pid = P.add("gate", c); S.addClause(std::move(c), pid); };
  Lit a = in[0], b = in[1];
  if (kind == 0) { cl({neg(o), a}); cl({neg(o), b}); cl({o, neg(a), neg(b)}); }
  else if (kind == 1) { cl({neg(o), a, b}); cl({neg(o), neg(a), neg(b)}); cl({o, neg(a), b}); cl({o, a, neg(b)}); }
  else if (kind == 2) {
    Lit c = in[2];  // a ? b : c
    cl({neg(o), neg(a), b}); cl({neg(o), a, c}); cl({o, neg(a), neg(b)}); cl({o, a, neg(c)});
    cl({neg(o), b, c}); cl({o, neg(b), neg(c)});
  } else {
    Lit c = in[2];
    cl({neg(o), a, b}); cl({neg(o), a, c}); cl({neg(o), b, c});
    cl({o, neg(a), neg(b)}); cl({o, neg(a), neg(c)}); cl({o, neg(b), neg(c)});
  }
  return o;
}
Lit BitBlaster::andG(Lit a, Lit b) {
  if (a == falseLit() || b == falseLit() || a == neg(b)) return falseLit();
  if (a == trueLit || a == b) return b;
  if (b == trueLit) return a;
  if (a > b) std::swap(a, b);
  return gate(0, {a, b});
}
Lit BitBlaster::xorG(Lit a, Lit b) {
  if (a == falseLit()) return b;
  if (b == falseLit()) return a;
  if (a == trueLit) return neg(b);
  if (b == trueLit) return neg(a);
  if (a == b) return falseLit();
  if (a == neg(b)) return trueLit;
  int flip = int(sign(a)) ^ int(sign(b));
  a = mkLit(var(a));
  b = mkLit(var(b));
  if (a > b) std::swap(a, b);
  return gate(1, {a, b}) ^ flip;
}
Lit BitBlaster::iteG(Lit c, Lit a, Lit b) {
  if (c == trueLit || a == b) return a;
  if (c == falseLit()) return b;
  if (a == trueLit) return orG(c, b);
  if (a == falseLit()) return andG(neg(c), b);
  if (b == trueLit) return orG(neg(c), a);
  if (b == falseLit()) return andG(c, a);
  if (a == neg(b)) return xorG(neg(c), a);
  if (sign(c)) { c = neg(c); std::swap(a, b); }
  return gate(2, {c, a, b});
}
Lit BitBlaster::majG(Lit a, Lit b, Lit c) {
  if (a == falseLit()) return andG(b, c);
  if (b == falseLit()) return andG(a, c);
  if (c == falseLit()) return andG(a, b);
  if (a == trueLit) return orG(b, c);
  if (b == trueLit) return orG(a, c);
  if (c == trueLit) return orG(a, b);
  if (a == b) return a;
  if (a == c) return a;
  if (b == c) return b;
  if (a == neg(b)) return c;
  if (a == neg(c)) return b;
  if (b == neg(c)) return a;
  std::vector<Lit> in{a, b, c};
  std::sort(in.begin(), in.end());
  return gate(3, in);
}
Lit BitBlaster::orAll(const Bits& b) {
  Lit r = falseLit();
  for (Lit l : b) r = orG(r, l);
  return r;
}
Bits BitBlaster::add(const Bits& a, const Bits& b, Lit c) {
  Bits r;
  for (size_t i = 0; i < a.size(); i++) {
    Lit x = xorG(a[i], b[i]);
    r.push_back(xorG(x, c));
    if (i + 1 < a.size()) c = majG(a[i], b[i], c);
  }
  return r;
}
static Bits inv(Bits a) { for (Lit& l : a) l = neg(l); return a; }
Bits BitBlaster::negate(const Bits& a) { return add(inv(a), Bits(a.size(), falseLit()), trueLit); }
Bits BitBlaster::mux(Lit c, const Bits& a, const Bits& b) {
  Bits r;
  for (size_t i = 0; i < a.size(); i++) r.push_back(iteG(c, a[i], b[i]));
  return r;
}
Bits BitBlaster::mul(const Bits& a0, const Bits& b0) {
  // Use the operand with more constant-zero bits as the multiplier.
  auto zeros = [&](const Bits& x) { return std::count(x.begin(), x.end(), falseLit()); };
  const Bits &a = zeros(a0) > zeros(b0) ? a0 : b0, &b = zeros(a0) > zeros(b0) ? b0 : a0;
  size_t w = a.size();
  Bits acc(w, falseLit());
  for (size_t i = 0; i < w; i++) {
    if (a[i] == falseLit()) continue;
    Bits row(w, falseLit());
    for (size_t j = 0; i + j < w; j++) row[i + j] = andG(a[i], b[j]);
    acc = add(acc, row, falseLit());
  }
  return acc;
}
std::pair<Bits, Bits> BitBlaster::divmod(const Bits& a, const Bits& b) {
  auto it = bitDivs_.find({a, b});
  if (it != bitDivs_.end()) return it->second;
  size_t w = a.size();
  Bits r(w + 1, falseLit()), q(w), d = b;
  d.push_back(falseLit());
  for (size_t i = w; i--;) {
    Bits s{a[i]};
    s.insert(s.end(), r.begin(), r.end() - 1);
    Lit ge = neg(ult(s, d, false));
    q[i] = ge;
    r = mux(ge, add(s, inv(d), trueLit), s);
  }
  r.pop_back();
  return bitDivs_[{a, b}] = {q, r};
}
Bits BitBlaster::shift(const Bits& a, const Bits& b, int kind, Lit fill) {
  size_t w = a.size();
  Bits r = a, high;
  for (size_t k = 0; k < b.size(); k++) {
    if (k >= 31 || (size_t(1) << k) >= w) { high.push_back(b[k]); continue; }
    size_t d = size_t(1) << k;
    Bits s(w, fill);
    for (size_t i = 0; i < w; i++) {
      if (kind == 0 && i >= d) s[i] = r[i - d];
      if (kind != 0 && i + d < w) s[i] = r[i + d];
    }
    r = mux(b[k], s, r);
  }
  return mux(orAll(high), Bits(w, fill), r);
}
Lit BitBlaster::ult(const Bits& a, const Bits& b, bool orEqual) {
  Lit c = orEqual ? trueLit : falseLit();
  for (size_t i = 0; i < a.size(); i++) c = majG(neg(a[i]), b[i], c);
  return c;
}
Lit BitBlaster::eq(const Bits& a, const Bits& b) {
  Lit r = trueLit;
  for (size_t i = 0; i < a.size(); i++) r = andG(r, neg(xorG(a[i], b[i])));
  return r;
}

const Bits& BitBlaster::bits(Term t) {
  auto it = cache_.find(t);
  if (it != cache_.end()) return it->second;
  Bits b = compute(t);
  if (P.on) P.blasts.push_back({t, b});
  return cache_[t] = b;
}

Bits BitBlaster::compute(Term t) {
  TermData d = T[t];
  int w = T.width(t);
  Term ex = expand ? expand(t) : -1;
  if (ex >= 0) return bits(ex);
  auto A = [&](int i) { return bits(d.args[size_t(i)]); };
  switch (d.op) {
    case Op::BvConst: {
      Bits r;
      for (int i = 0; i < w; i++) r.push_back(d.num.num().bit(unsigned(i)) ? trueLit : falseLit());
      return r;
    }
    case Op::Ite: return mux(litOf(d.args[0]), A(1), A(2));
    case Op::BvNot: return inv(A(0));
    case Op::BvNeg: return negate(A(0));
    case Op::BvAnd: case Op::BvOr: case Op::BvXor: {
      Bits a = A(0), b = A(1);
      for (size_t i = 0; i < a.size(); i++)
        a[i] = d.op == Op::BvAnd ? andG(a[i], b[i]) : d.op == Op::BvOr ? orG(a[i], b[i]) : xorG(a[i], b[i]);
      return a;
    }
    case Op::BvAdd: return add(A(0), A(1), falseLit());
    case Op::BvSub: return add(A(0), inv(A(1)), trueLit);
    case Op::BvMul: return mul(A(0), A(1));
    case Op::BvUdiv: return divmod(A(0), A(1)).first;
    case Op::BvUrem: return divmod(A(0), A(1)).second;
    case Op::BvSdiv: case Op::BvSrem: case Op::BvSmod: {
      Bits a = A(0), b = A(1);
      Lit sa = a.back(), sb = b.back();
      auto qr = divmod(mux(sa, negate(a), a), mux(sb, negate(b), b));
      if (d.op == Op::BvSdiv) return mux(xorG(sa, sb), negate(qr.first), qr.first);
      Bits sr = mux(sa, negate(qr.second), qr.second);
      if (d.op == Op::BvSrem) return sr;
      Lit adj = andG(orAll(qr.second), xorG(sa, sb));
      Bits m = mux(adj, add(sr, b, falseLit()), sr);
      return m;
    }
    case Op::BvShl: return shift(A(0), A(1), 0, falseLit());
    case Op::BvLshr: return shift(A(0), A(1), 1, falseLit());
    case Op::BvAshr: { Bits a = A(0); return shift(a, A(1), 2, a.back()); }
    case Op::Concat: { Bits r = A(1), h = A(0); r.insert(r.end(), h.begin(), h.end()); return r; }
    case Op::Extract: { Bits a = A(0); return Bits(a.begin() + d.p1, a.begin() + d.p0 + 1); }
    case Op::Zext: { Bits a = A(0); a.resize(size_t(w), falseLit()); return a; }
    case Op::Sext: { Bits a = A(0); Lit s = a.back(); a.resize(size_t(w), s); return a; }
    default: {
      Bits r;
      for (int i = 0; i < w; i++) r.push_back(leafBit(t, i));
      return r;
    }
  }
}

Lit BitBlaster::pred(Term t) {
  TermData d = T[t];
  Bits a = bits(d.args[0]), b = bits(d.args[1]);
  Lit r;
  switch (d.op) {
    case Op::Eq: r = eq(a, b); break;
    case Op::BvUlt: r = ult(a, b, false); break;
    case Op::BvUle: r = ult(a, b, true); break;
    default: {
      a.back() = neg(a.back());
      b.back() = neg(b.back());
      r = ult(a, b, d.op == Op::BvSle);
    }
  }
  if (P.on) P.blasts.push_back({t, {r}});
  return r;
}

}  // namespace entailer

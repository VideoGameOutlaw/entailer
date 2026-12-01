#include "eval.hpp"

namespace entailer {

int64_t cardinality(const TermTable& T, Sort s, int64_t cap) {
  const SortData& d = T.sortData(s);
  switch (d.kind) {
    case SK::Bool: return 2;
    case SK::RM: return 5;
    case SK::BV: return d.a < 40 && (int64_t(1) << d.a) <= cap ? int64_t(1) << d.a : 0;
    case SK::Data: {
      const Datatype& D = T.dt(s);
      int64_t n = 0;
      for (int c : D.ctors) {
        int64_t p = 1;
        for (Sort a : T.func(c).args) {
          if (T.sortData(a).kind == SK::Data && T.dt(a).rank >= D.rank) return 0;  // possibly recursive
          int64_t k = cardinality(T, a, cap);
          if (!k) return 0;
          p *= k;
          if (p > cap) return 0;
        }
        n += p;
      }
      return n <= cap ? n : 0;
    }
    default: return 0;
  }
}

Terms allValues(TermTable& T, Sort s) {
  SortData d = T.sortData(s);
  Terms r;
  if (d.kind == SK::Bool) r = {T.f_, T.t_};
  else if (d.kind == SK::RM) for (int i = 0; i < 5; i++) r.push_back(T.mk(Op::RmConst, T.rmS, {}, i));
  else if (d.kind == SK::BV) for (int64_t i = 0; i < (int64_t(1) << d.a); i++) r.push_back(T.bvT(BigInt(i), d.a));
  else if (d.kind == SK::Data) {
    for (int c : T.dt(s).ctors) {
      std::vector<Terms> parts{{}};
      for (Sort a : T.func(c).args) {
        std::vector<Terms> next;
        for (Term v : allValues(T, a))
          for (auto p : parts) { p.push_back(v); next.push_back(p); }
        parts = next;
      }
      for (auto& p : parts) r.push_back(T.app(c, p));
    }
  }
  return r;
}

Term arraySelect(TermTable& T, Term arr, Term idx) {
  while (T.op(arr) == Op::Store) {
    if (T.arg(arr, 1) == idx) return T.arg(arr, 2);
    arr = T.arg(arr, 0);
  }
  return T.arg(arr, 0);
}

// Canonical array values: constant base, stores in increasing index id, none equal to the base value.
static Term buildArray(TermTable& T, Sort s, Term def, std::map<Term, Term> m) {
  int64_t card = cardinality(T, T.sortData(s).a, 4096);
  if (card && int64_t(m.size()) == card) {
    def = m.begin()->second;
    for (auto& [k, v] : m) def = std::min(def, v);
  } else if (card) {
    // Some index keeps the default; a full table may still be reachable with a different base.
    std::map<Term, Term> full;
    for (Term i : allValues(T, T.sortData(s).a)) full[i] = m.count(i) ? m[i] : def;
    m = full;
    for (auto& [k, v] : m) def = std::min(def, v);
  }
  Term r = T.mk(Op::ConstArr, s, {def});
  for (auto& [k, v] : m)
    if (v != def) r = T.mk(Op::Store, s, {r, k, v});
  return r;
}

Term normalizeStore(TermTable& T, Term arr, Term idx, Term val) {
  std::map<Term, Term> m;
  Term a = arr;
  for (; T.op(a) == Op::Store; a = T.arg(a, 0)) m.emplace(T.arg(a, 1), T.arg(a, 2));
  Term def = T.arg(a, 0);
  if (idx >= 0) m[idx] = val;
  for (auto it = m.begin(); it != m.end();) it = it->second == def ? m.erase(it) : std::next(it);
  return buildArray(T, T.sort(arr), def, m);
}

Term Evaluator::eval(Term t) {
  auto it = cache_.find(t);
  if (it != cache_.end()) return it->second;
  if (++steps_ > stepLimit) throw CannotEval("evaluation step limit");
  Term r = compute(t);
  cache_[t] = r;
  return r;
}

Term Evaluator::evalForall(Term t) {
  Terms args = T[t].args;
  Term body = args.back();
  args.pop_back();
  std::vector<Terms> doms;
  for (Term v : args) {
    auto d = M.domain.find(T.sort(v));
    if (d != M.domain.end()) doms.push_back(d->second);
    else if (cardinality(T, T.sort(v), 4096)) doms.push_back(allValues(T, T.sort(v)));
    else throw CannotEval("quantifier over an infinite sort");
  }
  std::vector<size_t> ix(args.size());
  Model sub = M;
  for (;;) {
    for (size_t i = 0; i < args.size(); i++) sub.leaf[args[i]] = doms[i][ix[i]];
    Evaluator e(T, sub);
    e.stepLimit = stepLimit - steps_;
    Term v = e.eval(body);
    steps_ += e.steps_;
    if (v == T.f_) return T.f_;
    size_t i = 0;
    while (i < ix.size() && ++ix[i] == doms[i].size()) ix[i++] = 0;
    if (i == ix.size()) return T.t_;
  }
}

Term Evaluator::compute(Term t) {
  auto lf = M.leaf.find(t);
  if (lf != M.leaf.end()) return lf->second;
  TermData d = T[t];
  switch (d.op) {
    case Op::True: case Op::False: case Op::Num: case Op::BvConst: case Op::FpConst: case Op::RmConst: case Op::StrConst: case Op::UVal:
      return t;
    case Op::Forall: return evalForall(t);
    case Op::BVar: throw CannotEval("unbound variable");
    case Op::And:
      for (Term a : d.args) if (eval(a) == T.f_) return T.f_;
      return T.t_;
    case Op::Or:
      for (Term a : d.args) if (eval(a) == T.t_) return T.t_;
      return T.f_;
    case Op::Ite: return eval(eval(d.args[0]) == T.t_ ? d.args[1] : d.args[2]);
    case Op::InRe: {
      Term s = eval(d.args[0]);
      return T.boolT(reMatch(T, d.args[1], T[s].s));
    }
    default: break;
  }
  Terms a;
  for (Term x : d.args) a.push_back(eval(x));
  auto N = [&](size_t i) -> const Rat& { return T[a[i]].num; };
  auto apply0 = [&](const char* nm, Sort s) {
    int f = T.internalFunc(nm, {s}, s);
    auto it = M.funcs.find(f);
    if (it == M.funcs.end()) return T.num(Rat(0), s);
    auto e = it->second.table.find({a[0]});
    if (e != it->second.table.end()) return e->second;
    return it->second.def >= 0 ? it->second.def : T.num(Rat(0), s);
  };
  switch (d.op) {
    case Op::Not: return T.boolT(a[0] == T.f_);
    case Op::Xor: return T.boolT(a[0] != a[1]);
    case Op::Eq: return T.boolT(a[0] == a[1]);
    case Op::Add: { Rat r; for (size_t i = 0; i < a.size(); i++) r += N(i); return T.num(r, d.sort); }
    case Op::Mul: { Rat r = 1; for (size_t i = 0; i < a.size(); i++) r = r * N(i); return T.num(r, d.sort); }
    case Op::Le: return T.boolT(N(0) <= N(1));
    case Op::Lt: return T.boolT(N(0) < N(1));
    case Op::RDiv: return N(1).isZero() ? apply0("@rdiv0", d.sort) : T.num(N(0) / N(1), d.sort);
    case Op::IDiv: case Op::Mod: {
      if (N(1).isZero()) return apply0(d.op == Op::IDiv ? "@div0" : "@mod0", d.sort);
      BigInt x = N(0).num(), y = N(1).num(), m = BigInt::floorMod(x, y.abs());
      return T.intT(d.op == Op::Mod ? m : (x - m) / y);
    }
    case Op::ToInt: return T.intT(N(0).floor());
    case Op::ToReal: return T.num(N(0), T.realS);
    case Op::App: case Op::Sel: {
      if (d.op == Op::Sel && T[a[0]].p0 == T.func(d.p0).ctor) return T.arg(a[0], T.func(d.p0).index);
      auto it = M.funcs.find(d.p0);
      if (it != M.funcs.end()) {
        auto e = it->second.table.find(a);
        if (e != it->second.table.end()) return e->second;
        if (it->second.def >= 0) return it->second.def;
      }
      return T.defaultValue(d.sort);
    }
    case Op::Ctor: return T.app(d.p0, a);
    case Op::Test: return T.boolT(T[a[0]].p0 == T.func(d.p0).ctor);
    case Op::Select: return arraySelect(T, a[0], a[1]);
    case Op::Store: return normalizeStore(T, a[0], a[1], a[2]);
    case Op::ConstArr: return normalizeStore(T, T.mk(Op::ConstArr, d.sort, a), -1, -1);
    case Op::ArrDiff: throw CannotEval("array witness without a value");
    default: break;
  }
  if (d.op >= Op::BvNot && d.op <= Op::BvBit) return evalBv(t, a);
  if (d.op >= Op::FpMk && d.op <= Op::RmBits) return evalFp(t, a);
  return evalStr(t, a);
}

Term Evaluator::evalBv(Term t, const Terms& a) {
  const TermData& d = T[t];
  int w = T.kind(a[0]) == SK::BV ? T.width(a[0]) : 0;
  BigInt x = T[a[0]].num.num(), y = a.size() > 1 ? T[a[1]].num.num() : BigInt();
  BigInt M2 = BigInt::pow2(unsigned(w));
  auto sg = [&](const BigInt& v) { return v.bit(unsigned(w - 1)) ? v - M2 : v; };
  auto bitwise = [&](auto&& f) {
    BigInt r;
    for (int i = w; i--;) r = r + r + BigInt(int(f(x.bit(unsigned(i)), y.bit(unsigned(i)))));
    return T.bvT(r, w);
  };
  auto shift = [&]() { return y >= BigInt(w) ? w : int(y.i64()); };
  switch (d.op) {
    case Op::BvNot: return T.bvT(M2 - BigInt(1) - x, w);
    case Op::BvNeg: return T.bvT(-x, w);
    case Op::BvAnd: return bitwise([](bool p, bool q) { return p && q; });
    case Op::BvOr: return bitwise([](bool p, bool q) { return p || q; });
    case Op::BvXor: return bitwise([](bool p, bool q) { return p != q; });
    case Op::BvAdd: return T.bvT(x + y, w);
    case Op::BvSub: return T.bvT(x - y, w);
    case Op::BvMul: return T.bvT(x * y, w);
    case Op::BvUdiv: return T.bvT(y.isZero() ? M2 - BigInt(1) : x / y, w);
    case Op::BvUrem: return T.bvT(y.isZero() ? x : x % y, w);
    case Op::BvSdiv: { BigInt p = sg(x), q = sg(y); return T.bvT(q.isZero() ? BigInt(p.sgn() < 0 ? 1 : -1) : p / q, w); }
    case Op::BvSrem: { BigInt p = sg(x), q = sg(y); return T.bvT(q.isZero() ? p : p % q, w); }
    case Op::BvSmod: { BigInt p = sg(x), q = sg(y); return T.bvT(q.isZero() ? p : BigInt::floorMod(p, q), w); }
    case Op::BvShl: return T.bvT(x * BigInt::pow2(unsigned(shift())), w);
    case Op::BvLshr: return T.bvT(x / BigInt::pow2(unsigned(shift())), w);
    case Op::BvAshr: return T.bvT(BigInt::floorDiv(sg(x), BigInt::pow2(unsigned(shift()))), w);
    case Op::Concat: return T.bvT(x * BigInt::pow2(unsigned(T.width(a[1]))) + y, w + T.width(a[1]));
    case Op::Extract: return T.bvT(x / BigInt::pow2(unsigned(d.p1)), d.p0 - d.p1 + 1);
    case Op::Zext: return T.bvT(x, T.sortData(d.sort).a);
    case Op::Sext: return T.bvT(sg(x), T.sortData(d.sort).a);
    case Op::BvUlt: return T.boolT(x < y);
    case Op::BvUle: return T.boolT(x <= y);
    case Op::BvSlt: return T.boolT(sg(x) < sg(y));
    case Op::BvSle: return T.boolT(sg(x) <= sg(y));
    case Op::Bv2Nat: return T.intT(x);
    case Op::Nat2Bv: return T.bvT(x, T.sortData(d.sort).a);
    case Op::BvBit: return T.boolT(x.bit(unsigned(d.p0)));
    default: throw CannotEval("unsupported bit-vector operator");
  }
}

static bool reMatchRange(const TermTable& T, Term re, const std::vector<uint32_t>& s, size_t i, size_t j,
                         std::map<std::tuple<Term, size_t, size_t, int, int>, bool>& memo, int lo, int hi) {
  auto key = std::make_tuple(re, i, j, lo, hi);
  auto it = memo.find(key);
  if (it != memo.end()) return it->second;
  auto rec = [&](Term r, size_t p, size_t q, int l = 0, int h = 0) { return reMatchRange(T, r, s, p, q, memo, l, h); };
  const TermData& d = T[re];
  bool r = false;
  switch (d.op) {
    case Op::ReStr: {
      const auto& c = T[d.args[0]].s;
      r = c.size() == j - i && std::equal(c.begin(), c.end(), s.begin() + long(i));
      break;
    }
    case Op::ReNone: break;
    case Op::ReAll: r = true; break;
    case Op::ReAny: r = j - i == 1; break;
    case Op::ReRange: {
      const auto &p = T[d.args[0]].s, &q = T[d.args[1]].s;
      r = p.size() == 1 && q.size() == 1 && j - i == 1 && p[0] <= s[i] && s[i] <= q[0];
      break;
    }
    case Op::ReUnion: for (Term x : d.args) r = r || rec(x, i, j); break;
    case Op::ReInter: r = true; for (Term x : d.args) r = r && rec(x, i, j); break;
    case Op::ReComp: r = !rec(d.args[0], i, j); break;
    case Op::ReConcat: {  // lo is the index of the first remaining factor
      size_t k = size_t(lo);
      if (k + 1 == d.args.size()) r = rec(d.args[k], i, j);
      else for (size_t m = i; m <= j && !r; m++) r = rec(d.args[k], i, m) && rec(re, m, j, lo + 1);
      break;
    }
    case Op::ReStar:
      r = i == j;
      for (size_t m = i + 1; m <= j && !r; m++) r = rec(d.args[0], i, m) && rec(re, m, j);
      break;
    case Op::ReLoop: {
      // lo carries the number of completed iterations.
      if (lo >= d.p0 && i == j) { r = true; break; }
      if (lo >= d.p1) break;
      for (size_t m = i; m <= j && !r; m++) r = rec(d.args[0], i, m) && rec(re, m, j, lo + 1);
      break;
    }
    default: throw CannotEval("unsupported regular expression");
  }
  return memo[key] = r;
}
bool reMatch(const TermTable& T, Term re, const std::vector<uint32_t>& s) {
  std::map<std::tuple<Term, size_t, size_t, int, int>, bool> memo;
  return reMatchRange(T, re, s, 0, s.size(), memo, 0, 0);
}

Term Evaluator::evalStr(Term t, const Terms& a) {
  const TermData& d = T[t];
  using Str = std::vector<uint32_t>;
  auto S = [&](size_t i) -> const Str& { return T[a[i]].s; };
  auto I = [&](size_t i) -> const BigInt& { return T[a[i]].num.num(); };
  auto find = [](const Str& s, const Str& p, size_t from) -> int64_t {
    for (size_t i = from; i + p.size() <= s.size(); i++)
      if (std::equal(p.begin(), p.end(), s.begin() + long(i))) return int64_t(i);
    return -1;
  };
  auto sub = [&](const Str& s, const BigInt& i, const BigInt& n) {
    BigInt len = int64_t(s.size());
    if (i.sgn() < 0 || i >= len || n.sgn() <= 0) return T.strT({});
    BigInt e = i + n < len ? i + n : len;
    return T.strT(Str(s.begin() + long(i.i64()), s.begin() + long(e.i64())));
  };
  switch (d.op) {
    case Op::StrConcat: { Str r; for (Term x : a) r.insert(r.end(), T[x].s.begin(), T[x].s.end()); return T.strT(r); }
    case Op::StrLen: return T.intT(int64_t(S(0).size()));
    case Op::StrAt: return sub(S(0), I(1), 1);
    case Op::StrSub: return sub(S(0), I(1), I(2));
    case Op::StrPrefix: return T.boolT(S(0).size() <= S(1).size() && std::equal(S(0).begin(), S(0).end(), S(1).begin()));
    case Op::StrSuffix: return T.boolT(S(0).size() <= S(1).size() && std::equal(S(0).rbegin(), S(0).rend(), S(1).rbegin()));
    case Op::StrContains: return T.boolT(find(S(0), S(1), 0) >= 0);
    case Op::StrIndexOf:
      if (I(2).sgn() < 0 || I(2) > BigInt(int64_t(S(0).size()))) return T.intT(-1);
      return T.intT(find(S(0), S(1), size_t(I(2).i64())));
    case Op::StrReplace: {
      int64_t k = find(S(0), S(1), 0);
      if (k < 0) return a[0];
      Str r(S(0).begin(), S(0).begin() + long(k));
      r.insert(r.end(), S(2).begin(), S(2).end());
      r.insert(r.end(), S(0).begin() + long(k) + long(S(1).size()), S(0).end());
      return T.strT(r);
    }
    case Op::StrLt: return T.boolT(S(0) < S(1));
    case Op::StrLe: return T.boolT(S(0) <= S(1));
    case Op::StrToCode: return T.intT(S(0).size() == 1 ? int64_t(S(0)[0]) : int64_t(-1));
    case Op::StrFromCode:
      if (I(0).sgn() < 0 || I(0) > BigInt(0x2FFFF)) return T.strT({});
      return T.strT({uint32_t(I(0).i64())});
    case Op::StrToInt: {
      BigInt r;
      if (S(0).empty()) return T.intT(-1);
      for (uint32_t c : S(0)) {
        if (c < '0' || c > '9') return T.intT(-1);
        r = r * BigInt(10) + BigInt(int(c - '0'));
      }
      return T.intT(r);
    }
    case Op::StrFromInt: {
      if (I(0).sgn() < 0) return T.strT({});
      std::string s = I(0).str();
      return T.strT(Str(s.begin(), s.end()));
    }
    case Op::StrCh: return T.bvT(size_t(d.p0) < S(0).size() ? BigInt(int64_t(S(0)[size_t(d.p0)])) : BigInt(), 18);
    default: throw CannotEval(std::string("cannot evaluate ") + opName(d.op));
  }
}

}  // namespace entailer

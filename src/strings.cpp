// Strings: a bounded encoding whose bounds are assumptions. A refutation that does not use the
// bounds is a refutation of the original problem; one that does triggers a larger bound.
#include "regex.hpp"
#include "smt.hpp"

namespace entailer {

static const int kMaxCap = 64;

void Smt::strLeaves(Term t, std::set<Term>& out) {
  Op o = T.op(t);
  if (T.kind(t) == SK::String && o != Op::StrConst) {
    if (o == Op::App && T[t].args.empty()) { out.insert(t); return; }
    if (o == Op::App || o == Op::Select || o == Op::Sel || o == Op::StrFromInt || o == Op::BVar) { strUnsupported_ = true; return; }
  }
  for (Term a : Terms(T[t].args)) strLeaves(a, out);
}

void Smt::collectStrings(Term t) {
  if (strSeen_.count(t)) return;
  strSeen_[t] = 1;
  std::set<Term> leaves;
  strLeaves(t, leaves);
  for (Term x : leaves)
    if (std::find(strVars_.begin(), strVars_.end(), x) == strVars_.end()) {
      strVars_.push_back(x);
      Term len = T.mk(Op::StrLen, T.intS, {x});
      enqueueAxiom("sampled", T.mkLe(T.intT(0), len), {});
    }
  if (T.kind(t) != SK::String) strAtoms_.push_back(t);
}

Term Smt::chAt(const StrRep& r, int i) { return i >= 0 && i < int(r.ch.size()) ? r.ch[size_t(i)] : T.bvT(0, 18); }

const Smt::StrRep& Smt::rep(Term s, int K) {
  auto key = std::make_pair(K, s);
  auto it = strRep_.find(key);
  if (it != strRep_.end()) return it->second;
  StrRep r;
  TermData d = T[s];
  auto I = [&](int64_t v) { return T.intT(BigInt(v)); };
  auto ge = [&](Term a, int v) { return T.mkLe(I(v), a); };
  switch (d.op) {
    case Op::StrConst:
      for (uint32_t c : d.s) r.ch.push_back(T.bvT(BigInt(int64_t(c)), 18));
      r.len = I(int64_t(d.s.size()));
      break;
    case Op::StrConcat: {
      r.len = I(0);
      for (Term a : d.args) {
        StrRep x = r, y = rep(a, K);
        r = StrRep();
        int cap = int(x.ch.size() + y.ch.size());
        if (cap > kMaxCap) throw CannotEval("string too long for the bounded encoding");
        bool xConst = T.op(x.len) == Op::Num;
        r.len = xConst && T[x.len].num.isZero() ? y.len : T.mkAdd(x.len, y.len);
        for (int i = 0; i < cap; i++) {
          if (xConst) {
            int n = int(T[x.len].num.num().i64());
            r.ch.push_back(i < n ? chAt(x, i) : chAt(y, i - n));
            continue;
          }
          Term t = chAt(y, i);  // prefix empty
          for (int l = 1; l <= i && l <= int(x.ch.size()); l++) t = T.mkIte(ge(x.len, l), chAt(y, i - l), t);
          if (i < int(x.ch.size())) t = T.mkIte(ge(x.len, i + 1), chAt(x, i), t);
          r.ch.push_back(t);
        }
      }
      break;
    }
    case Op::StrAt: case Op::StrSub: {
      StrRep x = rep(d.args[0], K);
      Term st = d.args[1], n = d.op == Op::StrAt ? I(1) : d.args[2];
      Term rest = T.mkSub(x.len, st);
      Term bad = T.mkOr({T.mkLt(st, I(0)), T.mkLe(x.len, st), T.mkLe(n, I(0))});
      r.len = T.mkIte(bad, I(0), T.mkIte(T.mkLe(n, rest), n, rest));
      int cap = int(x.ch.size());
      if (T.op(n) == Op::Num && T[n].num < Rat(cap)) cap = std::max<int>(0, int(T[n].num.num().i64()));
      for (int k = 0; k < cap; k++) {
        Term t = T.bvT(0, 18);
        if (T.op(st) == Op::Num) {
          if (T[st].num.sgn() >= 0 && T[st].num < Rat(int(x.ch.size()))) t = chAt(x, int(T[st].num.num().i64()) + k);
        } else
          for (int o = int(x.ch.size()) - 1; o >= 0; o--) t = T.mkIte(T.mkEq(st, I(o)), chAt(x, o + k), t);
        r.ch.push_back(T.mkIte(ge(r.len, k + 1), t, T.bvT(0, 18)));
      }
      break;
    }
    case Op::StrReplace: {
      Term x = d.args[0], p = d.args[1];
      Term idx = T.mk(Op::StrIndexOf, T.intS, {x, p, I(0)});
      Term lp = T.mk(Op::StrLen, T.intS, {p}), lx = T.mk(Op::StrLen, T.intS, {x});
      Term pre = T.mk(Op::StrSub, T.stringS, {x, I(0), idx}), post = T.mk(Op::StrSub, T.stringS, {x, T.mkAdd(idx, lp), lx});
      r = rep(T.mkIte(T.mkLt(idx, I(0)), x, T.mk(Op::StrConcat, T.stringS, {pre, d.args[2], post})), K);
      break;
    }
    case Op::StrFromCode: {
      Term c = d.args[0];
      Term ok = T.mkAnd({T.mkLe(I(0), c), T.mkLe(c, I(0x2FFFF))});
      r.len = T.mkIte(ok, I(1), I(0));
      r.ch.push_back(T.mkIte(ok, T.mk(Op::Nat2Bv, T.bv(18), {c}), T.bvT(0, 18)));
      break;
    }
    case Op::Ite: {
      StrRep x = rep(d.args[1], K), y = rep(d.args[2], K);
      r.len = T.mkIte(d.args[0], x.len, y.len);
      for (int i = 0; i < int(std::max(x.ch.size(), y.ch.size())); i++) r.ch.push_back(T.mkIte(d.args[0], chAt(x, i), chAt(y, i)));
      break;
    }
    default:
      // Only variables are covered by the length assumptions.
      if (d.op != Op::App || !d.args.empty()) throw CannotEval("unsupported string term");
      r.len = T.mk(Op::StrLen, T.intS, {s});
      for (int i = 0; i < K; i++) r.ch.push_back(T.mk(Op::StrCh, T.bv(18), {s}, i));
  }
  return strRep_[key] = r;
}

Term Smt::occursAt(const StrRep& p, const StrRep& s, int k) {
  Terms c{T.mkLe(T.mkAdd(p.len, T.intT(k)), s.len)};
  for (int i = 0; i < int(p.ch.size()); i++)
    c.push_back(T.mkOr({T.mkLe(p.len, T.intT(i)), T.mkEq(chAt(p, i), chAt(s, k + i))}));
  return T.mkAnd(c);
}

Term Smt::regexTerm(const StrRep& r, Term re) {
  Regex R(T);
  Regex::Dfa d;
  if (!R.build(re, d, 120)) return -1;
  size_t n = d.accept.size();
  std::vector<char> live(d.accept.begin(), d.accept.end());
  for (bool ch = true; ch;) {
    ch = false;
    for (size_t i = 0; i < n; i++)
      if (!live[i]) for (int k : d.next[i]) if (live[size_t(k)]) { live[i] = 1; ch = true; break; }
  }
  auto inClass = [&](Term c, size_t lo, size_t hi) {  // classes lo..hi inclusive
    Terms a;
    if (d.starts[lo] > 0) a.push_back(T.bvPred(Op::BvUle, T.bvT(BigInt(int64_t(d.starts[lo])), 18), c));
    if (hi + 1 < d.starts.size()) a.push_back(T.bvPred(Op::BvUlt, c, T.bvT(BigInt(int64_t(d.starts[hi + 1])), 18)));
    return T.mkAnd(a);
  };
  std::map<int, Term> cur;
  if (live[0]) cur[0] = T.t_;
  Terms acc;
  int cap = int(r.ch.size());
  for (int i = 0; i <= cap; i++) {
    Terms a;
    for (auto& [q, t] : cur) if (d.accept[size_t(q)]) a.push_back(t);
    if (!a.empty()) acc.push_back(T.mkAnd({T.mkEq(r.len, T.intT(i)), T.mkOr(a)}));
    if (i == cap) break;
    std::map<int, Terms> nx;
    for (auto& [q, t] : cur)
      for (size_t c = 0; c < d.starts.size();) {
        size_t e = c;
        int k = d.next[size_t(q)][c];
        while (e + 1 < d.starts.size() && d.next[size_t(q)][e + 1] == k) e++;
        if (live[size_t(k)]) nx[k].push_back(t == T.t_ ? inClass(chAt(r, i), c, e) : T.mkAnd({t, inClass(chAt(r, i), c, e)}));
        c = e + 1;
      }
    cur.clear();
    for (auto& [k, ts] : nx) cur[k] = T.mkOr(ts);
  }
  return T.mkOr(acc);
}

// Definition of a string predicate or integer-valued string term, valid when every variable fits the bound.
Term Smt::strDef(Term t, int K) {
  TermData d = T[t];
  auto I = [&](int64_t v) { return T.intT(BigInt(v)); };
  switch (d.op) {
    case Op::Eq: {
      StrRep a = rep(d.args[0], K), b = rep(d.args[1], K);
      Terms c{T.mkEq(a.len, b.len)};
      for (int i = 0; i < int(std::max(a.ch.size(), b.ch.size())); i++) {
        Term x = chAt(a, i), y = chAt(b, i);
        if (x != y) c.push_back(T.mkEq(x, y));
      }
      return T.mkAnd(c);
    }
    case Op::StrLen: return T.mkEq(t, rep(d.args[0], K).len);
    case Op::StrPrefix: return occursAt(rep(d.args[0], K), StrRep(rep(d.args[1], K)), 0);
    case Op::StrSuffix: {
      StrRep p = rep(d.args[0], K), s = rep(d.args[1], K);
      Terms alts;
      for (int k = 0; k <= int(s.ch.size()); k++) alts.push_back(T.mkAnd({T.mkEq(T.mkAdd(p.len, I(k)), s.len), occursAt(p, s, k)}));
      return T.mkOr(alts);
    }
    case Op::StrContains: {
      StrRep s = rep(d.args[0], K), p = rep(d.args[1], K);
      Terms alts;
      for (int k = 0; k <= int(s.ch.size()); k++) alts.push_back(occursAt(p, s, k));
      return T.mkOr(alts);
    }
    case Op::StrIndexOf: {
      StrRep s = rep(d.args[0], K), p = rep(d.args[1], K);
      Term from = d.args[2], r = I(-1);
      for (int k = int(s.ch.size()); k >= 0; k--) r = T.mkIte(T.mkAnd({T.mkLe(from, I(k)), occursAt(p, s, k)}), I(k), r);
      return T.mkEq(t, T.mkIte(T.mkOr({T.mkLt(from, I(0)), T.mkLt(s.len, from)}), I(-1), r));
    }
    case Op::StrLt: case Op::StrLe: {
      StrRep a = rep(d.args[0], K), b = rep(d.args[1], K);
      Term r = T.boolT(d.op == Op::StrLe);
      for (int i = int(std::max(a.ch.size(), b.ch.size())) - 1; i >= 0; i--) {
        Term x = chAt(a, i), y = chAt(b, i);
        Term ea = T.mkLe(a.len, I(i)), eb = T.mkLe(b.len, I(i));
        Term both = T.mkOr({T.bvPred(Op::BvUlt, x, y), T.mkAnd({T.mkEq(x, y), r})});
        r = T.mkIte(ea, T.mkOr({T.mkNot(eb), T.boolT(d.op == Op::StrLe)}), T.mkIte(eb, T.f_, both));
      }
      return r;
    }
    case Op::StrToCode: {
      StrRep s = rep(d.args[0], K);
      return T.mkEq(t, T.mkIte(T.mkEq(s.len, I(1)), T.mk(Op::Bv2Nat, T.intS, {chAt(s, 0)}), I(-1)));
    }
    case Op::StrToInt: {
      StrRep s = rep(d.args[0], K);
      Term v = I(0);
      Terms ok{T.mkLe(I(1), s.len)};
      for (int i = 0; i < int(s.ch.size()); i++) {
        Term c = chAt(s, i), in = T.mkLe(I(i + 1), s.len);
        Term dig = T.mkSub(T.mk(Op::Bv2Nat, T.intS, {c}), I(48));
        ok.push_back(T.mkOr({T.mkNot(in), T.mkAnd({T.bvPred(Op::BvUle, T.bvT(48, 18), c), T.bvPred(Op::BvUle, c, T.bvT(57, 18))})}));
        v = T.mkIte(in, T.mkAdd(T.mk(Op::Mul, T.intS, {I(10), v}), dig), v);
      }
      return T.mkEq(t, T.mkIte(T.mkAnd(ok), v, I(-1)));
    }
    case Op::InRe: return regexTerm(rep(d.args[0], K), d.args[1]);
    default: return -1;
  }
}

// Unbounded facts about regular languages: emptiness of intersections and length ranges.
// An equality with a literal counts as membership in a one-word language.
void Smt::regexLemmas() {
  std::map<Term, std::vector<std::pair<Term, Term>>> by;  // string -> (atom, language)
  for (Term t : strAtoms_) {
    if (T.op(t) == Op::InRe) by[T.arg(t, 0)].push_back({t, T.arg(t, 1)});
    if (T.op(t) == Op::Eq)
      for (int k = 0; k < 2; k++)
        if (T.op(T.arg(t, k)) == Op::StrConst && T.op(T.arg(t, 1 - k)) != Op::StrConst)
          by[T.arg(t, 1 - k)].push_back({t, T.mk(Op::ReStr, T.reS, {T.arg(t, k)})});
  }
  Regex R(T);
  auto lang = [&](Term r, bool pos) { return pos ? r : R.comp(r); };
  auto lit = [&](Term a, bool pos) { return pos ? T.mkNot(a) : a; };  // literal of the lemma clause
  for (auto& [s, ats] : by) {
    bool anyRe = false;
    for (auto& a : ats) anyRe = anyRe || T.op(a.first) == Op::InRe;
    if (!anyRe) continue;
    Term len = T.mk(Op::StrLen, T.intS, {s});
    size_t n = std::min<size_t>(ats.size(), 8);
    for (size_t i = 0; i < n; i++) {
      if (!regexSeen_.insert({ats[i].first, -1}).second) continue;
      for (bool pos : {false, true}) {
        Term r = lang(ats[i].second, pos), l = lit(ats[i].first, pos);
        int e = R.empty(r);
        if (e == 1) enqueueAxiom("sampled", l, {});
        else if (e == 0) {
          int lo = R.minLen(r), hi = R.maxLen(r);
          if (lo > 0) enqueueAxiom("sampled", T.mkOr({l, T.mkLe(T.intT(lo), len)}), {});
          if (hi >= 0) enqueueAxiom("sampled", T.mkOr({l, T.mkLe(len, T.intT(hi))}), {});
        }
      }
    }
    if (!regexSeen_.insert({s, -2 - int(n)}).second) continue;
    for (size_t i = 0; i < n; i++)
      for (size_t j = 0; j < i; j++)
        for (int m = 0; m < 4; m++) {
          Term two = R.inter({lang(ats[i].second, m & 1), lang(ats[j].second, m & 2)});
          int e = R.empty(two);
          if (e == 1) enqueueAxiom("sampled", T.mkOr({lit(ats[i].first, m & 1), lit(ats[j].first, m & 2)}), {});
          if (e != 0) continue;
          for (size_t k = 0; k < j; k++)
            for (bool pos : {false, true})
              if (R.empty(R.inter({two, lang(ats[k].second, pos)})) == 1)
                enqueueAxiom("sampled", T.mkOr({lit(ats[i].first, m & 1), lit(ats[j].first, m & 2), lit(ats[k].first, pos)}), {});
        }
  }
}

bool Smt::encodeStrings(int K) {
  bool any = true;
  for (int pass = 0; any && pass < 10; pass++) {
    any = false;
    for (size_t i = 0; i < strVars_.size(); i++) {
      Term x = strVars_[i];
      if (!strDone_.insert({K, x}).second) continue;
      Term len = T.mk(Op::StrLen, T.intS, {x});
      for (int k = 0; k < K; k++) {
        Term c = T.mk(Op::StrCh, T.bv(18), {x}, k);
        if (!axiomSeen_.insert({"ch", {c}}).second) continue;
        enqueueAxiom("sampled", T.mkOr({T.mkLe(T.intT(k + 1), len), T.mkEq(c, T.bvT(0, 18))}), {});
        enqueueAxiom("sampled", T.bvPred(Op::BvUle, c, T.bvT(0x2FFFF, 18)), {});
      }
    }
    for (size_t i = 0; i < strAtoms_.size(); i++) {
      Term t = strAtoms_[i];
      if (!strDone_.insert({K, t}).second) continue;
      any = true;
      Term def = -1;
      try { def = strDef(t, K); } catch (CannotEval&) {}
      if (def < 0) { strUnsupported_ = true; continue; }
      if (T.sort(t) == T.boolS) def = T.mkEq(t, def);
      std::set<Term> leaves;
      strLeaves(t, leaves);
      Terms c;
      if (T.op(t) != Op::StrLen)
        for (Term x : leaves) c.push_back(T.mkNot(T.mkLe(T.mk(Op::StrLen, T.intS, {x}), T.intT(K))));
      c.push_back(def);
      enqueueAxiom("sampled", T.mkOr(c), {});
    }
    regexLemmas();
    drain();
  }
  return !strUnsupported_;
}

Result Smt::checkWithStrings(std::vector<Lit> as, const Terms& assumptions) {
  for (int K : {1, 3, 6, 10, 16}) {
    sat_.cancelUntil(0);
    encodeStrings(K);
    std::vector<Lit> b = as;
    for (Term x : strVars_) b.push_back(lit(T.mkLe(T.mk(Op::StrLen, T.intS, {x}), T.intT(K))));
    drain();
    int r = sat_.solve(b);
    if (r == 1) {
      Result v = verifyModel(assumptions);
      if (v == Result::Sat) return v;
      if (strUnsupported_) { reason = "unsupported string operation"; return Result::Unknown; }
      return v;
    }
    if (r < 0) return finish(r, assumptions);
    if (sat_.ok) {
      sat_.addClause(sat_.finalConflict, sat_.finalStep);
      r = sat_.solve(as);
      if (r < 0) return finish(r, assumptions);
    }
    if (r == 0) return finish(0, assumptions);
  }
  reason = "string length bound";
  return Result::Unknown;
}

}  // namespace entailer

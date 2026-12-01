#include "regex.hpp"

#include <set>

namespace entailer {

Term Regex::cat(Term a, Term b) {
  if (T.op(a) == Op::ReNone || T.op(b) == Op::ReNone) return none();
  if (a == eps()) return b;
  if (b == eps()) return a;
  return T.mk(Op::ReConcat, T.reS, {a, b});
}
Term Regex::uni(Terms a) {
  std::set<Term> s;
  for (Term x : a) {
    if (T.op(x) == Op::ReUnion) for (Term y : Terms(T[x].args)) s.insert(y);
    else s.insert(x);
  }
  s.erase(none());
  Term all = T.mk(Op::ReAll, T.reS, {});
  if (s.count(all)) return all;
  if (s.empty()) return none();
  if (s.size() == 1) return *s.begin();
  return T.mk(Op::ReUnion, T.reS, Terms(s.begin(), s.end()));
}
Term Regex::inter(Terms a) {
  std::set<Term> s;
  for (Term x : a) {
    if (T.op(x) == Op::ReInter) for (Term y : Terms(T[x].args)) s.insert(y);
    else s.insert(x);
  }
  Term all = T.mk(Op::ReAll, T.reS, {});
  s.erase(all);
  if (s.count(none())) return none();
  if (s.empty()) return all;
  if (s.size() == 1) return *s.begin();
  return T.mk(Op::ReInter, T.reS, Terms(s.begin(), s.end()));
}
Term Regex::comp(Term a) {
  if (T.op(a) == Op::ReComp) return T.arg(a, 0);
  if (T.op(a) == Op::ReNone) return T.mk(Op::ReAll, T.reS, {});
  if (T.op(a) == Op::ReAll) return none();
  return T.mk(Op::ReComp, T.reS, {a});
}
Term Regex::chain(const Terms& a, size_t from) {
  Term r = eps();
  for (size_t i = a.size(); i-- > from;) r = cat(a[i], r);
  return r;
}

bool Regex::nullable(Term r) {
  TermData d = T[r];
  switch (d.op) {
    case Op::ReStr: return T[d.args[0]].s.empty();
    case Op::ReAll: case Op::ReStar: return true;
    case Op::ReConcat: case Op::ReInter: for (Term a : d.args) if (!nullable(a)) return false; return true;
    case Op::ReUnion: for (Term a : d.args) if (nullable(a)) return true; return false;
    case Op::ReComp: return !nullable(d.args[0]);
    case Op::ReLoop: return d.p0 == 0 || nullable(d.args[0]);
    default: return false;
  }
}

Term Regex::derive(Term r, uint32_t c) {
  auto it = memo_.find({r, c});
  if (it != memo_.end()) return it->second;
  TermData d = T[r];
  Term o = none();
  switch (d.op) {
    case Op::ReStr: {
      auto s = T[d.args[0]].s;
      if (!s.empty() && s[0] == c) o = T.mk(Op::ReStr, T.reS, {T.strT({s.begin() + 1, s.end()})});
      break;
    }
    case Op::ReAny: o = eps(); break;
    case Op::ReAll: o = r; break;
    case Op::ReRange: {
      const auto &p = T[d.args[0]].s, &q = T[d.args[1]].s;
      if (p.size() == 1 && q.size() == 1 && p[0] <= c && c <= q[0]) o = eps();
      break;
    }
    case Op::ReUnion: { Terms a; for (Term x : d.args) a.push_back(derive(x, c)); o = uni(a); break; }
    case Op::ReInter: { Terms a; for (Term x : d.args) a.push_back(derive(x, c)); o = inter(a); break; }
    case Op::ReComp: o = comp(derive(d.args[0], c)); break;
    case Op::ReStar: o = cat(derive(d.args[0], c), r); break;
    case Op::ReLoop: {
      if (d.p1 == 0) break;
      Term rest = T.mk(Op::ReLoop, T.reS, d.args, std::max(0, d.p0 - 1), d.p1 - 1);
      o = cat(derive(d.args[0], c), d.p1 == 1 ? eps() : rest);
      break;
    }
    case Op::ReConcat: {
      Terms alts;
      for (size_t i = 0; i < d.args.size(); i++) {
        alts.push_back(cat(derive(d.args[i], c), chain(d.args, i + 1)));
        if (!nullable(d.args[i])) break;
      }
      o = uni(alts);
      break;
    }
    default: break;
  }
  return memo_[{r, c}] = o;
}

std::vector<uint32_t> Regex::classes(Term r) {
  std::set<uint32_t> b{0};
  std::set<Term> seen;
  std::vector<Term> st{r};
  while (!st.empty()) {
    Term t = st.back();
    st.pop_back();
    if (!seen.insert(t).second) continue;
    const TermData& d = T[t];
    if (d.op == Op::StrConst) for (uint32_t c : d.s) { b.insert(c); b.insert(c + 1); }
    if (d.op == Op::ReRange) {
      const auto &p = T[d.args[0]].s, &q = T[d.args[1]].s;
      if (p.size() == 1 && q.size() == 1) { b.insert(p[0]); b.insert(q[0] + 1); }
    }
    for (Term a : d.args) st.push_back(a);
  }
  b.erase(0x30000);
  return {b.begin(), b.end()};
}

bool Regex::build(Term r, Dfa& d, size_t maxStates) {
  d = Dfa();
  d.starts = classes(r);
  std::map<Term, int> id{{r, 0}};
  std::vector<Term> st{r};
  for (size_t i = 0; i < st.size(); i++) {
    d.accept.push_back(nullable(st[i]));
    std::vector<int> row;
    for (uint32_t c : d.starts) {
      Term n = derive(st[i], c);
      auto e = id.emplace(n, int(st.size()));
      if (e.second) {
        if (st.size() >= maxStates) return false;
        st.push_back(n);
      }
      row.push_back(e.first->second);
    }
    d.next.push_back(row);
  }
  return true;
}

int Regex::empty(Term r) {
  Dfa d;
  if (!build(r, d, 400)) return -1;
  for (char a : d.accept) if (a) return 0;
  return 1;
}

int Regex::minLen(Term r) {
  Dfa d;
  if (!build(r, d, 400)) return 0;
  std::vector<int> dist(d.accept.size(), -1), q{0};
  dist[0] = 0;
  for (size_t i = 0; i < q.size(); i++) {
    if (d.accept[size_t(q[i])]) return dist[size_t(q[i])];
    for (int n : d.next[size_t(q[i])])
      if (dist[size_t(n)] < 0) { dist[size_t(n)] = dist[size_t(q[i])] + 1; q.push_back(n); }
  }
  return 0;
}

int Regex::maxLen(Term r) {
  Dfa d;
  if (!build(r, d, 400)) return -1;
  size_t n = d.accept.size();
  // Keep states that can still accept; a cycle among them makes the language infinite.
  std::vector<char> live(d.accept.begin(), d.accept.end());
  for (bool ch = true; ch;) {
    ch = false;
    for (size_t i = 0; i < n; i++)
      if (!live[i])
        for (int k : d.next[i]) if (live[size_t(k)]) { live[i] = 1; ch = true; break; }
  }
  if (!live[0]) return -1;
  std::vector<int> best(n, -1), color(n, 0);
  bool cyc = false;
  std::vector<std::pair<int, size_t>> st{{0, 0}};
  color[0] = 1;
  while (!st.empty() && !cyc) {
    auto& [s, i] = st.back();
    if (i == d.next[size_t(s)].size()) {
      int b = d.accept[size_t(s)] ? 0 : -1;
      for (int k : d.next[size_t(s)]) if (live[size_t(k)] && best[size_t(k)] >= 0) b = std::max(b, best[size_t(k)] + 1);
      best[size_t(s)] = b;
      color[size_t(s)] = 2;
      st.pop_back();
      continue;
    }
    int k = d.next[size_t(s)][i++];
    if (!live[size_t(k)]) continue;
    if (color[size_t(k)] == 1) cyc = true;
    else if (color[size_t(k)] == 0) { color[size_t(k)] = 1; st.push_back({k, 0}); }
  }
  return cyc ? -1 : best[0];
}

}  // namespace entailer

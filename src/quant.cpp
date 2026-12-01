// Quantifiers: E-matching on triggers, then model-based checking and instantiation.
#include "smt.hpp"

namespace entailer {

static void collect(const TermTable& T, Term t, std::set<Term>& out) {
  if (!out.insert(t).second) return;
  for (Term a : T[t].args) collect(T, a, out);
}

const std::vector<Terms>& Smt::triggersOf(Term q) {
  auto it = triggers_.find(q);
  if (it != triggers_.end()) return it->second;
  std::vector<Terms> r = T.patterns(q);
  Terms vars(T[q].args.begin(), T[q].args.end() - 1);
  if (r.empty()) {
    std::set<Term> subs;
    collect(T, T[q].args.back(), subs);
    auto varsIn = [&](Term t) {
      std::set<Term> s, v;
      collect(T, t, s);
      for (Term x : vars) if (s.count(x)) v.insert(x);
      return v;
    };
    std::vector<std::pair<Term, std::set<Term>>> cands;
    for (Term t : subs) {
      Op o = T.op(t);
      if (!((o == Op::App || o == Op::Select || o == Op::Sel || o == Op::Ctor) && !T[t].args.empty())) continue;
      std::set<Term> inner;
      collect(T, t, inner);
      bool ok = true;  // interpreted operators cannot be matched
      for (Term x : inner) {
        Op p = T.op(x);
        if (!(p == Op::App || p == Op::Select || p == Op::Store || p == Op::Sel || p == Op::Ctor || p == Op::BVar || p == Op::Num || p == Op::BvConst)) ok = false;
      }
      auto v = varsIn(t);
      if (ok && !v.empty()) cands.push_back({t, v});
    }
    std::sort(cands.begin(), cands.end(), [&](auto& a, auto& b) {
      std::set<Term> x, y;
      collect(T, a.first, x);
      collect(T, b.first, y);
      return x.size() != y.size() ? x.size() < y.size() : a.first < b.first;
    });
    for (auto& c : cands)
      if (c.second.size() == vars.size() && r.size() < 3) r.push_back({c.first});
    if (r.empty()) {
      Terms multi;
      std::set<Term> cov;
      for (auto& c : cands) {
        size_t n = cov.size();
        cov.insert(c.second.begin(), c.second.end());
        if (cov.size() > n) multi.push_back(c.first);
      }
      if (cov.size() == vars.size()) r.push_back(multi);
    }
  }
  return triggers_[q] = r;
}

void Smt::matchTerm(Term p, int node, std::unordered_map<Term, Term>& b, const std::function<void()>& k) {
  if (T.op(p) == Op::BVar) {
    auto it = b.find(p);
    if (it == b.end()) {
      b[p] = euf_.term(node);
      k();
      b.erase(p);
    } else if (euf_.has(it->second) && euf_.rootOf(it->second) == euf_.find(node)) k();
    return;
  }
  if (T[p].args.empty()) {
    if (euf_.has(p) && euf_.rootOf(p) == euf_.find(node)) k();
    return;
  }
  for (int m : euf_.members(euf_.find(node))) {
    Term t = euf_.term(m);
    if (T.op(t) != T.op(p) || T[t].p0 != T[p].p0 || T[t].args.size() != T[p].args.size() || T.sort(t) != T.sort(p)) continue;
    std::function<void(size_t)> go = [&](size_t i) {
      if (i == T[p].args.size()) { k(); return; }
      matchTerm(T.arg(p, int(i)), euf_.idOf(T.arg(t, int(i))), b, [&] { go(i + 1); });
    };
    go(0);
  }
}

void Smt::matchPattern(const Terms& pats, size_t i, std::unordered_map<Term, Term>& b, const Terms& vars, std::vector<Terms>& out) {
  if (out.size() > 2000) return;
  if (i == pats.size()) {
    Terms v;
    for (Term x : vars) {
      auto it = b.find(x);
      if (it == b.end()) return;
      v.push_back(it->second);
    }
    out.push_back(v);
    return;
  }
  Term p = pats[i];
  if (T.op(p) == Op::BVar || T[p].args.empty()) return;
  std::set<int> roots;
  for (Term t : euf_.terms())
    if (T.op(t) == T.op(p) && T[t].p0 == T[p].p0 && T[t].args.size() == T[p].args.size()) roots.insert(euf_.rootOf(t));
  for (int r : roots) matchTerm(p, r, b, [&] { matchPattern(pats, i + 1, b, vars, out); });
}

bool Smt::instantiate(Term q, const Terms& vals) {
  if (!instSeen_.insert({q, vals}).second) return false;
  if (++instances_ > opt_.maxInst) return false;
  std::unordered_map<Term, Term> m, c;
  for (size_t i = 0; i < vals.size(); i++) m[T.arg(q, int(i))] = vals[i];
  int before = T.size(), g = 0;
  for (Term v : vals) g = std::max(g, genOf(v));
  Term inst = T.subst(T[q].args.back(), m, c);
  for (int t = before; t < T.size(); t++) gen_[t] = g + 1;
  Terms key{q};
  key.insert(key.end(), vals.begin(), vals.end());
  enqueueAxiom("inst", T.mkOr({T.mkNot(q), inst}), key);
  return true;
}

bool Smt::ematch(Term q) {
  Terms vars(T[q].args.begin(), T[q].args.end() - 1);
  std::vector<Terms> found;
  for (const Terms& p : triggersOf(q)) {
    std::unordered_map<Term, Term> b;
    matchPattern(p, 0, b, vars, found);
  }
  bool any = false;
  for (const Terms& v : found) {
    bool ok = true;
    for (size_t i = 0; i < v.size(); i++) ok = ok && T.sort(v[i]) == T.sort(vars[i]);
    for (Term x : v) ok = ok && genOf(x) <= genLimit_;
    if (!ok) continue;
    any = instantiate(q, v) || any;
  }
  return any;
}

// Replaces function symbols by their finite-table interpretation.
Term Smt::modelTerm(Term t, const Model& m, std::unordered_map<Term, Term>& cache) {
  auto it = cache.find(t);
  if (it != cache.end()) return it->second;
  TermData d = T[t];
  if (d.op == Op::Forall) throw CannotEval("nested quantifier");
  for (Term& a : d.args) a = modelTerm(a, m, cache);
  Term r;
  bool div0 = (d.op == Op::IDiv || d.op == Op::Mod || d.op == Op::RDiv) && T.op(d.args[1]) != Op::Num;
  if (div0 || d.op == Op::ArrDiff || d.op == Op::Sel) throw CannotEval("partial operator under a quantifier");
  if (d.op == Op::App) {
    auto f = m.funcs.find(d.p0);
    if (f == m.funcs.end()) r = T.defaultValue(d.sort);
    else {
      r = f->second.def >= 0 ? f->second.def : T.defaultValue(d.sort);
      for (auto& [k, v] : f->second.table) {
        Terms eqs;
        for (size_t i = 0; i < k.size(); i++) eqs.push_back(T.mkEq(d.args[i], k[i]));
        r = eqs.empty() ? v : T.mkIte(T.mkAnd(eqs), v, r);
      }
    }
  } else r = d.op == Op::Not ? T.mkNot(d.args[0]) : T.rebuild(t, d.args);
  return cache[t] = r;
}

// 1: holds in the model; 0: counterexamples found; -1: undetermined.
int Smt::modelCheck(Term q, Model& m, std::vector<Terms>& cex) {
  Terms vars(T[q].args.begin(), T[q].args.end() - 1);
  bool finite = true;
  double total = 1;
  std::vector<Terms> doms;
  for (Term v : vars) {
    Sort s = T.sort(v);
    Terms d;
    if (T.sortData(s).kind == SK::Uninterp) {
      Terms& dom = m.domain[s];
      if (dom.empty()) dom.push_back(T.uval(s, 0));
      d = dom;
    } else if (cardinality(T, s, 4096)) d = allValues(T, s);
    else { finite = false; break; }
    total *= double(d.size());
    doms.push_back(d);
  }
  if (finite && total <= 200000) {
    std::vector<size_t> ix(vars.size());
    bool unknown = false;
    for (;;) {
      Model sub = m;
      Terms vals;
      for (size_t i = 0; i < vars.size(); i++) { sub.leaf[vars[i]] = doms[i][ix[i]]; vals.push_back(doms[i][ix[i]]); }
      try {
        Evaluator e(T, sub);
        if (e.eval(T[q].args.back()) == T.f_) { cex.push_back(vals); if (cex.size() >= 8) return 0; }
      } catch (CannotEval&) { unknown = true; }
      size_t i = 0;
      while (i < ix.size() && ++ix[i] == doms[i].size()) ix[i++] = 0;
      if (i == ix.size()) break;
    }
    return !cex.empty() ? 0 : unknown ? -1 : 1;
  }
  if (opt_.depth > 0) return -1;
  // Ask a fresh solver for a counterexample under the interpretation.
  try {
    std::unordered_map<Term, Term> cache, sub, c2;
    Terms consts;
    for (Term v : vars) {
      if (T.kind(v) == SK::Uninterp || T.kind(v) == SK::String) return -1;
      Func f;
      f.name = "@cex" + std::to_string(T.funcCount());
      f.res = T.sort(v);
      f.internal = true;
      consts.push_back(T.app(T.newFunc(f), {}));
    }
    Term body = modelTerm(T[q].args.back(), m, cache);
    std::function<bool(Term)> hasUval = [&](Term t) {
      if (T.op(t) == Op::UVal) return true;
      for (Term a : T[t].args) if (hasUval(a)) return true;
      return false;
    };
    if (hasUval(body)) return -1;
    for (size_t i = 0; i < vars.size(); i++) sub[vars[i]] = consts[i];
    Term g = T.mkNot(T.subst(body, sub, c2));
    Options o = opt_;
    o.depth++;
    o.proofs = false;
    o.timeoutMs = opt_.timeoutMs > 0 ? std::min<long>(opt_.timeoutMs / 4 + 1, 2000) : 2000;
    Smt s(T, o);
    s.assertTerm(g, false);
    Result r = s.check({});
    if (r == Result::Unsat) return 1;
    if (r == Result::Unknown) return -1;
    Evaluator e(T, s.model());
    Terms vals;
    for (Term k : consts) vals.push_back(e.eval(k));
    cex.push_back(vals);
    return 0;
  } catch (Error&) {
    return -1;
  }
}

bool Smt::finiteQuant(Term q) {
  for (size_t i = 0; i + 1 < T[q].args.size(); i++) {
    Term v = T.arg(q, int(i));
    if (T.kind(v) != SK::Uninterp && !cardinality(T, T.sort(v), 4096)) return false;
  }
  return true;
}

// Lets the search identify elements of uninterpreted sorts, which keeps finite models small.
bool Smt::splitDomain() {
  std::map<Sort, std::map<int, Term>> reps;
  for (Term t : euf_.terms())
    if (T.kind(t) == SK::Uninterp) {
      auto& r = reps[T.sort(t)];
      auto e = r.emplace(euf_.rootOf(t), t);
      if (!e.second && genOf(t) < genOf(e.first->second)) e.first->second = t;
    }
  std::vector<Term> fresh;
  for (auto& [s, m] : reps) {
    std::vector<Term> v;
    for (auto& [r, t] : m) v.push_back(t);
    std::sort(v.begin(), v.end(), [&](Term a, Term b) { return genOf(a) != genOf(b) ? genOf(a) < genOf(b) : a < b; });
    for (size_t i = 0; i < v.size() && fresh.size() < 40; i++)
      for (size_t j = 0; j < i && fresh.size() < 40; j++) {
        Term e = T.mkEq(std::min(v[i], v[j]), std::max(v[i], v[j])), e2 = T.mkEq(std::max(v[i], v[j]), std::min(v[i], v[j]));
        if (!lits_.count(e) && !lits_.count(e2)) fresh.push_back(e);
      }
  }
  if (fresh.empty()) return false;
  sat_.cancelUntil(0);
  for (Term e : fresh) sat_.setPhase(var(lit(e)), true);
  drain();
  return true;
}

Final Smt::checkQuantifiers() {
  quantModelSet_ = false;
  verifiedForalls_.clear();
  Terms active;
  for (Term q : Terms(foralls_))
    if (sat_.value(lits_.at(q)) == 1) active.push_back(q);
  if (active.empty()) return Final::Ok;
  bool any = false;
  auto over = [&] { return instances_ > opt_.maxInst; };
  // Quantifiers over infinite sorts: triggers first, because checking a model is costly.
  for (Term q : active) if (!finiteQuant(q)) any = ematch(q) || any;
  if (over()) { reason = "quantifier instantiation limit"; return Final::GiveUp; }
  if (any) { sat_.cancelUntil(0); drain(); return Final::Continue; }
  if (++mbqiRound_ > 400) { reason = "model-based instantiation limit"; return Final::GiveUp; }
  Model m;
  if (!buildModel(m, true)) { reason = "quantifiers"; return Final::GiveUp; }
  bool undetermined = false, infinite = false;
  // Values of uninterpreted sorts stand for class representatives when instantiating.
  std::map<Term, Term> termFor;
  for (Term t : Terms(euf_.terms())) {
    if (T.kind(t) == SK::Bool) continue;
    auto it = classVal_.find(euf_.rootOf(t));
    if (it == classVal_.end()) continue;
    auto r = termFor.emplace(it->second, t);
    if (!r.second && genOf(t) < genOf(r.first->second)) r.first->second = t;
  }
  std::vector<std::pair<Term, Terms>> insts;
  for (Term q : active) {
    infinite = infinite || !finiteQuant(q);
    if (infinite && mbqiRound_ > 30) { reason = "model-based instantiation limit"; return Final::GiveUp; }
    std::vector<Terms> cex;
    int r = modelCheck(q, m, cex);
    if (r == 1) { verifiedForalls_[q] = true; continue; }
    if (r < 0) { undetermined = true; continue; }
    for (Terms v : cex) {
      for (Term& x : v) {
        if (T.kind(x) != SK::Uninterp) continue;
        auto it = termFor.find(x);
        if (it != termFor.end()) { x = it->second; continue; }
        // An empty universe: introduce a witness element.
        Sort s = T.sort(x);
        if (!elems_.count(s)) {
          Func f;
          f.name = "@el" + std::to_string(T.funcCount());
          f.res = s;
          f.internal = true;
          elems_[s] = T.app(T.newFunc(f), {});
        }
        x = elems_[s];
      }
      insts.push_back({q, v});
    }
  }
  if (insts.empty() && !undetermined) {
    model_ = m;
    quantModelSet_ = true;
    return Final::Ok;
  }
  if (!insts.empty() && splitDomain()) return Final::Continue;
  for (auto& [q, v] : insts) any = instantiate(q, v) || any;
  for (Term q : active) if (finiteQuant(q)) any = ematch(q) || any;
  while (!any && genLimit_ < 6) {
    genLimit_++;
    for (Term q : active) any = ematch(q) || any;
  }
  if (over()) { reason = "quantifier instantiation limit"; return Final::GiveUp; }
  if (!any) { reason = "quantifiers"; return Final::GiveUp; }
  sat_.cancelUntil(0);
  drain();
  return Final::Continue;
}

}  // namespace entailer

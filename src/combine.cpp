// Arrays, datatypes and model-based theory combination.
#include "smt.hpp"

namespace entailer {

static bool isArith(SK k) { return k == SK::Int || k == SK::Real; }

Term Smt::bvValue(Term t) {
  BigInt v;
  const Bits& b = bb_.bits(t);
  for (size_t i = b.size(); i--;) v = v + v + BigInt(sat_.value(b[i]) == 1 ? 1 : 0);
  return T.bvT(v, T.width(t));
}

// Value a theory solver assigns to a term, if the sort is owned by one.
std::optional<Term> Smt::theoryValue(Term t) {
  SK k = T.kind(t);
  if (isArith(k)) return T.num(arithValue(t), T.sort(t));
  if (k == SK::BV && bb_.has(t)) return bvValue(t);
  if (k == SK::FP) {
    Term b = T.mk(Op::FpBits, T.bv(T.sortData(T.sort(t)).a + T.sortData(T.sort(t)).b), {t});
    if (bb_.has(b)) return T.fpBitsT(T[bvValue(b)].num.num(), T.sort(t));
  }
  if (k == SK::RM) {
    if (T.op(t) == Op::RmConst) return t;
    Term b = T.mk(Op::RmBits, T.bv(3), {t});
    if (bb_.has(b)) return T.mk(Op::RmConst, T.rmS, {}, int(T[bvValue(b)].num.num().i64()));
  }
  if (k == SK::Bool) {
    auto it = lits_.find(t);
    if (it != lits_.end()) return T.boolT(sat_.value(it->second) == 1);
  }
  return std::nullopt;
}

bool Smt::checkArrays() {
  if (arrayTerms_.empty()) return false;
  std::map<int, Terms> selOf;  // class -> index terms read
  for (Term s : selectTerms_) selOf[euf_.rootOf(T.arg(s, 0))].push_back(T.arg(s, 1));
  // Constant arrays over a small index sort are compared at every index.
  if (!constArrTerms_.empty())
    for (Term a : Terms(arrayTerms_)) {
      Sort is = T.sortData(T.sort(a)).a;
      if (cardinality(T, is, 8) && smallIndex_.insert(euf_.rootOf(a)).second)
        for (Term v : allValues(T, is)) selOf[euf_.rootOf(a)].push_back(v);
    }
  smallIndex_.clear();
  bool any = false;
  struct Row2 { Term s, j; };
  std::vector<Row2> r2;
  for (Term s : storeTerms_) {
    Term a = T.arg(s, 0), i = T.arg(s, 1);
    for (Term base : {s, a})
      for (Term j : selOf[euf_.rootOf(base)])
        if (!euf_.has(j) || !euf_.same(i, j) || base == a) r2.push_back({s, j});
  }
  std::vector<std::pair<Term, Term>> consts;
  for (Term c : constArrTerms_)
    for (Term j : selOf[euf_.rootOf(c)]) consts.push_back({c, j});
  std::vector<Term> ext;
  for (auto& [t, l] : lits_)
    if (T.op(t) == Op::Eq && T.kind(T.arg(t, 0)) == SK::Array && sat_.value(l) == 0) ext.push_back(t);
  std::sort(ext.begin(), ext.end());
  for (auto& r : r2) {
    Term a = T.arg(r.s, 0), i = T.arg(r.s, 1);
    Term eq = T.mkEq(std::min(i, r.j), std::max(i, r.j));
    if (i == r.j) continue;
    any = onceAxiom("row2", T.mkOr({eq, T.mkEq(T.select(r.s, r.j), T.select(a, r.j))}), {r.s, r.j}) || any;
  }
  for (auto& c : consts) any = onceAxiom("const-array", T.mkEq(T.select(c.first, c.second), T.arg(c.first, 0)), {c.first, c.second}) || any;
  for (Term e : ext) {
    Term a = T.arg(e, 0), b = T.arg(e, 1);
    Term k = T.mk(Op::ArrDiff, T.sortData(T.sort(a)).a, {a, b});
    any = onceAxiom("array-ext", T.mkOr({e, T.mkNot(T.mkEq(T.select(a, k), T.select(b, k)))}), {a, b}) || any;
  }
  if (any) { sat_.cancelUntil(0); return true; }
  // Arrays passed to functions must be equal or provably different.
  Terms sh;
  for (Term t : sharedTerms_) if (T.kind(t) == SK::Array && std::find(sh.begin(), sh.end(), t) == sh.end()) sh.push_back(t);
  std::vector<Term> fresh;
  bool nestedOnly = true;
  for (Term f : funcTerms_) if (T.op(f) != Op::Select || T.kind(T.arg(f, 1)) == SK::Array) nestedOnly = false;
  for (Term s : storeTerms_) if (T.kind(T.arg(s, 2)) == SK::Array || T.kind(T.arg(s, 1)) == SK::Array) nestedOnly = false;
  if (!nestedOnly)
    for (size_t i = 0; i < sh.size(); i++)
      for (size_t j = 0; j < i; j++)
        if (T.sort(sh[i]) == T.sort(sh[j]) && !euf_.same(sh[i], sh[j])) {
          Term e = T.mkEq(sh[j], sh[i]), e2 = T.mkEq(sh[i], sh[j]);
          if (!lits_.count(e) && !lits_.count(e2)) fresh.push_back(e);
        }
  if (fresh.empty()) return false;
  sat_.cancelUntil(0);
  for (Term e : fresh) lit(e);
  return true;
}

bool Smt::checkData() {
  if (dataTerms_.empty()) return false;
  std::map<int, Term> ctorOf;
  for (Term t : dataTerms_) if (T.op(t) == Op::Ctor) ctorOf[euf_.rootOf(t)] = t;
  bool any = false;
  std::vector<std::pair<Term, size_t>> etas;
  std::set<int> did;
  for (Term t : dataTerms_) {
    int r = euf_.rootOf(t);
    if (T.op(t) == Op::Ctor || ctorOf.count(r) || did.count(r)) continue;
    const Datatype& D = T.dt(T.sort(t));
    for (size_t i = 0; i < D.ctors.size(); i++) {
      Term is = T.app(D.testers[i], {t});
      auto it = lits_.find(is);
      if (it == lits_.end() || sat_.value(it->second) != 1) continue;
      Terms a;
      for (int s : std::vector<int>(D.sels[i])) a.push_back(T.app(s, {t}));
      Term f = T.mkOr({T.mkNot(is), T.mkEq(t, T.app(D.ctors[i], a))});
      if (onceAxiom("dt-eta", f, {t, is})) { any = true; did.insert(r); }
    }
  }
  if (any) { sat_.cancelUntil(0); return true; }
  // Acyclicity: follow constructor arguments between classes.
  std::map<int, int> color;
  std::vector<Term> path;
  std::vector<Lit> confl;
  std::function<bool(int)> dfs = [&](int r) {
    color[r] = 1;
    auto it = ctorOf.find(r);
    if (it != ctorOf.end()) {
      Term c = it->second;
      for (Term a : Terms(T[c].args)) {
        if (T.kind(a) != SK::Data) continue;
        int q = euf_.rootOf(a);
        path.push_back(a);
        if (color[q] == 1) {
          // Collect equalities around the cycle: path holds arguments, each equal to the next constructor.
          size_t start = 0;
          for (size_t i = path.size(); i--;)
            if (euf_.rootOf(path[i]) == q && i + 1 != path.size()) { start = i + 1; break; }
          Term cur = path.back();
          std::set<Lit> ls;
          for (size_t i = start; i < path.size(); i++) {
            Term from = i == start ? cur : path[i - 1];
            for (Lit l : euf_.explainTerms(from, ctorOf.at(euf_.rootOf(from)))) ls.insert(l);
          }
          for (Lit l : ls) confl.push_back(neg(l));
          return true;
        }
        if (color[q] == 0 && dfs(q)) return true;
        path.pop_back();
      }
    }
    color[r] = 2;
    return false;
  };
  for (auto& [r, c] : ctorOf)
    if (color[r] == 0) {
      path.clear();
      if (dfs(r)) {
        Terms cs;
        for (auto& [x, y] : ctorOf) cs.push_back(y);
        clause(confl, "dt-cycle", cs);
        return true;
      }
    }
  return false;
}

Final Smt::checkInterface() {
  lra_.computeDelta();
  std::vector<Term> fresh;
  auto want = [&](Term a, Term b) {
    if (a == b) return;
    Term e = T.mkEq(std::min(a, b), std::max(a, b)), e2 = T.mkEq(std::max(a, b), std::min(a, b));
    if (lits_.count(e) || lits_.count(e2)) return;
    fresh.push_back(e);
  };
  // Equal in EUF but different in the owning theory.
  std::map<int, std::pair<Term, Term>> rep;
  for (Term t : euf_.terms()) {
    SK k = T.kind(t);
    if (k == SK::Bool || k == SK::Uninterp || k == SK::Data || k == SK::Array || k == SK::String) continue;
    auto v = theoryValue(t);
    if (!v) continue;
    auto r = rep.emplace(euf_.rootOf(t), std::make_pair(t, *v));
    if (!r.second && r.first->second.second != *v) want(r.first->second.first, t);
  }
  if (fresh.empty()) {
    // Equal in the owning theory but not merged, where congruence would matter.
    std::map<std::vector<long>, Term> sigs;
    Terms fs = funcTerms_;
    for (Term t : dataTerms_) if (T.op(t) == Op::Ctor && !T[t].args.empty()) fs.push_back(t);
    for (Term f : fs) {
      std::vector<long> key{long(T.op(f)), long(T.op(f) == Op::Select ? T.sort(T.arg(f, 0)) : T[f].p0)};
      for (Term a : Terms(T[f].args)) {
        auto v = theoryValue(a);
        if (v) { key.push_back(1); key.push_back(*v); }
        else { key.push_back(0); key.push_back(euf_.rootOf(a)); }
      }
      auto r = sigs.emplace(key, f);
      if (r.second) continue;
      Term g = r.first->second;
      if (euf_.same(f, g)) continue;
      auto vf = theoryValue(f), vg = theoryValue(g);
      if (vf && vg && *vf == *vg) continue;
      for (size_t i = 0; i < T[f].args.size(); i++)
        if (!euf_.same(T.arg(f, int(i)), T.arg(g, int(i)))) want(T.arg(f, int(i)), T.arg(g, int(i)));
    }
  }
  if (fresh.empty()) return Final::Ok;
  sat_.cancelUntil(0);
  for (Term e : fresh) {
    Lit l = lit(e);
    sat_.setPhase(var(l), !sign(l));
  }
  drain();
  return Final::Continue;
}

}  // namespace entailer

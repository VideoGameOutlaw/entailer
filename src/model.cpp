// Model construction and the independent check that precedes every "sat".
#include "smt.hpp"

namespace entailer {

Term Smt::valueOfClass(int root) {
  auto it = classVal_.find(root);
  if (it != classVal_.end()) return it->second;
  if (classBusy_[root]) throw CannotEval("cyclic value");
  classBusy_[root] = 1;
  std::vector<int> mem = euf_.members(root);
  Term rep = euf_.term(root);
  Sort s = T.sort(rep);
  Term v = -1;
  for (int m : mem) {
    auto tv = theoryValue(euf_.term(m));
    if (tv) { v = *tv; break; }
  }
  if (v < 0) switch (T.sortData(s).kind) {
    case SK::Uninterp: v = T.uval(s, freshCount_[s]++); break;
    case SK::Data: {
      for (int m : mem) {
        Term t = euf_.term(m);
        if (T.op(t) != Op::Ctor) continue;
        Terms a;
        for (Term x : Terms(T[t].args)) a.push_back(valueOfClass(euf_.rootOf(x)));
        v = T.app(T[t].p0, a);
        break;
      }
      if (v < 0) v = T.defaultValue(s);
      break;
    }
    case SK::Array: {
      // Arrays connected by stores share their default value.
      std::set<int> group{root};
      for (bool ch = true; ch;) {
        ch = false;
        for (Term st : storeTerms_) {
          int x = euf_.rootOf(st), y = euf_.rootOf(T.arg(st, 0));
          if (group.count(x) != group.count(y)) { group.insert(x); group.insert(y); ch = true; }
        }
      }
      Term def = -1;
      for (Term c : constArrTerms_)
        if (group.count(euf_.rootOf(c))) def = valueOfClass(euf_.rootOf(T.arg(c, 0)));
      Sort es = T.sortData(s).b;
      if (def < 0) {
        auto d = arrDefault_.find(*group.begin());
        if (d != arrDefault_.end()) def = d->second;
        else {
          SK ek = T.sortData(es).kind;
          // A default unlike every stored value keeps unrelated arrays apart.
          if (ek == SK::Int || ek == SK::Real) def = T.num(Rat(BigInt(int64_t(1000003 + 7 * int(arrDefault_.size())))), es);
          else def = T.defaultValue(es);
          arrDefault_[*group.begin()] = def;
        }
      }
      Term arr = T.mk(Op::ConstArr, s, {def});
      for (Term sel : selectTerms_)
        if (euf_.rootOf(T.arg(sel, 0)) == root)
          arr = normalizeStore(T, arr, valueOfClass(euf_.rootOf(T.arg(sel, 1))), valueOfClass(euf_.rootOf(sel)));
      v = normalizeStore(T, arr, -1, -1);
      break;
    }
    default: v = T.defaultValue(s);
  }
  classBusy_[root] = 0;
  return classVal_[root] = v;
}

bool Smt::buildModel(Model& m, bool) {
  classVal_.clear();
  classBusy_.clear();
  freshCount_.clear();
  arrDefault_.clear();
  m = Model();
  lra_.computeDelta();
  try {
    if (eufUsed_) {
      for (Term t : Terms(euf_.terms())) {
        SK k = T.kind(t);
        if (k == SK::String) continue;
        Term v = valueOfClass(euf_.rootOf(t));
        TermData d = T[t];
        if (k == SK::Uninterp) {
          Terms& dom = m.domain[d.sort];
          if (std::find(dom.begin(), dom.end(), v) == dom.end()) dom.push_back(v);
        }
        if ((d.op == Op::App || d.op == Op::Sel) && (d.op == Op::App || !d.args.empty())) {
          Terms a;
          for (Term x : d.args) a.push_back(valueOfClass(euf_.rootOf(x)));
          m.funcs[d.p0].table.emplace(a, v);
        }
      }
    }
    for (auto& [t, l] : lits_)
      if (T.op(t) == Op::App && T[t].args.empty()) m.funcs[T[t].p0].table.emplace(Terms{}, T.boolT(sat_.value(l) == 1));
    for (auto& [t, v] : arithVar_)
      if (T.op(t) == Op::App && T[t].args.empty()) m.funcs[T[t].p0].table.emplace(Terms{}, T.num(lra_.value(v), T.sort(t)));
    for (auto& [t, b] : bb_.all()) {
      if (T.op(t) == Op::App && T[t].args.empty()) m.funcs[T[t].p0].table.emplace(Terms{}, bvValue(t));
      if ((T.op(t) == Op::FpBits || T.op(t) == Op::RmBits) && T.op(T.arg(t, 0)) == Op::App && T[T.arg(t, 0)].args.empty()) {
        Term x = T.arg(t, 0);
        auto v = theoryValue(x);
        if (v) m.funcs[T[x].p0].table.emplace(Terms{}, *v);
      }
    }
    // String variables are read off the bounded encoding.
    for (Term x : strVars_) {
      if (T.op(x) != Op::App || !T[x].args.empty()) continue;
      Term len = T.mk(Op::StrLen, T.intS, {x});
      BigInt n = arithVar_.count(len) ? arithValue(len).num() : BigInt();
      std::vector<uint32_t> s;
      if (!n.small() || n.i64() > 100000) return false;
      for (int64_t i = 0; i < n.i64(); i++) {
        Term c = T.mk(Op::StrCh, T.bv(18), {x}, int(i));
        s.push_back(bb_.has(c) ? uint32_t(T[bvValue(c)].num.num().i64()) : uint32_t('a'));
      }
      m.funcs[T[x].p0].table.emplace(Terms{}, T.strT(s));
    }
  } catch (Error&) {
    return false;
  }
  // Divisions by zero are total functions; unlisted arguments take the default.
  for (auto& [f, in] : m.funcs)
    if (in.def < 0 && !in.table.empty()) {
      SK k = T.sortData(T.func(f).res).kind;
      if (k == SK::Uninterp || k == SK::Data || k == SK::Array || T.func(f).args.empty()) in.def = in.table.begin()->second;
      else in.def = T.defaultValue(T.func(f).res);
    }
  return true;
}

Result Smt::verifyModel(const Terms& assumptions) {
  if (!quantModelSet_ && !buildModel(model_, false)) {
    modelFailures++;
    reason = "model construction";
    return Result::Unknown;
  }
  bool quant = !foralls_.empty();
  try {
    auto check = [&](Term f) {
      if (quant) {
        Model m = model_;
        for (auto& [q, ok] : verifiedForalls_) if (ok) m.leaf[q] = T.t_;
        // A universal assigned false is refuted by its witness, innermost first.
        for (size_t i = foralls_.size(); i--;) {
          Term q = foralls_[i];
          if (m.leaf.count(q) || sat_.value(lits_.at(q)) != 0) continue;
          try {
            Evaluator w(T, m);
            if (w.eval(skolemInst_.at(q)) == T.f_) m.leaf[q] = T.f_;
          } catch (Error&) {}
        }
        Evaluator e(T, m);
        return e.isTrue(f);
      }
      Evaluator e(T, model_);
      return e.isTrue(f);
    };
    for (auto& a : asserts_)
      if (!check(a.f)) { modelFailures++; reason = "model check failed"; return Result::Unknown; }
    for (Term t : assumptions)
      if (!check(t)) { modelFailures++; reason = "model check failed"; return Result::Unknown; }
  } catch (Error& e) {
    reason = std::string("model check: ") + e.what();
    return Result::Unknown;
  }
  return Result::Sat;
}

}  // namespace entailer

// Optimisation: lexicographic objectives and MaxSMT by model-improving search with simplex hints.
#include <algorithm>

#include "commands.hpp"

namespace entailer {

void Smt::registerObjective(Term t) {
  sat_.cancelUntil(0);
  if (needsEuf(t)) enableEuf();
  (void)linearize(t);
  arithTerm_.resize(size_t(lra_.nVars()), -1);
  drain();
}

Smt::Hint Smt::improveHint(Term objective) {
  Hint h;
  if (eufUsed_ || !nlTerms_.empty() || !foralls_.empty() || !strVars_.empty()) return h;
  Lin l = linearize(objective);
  if (l.c.empty()) return h;
  Rat k = l.k;
  l.k = 0;
  // The slack table needs a canonical form; scale by the leading coefficient's sign-free inverse.
  Rat f = l.c.begin()->second;
  bool neg = f.sgn() < 0;
  Lin n;
  n.add(l, Rat(1) / f);
  int v = lra_.slack(n);
  arithTerm_.resize(size_t(lra_.nVars()), -1);
  DRat out;
  if (neg) {
    Lin m;
    m.add(n, -1);
    v = lra_.slack(m);
    arithTerm_.resize(size_t(lra_.nVars()), -1);
  }
  h.known = true;
  if (!lra_.minimize(v, out)) {
    h.unbounded = !budget_.expired();
    h.known = h.unbounded;
    return h;
  }
  h.value = out * f.abs() + DRat{k, Rat()};
  return h;
}

// Minimises obj under the current facts; `fixed` collects constraints for later objectives.
Result Commands::solveOne(Term obj, std::string& result, Terms& fixed) {
  TermTable& T = *T_;
  Sort s = T.sort(obj);
  S_->registerObjective(prep(obj));
  Result first = solve(fixed);
  if (first != Result::Sat) return first;
  bool isInt = s == T.intS;
  Rat best;
  bool attained = true;
  BigInt step = 1;
  Model bestModel = model_;
  for (int it = 0;; it++) {
    if (it > 4000) { result = "unknown"; break; }
    Evaluator ev(T, model_);
    best = T[ev.eval(obj)].num;
    bestModel = model_;
    attained = true;
    Smt::Hint h = S_->improveHint(prep(obj));
    if (h.known && h.unbounded) { result = "(- oo)"; model_ = bestModel; return Result::Sat; }
    Term bound;
    if (!isInt) {
      bound = T.mkLt(obj, T.num(best, s));
      if (h.known && h.value.r < best) {
        best = h.value.r;
        attained = false;
        // Strictly below the local optimum, or attaining it when the simplex value has no epsilon part.
        bound = h.value.d.isZero() ? T.mkLe(obj, T.num(best, s)) : T.mkLt(obj, T.num(best, s));
      } else if (h.known && h.value.r == best && h.value.d.isZero()) attained = true;
    } else bound = T.mkLe(obj, T.num(best - Rat(step), s));
    Terms as = fixed;
    as.push_back(bound);
    Result r = solve(as);
    if (r == Result::Unknown) { result = "unknown"; last_ = r; return r; }
    if (r == Result::Sat) { if (isInt) step = step * BigInt(2); continue; }
    if (isInt && !step.isOne()) {
      // Re-establish the incumbent and continue with unit steps.
      step = 1;
      fixed.push_back(T.mkLe(obj, T.num(best, s)));
      if (solve(fixed) != Result::Sat) { result = "unknown"; return Result::Unknown; }
      continue;
    }
    break;
  }
  if (result.empty()) {
    if (!attained) {
      // The infimum is approached but not reached.
      Terms as = fixed;
      as.push_back(T.mkEq(obj, T.num(best, s)));
      if (solve(as) == Result::Sat) { attained = true; bestModel = model_; }
    }
    std::string v = T.str(T.num(best, s));
    result = attained ? v : "(+ " + v + " epsilon)";
    if (attained) fixed.push_back(T.mkEq(obj, T.num(best, s)));
  }
  model_ = bestModel;
  return Result::Sat;
}

Result Commands::optimize() {
  TermTable& T = *T_;
  if (!S_) resetSolver();
  Terms fixed = lastAssumptions_;
  Result r = Result::Sat;
  objResults_.clear();
  for (auto& o : objectives_) {
    Term obj = o.t;
    if (o.soft) {
      Terms parts;
      bool real = false;
      for (auto& s : softs_) if (s.id == o.label) real = real || !s.w.isInt();
      Sort st = real ? T.realS : T.intS;
      for (auto& s : softs_) {
        if (s.id != o.label) continue;
        Term w = T.num(s.w, st), z = T.num(Rat(), st);
        parts.push_back(T.mkIte(s.f, z, w));
      }
      obj = parts.size() == 1 ? parts[0] : T.mk(Op::Add, st, parts);
    }
    if (o.maximize) obj = T.mkNeg(obj);
    std::string res;
    r = solveOne(obj, res, fixed);
    if (r != Result::Sat) break;
    if (o.maximize && res != "unknown") {
      if (res == "(- oo)") res = "oo";
      else {
        bool eps = res.find("epsilon") != std::string::npos;
        Evaluator ev(T, model_);
        Rat v = -T[ev.eval(obj)].num;
        if (eps) {
          std::string inner = res.substr(3, res.size() - 3 - 9);
          res = "(- " + std::string("(- ") + inner + ") epsilon)";
        } else res = T.str(T.num(v, T.sort(obj)));
      }
    }
    objResults_.push_back(res);
  }
  if (r == Result::Sat) {
    Model keep = model_;
    Evaluator ev(T, keep);
    for (auto& f : facts_)
      if (!ev.isTrue(f.f)) { reason_ = "model check failed"; return Result::Unknown; }
    model_ = keep;
  }
  return r;
}

}  // namespace entailer

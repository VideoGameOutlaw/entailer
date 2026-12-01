#include "simplex.hpp"



namespace entailer {

int Simplex::newVar(bool isInt) {
  int v = nVars();
  vars_.emplace_back();
  vars_.back().isInt = isInt;
  vars_.back().form.add(v, 1);
  return v;
}

int Simplex::slack(const Lin& l) {
  if (l.c.size() == 1 && l.c.begin()->second == Rat(1)) return l.c.begin()->first;
  std::vector<std::pair<int, Rat>> key(l.c.begin(), l.c.end());
  auto it = slackIndex_.find(key);
  if (it != slackIndex_.end()) return it->second;
  bool allInt = true;
  for (auto& [v, r] : l.c) allInt = allInt && isInt(v) && r.isInt();
  int s = newVar(allInt);
  Lin form;
  for (auto& [v, r] : l.c) form.add(v, r);
  vars_[size_t(s)].form = form;
  Row row;
  row.basic = s;
  DRat val;
  for (auto& [v, r] : l.c) {
    val = val + vars_[size_t(v)].beta * r;
    auto addTo = [&](int x, const Rat& k) {
      auto& e = row.c[x];
      e += k;
      if (e.isZero()) row.c.erase(x);
    };
    if (vars_[size_t(v)].row >= 0)
      for (auto& [x, k] : rows_[size_t(vars_[size_t(v)].row)].c) addTo(x, k * r);
    else addTo(v, r);
  }
  int ri = int(rows_.size());
  for (auto& [x, k] : row.c) vars_[size_t(x)].cols.insert(ri);
  vars_[size_t(s)].row = ri;
  vars_[size_t(s)].beta = val;
  rows_.push_back(std::move(row));
  slackIndex_[key] = s;
  return s;
}

void Simplex::addAtom(Lit l, int x, const DRat& b) {
  if (atoms_.count(var(l))) return;
  atoms_[var(l)] = {x, l, b};
  S.setTheoryVar(var(l));
  auto& list = byVar_[x];
  auto pos = std::lower_bound(list.begin(), list.end(), b, [](const std::pair<DRat, Lit>& p, const DRat& q) { return p.first < q; });
  auto link = [&](Lit small, Lit big) {  // small implies big
    if (small == big) return;
    std::vector<Lit> c{neg(small), big};
    int pid = P.add("la", c, {}, {Rat(1), Rat(1)});
    S.addClause(c, pid);
  };
  if (pos != list.begin()) link(std::prev(pos)->second, l);
  if (pos != list.end()) {
    link(l, pos->second);
    if (pos->first == b) link(pos->second, l);
  }
  list.insert(pos, {b, l});
  if (S.value(l) >= 0) incoming_.push_back(S.value(l) ? l : neg(l));
}

void Simplex::onAssign(Lit l) {
  if (atoms_.count(var(l))) incoming_.push_back(l);
}

void Simplex::conflict(std::vector<std::pair<Lit, Rat>> parts) {
  conflictsFound++;
  std::map<Lit, Rat> m;
  for (auto& [l, r] : parts) m[l] += r;
  std::vector<Lit> c;
  std::vector<Rat> k;
  for (auto& [l, r] : m) { c.push_back(neg(l)); k.push_back(r); }
  int pid = P.add("la", c, {}, k);
  S.addClause(c, pid);
}

bool Simplex::assertBound(int x, bool upper, const DRat& b, Lit l) {
  Var& v = vars_[size_t(x)];
  Bound& cur = upper ? v.hi : v.lo;
  Bound& other = upper ? v.lo : v.hi;
  if (cur.lit != -1 && (upper ? cur.b <= b : b <= cur.b)) return true;
  if (other.lit != -1 && (upper ? b < other.b : other.b < b)) {
    conflict({{l, Rat(1)}, {other.lit, Rat(1)}});
    return false;
  }
  trail_.push_back({x, upper, cur});
  cur = {b, l};
  if (v.row >= 0) dirty_.insert(x);
  else if (upper ? b < v.beta : v.beta < b) update(x, b);
  return true;
}

void Simplex::update(int x, const DRat& val) {
  DRat d = val - vars_[size_t(x)].beta;
  for (int r : vars_[size_t(x)].cols) {
    int b = rows_[size_t(r)].basic;
    vars_[size_t(b)].beta = vars_[size_t(b)].beta + d * rows_[size_t(r)].c.at(x);
    dirty_.insert(b);
  }
  vars_[size_t(x)].beta = val;
}

void Simplex::pivot(int ri, int x) {
  pivots++;
  Row& row = rows_[size_t(ri)];
  int b = row.basic;
  Rat a = row.c.at(x);
  Rat inv = Rat(1) / a;
  std::map<int, Rat> n;
  for (auto& [v, k] : row.c) {
    if (v == x) continue;
    n[v] = -(k * inv);
  }
  n[b] = inv;
  vars_[size_t(x)].cols.erase(ri);
  vars_[size_t(b)].cols.insert(ri);
  row.c = std::move(n);
  row.basic = x;
  vars_[size_t(x)].row = ri;
  vars_[size_t(b)].row = -1;
  for (int o : std::set<int>(vars_[size_t(x)].cols)) {
    Row& q = rows_[size_t(o)];
    Rat k = q.c.at(x);
    q.c.erase(x);
    for (auto& [v, r] : row.c) {
      auto e = q.c.emplace(v, Rat());
      e.first->second += k * r;
      if (e.first->second.isZero()) { q.c.erase(e.first); vars_[size_t(v)].cols.erase(o); }
      else if (e.second) vars_[size_t(v)].cols.insert(o);
    }
  }
  vars_[size_t(x)].cols.clear();
}

void Simplex::pivotUpdate(int ri, int x, const DRat& val) {
  int b = rows_[size_t(ri)].basic;
  Rat a = rows_[size_t(ri)].c.at(x);
  DRat th = (val - vars_[size_t(b)].beta) * (Rat(1) / a);
  vars_[size_t(b)].beta = val;
  vars_[size_t(x)].beta = vars_[size_t(x)].beta + th;
  for (int o : vars_[size_t(x)].cols)
    if (o != ri) {
      int y = rows_[size_t(o)].basic;
      vars_[size_t(y)].beta = vars_[size_t(y)].beta + th * rows_[size_t(o)].c.at(x);
      dirty_.insert(y);
    }
  dirty_.insert(x);
  pivot(ri, x);
}

bool Simplex::check() {
  int it = 0;
  while (!dirty_.empty()) {
    int x = *dirty_.begin();
    const Var& v = vars_[size_t(x)];
    bool low = v.row >= 0 && v.lo.lit != -1 && v.beta < v.lo.b;
    bool high = v.row >= 0 && v.hi.lit != -1 && v.hi.b < v.beta;
    if (!low && !high) { dirty_.erase(dirty_.begin()); continue; }
    if ((++it & 127) == 0 && budget && budget->expired()) return true;  // the search loop stops on the budget
    const Row& row = rows_[size_t(v.row)];
    int enter = -1;
    for (auto& [y, a] : row.c) {
      const Var& w = vars_[size_t(y)];
      bool inc = (a.sgn() > 0) == low;  // y must increase
      bool can = inc ? (w.hi.lit == -1 || w.beta < w.hi.b) : (w.lo.lit == -1 || w.lo.b < w.beta);
      if (can) { enter = y; break; }
    }
    if (enter < 0) {
      std::vector<std::pair<Lit, Rat>> parts{{low ? v.lo.lit : v.hi.lit, Rat(1)}};
      for (auto& [y, a] : row.c) {
        bool inc = (a.sgn() > 0) == low;
        parts.push_back({inc ? vars_[size_t(y)].hi.lit : vars_[size_t(y)].lo.lit, a.abs()});
      }
      conflict(parts);
      return false;
    }
    pivotUpdate(v.row, enter, low ? v.lo.b : v.hi.b);
  }
  return true;
}

void Simplex::propagate() {
  for (size_t i = 0; i < incoming_.size(); i++) {
    Lit l = incoming_[i];
    const AtomInfo& a = atoms_.at(var(l));
    bool ok;
    if (l == a.l) ok = assertBound(a.x, true, a.b, l);
    else ok = assertBound(a.x, false, isInt(a.x) ? DRat{a.b.r + Rat(1), Rat()} : DRat{a.b.r, a.b.d + Rat(1)}, l);
    if (!ok) { incoming_.clear(); return; }
  }
  incoming_.clear();
  check();
}

void Simplex::backtrack(int level) {
  incoming_.clear();
  if (int(levels_.size()) <= level) return;
  size_t to = levels_[size_t(level)];
  levels_.resize(size_t(level));
  while (trail_.size() > to) {
    Undo& u = trail_.back();
    Var& v = vars_[size_t(u.x)];
    (u.upper ? v.hi : v.lo) = u.old;
    trail_.pop_back();
  }
}

Simplex::IntResult Simplex::integerCheck(Branch& br, Cut& cut, int round) {
  std::vector<int> frac;
  for (int x = 0; x < nVars(); x++) {
    const Var& v = vars_[size_t(x)];
    // Slack variables follow from the originals, whose form is the variable itself.
    if (v.isInt && v.form.c.size() == 1 && v.form.c.begin()->first == x && (!v.beta.r.isInt() || !v.beta.d.isZero())) frac.push_back(x);
  }
  if (frac.empty()) return IntResult::Integral;
  if (round % 4 == 0 && equalityCut(cut)) return IntResult::Cut;
  if (round % 3 == 1) {
    for (int x : frac) {
      const Var& v = vars_[size_t(x)];
      if (v.row < 0) continue;
      bool ok = true;
      Lin form;
      form.add(v.form, 1);
      cut.premises.clear();
      cut.coefs.clear();
      size_t big = 0;
      for (auto& [y, a] : rows_[size_t(v.row)].c) {
        const Var& w = vars_[size_t(y)];
        if (!w.isInt) { ok = false; break; }
        bool atLo = w.lo.lit != -1 && w.beta == w.lo.b, atHi = w.hi.lit != -1 && w.beta == w.hi.b;
        Rat c = atLo ? a : -a;
        if (!atLo && !atHi) {
          if (!a.isInt() || !w.beta.r.isInt()) { ok = false; break; }
          form.add(w.form, -a);  // integral contribution
          form.k += a * w.beta.r;
          continue;
        }
        Rat f = c.frac(), fl = c - f;
        big = std::max(big, size_t(c.den().bits()));
        if (atLo) { form.add(w.form, -fl); form.k += fl * w.lo.b.r; }
        else { form.add(w.form, fl); form.k -= fl * w.hi.b.r; }
        if (!f.isZero()) {
          cut.premises.push_back(atLo ? w.lo.lit : w.hi.lit);
          cut.coefs.push_back(f);
        }
      }
      if (!ok || big > 40 || v.beta.r.isInt()) continue;
      // form >= beta with integer coefficients, so form >= ceil(beta).
      BigInt lo = (v.beta.r - form.k).ceil();
      form.k = 0;
      bool integral = !form.c.empty();
      for (auto& [y, a] : form.c) integral = integral && a.isInt() && a.num().bits() < 60;
      if (!integral) continue;
      cut.form = form;
      cut.lo = lo;
      cut.both = false;
      return IntResult::Cut;
    }
  }
  int x = frac[size_t(round) % frac.size()];
  const DRat& b = vars_[size_t(x)].beta;
  br.x = x;
  br.floor = b.r.isInt() && b.d.sgn() < 0 ? b.r.num() - BigInt(1) : b.r.floor();
  return IntResult::Branch;
}

// Solves the system of fixed integer forms over Z; reports a combination with no integer solution.
bool Simplex::equalityCut(Cut& cut) {
  struct Eq { std::map<int, BigInt> c; BigInt k; std::map<int, Rat> mult; };
  std::vector<Eq> eqs;
  std::vector<int> src;
  for (int x = 0; x < nVars(); x++) {
    const Var& v = vars_[size_t(x)];
    if (!v.isInt || v.lo.lit == -1 || v.hi.lit == -1 || !(v.lo.b == v.hi.b) || eqs.size() > 60) continue;
    Eq e;
    for (auto& [y, r] : v.form.c) e.c[y] = r.num();
    e.k = v.lo.b.r.num();
    e.mult[int(src.size())] = 1;
    src.push_back(x);
    eqs.push_back(e);
  }
  int fresh = nVars();
  for (size_t i = 0; i < eqs.size(); i++) {
    for (int guard = 0; guard < 200; guard++) {
      Eq& e = eqs[i];
      if (e.c.empty()) break;
      BigInt g;
      for (auto& [y, a] : e.c) g = BigInt::gcd(g, a);
      if (g.bits() > 50) return false;
      if (!(e.k % g).isZero()) {
        cut.form = Lin();
        cut.premises.clear(); cut.premises2.clear(); cut.coefs.clear();
        Rat r = Rat(e.k, g);
        for (auto& [m, f] : e.mult) {
          Rat q = f / Rat(g);
          if (q.isZero()) continue;
          const Var& v = vars_[size_t(src[size_t(m)])];
          cut.form.add(v.form, q);
          cut.premises.push_back(q.sgn() > 0 ? v.lo.lit : v.hi.lit);
          cut.premises2.push_back(q.sgn() > 0 ? v.hi.lit : v.lo.lit);
          cut.coefs.push_back(q.abs());
        }
        for (auto& [y, a] : cut.form.c) if (!a.isInt()) return false;
        if (cut.form.c.empty()) return false;
        cut.lo = r.ceil();
        cut.both = true;
        return true;
      }
      if (!g.isOne()) {
        for (auto& [y, a] : e.c) a = a / g;
        e.k = e.k / g;
        for (auto& [m, f] : e.mult) f = f / Rat(g);
      }
      int best = -1;
      for (auto& [y, a] : e.c)
        if (best < 0 || a.abs() < e.c[best].abs()) best = y;
      BigInt c = e.c[best];
      if (c.abs().isOne()) {
        for (size_t j = i + 1; j < eqs.size(); j++) {
          auto it = eqs[j].c.find(best);
          if (it == eqs[j].c.end()) continue;
          BigInt f = it->second * c;  // c is its own inverse
          for (auto& [y, a] : e.c) {
            BigInt& t = eqs[j].c[y];
            t = t - f * a;
            if (t.isZero()) eqs[j].c.erase(y);
          }
          eqs[j].k = eqs[j].k - f * e.k;
          for (auto& [m, r] : e.mult) eqs[j].mult[m] -= Rat(f) * r;
        }
        break;
      }
      // x = t - sum q_y y shrinks the other coefficients below |c|.
      std::map<int, BigInt> q;
      for (auto& [y, a] : e.c)
        if (y != best) q[y] = BigInt::floorDiv(a, c);
      int t = fresh++;
      for (size_t j = i; j < eqs.size(); j++) {
        auto it = eqs[j].c.find(best);
        if (it == eqs[j].c.end()) continue;
        BigInt f = it->second;
        eqs[j].c.erase(it);
        eqs[j].c[t] = f;
        for (auto& [y, k] : q) {
          BigInt& z = eqs[j].c[y];
          z = z - f * k;
          if (z.isZero()) eqs[j].c.erase(y);
        }
      }
    }
  }
  return false;
}

void Simplex::computeDelta() {
  delta_ = 1;
  std::vector<DRat> vals;
  for (const Var& v : vars_) {
    auto lim = [&](const DRat& a, const DRat& b) {  // a <= b must survive
      if (a.r < b.r && a.d > b.d) { Rat m = (b.r - a.r) / (a.d - b.d); if (m < delta_) delta_ = m; }
    };
    if (v.lo.lit != -1) lim(v.lo.b, v.beta);
    if (v.hi.lit != -1) lim(v.beta, v.hi.b);
    vals.push_back(v.beta);
  }
  std::sort(vals.begin(), vals.end());
  vals.erase(std::unique(vals.begin(), vals.end()), vals.end());
  if (vals.size() < 400)
    for (size_t i = 0; i < vals.size(); i++)
      for (size_t j = i + 1; j < vals.size(); j++) {
        if (vals[i].d == vals[j].d) continue;
        Rat m = (vals[j].r - vals[i].r) / (vals[i].d - vals[j].d);
        if (m.sgn() > 0 && m <= delta_) delta_ = m / Rat(2);
      }
}

bool Simplex::minimize(int v, DRat& out) {
  for (int it = 0; it < 20000; it++) {
    if (budget && budget->expired()) return false;
    std::vector<std::pair<int, Rat>> obj;
    if (vars_[size_t(v)].row >= 0)
      for (auto& [x, a] : rows_[size_t(vars_[size_t(v)].row)].c) obj.push_back({x, a});
    else obj.push_back({v, Rat(1)});
    int enter = -1;
    bool inc = false;
    for (auto& [x, a] : obj) {
      const Var& w = vars_[size_t(x)];
      inc = a.sgn() < 0;
      if (inc ? (w.hi.lit == -1 || w.beta < w.hi.b) : (w.lo.lit == -1 || w.lo.b < w.beta)) { enter = x; break; }
    }
    if (enter < 0) { out = vars_[size_t(v)].beta; return true; }
    const Var& w = vars_[size_t(enter)];
    Rat dir = inc ? Rat(1) : Rat(-1);
    bool has = false;
    DRat best;
    int row = -1;
    if (inc ? w.hi.lit != -1 : w.lo.lit != -1) { has = true; best = inc ? w.hi.b - w.beta : w.beta - w.lo.b; }
    for (int r : w.cols) {
      int b = rows_[size_t(r)].basic;
      Rat k = rows_[size_t(r)].c.at(enter) * dir;
      const Var& y = vars_[size_t(b)];
      DRat room;
      if (k.sgn() > 0 && y.hi.lit != -1) room = (y.hi.b - y.beta) * (Rat(1) / k);
      else if (k.sgn() < 0 && y.lo.lit != -1) room = (y.beta - y.lo.b) * (Rat(-1) / k);
      else continue;
      if (!has || room < best || (room == best && row >= 0 && b < rows_[size_t(row)].basic)) { has = true; best = room; row = r; }
    }
    if (!has) return false;
    if (row < 0) update(enter, w.beta + best * dir);
    else {
      int b = rows_[size_t(row)].basic;
      DRat target = vars_[size_t(b)].beta + best * (rows_[size_t(row)].c.at(enter) * dir);
      pivotUpdate(row, enter, target);
    }
    dirty_.clear();
  }
  return false;
}

}  // namespace entailer

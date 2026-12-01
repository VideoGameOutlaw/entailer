#include "sat.hpp"

#include <cmath>

namespace entailer {

int Sat::newVar() {
  int v = nVars();
  assign_.push_back(-1);
  phase_.push_back(0);
  seen_.push_back(0);
  seen0_.push_back(0);
  theoryVar_.push_back(0);
  level_.push_back(0);
  reason_.push_back(-1);
  tpos_.push_back(0);
  activity_.push_back(0);
  heapPos_.push_back(-1);
  watches_.emplace_back();
  watches_.emplace_back();
  heapInsert(v);
  return v;
}

void Sat::heapUp(int i) {
  int v = heap_[size_t(i)];
  while (i > 0) {
    int p = (i - 1) / 2;
    if (activity_[size_t(heap_[size_t(p)])] >= activity_[size_t(v)]) break;
    heap_[size_t(i)] = heap_[size_t(p)];
    heapPos_[size_t(heap_[size_t(i)])] = i;
    i = p;
  }
  heap_[size_t(i)] = v;
  heapPos_[size_t(v)] = i;
}
void Sat::heapDown(int i) {
  int v = heap_[size_t(i)], n = int(heap_.size());
  for (;;) {
    int c = 2 * i + 1;
    if (c >= n) break;
    if (c + 1 < n && activity_[size_t(heap_[size_t(c + 1)])] > activity_[size_t(heap_[size_t(c)])]) c++;
    if (activity_[size_t(heap_[size_t(c)])] <= activity_[size_t(v)]) break;
    heap_[size_t(i)] = heap_[size_t(c)];
    heapPos_[size_t(heap_[size_t(i)])] = i;
    i = c;
  }
  heap_[size_t(i)] = v;
  heapPos_[size_t(v)] = i;
}
void Sat::heapInsert(int v) {
  if (heapPos_[size_t(v)] >= 0) return;
  heap_.push_back(v);
  heapPos_[size_t(v)] = int(heap_.size()) - 1;
  heapUp(int(heap_.size()) - 1);
}
int Sat::heapPop() {
  int v = heap_[0];
  heapPos_[size_t(v)] = -1;
  int l = heap_.back();
  heap_.pop_back();
  if (!heap_.empty()) {
    heap_[0] = l;
    heapPos_[size_t(l)] = 0;
    heapDown(0);
  }
  return v;
}
void Sat::bumpVar(int v) {
  if ((activity_[size_t(v)] += inc_) > 1e100) {
    for (double& a : activity_) a *= 1e-100;
    inc_ *= 1e-100;
  }
  if (heapPos_[size_t(v)] >= 0) heapUp(heapPos_[size_t(v)]);
}

int Sat::alloc(const std::vector<Lit>& c, int lbd, int pid) {
  int r = int(mem_.size());
  mem_.push_back(int(c.size()));
  mem_.push_back(lbd);
  mem_.push_back(0);
  mem_.push_back(pid);
  mem_.insert(mem_.end(), c.begin(), c.end());
  return r;
}
void Sat::attach(int c) {
  Lit* l = lits(c);
  watches_[size_t(neg(l[0]))].push_back({c, l[1]});
  watches_[size_t(neg(l[1]))].push_back({c, l[0]});
}
void Sat::enqueue(Lit l, int reason) {
  int v = var(l);
  assign_[size_t(v)] = sign(l) ? 0 : 1;
  level_[size_t(v)] = decisionLevel();
  reason_[size_t(v)] = reason;
  tpos_[size_t(v)] = int(trail_.size());
  trail_.push_back(l);
}
void Sat::enqueueLazy(Lit l, int data) {
  if (value(l) == -1) enqueue(l, -2 - data);
}
void Sat::cancelUntil(int lvl) {
  if (decisionLevel() <= lvl) return;
  size_t start = size_t(trailLim_[size_t(lvl)]);
  for (size_t i = trail_.size(); i-- > start;) {
    int v = var(trail_[i]);
    phase_[size_t(v)] = char(assign_[size_t(v)]);
    assign_[size_t(v)] = -1;
    heapInsert(v);
  }
  trail_.resize(start);
  trailLim_.resize(size_t(lvl));
  qhead_ = start;
  thead_ = std::min(thead_, start);
  if (theory) theory->onBacktrack(lvl);
}

void Sat::addClause(std::vector<Lit> c, int pid) { pending_.emplace_back(std::move(c), pid); }

// Installs queued clauses. Returns a conflicting clause or -1.
int Sat::flushPending() {
  while (!pending_.empty()) {
    auto [c, pid] = std::move(pending_.back());
    pending_.pop_back();
    std::sort(c.begin(), c.end());
    c.erase(std::unique(c.begin(), c.end()), c.end());
    bool taut = false;
    for (size_t i = 0; i + 1 < c.size(); i++) taut |= c[i + 1] == neg(c[i]) && !sign(c[i]);
    for (Lit l : c) taut |= value(l) == 1 && level_[size_t(var(l))] == 0;
    if (taut) continue;
    auto key = [&](Lit l) { int v = value(l); return v == 1 ? 1 << 30 : v == -1 ? 1 << 29 : level_[size_t(var(l))]; };
    std::sort(c.begin(), c.end(), [&](Lit a, Lit b) { return key(a) > key(b); });
    int cr = alloc(c, -1, pid);
    clauses_.push_back(cr);
    if (c.empty()) return cr;
    if (c.size() == 1) {
      cancelUntil(0);
      if (value(c[0]) == 0) return cr;
      if (value(c[0]) == -1) enqueue(c[0], cr);
      continue;
    }
    attach(cr);
    if (value(c[1]) != 0 || value(c[0]) == 1) continue;
    if (value(c[0]) == 0) {
      int l0 = level_[size_t(var(c[0]))], l1 = level_[size_t(var(c[1]))];
      if (l0 == l1) { cancelUntil(l0); return cr; }
      cancelUntil(l1);
    }
    enqueue(c[0], cr);
  }
  return -1;
}

int Sat::propagateBool() {
  while (qhead_ < trail_.size()) {
    Lit p = trail_[qhead_++];
    propagations++;
    auto& ws = watches_[size_t(p)];
    size_t j = 0;
    for (size_t i = 0; i < ws.size(); i++) {
      Watch w = ws[i];
      if (value(w.blocker) == 1) { ws[j++] = w; continue; }
      int cr = w.cref;
      if (mem_[size_t(cr + 1)] == -3) continue;  // deleted
      Lit* l = lits(cr);
      Lit np = neg(p);
      if (l[0] == np) std::swap(l[0], l[1]);
      if (value(l[0]) == 1) { ws[j++] = {cr, l[0]}; continue; }
      int n = size(cr);
      bool moved = false;
      for (int k = 2; k < n; k++)
        if (value(l[k]) != 0) {
          std::swap(l[1], l[k]);
          watches_[size_t(neg(l[1]))].push_back({cr, l[0]});
          moved = true;
          break;
        }
      if (moved) continue;
      ws[j++] = {cr, l[0]};
      if (value(l[0]) == 0) {
        while (++i < ws.size()) ws[j++] = ws[i];
        ws.resize(j);
        return cr;
      }
      enqueue(l[0], cr);
    }
    ws.resize(j);
  }
  return -1;
}

int Sat::propagateAll() {
  for (;;) {
    int c = flushPending();
    if (c >= 0) return c;
    c = propagateBool();
    if (c >= 0) return c;
    if (!theory) return -1;
    while (thead_ < trail_.size()) {
      Lit l = trail_[thead_++];
      if (theoryVar_[size_t(var(l))]) theory->onAssign(l);
    }
    size_t before = trail_.size();
    theory->propagate();
    if (pending_.empty() && trail_.size() == before) return -1;
  }
}

int Sat::reasonClause(int v) {
  int r = reason_[size_t(v)];
  if (r >= -1) return r;
  Lit l = mkLit(v, assign_[size_t(v)] == 0);
  int pid = -1;
  std::vector<Lit> c = theory->explain(l, -2 - r, pid);
  int cr = alloc(c, -2, pid);
  temps_.push_back(cr);
  reason_[size_t(v)] = cr;
  return cr;
}

void Sat::collect0(int v, std::vector<int>& used) {
  std::vector<int> st{v};
  while (!st.empty()) {
    int x = st.back();
    st.pop_back();
    if (seen0_[size_t(x)]) continue;
    seen0_[size_t(x)] = 1;
    used.push_back(x);
    int r = reasonClause(x);
    if (r < 0) continue;
    for (int i = 0; i < size(r); i++)
      if (var(lits(r)[i]) != x) st.push_back(var(lits(r)[i]));
  }
}

std::vector<int> Sat::hintsFor(std::vector<int> vars, int confl) {
  std::vector<int> h;
  for (int v : vars) seen0_[size_t(v)] = 0;
  if (!proof_.on) return h;
  std::sort(vars.begin(), vars.end(), [&](int a, int b) { return tpos_[size_t(a)] < tpos_[size_t(b)]; });
  for (int v : vars) {
    int r = reason_[size_t(v)];
    if (r >= 0) h.push_back(mem_[size_t(r + 3)]);
  }
  if (confl >= 0) h.push_back(mem_[size_t(confl + 3)]);
  return h;
}

bool Sat::redundant(Lit l, std::vector<int>& resolved) {
  // Iterative check that l is implied by other literals marked seen.
  std::vector<int> st{var(l)}, marked, res;
  while (!st.empty()) {
    int v = st.back();
    st.pop_back();
    int r = reasonClause(v);
    if (r < 0) { for (int m : marked) seen_[size_t(m)] = 0; return false; }
    res.push_back(v);
    for (int i = 0; i < size(r); i++) {
      int u = var(lits(r)[i]);
      if (u == v || seen_[size_t(u)]) continue;
      if (level_[size_t(u)] == 0) continue;
      if (reason_[size_t(u)] == -1) { for (int m : marked) seen_[size_t(m)] = 0; return false; }
      seen_[size_t(u)] = 2;
      marked.push_back(u);
      st.push_back(u);
    }
  }
  for (int m : marked) seen_[size_t(m)] = 0;
  resolved.insert(resolved.end(), res.begin(), res.end());
  return true;
}

void Sat::analyze(int confl, std::vector<Lit>& out, int& back, std::vector<int>& hints) {
  out.assign(1, 0);
  std::vector<int> toClear, resolved;
  int pathC = 0, c = confl;
  Lit p = -1;
  size_t idx = trail_.size();
  do {
    if (mem_[size_t(c + 1)] >= 0) mem_[size_t(c + 2)] = int(conflicts);
    for (int i = 0; i < size(c); i++) {
      Lit q = lits(c)[i];
      int v = var(q);
      if (q == p || seen_[size_t(v)]) continue;
      if (level_[size_t(v)] == 0) { if (proof_.on) collect0(v, resolved); continue; }
      seen_[size_t(v)] = 1;
      toClear.push_back(v);
      bumpVar(v);
      if (level_[size_t(v)] >= decisionLevel()) pathC++;
      else out.push_back(q);
    }
    while (!seen_[size_t(var(trail_[idx - 1]))]) idx--;
    p = trail_[--idx];
    if (--pathC > 0) {
      c = reasonClause(var(p));
      resolved.push_back(var(p));
    }
    seen_[size_t(var(p))] = pathC > 0 ? 1 : seen_[size_t(var(p))];
  } while (pathC > 0);
  out[0] = neg(p);
  size_t j = 1;
  std::vector<int> minimised;
  for (size_t i = 1; i < out.size(); i++) {
    if (reason_[size_t(var(out[i]))] == -1 || !redundant(out[i], minimised)) out[j++] = out[i];
  }
  out.resize(j);
  if (proof_.on) {
    for (int v : minimised) resolved.push_back(v);
    for (size_t k = 0, n = minimised.size(); k < n; k++) {
      int r = reasonClause(minimised[k]);
      for (int i = 0; i < size(r); i++)
        if (level_[size_t(var(lits(r)[i]))] == 0) collect0(var(lits(r)[i]), resolved);
    }
    std::sort(resolved.begin(), resolved.end());
    resolved.erase(std::unique(resolved.begin(), resolved.end()), resolved.end());
  }
  hints = hintsFor(resolved, confl);
  back = 0;
  if (out.size() > 1) {
    size_t m = 1;
    for (size_t i = 2; i < out.size(); i++)
      if (level_[size_t(var(out[i]))] > level_[size_t(var(out[m]))]) m = i;
    std::swap(out[1], out[m]);
    back = level_[size_t(var(out[1]))];
  }
  for (int v : toClear) seen_[size_t(v)] = 0;
}

void Sat::analyzeFinal(Lit p) {  // p is an assumption that is false
  finalConflict.assign(1, neg(p));
  std::vector<int> used;
  std::vector<int> st{var(p)};
  std::vector<char> mark(assign_.size(), 0);
  while (!st.empty()) {
    int v = st.back();
    st.pop_back();
    if (mark[size_t(v)]) continue;
    mark[size_t(v)] = 1;
    if (level_[size_t(v)] == 0) { if (proof_.on) collect0(v, used); continue; }
    int r = reasonClause(v);
    if (r < 0) {
      Lit d = mkLit(v, assign_[size_t(v)] == 0);
      if (var(d) != var(p)) finalConflict.push_back(neg(d));
      else if (d != p) finalConflict.push_back(neg(d));
      continue;
    }
    used.push_back(v);
    for (int i = 0; i < size(r); i++) st.push_back(var(lits(r)[i]));
  }
  std::sort(used.begin(), used.end());
  used.erase(std::unique(used.begin(), used.end()), used.end());
  finalStep = proof_.addRup(finalConflict, hintsFor(used, -1));
}

void Sat::refuteAtRoot(int confl) {
  ok = false;
  finalConflict.clear();
  std::vector<int> used;
  if (proof_.on)
    for (int i = 0; i < size(confl); i++) collect0(var(lits(confl)[i]), used);
  finalStep = proof_.addRup({}, hintsFor(used, confl));
}

void Sat::reduceDb() {
  std::vector<char> locked;
  std::vector<int> keep;
  std::sort(learnt_.begin(), learnt_.end(), [&](int a, int b) {
    int la = mem_[size_t(a + 1)], lb = mem_[size_t(b + 1)];
    return la != lb ? la < lb : mem_[size_t(a + 2)] > mem_[size_t(b + 2)];
  });
  for (size_t i = 0; i < learnt_.size(); i++) {
    int c = learnt_[i];
    Lit l0 = lits(c)[0];
    bool lock = value(l0) == 1 && reason_[size_t(var(l0))] == c;
    if (i < learnt_.size() / 2 || mem_[size_t(c + 1)] <= 2 || lock) keep.push_back(c);
    else { mem_[size_t(c + 1)] = -3; wasted_ += size(c) + kHeader; }
  }
  learnt_ = keep;
  gc();
}

void Sat::gc() {
  std::vector<int> old = std::move(mem_);
  mem_.clear();
  std::unordered_map<int, int> moved;
  auto copy = [&](int c) {
    int r = int(mem_.size());
    mem_.insert(mem_.end(), old.begin() + c, old.begin() + c + kHeader + old[size_t(c)]);
    moved[c] = r;
    return r;
  };
  for (int& c : clauses_) c = copy(c);
  for (int& c : learnt_) c = copy(c);
  std::vector<int> t;
  std::unordered_map<int, char> used;
  for (Lit l : trail_) if (reason_[size_t(var(l))] >= 0) used[reason_[size_t(var(l))]] = 1;
  for (int c : temps_) if (used.count(c)) t.push_back(copy(c));
  temps_ = t;
  for (Lit l : trail_) {
    int& r = reason_[size_t(var(l))];
    if (r >= 0) r = moved.at(r);
  }
  for (auto& w : watches_) {
    size_t j = 0;
    for (auto& x : w) {
      auto it = moved.find(x.cref);
      if (it != moved.end()) w[j++] = {it->second, x.blocker};
    }
    w.resize(j);
  }
  wasted_ = 0;
}

static double luby(double y, int x) {
  int sz, seq;
  for (sz = 1, seq = 0; sz < x + 1; seq++, sz = 2 * sz + 1) {}
  while (sz - 1 != x) { sz = (sz - 1) >> 1; seq--; x = x % sz; }
  return std::pow(y, seq);
}

int Sat::solve(const std::vector<Lit>& as) {
  cancelUntil(0);
  finalConflict.clear();
  if (!ok) return 0;
  long limit = 100, since = 0, nextReduce = conflicts + 4000;
  int rs = 0;
  int polls = 0;
  for (;;) {
    int confl = propagateAll();
    if (confl >= 0) {
      int mx = 0;
      for (int i = 0; i < size(confl); i++) mx = std::max(mx, level_[size_t(var(lits(confl)[i]))]);
      cancelUntil(mx);
      conflicts++;
      since++;
      if (decisionLevel() == 0) { refuteAtRoot(confl); return 0; }
      std::vector<Lit> out;
      std::vector<int> hints;
      int back;
      analyze(confl, out, back, hints);
      int pid = proof_.addRup(out, hints);
      int lbd = 0;
      std::vector<int> lv;
      for (Lit l : out) lv.push_back(level_[size_t(var(l))]);
      std::sort(lv.begin(), lv.end());
      lbd = int(std::unique(lv.begin(), lv.end()) - lv.begin());
      cancelUntil(back);
      int cr = alloc(out, lbd, pid);
      mem_[size_t(cr + 2)] = int(conflicts);
      learnts++;
      if (out.size() == 1) clauses_.push_back(cr);
      else { learnt_.push_back(cr); attach(cr); }
      enqueue(out[0], cr);
      inc_ /= 0.95;
      if ((conflicts & 63) == 0 && budget && budget->expired()) { cancelUntil(0); return -1; }
      continue;
    }
    if (since >= limit) {
      since = 0;
      limit = long(100 * luby(2, ++rs));
      restarts++;
      cancelUntil(0);
      if (conflicts >= nextReduce) { reduceDb(); nextReduce = conflicts + 4000 + 500 * rs; }
      continue;
    }
    if ((++polls & 255) == 0 && budget && budget->expired()) { cancelUntil(0); return -1; }
    Lit next = -1;
    while (decisionLevel() < int(as.size())) {
      Lit p = as[size_t(decisionLevel())];
      if (value(p) == 1) { trailLim_.push_back(int(trail_.size())); if (theory) theory->onNewLevel(); }
      else if (value(p) == 0) { analyzeFinal(p); cancelUntil(0); return 0; }
      else { next = p; break; }
    }
    if (next == -1) {
      while (!heap_.empty()) {
        int v = heapPop();
        if (assign_[size_t(v)] == -1) { next = mkLit(v, !phase_[size_t(v)]); break; }
      }
      if (next == -1) {
        if (!theory) return 1;
        Final f = theory->finalCheck();
        if (f == Final::Ok && pending_.empty()) return 1;  // the caller reads the assignment before cancelling
        if (f == Final::GiveUp) { cancelUntil(0); return -1; }
        if (budget && budget->expired()) { cancelUntil(0); return -1; }
        continue;
      }
      decisions++;
    }
    trailLim_.push_back(int(trail_.size()));
    if (theory) theory->onNewLevel();
    enqueue(next, -1);
  }
}

}  // namespace entailer

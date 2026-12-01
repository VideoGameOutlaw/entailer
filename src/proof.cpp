// Proof emission: trims to the dependency cone of the final step and prints it.
#include "proof.hpp"

#include <functional>
#include <ostream>
#include <set>

namespace entailer {

void writeProof(std::ostream& o, const TermTable& T, const Proof& p, int finalStep, const std::vector<Term>& atomOf,
                const std::vector<char>& isSelector, int checkIndex) {
  o << "p entailer 1 " << checkIndex << "\n";
  std::vector<char> used(p.steps.size(), 0);
  std::vector<int> st{finalStep};
  std::map<Lit, int> inputUnit;
  for (size_t i = 0; i < p.steps.size(); i++)
    if (p.steps[i].rule == "input" && p.steps[i].lits.size() == 1) inputUnit[p.steps[i].lits[0]] = int(i);
  std::vector<int> tail;  // assumption units that close the final clause
  for (Lit l : p.steps[size_t(finalStep)].lits)
    if (!isSelector[size_t(var(l))]) {
      auto it = inputUnit.find(neg(l));
      if (it != inputUnit.end()) { tail.push_back(it->second); st.push_back(it->second); }
    }
  while (!st.empty()) {
    int s = st.back();
    st.pop_back();
    if (s < 0 || used[size_t(s)]) continue;
    used[size_t(s)] = 1;
    for (int h : p.steps[size_t(s)].hints) st.push_back(h);
  }
  // Variables in use, closed under gate inputs.
  std::map<int, const GateDef*> gateOf;
  for (auto& g : p.gates) gateOf[g.out] = &g;
  std::set<int> vars{0};
  std::vector<int> vs;
  auto addVar = [&](int v) { if (!isSelector[size_t(v)] && vars.insert(v).second) vs.push_back(v); };
  for (size_t i = 0; i < used.size(); i++)
    if (used[i]) for (Lit l : p.steps[i].lits) addVar(var(l));
  std::unordered_map<int, std::vector<const BlastDef*>> blastByVar;
  std::map<Term, const BlastDef*> blastOf;
  for (auto& b : p.blasts) {
    blastOf[b.t] = &b;
    if (T.sort(b.t) == T.boolS) blastByVar[var(b.bits[0])].push_back(&b);
  }
  std::set<const BlastDef*> blasts;
  std::set<Term> terms;
  std::vector<Term> order;
  std::function<void(Term)> addTerm = [&](Term t) {
    if (!terms.insert(t).second) return;
    if (T.op(t) == Op::BvBit) {
      auto it = blastOf.find(T.arg(t, 0));
      if (it != blastOf.end() && blasts.insert(it->second).second)
        for (Lit l : it->second->bits) addVar(var(l));
    }
    if (T.sort(t) == T.boolS) {
      auto it = blastOf.find(t);
      if (it != blastOf.end() && blasts.insert(it->second).second) addVar(var(it->second->bits[0]));
    }
    if (T.op(t) != Op::Forall) for (Term a : T[t].args) addTerm(a);
    order.push_back(t);
  };
  for (size_t i = 0; i < used.size(); i++)
    if (used[i]) for (Term t : p.steps[i].terms) addTerm(t);
  while (!vs.empty()) {
    int v = vs.back();
    vs.pop_back();
    auto g = gateOf.find(v);
    if (g != gateOf.end()) for (Lit l : g->second->in) addVar(var(l));
    else if (atomOf[size_t(v)] >= 0) addTerm(atomOf[size_t(v)]);
  }
  addTerm(T.t_);
  // Skolem and other internal constants occurring in the printed terms (also under quantifiers).
  std::set<int> skolems;
  std::set<Term> seen;
  std::function<void(Term)> scan = [&](Term t) {
    if (!seen.insert(t).second) return;
    if (T.op(t) == Op::App && T[t].args.empty() && T.func(T[t].p0).internal) skolems.insert(T[t].p0);
    for (Term a : T[t].args) scan(a);
  };
  for (Term t : order) scan(t);
  for (int f : skolems) o << "s " << T.func(f).name << " " << T.sortStr(T.func(f).res) << "\n";
  std::unordered_map<Term, int> shared;
  // Terms with free bound variables are printed only inside their quantifier.
  std::unordered_map<Term, bool> fb;
  for (Term t : order) {
    if (T.hasFreeBVar(t, fb)) continue;
    o << "d " << t << " " << T.print(t, &shared) << "\n";
    shared[t] = t;
  }
  for (int v : vars)
    if (!gateOf.count(v) && atomOf[size_t(v)] >= 0) o << "a " << v << " " << atomOf[size_t(v)] << "\n";
  auto num = [](Lit l) { return std::to_string(sign(l) ? -(var(l) + 1) : var(l) + 1); };
  static const char* kinds[] = {"and", "xor", "ite", "maj"};
  for (int v : vars) {
    auto g = gateOf.find(v);
    if (g == gateOf.end()) continue;
    o << "g " << v << " " << kinds[g->second->kind];
    for (Lit l : g->second->in) o << " " << num(l);
    o << "\n";
  }
  for (auto* b : blasts) {
    if (!shared.count(b->t)) continue;
    o << "b " << b->t;
    for (Lit l : b->bits) o << " " << num(l);
    o << "\n";
  }
  auto line = [&](size_t i) {
    const ProofStep& s = p.steps[i];
    o << "c " << i << " " << s.rule;
    for (Lit l : s.lits) if (!isSelector[size_t(var(l))]) o << " " << num(l);
    o << " 0";
    if (s.rule == "rup") for (int h : s.hints) o << " " << h;
    for (auto& r : s.coefs) o << " " << r.str();
    for (Term t : s.terms) o << " ?" << t;
    o << "\n";
  };
  for (size_t i = 0; i < used.size(); i++) if (used[i]) line(i);
  if (!tail.empty()) {
    o << "c " << p.steps.size() << " rup 0";
    for (int t : tail) o << " " << t;
    o << " " << finalStep << "\n";
  }
  o << "q " << (tail.empty() ? size_t(finalStep) : p.steps.size()) << "\n";
}

}  // namespace entailer

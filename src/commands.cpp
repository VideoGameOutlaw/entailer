#include "commands.hpp"

#include <algorithm>
#include <fstream>
#include <ostream>
#include <sstream>

namespace entailer {

Commands::Commands(std::ostream& out, CliOptions o) : out_(out), cli_(std::move(o)) {
  optProofs_ = cli_.proofs;
  resetAll();
}

Options Commands::engineOptions() const {
  Options o;
  o.timeoutMs = cli_.timeoutMs;
  o.proofs = optProofs_;
  return o;
}

void Commands::resetAll() {
  S_.reset();
  R_.reset();
  E_.reset();
  T_ = std::make_unique<TermTable>();
  E_ = std::make_unique<Elab>(*T_);
  R_ = std::make_unique<Rewriter>(*T_);
  facts_.clear();
  named_.clear();
  levels_.clear();
  softs_.clear();
  objectives_.clear();
  haveResult_ = false;
  logic_.clear();
}

// Rebuilds the engine from the current facts (after option changes or reset-assertions).
void Commands::resetSolver() {
  S_ = std::make_unique<Smt>(*T_, engineOptions());
  size_t k = 0;
  for (size_t i = 0; i <= facts_.size(); i++) {
    while (k < levels_.size() && levels_[k].asserts == i) { S_->push(); k++; }
    if (i < facts_.size()) S_->assertTerm(prep(facts_[i].f), facts_[i].tracked);
  }
}

Term Commands::prep(Term f) { return optProofs_ || cli_.noRewrite ? f : R_->simplify(f); }

void Commands::assertFact(Term f, bool named) {
  bool tracked = named && optCores_;
  facts_.push_back({f, tracked});
  if (S_) S_->assertTerm(prep(f), tracked);
}

void Commands::report(const std::string& m) {
  hadError = true;
  std::string q;
  for (char c : m) { q += c; if (c == '"') q += c; }
  out_ << "(error \"" << q << "\")" << std::endl;
}

bool Commands::run(Reader& r) {
  for (;;) {
    SExpr e;
    try {
      if (!r.next(e)) return true;
    } catch (Error& x) {
      report(x.what());
      r.recover();
      continue;
    }
    try {
      if (!exec(e)) return false;
    } catch (std::exception& x) {
      report(x.what());
    }
    out_.flush();
  }
}

static void arity(const SExpr& e, size_t n) {
  if (e.kids.size() != n + 1) Elab::fail(e, e.kids[0].text + " expects " + std::to_string(n) + " arguments");
}

static Rat constant(const TermTable& T, Term t, const SExpr& at) {
  if (T.op(t) == Op::Num) return T[t].num;
  if (T.op(t) == Op::Mul && T[t].args.size() == 2 && T.op(T.arg(t, 0)) == Op::Num && T.op(T.arg(t, 1)) == Op::Num)
    return T[T.arg(t, 0)].num * T[T.arg(t, 1)].num;
  Elab::fail(at, "numeric constant expected");
}

bool Commands::exec(const SExpr& e) {
  if (!e.isList() || e.kids.empty() || e.kids[0].kind != SExpr::Symbol) Elab::fail(e, "command expected");
  TermTable& T = *T_;
  Elab& E = *E_;
  const std::string& c = e.kids[0].text;
  auto success = [&] { if (printSuccess_) out_ << "success\n"; };
  auto count = [&](int dflt) {
    if (e.kids.size() < 2) return dflt;
    if (e.kids[1].kind != SExpr::Numeral || e.kids[1].text.size() > 6) Elab::fail(e.kids[1], "numeral expected");
    return std::stoi(e.kids[1].text);
  };
  if (c == "exit") return false;
  if (c == "set-logic") { arity(e, 1); logic_ = e.kids[1].text; success(); return true; }
  if (c == "set-info") { success(); return true; }
  if (c == "set-option") {
    if (e.kids.size() < 3) Elab::fail(e, "set-option expects a name and a value");
    const std::string &k = e.kids[1].text, &v = e.kids[2].text;
    bool on = v == "true";
    if (k == ":produce-unsat-cores") optCores_ = on;
    else if (k == ":produce-proofs") { if (optProofs_ != on && S_) S_.reset(); optProofs_ = on || cli_.proofs; }
    else if (k == ":minimal-unsat-cores" || k == ":smt.core.minimize") { minimalCores_ = on; optCores_ = optCores_ || on; }
    else if (k == ":print-success") printSuccess_ = on;
    else if (k == ":timeout" || k == ":reproducible-resource-limit") { if (e.kids[2].kind != SExpr::Numeral) Elab::fail(e, "numeral expected"); cli_.timeoutMs = std::stol(v); S_.reset(); }
    success();
    return true;
  }
  if (c == "get-option" || c == "get-info") {
    arity(e, 1);
    const std::string& k = e.kids[1].text;
    if (k == ":name") out_ << "(:name \"entailer\")\n";
    else if (k == ":version") out_ << "(:version \"1.0.0\")\n";
    else if (k == ":authors") out_ << "(:authors \"entailer contributors\")\n";
    else if (k == ":reason-unknown") out_ << "(:reason-unknown \"" << reason_ << "\")\n";
    else if (k == ":all-statistics") { out_ << "("; printStats(out_); out_ << ")\n"; }
    else out_ << "unsupported\n";
    return true;
  }
  if (c == "echo") { arity(e, 1); out_ << e.kids[1].text << "\n"; return true; }
  if (c == "declare-const") { arity(e, 2); E.declareFun(e.kids[1], e.kids[1].text, {}, E.sort(e.kids[2])); success(); return true; }
  if (c == "declare-fun") {
    arity(e, 3);
    if (!e.kids[2].isList()) Elab::fail(e.kids[2], "sort list expected");
    std::vector<Sort> a;
    for (auto& s : e.kids[2].kids) a.push_back(E.sort(s));
    E.declareFun(e.kids[1], e.kids[1].text, a, E.sort(e.kids[3]));
    success();
    return true;
  }
  if (c == "declare-sort") {
    if (e.kids.size() < 2) Elab::fail(e, "declare-sort expects a name");
    E.declareSort(e.kids[1], e.kids.size() > 2 ? std::stoi(e.kids[2].text) : 0);
    success();
    return true;
  }
  if (c == "define-sort") { arity(e, 3); E.defineSort(e.kids[1], e.kids[2], e.kids[3]); success(); return true; }
  if (c == "define-fun" || c == "define-fun-rec") { arity(e, 4); E.defineFun(e.kids[1], e.kids[2], e.kids[3], e.kids[4], c != "define-fun"); success(); return true; }
  if (c == "define-const") { arity(e, 3); SExpr none; E.defineFun(e.kids[1], none, e.kids[2], e.kids[3], false); success(); return true; }
  if (c == "declare-datatypes") {
    arity(e, 2);
    std::vector<SExpr> names;
    for (auto& n : e.kids[1].kids) {
      if (!n.isList()) { names.push_back(n); continue; }
      if (n.kids.size() != 2 || n.kids[1].text != "0") Elab::fail(n, "parametric datatypes are not supported");
      names.push_back(n.kids[0]);
    }
    if (names.size() != e.kids[2].kids.size()) Elab::fail(e, "datatype names and definitions differ in number");
    E.declareDatatypes(names, e.kids[2].kids);
    success();
    return true;
  }
  if (c == "declare-datatype") { arity(e, 2); E.declareDatatypes({e.kids[1]}, {e.kids[2]}); success(); return true; }
  if (c == "assert") {
    arity(e, 1);
    size_t n0 = E.named.size();
    Term f = E.boolTerm(e.kids[1]);
    bool top = e.kids[1].isList() && !e.kids[1].kids.empty() && e.kids[1].kids[0].isSym("!") && E.named.size() > n0;
    if (top) named_.push_back({E.named.back().first, f});
    haveResult_ = false;
    assertFact(f, top);
    success();
    return true;
  }
  if (c == "assert-soft") {
    if (e.kids.size() < 2) Elab::fail(e, "assert-soft expects a formula");
    Soft s{E.boolTerm(e.kids[1]), Rat(1), "goal"};
    for (size_t i = 2; i + 1 < e.kids.size(); i += 2) {
      if (e.kids[i].text == ":weight") s.w = constant(T, E.term(e.kids[i + 1]), e.kids[i + 1]);
      else if (e.kids[i].text == ":id") s.id = e.kids[i + 1].text;
    }
    softs_.push_back(s);
    bool found = false;
    for (auto& o : objectives_) found = found || (o.soft && o.label == s.id);
    if (!found) objectives_.push_back({-1, false, s.id, true});
    success();
    return true;
  }
  if (c == "minimize" || c == "maximize") {
    arity(e, 1);
    Term t = E.term(e.kids[1]);
    if (T.kind(t) != SK::Int && T.kind(t) != SK::Real) Elab::fail(e.kids[1], "objective must be arithmetic");
    objectives_.push_back({t, c == "maximize", toString(e.kids[1]), false});
    success();
    return true;
  }
  if (c == "push") {
    for (int i = count(1); i-- > 0;) {
      levels_.push_back({E.mark(), facts_.size(), objectives_.size(), softs_.size(), named_.size()});
      if (S_) S_->push();
    }
    success();
    return true;
  }
  if (c == "pop") {
    int n = count(1);
    if (size_t(n) > levels_.size()) Elab::fail(e, "pop without matching push");
    while (n-- > 0) {
      Level l = levels_.back();
      levels_.pop_back();
      E.popTo(l.symbols);
      facts_.resize(l.asserts);
      objectives_.resize(l.objectives);
      softs_.resize(l.softs);
      named_.resize(l.named);
      if (S_) S_->pop();
      dirty_ = true;
    }
    haveResult_ = false;
    success();
    return true;
  }
  if (c == "check-sat") { arity(e, 0); checkSat({}); return true; }
  if (c == "check-sat-assuming") {
    arity(e, 1);
    Terms a;
    for (auto& k : e.kids[1].kids) a.push_back(E.boolTerm(k));
    checkSat(a);
    return true;
  }
  auto needSat = [&] { if (!haveResult_ || last_ != Result::Sat) throw Error("no model available"); };
  auto needUnsat = [&] { if (!haveResult_ || last_ != Result::Unsat) throw Error("last answer was not unsat"); };
  if (c == "get-model") { needSat(); printModel(); return true; }
  if (c == "get-value") {
    arity(e, 1);
    needSat();
    out_ << "(";
    bool first = true;
    for (auto& k : e.kids[1].kids) {
      Term t = E.term(k);
      Evaluator ev(T, model_);
      out_ << (first ? "" : "\n ") << "(" << toString(k) << " " << T.str(ev.eval(t)) << ")";
      first = false;
    }
    out_ << ")\n";
    return true;
  }
  if (c == "get-unsat-core") { needUnsat(); if (!optCores_) throw Error("set :produce-unsat-cores first"); printCore(); return true; }
  if (c == "get-unsat-assumptions") {
    needUnsat();
    out_ << "(";
    bool first = true;
    for (Term a : lastAssumptions_)
      if (std::find(core_.begin(), core_.end(), prep(a)) != core_.end()) { out_ << (first ? "" : " ") << T.str(a); first = false; }
    out_ << ")\n";
    return true;
  }
  if (c == "get-proof") { needUnsat(); if (!optProofs_) throw Error("set :produce-proofs first"); out_ << proofText_; return true; }
  if (c == "get-assertions") {
    out_ << "(";
    for (size_t i = 0; i < facts_.size(); i++) out_ << (i ? "\n " : "") << T.str(facts_[i].f);
    out_ << ")\n";
    return true;
  }
  if (c == "get-objectives") {
    out_ << "(objectives";
    for (size_t i = 0; i < objResults_.size() && i < objectives_.size(); i++) out_ << "\n (" << objectives_[i].label << " " << objResults_[i] << ")";
    out_ << "\n)\n";
    return true;
  }
  if (c == "reset") { resetAll(); success(); return true; }
  if (c == "reset-assertions") {
    while (!levels_.empty()) { E.popTo(levels_.back().symbols); levels_.pop_back(); }
    facts_.clear();
    named_.clear();
    softs_.clear();
    objectives_.clear();
    S_.reset();
    haveResult_ = false;
    success();
    return true;
  }
  Elab::fail(e, "unknown command " + c);
}

Result Commands::solve(const Terms& assumptions) {
  if (!S_) resetSolver();
  Terms a;
  for (Term t : assumptions) a.push_back(prep(t));
  Result r = S_->check(a);
  if (r == Result::Unknown && dirty_ && S_->reason != "timeout") {
    // Leftovers of popped scopes can defeat the completeness checks; retry on a clean engine.
    resetSolver();
    dirty_ = false;
    r = S_->check(a);
  }
  if (r == Result::Sat) {
    model_ = S_->model();
    // The answer is confirmed on the formulas as written, not on their simplified forms.
    {
      try {
        bool quant = false;
        for (auto& f : facts_) {
          std::vector<Term> st{f.f};
          std::unordered_map<Term, char> seen;
          while (!st.empty()) {
            Term t = st.back();
            st.pop_back();
            if (seen[t]++) continue;
            quant = quant || T_->op(t) == Op::Forall;
            for (Term x : (*T_)[t].args) st.push_back(x);
          }
        }
        if (!quant) {
          Evaluator ev(*T_, model_);
          for (auto& f : facts_) if (!ev.isTrue(f.f)) { r = Result::Unknown; S_->reason = "model check failed"; S_->modelFailures++; }
          for (Term t : assumptions) if (!ev.isTrue(t)) { r = Result::Unknown; S_->reason = "model check failed"; }
        }
      } catch (Error& x) {
        r = Result::Unknown;
        S_->reason = x.what();
      }
    }
  }
  reason_ = S_->reason;
  if (r == Result::Unsat) core_ = S_->core;
  return r;
}

void Commands::checkSat(const Terms& assumptions) {
  lastAssumptions_ = assumptions;
  proofText_.clear();
  objResults_.clear();
  checkIndex_++;
  try {
    if (logic_ == "HORN") {
      std::ostringstream info;
      Terms cl;
      for (auto& f : facts_) cl.push_back(f.f);
      cl.insert(cl.end(), assumptions.begin(), assumptions.end());
      last_ = solveHorn(*T_, cl, cli_.timeoutMs ? cli_.timeoutMs : 60000, info);
      reason_ = "bounds exhausted";
      out_ << resultName(last_) << "\n" << info.str();
      model_ = Model();
      haveResult_ = false;  // neither models nor cores are kept for Horn answers
      return;
    }
    last_ = objectives_.empty() ? solve(assumptions) : optimize();
  } catch (CannotEval& x) {
    last_ = Result::Unknown;
    reason_ = x.what();
  } catch (Error& x) {
    S_.reset();
    throw;
  }
  haveResult_ = true;
  if (last_ == Result::Unsat && optProofs_ && objectives_.empty()) {
    std::ostringstream p;
    S_->emitProof(p, checkIndex_);
    proofText_ = p.str();
    if (!cli_.proofFile.empty()) {
      std::ofstream f(cli_.proofFile, checkIndex_ == 1 ? std::ios::trunc : std::ios::app);
      f << proofText_;
    }
  }
  out_ << resultName(last_) << "\n";
}

void Commands::printModel() {
  TermTable& T = *T_;
  out_ << "(\n";
  for (auto& [s, dom] : model_.domain) {
    out_ << "  ; universe of " << T.sortStr(s) << ":";
    for (Term v : dom) out_ << " " << T.str(v);
    out_ << "\n";
  }
  for (int f : E_->userFuncs()) {
    Func fn = T.func(f);
    FuncInterp in;
    auto it = model_.funcs.find(f);
    if (it != model_.funcs.end()) in = it->second;
    Term def = in.def >= 0 ? in.def : T.defaultValue(fn.res);
    out_ << "  (define-fun " << T.symbol(fn.name) << " (";
    for (size_t i = 0; i < fn.args.size(); i++) out_ << (i ? " " : "") << "(x!" << i << " " << T.sortStr(fn.args[i]) << ")";
    out_ << ") " << T.sortStr(fn.res) << "\n    ";
    if (fn.args.empty()) { out_ << T.str(in.table.count({}) ? in.table.at({}) : def) << ")\n"; continue; }
    int open = 0;
    for (auto& [k, v] : in.table) {
      if (v == def) continue;
      out_ << "(ite ";
      if (k.size() > 1) out_ << "(and";
      for (size_t i = 0; i < k.size(); i++) out_ << (k.size() > 1 ? " " : "") << "(= x!" << i << " " << T.str(k[i]) << ")";
      if (k.size() > 1) out_ << ")";
      out_ << " " << T.str(v) << " ";
      open++;
    }
    out_ << T.str(def) << std::string(size_t(open), ')') << ")\n";
  }
  out_ << ")\n";
}

// Deletion-based minimisation: every remaining assertion is needed.
Terms Commands::minimizeCore(Terms core) {
  Terms fixed;
  for (auto& f : facts_) if (!f.tracked) fixed.push_back(prep(f.f));
  for (Term t : lastAssumptions_) fixed.push_back(prep(t));
  for (size_t i = 0; i < core.size();) {
    Options o = engineOptions();
    o.proofs = false;
    Smt s(*T_, o);
    for (Term t : fixed) s.assertTerm(t, false);
    for (size_t j = 0; j < core.size(); j++) if (j != i) s.assertTerm(core[j], true);
    if (s.check({}) == Result::Unsat) {
      Terms keep;
      for (size_t j = 0; j < core.size(); j++)
        if (j != i && std::find(s.core.begin(), s.core.end(), core[j]) != s.core.end()) keep.push_back(core[j]);
      // Entries before i were already shown necessary and therefore stay.
      size_t before = 0;
      for (size_t j = 0; j < i; j++) if (std::find(keep.begin(), keep.end(), core[j]) != keep.end()) before++;
      core = keep;
      i = before;
    } else i++;
  }
  return core;
}

void Commands::printCore() {
  Terms core = core_;
  if (minimalCores_) core = minimizeCore(core);
  out_ << "(";
  bool first = true;
  for (auto& n : named_)
    if (auto it = std::find(core.begin(), core.end(), prep(n.f)); it != core.end()) {
      core.erase(it);  // assertions with the same simplified form are interchangeable
      out_ << (first ? "" : " ") << T_->symbol(n.name); first = false; }
  out_ << ")\n";
}

void Commands::printStats(std::ostream& o) const {
  if (!S_) return;
  for (auto& [k, v] : S_->stats()) o << ":" << k << " " << v << " ";
  o << ":model-failures " << S_->modelFailures;
}

}  // namespace entailer

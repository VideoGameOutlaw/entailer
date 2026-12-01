// entailer-check problem.smt2 proof: replays the script and validates each proof block.
#include <pthread.h>

#include <fstream>
#include <iostream>
#include <memory>
#include <sstream>

#include "check.hpp"

using namespace entailer;

static std::string slurp(const char* p, bool& ok) {
  std::ifstream f(p);
  ok = bool(f);
  std::stringstream s;
  s << f.rdbuf();
  return s.str();
}

static int realMain(int argc, char** argv) {
  bool verbose = argc == 4 && std::string(argv[3]) == "--verbose";
  if (argc != 3 && !verbose) {
    std::cerr << "usage: entailer-check problem.smt2 proof-file [--verbose]\n";
    return 2;
  }
  bool ok1, ok2;
  std::string script = slurp(argv[1], ok1), proof = slurp(argv[2], ok2);
  if (!ok1 || !ok2) { std::cerr << "entailer-check: cannot open input\n"; return 2; }
  std::map<int, std::vector<std::string>> blocks;
  int cur = 0;
  std::istringstream in(proof);
  for (std::string line; std::getline(in, line);) {
    if (line.compare(0, 13, "p entailer 1 ") == 0) cur = std::atoi(line.c_str() + 13);
    blocks[cur].push_back(line);
  }
  if (blocks.count(0)) { std::cout << "rejected: lines before the header\n"; return 1; }
  auto T = std::make_unique<TermTable>();
  auto E = std::make_unique<Elab>(*T);
  std::vector<Term> facts;
  std::vector<std::pair<size_t, size_t>> levels;
  int index = 0, verified = 0;
  Reader r(script);
  SExpr e;
  try {
    while (r.next(e)) {
      if (!e.isList() || e.kids.empty()) throw Error("command expected");
      const std::string c = e.kids[0].text;
      auto arg = [&](size_t i) -> const SExpr& { if (i >= e.kids.size()) Elab::fail(e, "missing argument"); return e.kids[i]; };
      if (c == "exit") break;
      if (c == "declare-const") E->declareFun(arg(1), arg(1).text, {}, E->sort(arg(2)));
      else if (c == "declare-fun") {
        std::vector<Sort> a;
        for (auto& s : arg(2).kids) a.push_back(E->sort(s));
        E->declareFun(arg(1), arg(1).text, a, E->sort(arg(3)));
      } else if (c == "declare-sort") E->declareSort(arg(1), e.kids.size() > 2 ? std::atoi(e.kids[2].text.c_str()) : 0);
      else if (c == "define-sort") E->defineSort(arg(1), arg(2), arg(3));
      else if (c == "define-fun") E->defineFun(arg(1), arg(2), arg(3), arg(4), false);
      else if (c == "define-const") E->defineFun(arg(1), SExpr(), arg(2), arg(3), false);
      else if (c == "declare-datatypes") {
        std::vector<SExpr> n;
        for (auto& x : arg(1).kids) n.push_back(x.isList() ? x.kids.at(0) : x);
        E->declareDatatypes(n, arg(2).kids);
      } else if (c == "declare-datatype") E->declareDatatypes({arg(1)}, {arg(2)});
      else if (c == "assert") facts.push_back(E->boolTerm(arg(1)));
      else if (c == "push" || c == "pop") {
        int n = e.kids.size() > 1 ? std::atoi(e.kids[1].text.c_str()) : 1;
        while (n-- > 0) {
          if (c == "push") levels.push_back({E->mark(), facts.size()});
          else {
            if (levels.empty()) Elab::fail(e, "pop without push");
            E->popTo(levels.back().first);
            facts.resize(levels.back().second);
            levels.pop_back();
          }
        }
      } else if (c == "reset") {
        E.reset();
        T = std::make_unique<TermTable>();
        E = std::make_unique<Elab>(*T);
        facts.clear();
        levels.clear();
      } else if (c == "reset-assertions") {
        while (!levels.empty()) { E->popTo(levels.back().first); levels.pop_back(); }
        facts.clear();
      } else if (c == "check-sat" || c == "check-sat-assuming") {
        index++;
        std::vector<Term> in2 = facts;
        if (c == "check-sat-assuming") for (auto& k : arg(1).kids) in2.push_back(E->boolTerm(k));
        auto b = blocks.find(index);
        if (b == blocks.end()) continue;
        check::Checker ck(*T, *E);
        for (Term f : in2) ck.addInput(f);
        ck.run(b->second);
        E->allowInternal = false;
        verified++;
        std::cout << "check " << index << ": verified, " << ck.steps << " steps";
        if (ck.blastChecks) std::cout << ", " << ck.blastChecks << " circuit comparisons";
        if (ck.sampled) std::cout << ", " << ck.sampled << " evaluated lemmas";
        std::cout << "\n";
        if (verbose) for (auto& [k, n] : ck.byRule) std::cout << "  " << k << " " << n << "\n";
        blocks.erase(b);
      }
    }
  } catch (std::exception& x) {
    std::cout << "rejected (check " << index << "): " << x.what() << "\n";
    return 1;
  }
  if (!blocks.empty() || verified == 0) { std::cout << "rejected: " << (verified ? "a proof block matches no check" : "no proof found") << "\n"; return 1; }
  return 0;
}

int main(int argc, char** argv) {
  struct Args { int argc; char** argv; int rc; } args{argc, argv, 0};
  pthread_attr_t at;
  pthread_attr_init(&at);
  pthread_attr_setstacksize(&at, size_t(512) << 20);
  pthread_t th;
  auto entry = [](void* p) -> void* {
    auto* a = static_cast<Args*>(p);
    a->rc = realMain(a->argc, a->argv);
    return nullptr;
  };
  if (pthread_create(&th, &at, entry, &args) != 0) return realMain(argc, argv);
  pthread_join(th, nullptr);
  return args.rc;
}

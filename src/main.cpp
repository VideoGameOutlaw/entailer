// Command line driver.
#include <pthread.h>

#include <fstream>
#include <iostream>
#include <sstream>


#include "commands.hpp"

using namespace entailer;

static const char* kUsage =
    "usage: entailer [options] [file.smt2]\n"
    "  Reads SMT-LIB 2.6 commands from the file, or from standard input.\n"
    "  --timeout MS     limit for each check-sat\n"
    "  --proof FILE     write a proof of every unsat answer to FILE\n"
    "  --proofs         produce proofs (printed by get-proof)\n"
    "  --no-rewrite     skip the preprocessing rewriter\n"
    "  --stats          print solver statistics to standard error\n"
    "  --interactive    prompt and answer command by command\n"
    "  --version, --help\n";

static int interactive(Commands& c) {
  std::string buf, line;
  std::cout << "entailer 1.0.0\n> " << std::flush;
  while (std::getline(std::cin, line)) {
    buf += line + "\n";
    // Run once the parentheses balance.
    int depth = 0;
    bool str = false, bar = false, com = false;
    for (char ch : buf) {
      if (com) { com = ch != '\n'; continue; }
      if (ch == '"' && !bar) str = !str;
      else if (ch == '|' && !str) bar = !bar;
      else if (!str && !bar) {
        if (ch == ';') com = true;
        else if (ch == '(') depth++;
        else if (ch == ')') depth--;
      }
    }
    if (depth <= 0 && !str && !bar) {
      Reader r(buf);
      buf.clear();
      if (!c.run(r)) return 0;
      std::cout << "> ";
    } else std::cout << "  ";
    std::cout << std::flush;
  }
  std::cout << "\n";
  return 0;
}

static int realMain(int argc, char** argv) {
  CliOptions o;
  std::string file;
  for (int i = 1; i < argc; i++) {
    std::string a = argv[i];
    auto next = [&]() -> std::string {
      if (i + 1 >= argc) { std::cerr << "entailer: " << a << " needs a value\n"; exit(2); }
      return argv[++i];
    };
    if (a == "--help" || a == "-h") { std::cout << kUsage; return 0; }
    if (a == "--version") { std::cout << "entailer 1.0.0\n"; return 0; }
    if (a == "--timeout") {
      std::string v = next();
      if (v.empty() || v.size() > 9 || v.find_first_not_of("0123456789") != std::string::npos) { std::cerr << "entailer: bad timeout " << v << "\n"; return 2; }
      o.timeoutMs = std::stol(v);
    } else if (a == "--proof") { o.proofFile = next(); o.proofs = true; }
    else if (a == "--proofs") o.proofs = true;
    else if (a == "--no-rewrite") o.noRewrite = true;
    else if (a == "--stats") o.stats = true;
    else if (a == "--interactive" || a == "-i") o.interactive = true;
    else if (a.size() > 1 && a[0] == '-') { std::cerr << "entailer: unknown option " << a << "\n" << kUsage; return 2; }
    else if (!file.empty()) { std::cerr << "entailer: more than one input file\n"; return 2; }
    else file = a;
  }
  Commands c(std::cout, o);
  if (o.interactive && file.empty()) return interactive(c);
  std::stringstream s;
  if (file.empty() || file == "-") s << std::cin.rdbuf();
  else {
    std::ifstream f(file);
    if (!f) { std::cerr << "entailer: cannot open " << file << "\n"; return 2; }
    s << f.rdbuf();
  }
  Reader r(s.str());
  c.run(r);
  if (o.stats) { c.printStats(std::cerr); std::cerr << "\n"; }
  return c.hadError ? 1 : 0;
}



int main(int argc, char** argv) {
  // Deep terms recurse; run on a thread with a large stack.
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

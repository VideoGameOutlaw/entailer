// S-expression reader and SMT-LIB 2.6 term elaboration.
#pragma once
#include <string>
#include <unordered_map>
#include <vector>

#include "term.hpp"

namespace entailer {

struct SExpr {
  enum Kind { Symbol, Keyword, Numeral, Decimal, Hex, Bin, Str, List } kind = List;
  std::string text;
  std::vector<SExpr> kids;
  int line = 0, col = 0;
  bool isList() const { return kind == List; }
  bool isSym(const char* s) const { return kind == Symbol && text == s; }
};
std::string toString(const SExpr& e);

// Incremental reader over a text buffer.
class Reader {
  std::string src_;
  size_t pos_ = 0;
  int line_ = 1, col_ = 1;
  void adv();
  void skip();
  [[noreturn]] void fail(const std::string& m, int l, int c);
  SExpr read(int depth);

 public:
  explicit Reader(std::string src) : src_(std::move(src)) {}
  bool next(SExpr& out);  // false at end of input; throws Error
  void recover();         // skips to the next line that starts a command
};

struct Macro {
  Terms params;
  Term body;
};

// Symbol tables plus elaboration of s-expressions to terms. Scopes follow push/pop.
class Elab {
  struct Entry {
    std::string name;
    int kind;  // 0 function, 1 macro, 2 sort, 3 sort macro, 4 named term
    int func;
    Macro macro;
    Sort sort;
    SExpr sortDef;
    std::vector<std::string> sortParams;
    int arity;
  };
  std::vector<Entry> entries_;
  std::unordered_map<std::string, std::vector<int>> byName_;
  std::unordered_map<std::string, std::vector<Term>> locals_;
  std::unordered_map<std::string, Term> refs_;
  int depth_ = 0;
  Entry* find(const std::string& n);
  void add(Entry e, const SExpr& at);
  void popEntries(size_t n);
  Sort sortWith(const SExpr& e, const std::unordered_map<std::string, Sort>& params);
  Term apply(const SExpr& at, const std::string& f, const std::vector<int>& idx, Terms a);
  Term applyBv(const SExpr& at, const std::string& f, const std::vector<int>& idx, Terms& a);
  Term applyFp(const SExpr& at, const std::string& f, const std::vector<int>& idx, Terms& a);
  Term applyStr(const SExpr& at, const std::string& f, const std::vector<int>& idx, Terms& a);
  Term applyFunc(const SExpr& at, int f, Terms a);
  Term symbol(const SExpr& e);
  Term quant(const SExpr& e, bool forall);
  Term match(const SExpr& e);
  void need(const SExpr& at, const std::string& f, const Terms& a, size_t n);
  void needSort(const SExpr& at, const std::string& f, const Terms& a, SK k);
  void same(const SExpr& at, const std::string& f, const Terms& a);
  void promote(Terms& a);

 public:
  TermTable& T;
  bool allowInternal = false;  // accept @-operators and ?n references (proof files)
  std::vector<std::pair<std::string, Term>> named;  // terms named with (! t :named n)
  explicit Elab(TermTable& t) : T(t) {}
  [[noreturn]] static void fail(const SExpr& at, const std::string& m);
  Term term(const SExpr& e);
  Term boolTerm(const SExpr& e);
  Sort sort(const SExpr& e) { return sortWith(e, {}); }
  int declareFun(const SExpr& at, const std::string& n, std::vector<Sort> args, Sort res);
  void defineFun(const SExpr& name, const SExpr& params, const SExpr& res, const SExpr& body, bool rec);
  void declareSort(const SExpr& name, int arity);
  void defineSort(const SExpr& name, const SExpr& params, const SExpr& body);
  void declareDatatypes(const std::vector<SExpr>& names, const std::vector<SExpr>& defs);
  void setRef(const std::string& n, Term t) { refs_[n] = t; }
  size_t mark() const { return entries_.size(); }
  void popTo(size_t m);
  std::vector<int> userFuncs() const;  // visible declared functions in order
};

}  // namespace entailer

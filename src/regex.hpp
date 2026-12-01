// Symbolic regular expressions: Brzozowski derivatives over character classes.
#pragma once
#include <map>

#include "term.hpp"

namespace entailer {

class Regex {
 public:
  explicit Regex(TermTable& t) : T(t) {}
  bool nullable(Term r);
  Term derive(Term r, uint32_t c);
  Term inter(Terms a);
  Term comp(Term a);
  // Interval starts: characters in [starts[i], starts[i+1]) behave alike in r.
  std::vector<uint32_t> classes(Term r);
  struct Dfa {
    std::vector<uint32_t> starts;
    std::vector<std::vector<int>> next;  // state x class
    std::vector<char> accept;
  };
  bool build(Term r, Dfa& d, size_t maxStates);
  // 1 empty, 0 nonempty, -1 too large.
  int empty(Term r);
  int minLen(Term r);          // of a nonempty language; computed by search
  int maxLen(Term r);          // -1 when unbounded or unknown

 private:
  TermTable& T;
  std::map<std::pair<Term, uint32_t>, Term> memo_;
  Term none() { return T.mk(Op::ReNone, T.reS, {}); }
  Term eps() { return T.mk(Op::ReStr, T.reS, {T.strT({})}); }
  Term cat(Term a, Term b);
  Term uni(Terms a);
  Term chain(const Terms& a, size_t from);
};

}  // namespace entailer

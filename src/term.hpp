// Hash-consed sorts, declarations and terms.
#pragma once
#include <deque>
#include <map>
#include <memory>
#include <string>
#include <unordered_map>
#include <vector>

#include "bigint.hpp"

namespace entailer {

using Term = int;
using Sort = int;
using Terms = std::vector<Term>;

struct Error : std::runtime_error {
  using std::runtime_error::runtime_error;
};

enum class SK { Bool, Int, Real, BV, FP, RM, String, RegLan, Array, Uninterp, Data };
struct SortData {
  SK kind;
  int a = 0, b = 0;  // BV width; FP eb,sb; array index,element
  std::string name;
};

enum class FK { Uf, Ctor, Sel, Tester };
struct Func {
  std::string name;
  std::vector<Sort> args;
  Sort res;
  FK kind = FK::Uf;
  int ctor = -1;   // Sel/Tester: function id of the constructor
  int index = -1;  // Ctor: position in the datatype; Sel: field position
  bool internal = false;
};
struct Datatype {
  Sort sort;
  std::vector<int> ctors;                // function ids
  std::vector<std::vector<int>> sels;    // per constructor
  std::vector<int> testers;
  std::vector<int> baseOrder;            // constructors ordered by well-founded depth
  int rank = -1;
};

enum class Op : uint8_t {
  True, False, Not, And, Or, Xor, Ite, Eq,
  Num, Add, Mul, Le, Lt, RDiv, IDiv, Mod, ToInt, ToReal,
  App, Ctor, Sel, Test, Select, Store, ConstArr, ArrDiff,
  BvConst, BvNot, BvNeg, BvAnd, BvOr, BvXor, BvAdd, BvSub, BvMul, BvUdiv, BvUrem, BvSdiv, BvSrem, BvSmod,
  BvShl, BvLshr, BvAshr, Concat, Extract, Zext, Sext, BvUlt, BvUle, BvSlt, BvSle, Bv2Nat, Nat2Bv, BvBit,
  FpConst, RmConst, FpMk, FpAbs, FpNeg, FpAdd, FpSub, FpMul, FpDiv, FpFma, FpSqrt, FpRem, FpRti, FpMin, FpMax,
  FpLeq, FpLt, FpEq, FpIs, FpOfBv, FpOfFp, FpOfSbv, FpOfUbv, FpOfReal, FpToUbv, FpToSbv, FpToReal, FpBits, RmBits,
  StrConst, StrConcat, StrLen, StrAt, StrSub, StrPrefix, StrSuffix, StrContains, StrIndexOf, StrReplace, StrLt, StrLe,
  StrToCode, StrFromCode, StrToInt, StrFromInt, InRe, StrCh,
  ReStr, ReNone, ReAll, ReAny, ReConcat, ReUnion, ReInter, ReStar, ReComp, ReRange, ReLoop,
  Forall, BVar, UVal
};

struct TermData {
  Op op;
  Sort sort;
  Terms args;
  int p0 = 0, p1 = 0;
  Rat num;                  // Num, BvConst, FpConst (IEEE bits)
  std::vector<uint32_t> s;  // StrConst code points
};

class TermTable {
  std::deque<TermData> terms_;
  std::unordered_multimap<size_t, Term> index_;
  std::deque<SortData> sorts_;
  std::deque<Func> funcs_;
  std::vector<std::string> bvarNames_;
  std::map<Term, std::vector<Terms>> patterns_;
  static size_t hashOf(const TermData& d);

 public:
  std::vector<Datatype> datatypes;
  TermTable();
  const TermData& operator[](Term t) const { return terms_[size_t(t)]; }
  const TermData& at(Term t) const { return terms_[size_t(t)]; }
  int size() const { return int(terms_.size()); }
  Op op(Term t) const { return terms_[size_t(t)].op; }
  Sort sort(Term t) const { return terms_[size_t(t)].sort; }
  Term arg(Term t, int i) const { return terms_[size_t(t)].args[size_t(i)]; }
  SK kind(Term t) const { return sorts_[size_t(sort(t))].kind; }
  int width(Term t) const { return sorts_[size_t(sort(t))].a; }
  const SortData& sortData(Sort s) const { return sorts_[size_t(s)]; }
  const Func& func(int f) const { return funcs_[size_t(f)]; }
  int funcCount() const { return int(funcs_.size()); }
  const std::string& bvarName(int i) const { return bvarNames_[size_t(i)]; }
  const std::vector<Terms>& patterns(Term t) const;
  void setPatterns(Term t, std::vector<Terms> p) { patterns_[t] = std::move(p); }

  // Sorts
  Sort boolS, intS, realS, rmS, stringS, reS;
  Sort mkSort(SortData d);
  Sort bv(int w) { return mkSort({SK::BV, w, 0, ""}); }
  Sort fp(int e, int s) { return mkSort({SK::FP, e, s, ""}); }
  Sort array(Sort i, Sort e) { return mkSort({SK::Array, i, e, ""}); }
  Sort uninterp(const std::string& n) { return mkSort({SK::Uninterp, 0, 0, n}); }
  std::string sortStr(Sort s) const;

  // Functions
  int newFunc(Func f) { funcs_.push_back(std::move(f)); return int(funcs_.size()) - 1; }
  int internalFunc(const std::string& name, std::vector<Sort> args, Sort res);

  // Terms
  Term mk(TermData d);
  Term mk(Op op, Sort s, Terms args, int p0 = 0, int p1 = 0) { return mk({op, s, std::move(args), p0, p1, Rat(), {}}); }
  Term t_, f_;
  Term boolT(bool b) const { return b ? t_ : f_; }
  Term mkNot(Term a);
  Term mkAnd(Terms a);
  Term mkOr(Terms a);
  Term mkEq(Term a, Term b) { return mk(Op::Eq, boolS, {a, b}); }
  Term mkIte(Term c, Term a, Term b) { return mk(Op::Ite, sort(a), {c, a, b}); }
  Term num(Rat r, Sort s);
  Term intT(BigInt v) { return num(Rat(std::move(v)), intS); }
  Term mkAdd(Term a, Term b) { return mk(Op::Add, sort(a), {a, b}); }
  Term mkNeg(Term a) { return mk(Op::Mul, sort(a), {num(Rat(-1), sort(a)), a}); }
  Term mkSub(Term a, Term b) { return mkAdd(a, mkNeg(b)); }
  Term mkLe(Term a, Term b) { return mk(Op::Le, boolS, {a, b}); }
  Term mkLt(Term a, Term b) { return mk(Op::Lt, boolS, {a, b}); }
  Term bvT(const BigInt& v, int w);
  Term bvOp(Op o, Term a, Term b) { return mk(o, sort(a), {a, b}); }
  Term bvPred(Op o, Term a, Term b) { return mk(o, boolS, {a, b}); }
  Term extract(Term a, int hi, int lo);
  Term concat(Term a, Term b) { return mk(Op::Concat, bv(width(a) + width(b)), {a, b}); }
  Term zext(Term a, int n) { return n == 0 ? a : mk(Op::Zext, bv(width(a) + n), {a}); }
  Term sext(Term a, int n) { return n == 0 ? a : mk(Op::Sext, bv(width(a) + n), {a}); }
  Term fpBitsT(const BigInt& bits, Sort s);  // canonicalises NaN
  Term strT(std::vector<uint32_t> s);
  Term app(int f, Terms args);
  Term newBVar(const std::string& name, Sort s);
  Term uval(Sort s, int i) { return mk(Op::UVal, s, {}, i); }
  Term mkForall(Terms vars, Term body);
  Term select(Term a, Term i) { return mk(Op::Select, sortData(sort(a)).b, {a, i}); }
  Term defaultValue(Sort s);
  const Datatype& dt(Sort s) const { return datatypes[size_t(sortData(s).a)]; }

  bool isValue(Term t) const;
  bool isNot(Term t) const { return op(t) == Op::Not; }
  Term subst(Term t, const std::unordered_map<Term, Term>& m, std::unordered_map<Term, Term>& cache);
  Term rebuild(Term t, Terms args);
  bool hasFreeBVar(Term t, std::unordered_map<Term, bool>& cache) const;

  // Printing. `shared` maps a subterm to a reference name printed in its place.
  std::string str(Term t) const { return print(t, nullptr); }
  std::string print(Term t, const std::unordered_map<Term, int>* shared) const;
  std::string symbol(const std::string& s) const;
};

const char* opName(Op o);
std::string strLiteral(const std::vector<uint32_t>& s);

}  // namespace entailer

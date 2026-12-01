#include "term.hpp"

#include <cstring>
#include <functional>
#include <sstream>

namespace entailer {

TermTable::TermTable() {
  boolS = mkSort({SK::Bool, 0, 0, "Bool"});
  intS = mkSort({SK::Int, 0, 0, "Int"});
  realS = mkSort({SK::Real, 0, 0, "Real"});
  rmS = mkSort({SK::RM, 0, 0, "RoundingMode"});
  stringS = mkSort({SK::String, 0, 0, "String"});
  reS = mkSort({SK::RegLan, 0, 0, "RegLan"});
  t_ = mk(Op::True, boolS, {});
  f_ = mk(Op::False, boolS, {});
}

size_t TermTable::hashOf(const TermData& d) {
  size_t h = size_t(d.op) * 0x9e3779b97f4a7c15ull + size_t(d.sort);
  auto mix = [&](size_t x) { h = (h ^ x) * 0x100000001b3ull + (h >> 29); };
  for (Term a : d.args) mix(size_t(a));
  mix(size_t(d.p0));
  mix(size_t(d.p1));
  mix(d.num.hash());
  for (uint32_t c : d.s) mix(c);
  return h;
}

Term TermTable::mk(TermData d) {
  size_t h = hashOf(d);
  auto r = index_.equal_range(h);
  for (auto it = r.first; it != r.second; ++it) {
    const TermData& o = terms_[size_t(it->second)];
    if (o.op == d.op && o.sort == d.sort && o.p0 == d.p0 && o.p1 == d.p1 && o.args == d.args && o.num == d.num &&
        o.s == d.s)
      return it->second;
  }
  Term t = int(terms_.size());
  terms_.push_back(std::move(d));
  index_.emplace(h, t);
  return t;
}

Sort TermTable::mkSort(SortData d) {
  for (size_t i = 0; i < sorts_.size(); i++)
    if (sorts_[i].kind == d.kind && sorts_[i].a == d.a && sorts_[i].b == d.b && sorts_[i].name == d.name) return int(i);
  sorts_.push_back(std::move(d));
  return int(sorts_.size()) - 1;
}

std::string TermTable::sortStr(Sort s) const {
  const SortData& d = sortData(s);
  switch (d.kind) {
    case SK::BV: return "(_ BitVec " + std::to_string(d.a) + ")";
    case SK::FP: return "(_ FloatingPoint " + std::to_string(d.a) + " " + std::to_string(d.b) + ")";
    case SK::Array: return "(Array " + sortStr(d.a) + " " + sortStr(d.b) + ")";
    case SK::Uninterp: case SK::Data: return symbol(d.name);
    default: return d.name;
  }
}

int TermTable::internalFunc(const std::string& name, std::vector<Sort> args, Sort res) {
  for (size_t i = 0; i < funcs_.size(); i++)
    if (funcs_[i].internal && funcs_[i].name == name && funcs_[i].args == args && funcs_[i].res == res) return int(i);
  Func f;
  f.name = name;
  f.args = std::move(args);
  f.res = res;
  f.internal = true;
  return newFunc(f);
}

const std::vector<Terms>& TermTable::patterns(Term t) const {
  static const std::vector<Terms> none;
  auto it = patterns_.find(t);
  return it == patterns_.end() ? none : it->second;
}

Term TermTable::mkNot(Term a) {
  if (a == t_) return f_;
  if (a == f_) return t_;
  if (op(a) == Op::Not) return arg(a, 0);
  return mk(Op::Not, boolS, {a});
}
Term TermTable::mkAnd(Terms a) {
  if (a.empty()) return t_;
  if (a.size() == 1) return a[0];
  return mk(Op::And, boolS, std::move(a));
}
Term TermTable::mkOr(Terms a) {
  if (a.empty()) return f_;
  if (a.size() == 1) return a[0];
  return mk(Op::Or, boolS, std::move(a));
}
Term TermTable::num(Rat r, Sort s) { return mk({Op::Num, s, {}, 0, 0, std::move(r), {}}); }
Term TermTable::bvT(const BigInt& v, int w) {
  return mk({Op::BvConst, bv(w), {}, 0, 0, Rat(BigInt::floorMod(v, BigInt::pow2(unsigned(w)))), {}});
}
Term TermTable::extract(Term a, int hi, int lo) {
  if (lo == 0 && hi == width(a) - 1) return a;
  return mk(Op::Extract, bv(hi - lo + 1), {a}, hi, lo);
}
Term TermTable::fpBitsT(const BigInt& bits, Sort s) {
  int eb = sortData(s).a, sb = sortData(s).b;
  BigInt man = BigInt::floorMod(bits, BigInt::pow2(unsigned(sb - 1)));
  BigInt ex = BigInt::floorMod(BigInt::floorDiv(bits, BigInt::pow2(unsigned(sb - 1))), BigInt::pow2(unsigned(eb)));
  BigInt b = bits;
  if (ex == BigInt::pow2(unsigned(eb)) - BigInt(1) && !man.isZero())
    b = ex * BigInt::pow2(unsigned(sb - 1)) + BigInt::pow2(unsigned(sb - 2));
  return mk({Op::FpConst, s, {}, 0, 0, Rat(b), {}});
}
Term TermTable::strT(std::vector<uint32_t> s) { return mk({Op::StrConst, stringS, {}, 0, 0, Rat(), std::move(s)}); }
Term TermTable::app(int f, Terms args) {
  const Func& fn = func(f);
  Op o = fn.kind == FK::Ctor ? Op::Ctor : fn.kind == FK::Sel ? Op::Sel : fn.kind == FK::Tester ? Op::Test : Op::App;
  return mk(o, fn.res, std::move(args), f);
}
Term TermTable::newBVar(const std::string& name, Sort s) {
  bvarNames_.push_back(name);
  return mk(Op::BVar, s, {}, int(bvarNames_.size()) - 1);
}
Term TermTable::mkForall(Terms vars, Term body) {
  vars.push_back(body);
  return mk(Op::Forall, boolS, std::move(vars));
}

Term TermTable::defaultValue(Sort s) {
  SortData d = sortData(s);
  switch (d.kind) {
    case SK::Bool: return f_;
    case SK::Int: case SK::Real: return num(Rat(0), s);
    case SK::BV: return bvT(0, d.a);
    case SK::FP: return fpBitsT(0, s);
    case SK::RM: return mk(Op::RmConst, rmS, {}, 0);
    case SK::String: return strT({});
    case SK::Array: return mk(Op::ConstArr, s, {defaultValue(d.b)});
    case SK::Uninterp: return uval(s, 0);
    case SK::Data: {
      int c = dt(s).baseOrder[0];
      Terms a;
      for (Sort x : std::vector<Sort>(func(c).args)) a.push_back(defaultValue(x));
      return app(c, a);
    }
    default: throw Error("no default value for sort " + sortStr(s));
  }
}

bool TermTable::isValue(Term t) const {
  switch (op(t)) {
    case Op::True: case Op::False: case Op::Num: case Op::BvConst: case Op::FpConst: case Op::RmConst: case Op::StrConst:
    case Op::UVal: return true;
    case Op::Ctor: case Op::ConstArr: case Op::Store:
      for (Term a : at(t).args)
        if (!isValue(a)) return false;
      return true;
    default: return false;
  }
}

Term TermTable::rebuild(Term t, Terms args) {
  TermData d = at(t);
  if (d.args == args) return t;
  d.args = std::move(args);
  return mk(std::move(d));
}

Term TermTable::subst(Term t, const std::unordered_map<Term, Term>& m, std::unordered_map<Term, Term>& cache) {
  auto f = m.find(t);
  if (f != m.end()) return f->second;
  auto c = cache.find(t);
  if (c != cache.end()) return c->second;
  Terms args = at(t).args;
  if (op(t) == Op::Forall && std::any_of(args.begin(), args.end() - 1, [&](Term v) { return m.count(v) > 0; })) {
    // A macro used inside its own argument binds one variable twice; the inner binding hides the outer one.
    std::unordered_map<Term, Term> inner = m, fresh;
    for (size_t i = 0; i + 1 < args.size(); i++) inner.erase(args[i]);
    return cache[t] = subst(t, inner, fresh);
  }
  for (Term& a : args) a = subst(a, m, cache);
  Term r = rebuild(t, args);
  if (op(t) == Op::Not && r != t) r = mkNot(args[0]);
  if (op(t) == Op::Forall && r != t && !patterns(t).empty()) {
    std::vector<Terms> ps = patterns(t);
    for (Terms& p : ps)
      for (Term& a : p) a = subst(a, m, cache);
    setPatterns(r, ps);
  }
  return cache[t] = r;
}

bool TermTable::hasFreeBVar(Term t, std::unordered_map<Term, bool>& cache) const {
  auto it = cache.find(t);
  if (it != cache.end()) return it->second;
  bool r = false;
  if (op(t) == Op::BVar) r = true;
  else if (op(t) == Op::Forall) {
    // Collect free variables of the body minus the bound ones.
    std::vector<Term> st{at(t).args.back()}, bound(at(t).args.begin(), at(t).args.end() - 1);
    std::unordered_map<Term, bool> seen;
    while (!st.empty() && !r) {
      Term x = st.back();
      st.pop_back();
      if (seen[x]) continue;
      seen[x] = true;
      if (op(x) == Op::BVar && std::find(bound.begin(), bound.end(), x) == bound.end()) r = true;
      if (op(x) == Op::Forall) bound.insert(bound.end(), at(x).args.begin(), at(x).args.end() - 1);
      for (Term a : at(x).args) st.push_back(a);
    }
  } else {
    for (Term a : at(t).args)
      if (hasFreeBVar(a, cache)) { r = true; break; }
  }
  return cache[t] = r;
}

const char* opName(Op o) {
  switch (o) {
    case Op::True: return "true"; case Op::False: return "false"; case Op::Not: return "not"; case Op::And: return "and";
    case Op::Or: return "or"; case Op::Xor: return "xor"; case Op::Ite: return "ite"; case Op::Eq: return "=";
    case Op::Add: return "+"; case Op::Mul: return "*"; case Op::Le: return "<="; case Op::Lt: return "<";
    case Op::RDiv: return "/"; case Op::IDiv: return "div"; case Op::Mod: return "mod"; case Op::ToInt: return "to_int";
    case Op::ToReal: return "to_real"; case Op::Select: return "select"; case Op::Store: return "store";
    case Op::ArrDiff: return "@diff"; case Op::BvNot: return "bvnot"; case Op::BvNeg: return "bvneg";
    case Op::BvAnd: return "bvand"; case Op::BvOr: return "bvor"; case Op::BvXor: return "bvxor"; case Op::BvAdd: return "bvadd";
    case Op::BvSub: return "bvsub"; case Op::BvMul: return "bvmul"; case Op::BvUdiv: return "bvudiv"; case Op::BvUrem: return "bvurem";
    case Op::BvSdiv: return "bvsdiv"; case Op::BvSrem: return "bvsrem"; case Op::BvSmod: return "bvsmod"; case Op::BvShl: return "bvshl";
    case Op::BvLshr: return "bvlshr"; case Op::BvAshr: return "bvashr"; case Op::Concat: return "concat"; case Op::BvUlt: return "bvult";
    case Op::BvUle: return "bvule"; case Op::BvSlt: return "bvslt"; case Op::BvSle: return "bvsle"; case Op::Bv2Nat: return "bv2nat";
    case Op::FpMk: return "fp"; case Op::FpAbs: return "fp.abs"; case Op::FpNeg: return "fp.neg"; case Op::FpAdd: return "fp.add";
    case Op::FpSub: return "fp.sub"; case Op::FpMul: return "fp.mul"; case Op::FpDiv: return "fp.div"; case Op::FpFma: return "fp.fma";
    case Op::FpSqrt: return "fp.sqrt"; case Op::FpRem: return "fp.rem"; case Op::FpRti: return "fp.roundToIntegral";
    case Op::FpMin: return "fp.min"; case Op::FpMax: return "fp.max"; case Op::FpLeq: return "fp.leq"; case Op::FpLt: return "fp.lt";
    case Op::FpEq: return "fp.eq"; case Op::FpToReal: return "fp.to_real"; case Op::FpBits: return "@fpbits"; case Op::RmBits: return "@rmbits";
    case Op::StrConcat: return "str.++"; case Op::StrLen: return "str.len"; case Op::StrAt: return "str.at"; case Op::StrSub: return "str.substr";
    case Op::StrPrefix: return "str.prefixof"; case Op::StrSuffix: return "str.suffixof"; case Op::StrContains: return "str.contains";
    case Op::StrIndexOf: return "str.indexof"; case Op::StrReplace: return "str.replace"; case Op::StrLt: return "str.<"; case Op::StrLe: return "str.<=";
    case Op::StrToCode: return "str.to_code"; case Op::StrFromCode: return "str.from_code"; case Op::StrToInt: return "str.to_int";
    case Op::StrFromInt: return "str.from_int"; case Op::InRe: return "str.in_re"; case Op::ReStr: return "str.to_re"; case Op::ReNone: return "re.none";
    case Op::ReAll: return "re.all"; case Op::ReAny: return "re.allchar"; case Op::ReConcat: return "re.++"; case Op::ReUnion: return "re.union";
    case Op::ReInter: return "re.inter"; case Op::ReStar: return "re.*"; case Op::ReComp: return "re.comp"; case Op::ReRange: return "re.range";
    default: return "?";
  }
}

std::string TermTable::symbol(const std::string& s) const {
  bool plain = !s.empty() && !(s[0] >= '0' && s[0] <= '9');
  for (char c : s)
    if (!isalnum(static_cast<unsigned char>(c)) && !strchr("~!@$%^&*_-+=<>.?/", c)) plain = false;
  return plain ? s : "|" + s + "|";
}

std::string strLiteral(const std::vector<uint32_t>& s) {
  std::ostringstream o;
  o << '"';
  for (uint32_t c : s) {
    if (c == '"') o << "\"\"";
    else if (c >= 32 && c < 127 && c != '\\') o << char(c);
    else o << "\\u{" << std::hex << c << std::dec << "}";
  }
  o << '"';
  return o.str();
}

static std::string ratStr(const Rat& r, bool real) {
  Rat a = r.abs();
  std::string s = a.num().str();
  if (real) s += ".0";
  if (!a.isInt()) s = "(/ " + s + " " + a.den().str() + ".0)";
  return r.sgn() < 0 ? "(- " + s + ")" : s;
}

std::string TermTable::print(Term t, const std::unordered_map<Term, int>* shared) const {
  std::ostringstream o;
  auto sub = [&](Term a) {
    if (shared) {
      auto it = shared->find(a);
      if (it != shared->end()) return "?" + std::to_string(it->second);
    }
    return print(a, shared);
  };
  const TermData& d = at(t);
  auto bin = [&](const BigInt& v, int w) {
    std::string r = "#b";
    for (int i = w; i--;) r += v.bit(unsigned(i)) ? '1' : '0';
    return r;
  };
  std::string head;
  auto S = [](int x) { return std::to_string(x); };
  switch (d.op) {
    case Op::True: case Op::False: case Op::ReNone: case Op::ReAll: case Op::ReAny: return opName(d.op);
    case Op::Num: return ratStr(d.num, d.sort == realS);
    case Op::BvConst: return bin(d.num.num(), sortData(d.sort).a);
    case Op::FpConst: {
      int eb = sortData(d.sort).a, sb = sortData(d.sort).b;
      std::string b = bin(d.num.num(), eb + sb).substr(2);
      bool ones = b.substr(1, size_t(eb)).find('0') == std::string::npos;
      if (ones && b.substr(size_t(eb) + 1).find('1') != std::string::npos) return "(_ NaN " + S(eb) + " " + S(sb) + ")";
      return "(fp #b" + b.substr(0, 1) + " #b" + b.substr(1, size_t(eb)) + " #b" + b.substr(size_t(eb) + 1) + ")";
    }
    case Op::RmConst: {
      static const char* n[] = {"RNE", "RNA", "RTP", "RTN", "RTZ"};
      return n[d.p0];
    }
    case Op::StrConst: return strLiteral(d.s);
    case Op::UVal: return "(as @" + S(d.p0) + " " + sortStr(d.sort) + ")";
    case Op::BVar: return symbol(bvarName(d.p0) + "!" + S(d.p0));
    case Op::Forall: {
      o << "(forall (";
      for (size_t i = 0; i + 1 < d.args.size(); i++)
        o << (i ? " " : "") << "(" << symbol(bvarName(at(d.args[i]).p0) + "!" + S(at(d.args[i]).p0)) << " "
          << sortStr(sort(d.args[i])) << ")";
      o << ") " << print(d.args.back(), nullptr) << ")";
      return o.str();
    }
    case Op::App: case Op::Ctor: case Op::Sel: head = symbol(func(d.p0).name); break;
    case Op::Test: head = "(_ is " + symbol(func(func(d.p0).ctor).name) + ")"; break;
    case Op::ConstArr: head = "(as const " + sortStr(d.sort) + ")"; break;
    case Op::Extract: head = "(_ extract " + S(d.p0) + " " + S(d.p1) + ")"; break;
    case Op::Zext: head = "(_ zero_extend " + S(sortData(d.sort).a - width(d.args[0])) + ")"; break;
    case Op::Sext: head = "(_ sign_extend " + S(sortData(d.sort).a - width(d.args[0])) + ")"; break;
    case Op::Nat2Bv: head = "(_ int2bv " + S(sortData(d.sort).a) + ")"; break;
    case Op::BvBit: head = "(_ @bit " + S(d.p0) + ")"; break;
    case Op::StrCh: head = "(_ @ch " + S(d.p0) + ")"; break;
    case Op::ReLoop: head = "(_ re.loop " + S(d.p0) + " " + S(d.p1) + ")"; break;
    case Op::FpOfBv: case Op::FpOfFp: case Op::FpOfSbv: case Op::FpOfReal:
      head = "(_ to_fp " + S(sortData(d.sort).a) + " " + S(sortData(d.sort).b) + ")"; break;
    case Op::FpOfUbv: head = "(_ to_fp_unsigned " + S(sortData(d.sort).a) + " " + S(sortData(d.sort).b) + ")"; break;
    case Op::FpToUbv: head = "(_ fp.to_ubv " + S(sortData(d.sort).a) + ")"; break;
    case Op::FpToSbv: head = "(_ fp.to_sbv " + S(sortData(d.sort).a) + ")"; break;
    case Op::FpIs: {
      static const char* n[] = {"isNormal", "isSubnormal", "isZero", "isInfinite", "isNaN", "isNegative", "isPositive"};
      head = std::string("fp.") + n[d.p0];
      break;
    }
    default: head = opName(d.op);
  }
  if (d.args.empty()) return head;
  o << "(" << head;
  for (Term a : d.args) o << " " << sub(a);
  o << ")";
  return o.str();
}

}  // namespace entailer

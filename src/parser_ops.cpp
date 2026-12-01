// Sort checking and construction of operator applications.
#include "parser.hpp"

namespace entailer {

void Elab::need(const SExpr& at, const std::string& f, const Terms& a, size_t n) {
  if (a.size() != n) fail(at, f + " expects " + std::to_string(n) + " arguments, got " + std::to_string(a.size()));
}
void Elab::needSort(const SExpr& at, const std::string& f, const Terms& a, SK k) {
  for (Term t : a)
    if (T.kind(t) != k) fail(at, f + ": argument has sort " + T.sortStr(T.sort(t)));
}
void Elab::same(const SExpr& at, const std::string& f, const Terms& a) {
  for (Term t : a)
    if (T.sort(t) != T.sort(a[0]))
      fail(at, f + ": arguments have different sorts " + T.sortStr(T.sort(a[0])) + " and " + T.sortStr(T.sort(t)));
}
// Int literals and terms are promoted when mixed with Real.
void Elab::promote(Terms& a) {
  bool real = false, ok = true;
  for (Term t : a) {
    if (T.sort(t) == T.realS) real = true;
    else if (T.sort(t) != T.intS) ok = false;
  }
  if (!real || !ok) return;
  for (Term& t : a)
    if (T.sort(t) == T.intS) t = T.op(t) == Op::Num ? T.num(T[t].num, T.realS) : T.mk(Op::ToReal, T.realS, {t});
}

Term Elab::applyFunc(const SExpr& at, int f, Terms a) {
  const Func& fn = T.func(f);
  if (fn.args.size() != a.size())
    fail(at, fn.name + " expects " + std::to_string(fn.args.size()) + " arguments, got " + std::to_string(a.size()));
  for (size_t i = 0; i < a.size(); i++) {
    if (fn.args[i] == T.realS && T.sort(a[i]) == T.intS)
      a[i] = T.op(a[i]) == Op::Num ? T.num(T[a[i]].num, T.realS) : T.mk(Op::ToReal, T.realS, {a[i]});
    if (T.sort(a[i]) != fn.args[i])
      fail(at, fn.name + ": argument " + std::to_string(i + 1) + " has sort " + T.sortStr(T.sort(a[i])) + ", expected " +
                   T.sortStr(fn.args[i]));
  }
  return T.app(f, std::move(a));
}

Term Elab::apply(const SExpr& at, const std::string& f, const std::vector<int>& idx, Terms a) {
  if (idx.empty())
    if (Entry* n = find(f)) {
      if (n->kind == 0) return applyFunc(at, n->func, a);
      if (n->kind == 1) {
        Macro m = n->macro;
        need(at, f, a, m.params.size());
        std::unordered_map<Term, Term> s, c;
        for (size_t i = 0; i < a.size(); i++) {
          if (T.sort(m.params[i]) == T.realS && T.sort(a[i]) == T.intS) a[i] = T.mk(Op::ToReal, T.realS, {a[i]});
          if (T.sort(a[i]) != T.sort(m.params[i])) fail(at, f + ": argument " + std::to_string(i + 1) + " has the wrong sort");
          s[m.params[i]] = a[i];
        }
        return T.subst(m.body, s, c);
      }
    }
  if (a.empty()) fail(at, "unknown function " + f + " or missing arguments");
  auto left = [&](auto&& g) { Term r = a[0]; for (size_t i = 1; i < a.size(); i++) r = g(r, a[i]); return r; };
  auto chain = [&](auto&& g) {
    Terms cs;
    for (size_t i = 0; i + 1 < a.size(); i++) cs.push_back(g(a[i], a[i + 1]));
    return T.mkAnd(cs);
  };
  auto atLeast2 = [&] { if (a.size() < 2) fail(at, f + " expects at least 2 arguments"); };
  if (f == "not") { need(at, f, a, 1); needSort(at, f, a, SK::Bool); return T.mkNot(a[0]); }
  if (f == "and") { needSort(at, f, a, SK::Bool); return T.mkAnd(a); }
  if (f == "or") { needSort(at, f, a, SK::Bool); return T.mkOr(a); }
  if (f == "xor") { atLeast2(); needSort(at, f, a, SK::Bool); return left([&](Term x, Term y) { return T.mk(Op::Xor, T.boolS, {x, y}); }); }
  if (f == "=>") {
    atLeast2();
    needSort(at, f, a, SK::Bool);
    Term r = a.back();
    for (size_t i = a.size() - 1; i--;) r = T.mkOr({T.mkNot(a[i]), r});
    return r;
  }
  if (f == "ite") {
    need(at, f, a, 3);
    if (T.sort(a[0]) != T.boolS) fail(at, "ite condition must be Bool");
    Terms b{a[1], a[2]};
    promote(b);
    same(at, f, b);
    return T.mkIte(a[0], b[0], b[1]);
  }
  if (f == "=" || f == "distinct") {
    atLeast2();
    promote(a);
    same(at, f, a);
    if (T.kind(a[0]) == SK::RegLan) fail(at, "equality of regular languages is not supported");
    if (f == "=") return chain([&](Term x, Term y) { return T.mkEq(x, y); });
    Terms cs;
    for (size_t i = 0; i < a.size(); i++)
      for (size_t j = i + 1; j < a.size(); j++) cs.push_back(T.mkNot(T.mkEq(a[i], a[j])));
    return T.mkAnd(cs);
  }
  if (f == "select") {
    need(at, f, a, 2);
    if (T.kind(a[0]) != SK::Array) fail(at, "select needs an array");
    if (T.sortData(T.sort(a[0])).a != T.sort(a[1])) fail(at, "select: index has the wrong sort");
    return T.select(a[0], a[1]);
  }
  if (f == "store") {
    need(at, f, a, 3);
    if (T.kind(a[0]) != SK::Array) fail(at, "store needs an array");
    SortData s = T.sortData(T.sort(a[0]));
    if (s.b == T.realS && T.sort(a[2]) == T.intS) a[2] = T.mk(Op::ToReal, T.realS, {a[2]});
    if (s.a != T.sort(a[1]) || s.b != T.sort(a[2])) fail(at, "store: index or element has the wrong sort");
    return T.mk(Op::Store, T.sort(a[0]), a);
  }
  if (allowInternal) {
    if (f == "@diff") { need(at, f, a, 2); needSort(at, f, a, SK::Array); same(at, f, a); return T.mk(Op::ArrDiff, T.sortData(T.sort(a[0])).a, a); }
    if (f == "@fpbits") { need(at, f, a, 1); needSort(at, f, a, SK::FP); SortData s = T.sortData(T.sort(a[0])); return T.mk(Op::FpBits, T.bv(s.a + s.b), a); }
    if (f == "@rmbits") { need(at, f, a, 1); needSort(at, f, a, SK::RM); return T.mk(Op::RmBits, T.bv(3), a); }
    if (f == "@bit" && idx.size() == 1) { need(at, f, a, 1); needSort(at, f, a, SK::BV); return T.mk(Op::BvBit, T.boolS, a, idx[0]); }
    if (f == "@ch" && idx.size() == 1) { need(at, f, a, 1); needSort(at, f, a, SK::String); return T.mk(Op::StrCh, T.bv(18), a, idx[0]); }
    if (f == "@div0" || f == "@mod0" || f == "@rdiv0") {
      need(at, f, a, 1);
      return T.app(T.internalFunc(f, {T.sort(a[0])}, T.sort(a[0])), a);
    }
  }
  // Arithmetic
  SK k0 = T.kind(a[0]);
  if (f == "+" || f == "-" || f == "*" || f == "/" || f == "<=" || f == "<" || f == ">=" || f == ">") {
    promote(a);
    if (f == "/")
      for (Term& t : a)
        if (T.sort(t) == T.intS) t = T.op(t) == Op::Num ? T.num(T[t].num, T.realS) : T.mk(Op::ToReal, T.realS, {t});
    same(at, f, a);
    k0 = T.kind(a[0]);
    if (k0 != SK::Int && k0 != SK::Real) fail(at, f + " needs arithmetic arguments");
    Sort s = T.sort(a[0]);
    if (f == "-" && a.size() == 1) return T.op(a[0]) == Op::Num ? T.num(-T[a[0]].num, s) : T.mkNeg(a[0]);
    if (f == "+") return a.size() == 1 ? a[0] : T.mk(Op::Add, s, a);
    if (f == "-") { Terms b{a[0]}; for (size_t i = 1; i < a.size(); i++) b.push_back(T.mkNeg(a[i])); return T.mk(Op::Add, s, b); }
    if (f == "*") return a.size() == 1 ? a[0] : T.mk(Op::Mul, s, a);
    atLeast2();
    if (f == "/")
      return left([&](Term x, Term y) {
        if (T.op(x) == Op::Num && T.op(y) == Op::Num && !T[y].num.isZero()) return T.num(T[x].num / T[y].num, T.realS);
        return T.mk(Op::RDiv, T.realS, {x, y});
      });
    if (f == "<=") return chain([&](Term x, Term y) { return T.mkLe(x, y); });
    if (f == "<") return chain([&](Term x, Term y) { return T.mkLt(x, y); });
    if (f == ">=") return chain([&](Term x, Term y) { return T.mkLe(y, x); });
    return chain([&](Term x, Term y) { return T.mkLt(y, x); });
  }
  if (f == "div" || f == "mod") {
    if (f == "mod") need(at, f, a, 2); else atLeast2();
    needSort(at, f, a, SK::Int);
    Op o = f == "div" ? Op::IDiv : Op::Mod;
    return left([&](Term x, Term y) { return T.mk(o, T.intS, {x, y}); });
  }
  if (f == "abs") { need(at, f, a, 1); needSort(at, f, a, SK::Int); return T.mkIte(T.mkLt(a[0], T.intT(0)), T.mkNeg(a[0]), a[0]); }
  if (f == "divisible" && idx.size() == 1) { need(at, f, a, 1); needSort(at, f, a, SK::Int); return T.mkEq(T.mk(Op::Mod, T.intS, {a[0], T.intT(idx[0])}), T.intT(0)); }
  if (f == "to_real") { need(at, f, a, 1); if (T.sort(a[0]) == T.realS) return a[0]; needSort(at, f, a, SK::Int); return T.mk(Op::ToReal, T.realS, a); }
  if (f == "to_int" || f == "is_int") {
    need(at, f, a, 1);
    if (T.sort(a[0]) == T.intS) return f == "to_int" ? a[0] : T.t_;
    needSort(at, f, a, SK::Real);
    Term ti = T.mk(Op::ToInt, T.intS, a);
    return f == "to_int" ? ti : T.mkEq(a[0], T.mk(Op::ToReal, T.realS, {ti}));
  }
  if (f.compare(0, 3, "fp.") == 0 || f == "fp" || f.compare(0, 5, "to_fp") == 0) return applyFp(at, f, idx, a);
  if (f.compare(0, 4, "str.") == 0 || f.compare(0, 3, "re.") == 0 || f.compare(0, 4, "int.") == 0) return applyStr(at, f, idx, a);
  return applyBv(at, f, idx, a);
}

Term Elab::applyBv(const SExpr& at, const std::string& f, const std::vector<int>& idx, Terms& a) {
  if ((f == "int2bv" || f == "int_to_bv" || f == "nat2bv") && idx.size() == 1) {
    need(at, f, a, 1);
    needSort(at, f, a, SK::Int);
    if (idx[0] < 1 || idx[0] > 4096) fail(at, "bad width");
    return T.mk(Op::Nat2Bv, T.bv(idx[0]), a);
  }
  static const std::unordered_map<std::string, Op> bin{
      {"bvand", Op::BvAnd}, {"bvor", Op::BvOr}, {"bvxor", Op::BvXor}, {"bvadd", Op::BvAdd}, {"bvsub", Op::BvSub}, {"bvmul", Op::BvMul},
      {"bvudiv", Op::BvUdiv}, {"bvurem", Op::BvUrem}, {"bvsdiv", Op::BvSdiv}, {"bvsrem", Op::BvSrem}, {"bvsmod", Op::BvSmod},
      {"bvshl", Op::BvShl}, {"bvlshr", Op::BvLshr}, {"bvashr", Op::BvAshr}};
  static const std::unordered_map<std::string, std::pair<Op, bool>> pred{
      {"bvult", {Op::BvUlt, false}}, {"bvule", {Op::BvUle, false}}, {"bvugt", {Op::BvUlt, true}}, {"bvuge", {Op::BvUle, true}},
      {"bvslt", {Op::BvSlt, false}}, {"bvsle", {Op::BvSle, false}}, {"bvsgt", {Op::BvSlt, true}}, {"bvsge", {Op::BvSle, true}}};
  auto b = bin.find(f);
  auto p = pred.find(f);
  bool known = b != bin.end() || p != pred.end() || f == "bvnot" || f == "bvneg" || f == "bvnand" || f == "bvnor" || f == "bvxnor" ||
               f == "bvcomp" || f == "concat" || f == "extract" || f == "zero_extend" || f == "sign_extend" || f == "rotate_left" ||
               f == "rotate_right" || f == "repeat" || f == "bv2nat" || f == "ubv_to_int" || f == "sbv_to_int";
  if (!known) fail(at, "unknown function " + f);
  needSort(at, f, a, SK::BV);
  int w = T.width(a[0]);
  if (b != bin.end()) {
    if (a.size() < 2) fail(at, f + " expects at least 2 arguments");
    if (a.size() > 2 && f != "bvand" && f != "bvor" && f != "bvxor" && f != "bvadd" && f != "bvmul") need(at, f, a, 2);
    same(at, f, a);
    Term r = a[0];
    for (size_t i = 1; i < a.size(); i++) r = T.bvOp(b->second, r, a[i]);
    return r;
  }
  if (p != pred.end()) { need(at, f, a, 2); same(at, f, a); return p->second.second ? T.bvPred(p->second.first, a[1], a[0]) : T.bvPred(p->second.first, a[0], a[1]); }
  if (f == "bvnot") { need(at, f, a, 1); return T.mk(Op::BvNot, T.sort(a[0]), a); }
  if (f == "bvneg") { need(at, f, a, 1); return T.mk(Op::BvNeg, T.sort(a[0]), a); }
  if (f == "bvnand" || f == "bvnor" || f == "bvxnor") {
    need(at, f, a, 2);
    same(at, f, a);
    return T.mk(Op::BvNot, T.sort(a[0]), {T.bvOp(f == "bvnand" ? Op::BvAnd : f == "bvnor" ? Op::BvOr : Op::BvXor, a[0], a[1])});
  }
  if (f == "bvcomp") { need(at, f, a, 2); same(at, f, a); return T.mkIte(T.mkEq(a[0], a[1]), T.bvT(1, 1), T.bvT(0, 1)); }
  if (f == "concat") {
    Term r = a[0];
    for (size_t i = 1; i < a.size(); i++) r = T.concat(r, a[i]);
    if (T.width(r) > 65536) fail(at, "bit-vector too wide");
    return r;
  }
  need(at, f, a, 1);
  if (f == "bv2nat" || f == "ubv_to_int") return T.mk(Op::Bv2Nat, T.intS, a);
  if (f == "sbv_to_int") {
    Term u = T.mk(Op::Bv2Nat, T.intS, a);
    return T.mkIte(T.bvPred(Op::BvSlt, a[0], T.bvT(0, w)), T.mkSub(u, T.intT(BigInt::pow2(unsigned(w)))), u);
  }
  if (f == "extract") {
    if (idx.size() != 2) fail(at, "extract needs two indices");
    if (idx[0] >= w || idx[1] > idx[0]) fail(at, "extract indices out of range for width " + std::to_string(w));
    return T.extract(a[0], idx[0], idx[1]);
  }
  if (idx.size() != 1) fail(at, f + " needs one index");
  if (w + int64_t(idx[0]) > 65536 || (f == "repeat" && int64_t(w) * idx[0] > 65536)) fail(at, "bit-vector too wide");
  if (f == "zero_extend") return T.zext(a[0], idx[0]);
  if (f == "sign_extend") return T.sext(a[0], idx[0]);
  if (f == "repeat") {
    if (idx[0] < 1) fail(at, "repeat count must be positive");
    Term r = a[0];
    for (int i = 1; i < idx[0]; i++) r = T.concat(r, a[0]);
    return r;
  }
  int k = idx[0] % w;
  if (f == "rotate_right") k = (w - k) % w;
  return k == 0 ? a[0] : T.concat(T.extract(a[0], w - k - 1, 0), T.extract(a[0], w - 1, w - k));
}

Term Elab::applyFp(const SExpr& at, const std::string& f, const std::vector<int>& idx, Terms& a) {
  if (f == "fp") {
    need(at, f, a, 3);
    needSort(at, f, a, SK::BV);
    if (T.width(a[0]) != 1) fail(at, "fp: sign must have width 1");
    int e = T.width(a[1]), s = T.width(a[2]) + 1;
    if (e < 2 || e > 15 || s < 2 || s > 128) fail(at, "fp: unsupported widths");
    return T.mk(Op::FpMk, T.fp(e, s), a);
  }
  if (f == "to_fp" || f == "to_fp_unsigned") {
    if (idx.size() != 2 || idx[0] < 2 || idx[0] > 15 || idx[1] < 2 || idx[1] > 128) fail(at, f + " needs two valid indices");
    Sort s = T.fp(idx[0], idx[1]);
    if (f == "to_fp_unsigned") {
      need(at, f, a, 2);
      if (T.kind(a[0]) != SK::RM || T.kind(a[1]) != SK::BV) fail(at, f + " expects a rounding mode and a bit-vector");
      return T.mk(Op::FpOfUbv, s, a);
    }
    if (a.size() == 1) {
      if (T.kind(a[0]) != SK::BV || T.width(a[0]) != idx[0] + idx[1]) fail(at, "to_fp expects a bit-vector of width " + std::to_string(idx[0] + idx[1]));
      return T.mk(Op::FpOfBv, s, a);
    }
    need(at, f, a, 2);
    if (T.kind(a[0]) != SK::RM) fail(at, "to_fp expects a rounding mode");
    switch (T.kind(a[1])) {
      case SK::FP: return T.mk(Op::FpOfFp, s, a);
      case SK::BV: return T.mk(Op::FpOfSbv, s, a);
      case SK::Int: a[1] = T.op(a[1]) == Op::Num ? T.num(T[a[1]].num, T.realS) : T.mk(Op::ToReal, T.realS, {a[1]}); [[fallthrough]];
      case SK::Real: return T.mk(Op::FpOfReal, s, a);
      default: fail(at, "to_fp: unsupported argument sort");
    }
  }
  struct Sig { const char* n; Op o; int rm; int n_; };
  static const Sig sigs[] = {{"fp.abs", Op::FpAbs, 0, 1}, {"fp.neg", Op::FpNeg, 0, 1}, {"fp.add", Op::FpAdd, 1, 2}, {"fp.sub", Op::FpSub, 1, 2},
                             {"fp.mul", Op::FpMul, 1, 2}, {"fp.div", Op::FpDiv, 1, 2}, {"fp.fma", Op::FpFma, 1, 3}, {"fp.sqrt", Op::FpSqrt, 1, 1},
                             {"fp.rem", Op::FpRem, 0, 2}, {"fp.roundToIntegral", Op::FpRti, 1, 1}, {"fp.min", Op::FpMin, 0, 2}, {"fp.max", Op::FpMax, 0, 2}};
  for (auto& g : sigs)
    if (f == g.n) {
      need(at, f, a, size_t(g.rm + g.n_));
      if (g.rm && T.kind(a[0]) != SK::RM) fail(at, f + " expects a rounding mode first");
      Terms b(a.begin() + g.rm, a.end());
      needSort(at, f, b, SK::FP);
      same(at, f, b);
      return T.mk(g.o, T.sort(b[0]), a);
    }
  static const char* preds[] = {"isNormal", "isSubnormal", "isZero", "isInfinite", "isNaN", "isNegative", "isPositive"};
  for (int i = 0; i < 7; i++)
    if (f == std::string("fp.") + preds[i]) { need(at, f, a, 1); needSort(at, f, a, SK::FP); return T.mk(Op::FpIs, T.boolS, a, i); }
  if (f == "fp.leq" || f == "fp.lt" || f == "fp.geq" || f == "fp.gt" || f == "fp.eq") {
    if (a.size() < 2) fail(at, f + " expects at least 2 arguments");
    needSort(at, f, a, SK::FP);
    same(at, f, a);
    Terms cs;
    bool sw = f == "fp.geq" || f == "fp.gt";
    Op o = f == "fp.eq" ? Op::FpEq : (f == "fp.leq" || f == "fp.geq") ? Op::FpLeq : Op::FpLt;
    for (size_t i = 0; i + 1 < a.size(); i++) cs.push_back(sw ? T.mk(o, T.boolS, {a[i + 1], a[i]}) : T.mk(o, T.boolS, {a[i], a[i + 1]}));
    return T.mkAnd(cs);
  }
  if (f == "fp.to_ubv" || f == "fp.to_sbv") {
    if (idx.size() != 1 || idx[0] < 1 || idx[0] > 256) fail(at, f + " needs one index");
    need(at, f, a, 2);
    if (T.kind(a[0]) != SK::RM || T.kind(a[1]) != SK::FP) fail(at, f + " expects a rounding mode and a float");
    return T.mk(f == "fp.to_ubv" ? Op::FpToUbv : Op::FpToSbv, T.bv(idx[0]), a);
  }
  if (f == "fp.to_real") { need(at, f, a, 1); needSort(at, f, a, SK::FP); return T.mk(Op::FpToReal, T.realS, a); }
  fail(at, "unknown function " + f);
}

Term Elab::applyStr(const SExpr& at, const std::string& f, const std::vector<int>& idx, Terms& a) {
  auto sig = [&](std::initializer_list<SK> ks) {
    need(at, f, a, ks.size());
    size_t i = 0;
    for (SK k : ks)
      if (T.kind(a[i++]) != k) fail(at, f + ": argument " + std::to_string(i) + " has sort " + T.sortStr(T.sort(a[i - 1])));
  };
  const SK S = SK::String, I = SK::Int, R = SK::RegLan;
  if (f == "str.++" || f == "re.++" || f == "re.union" || f == "re.inter") {
    if (f == "str.++") needSort(at, f, a, S); else needSort(at, f, a, R);
    Op o = f == "str.++" ? Op::StrConcat : f == "re.++" ? Op::ReConcat : f == "re.union" ? Op::ReUnion : Op::ReInter;
    return a.size() == 1 ? a[0] : T.mk(o, T.sort(a[0]), a);
  }
  struct One { const char* n; Op o; std::vector<SK> k; int res; };  // res: 0 Bool 1 Int 2 String 3 RegLan
  static const std::vector<One> ops{
      {"str.len", Op::StrLen, {S}, 1}, {"str.at", Op::StrAt, {S, I}, 2}, {"str.substr", Op::StrSub, {S, I, I}, 2},
      {"str.prefixof", Op::StrPrefix, {S, S}, 0}, {"str.suffixof", Op::StrSuffix, {S, S}, 0}, {"str.contains", Op::StrContains, {S, S}, 0},
      {"str.indexof", Op::StrIndexOf, {S, S, I}, 1}, {"str.replace", Op::StrReplace, {S, S, S}, 2}, {"str.<", Op::StrLt, {S, S}, 0},
      {"str.<=", Op::StrLe, {S, S}, 0}, {"str.to_code", Op::StrToCode, {S}, 1}, {"str.from_code", Op::StrFromCode, {I}, 2},
      {"str.to_int", Op::StrToInt, {S}, 1}, {"str.from_int", Op::StrFromInt, {I}, 2}, {"str.in_re", Op::InRe, {S, R}, 0},
      {"str.to_re", Op::ReStr, {S}, 3}, {"re.*", Op::ReStar, {R}, 3}, {"re.comp", Op::ReComp, {R}, 3}, {"re.range", Op::ReRange, {S, S}, 3}};
  for (auto& o : ops)
    if (f == o.n) {
      need(at, f, a, o.k.size());
      for (size_t i = 0; i < a.size(); i++)
        if (T.kind(a[i]) != o.k[i]) fail(at, f + ": argument " + std::to_string(i + 1) + " has sort " + T.sortStr(T.sort(a[i])));
      if ((o.o == Op::ReStr && T.op(a[0]) != Op::StrConst) || (o.o == Op::ReRange && (T.op(a[0]) != Op::StrConst || T.op(a[1]) != Op::StrConst)))
        fail(at, f + " is supported on string literals only");
      Sort r = o.res == 0 ? T.boolS : o.res == 1 ? T.intS : o.res == 2 ? T.stringS : T.reS;
      return T.mk(o.o, r, a);
    }
  if (f == "re.+") { sig({R}); return T.mk(Op::ReConcat, T.reS, {a[0], T.mk(Op::ReStar, T.reS, {a[0]})}); }
  if (f == "re.opt") { sig({R}); return T.mk(Op::ReUnion, T.reS, {T.mk(Op::ReStr, T.reS, {T.strT({})}), a[0]}); }
  if (f == "re.diff") { sig({R, R}); return T.mk(Op::ReInter, T.reS, {a[0], T.mk(Op::ReComp, T.reS, {a[1]})}); }
  if (f == "re.loop" && idx.size() == 2) {
    sig({R});
    if (idx[0] > 1000 || idx[1] > 1000) fail(at, "loop bound too large");
    return idx[0] > idx[1] ? T.mk(Op::ReNone, T.reS, {}) : T.mk(Op::ReLoop, T.reS, a, idx[0], idx[1]);
  }
  if (f == "re.^" && idx.size() == 1) {
    sig({R});
    if (idx[0] > 1000) fail(at, "loop bound too large");
    return T.mk(Op::ReLoop, T.reS, a, idx[0], idx[0]);
  }
  if (f == "str.is_digit") {
    sig({S});
    Term c = T.mk(Op::StrToCode, T.intS, {a[0]});
    return T.mkAnd({T.mkLe(T.intT(48), c), T.mkLe(c, T.intT(57))});
  }
  fail(at, "unknown function " + f);
}

}  // namespace entailer

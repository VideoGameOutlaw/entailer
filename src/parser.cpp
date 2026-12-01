#include "parser.hpp"

#include <cstring>

namespace entailer {

void Reader::adv() {
  if (src_[pos_] == '\n') { line_++; col_ = 1; } else col_++;
  pos_++;
}
void Reader::skip() {
  while (pos_ < src_.size()) {
    char c = src_[pos_];
    if (c == ';') while (pos_ < src_.size() && src_[pos_] != '\n') adv();
    else if (c == ' ' || c == '\t' || c == '\n' || c == '\r') adv();
    else break;
  }
}
void Reader::fail(const std::string& m, int l, int c) {
  throw Error("line " + std::to_string(l) + " column " + std::to_string(c) + ": " + m);
}
bool Reader::next(SExpr& out) {
  skip();
  if (pos_ >= src_.size()) return false;
  out = read(0);
  return true;
}
void Reader::recover() {
  while (pos_ < src_.size()) {
    while (pos_ < src_.size() && src_[pos_] != '\n') adv();
    if (pos_ < src_.size()) adv();
    if (pos_ < src_.size() && src_[pos_] == '(') return;
  }
}
static bool symChar(char c) { return isalnum(static_cast<unsigned char>(c)) || (c && strchr("~!@$%^&*_-+=<>.?/", c)); }

SExpr Reader::read(int depth) {
  if (depth > 4000) fail("expression nested too deeply", line_, col_);
  skip();
  SExpr e;
  e.line = line_;
  e.col = col_;
  if (pos_ >= src_.size()) fail("unexpected end of input", line_, col_);
  char c = src_[pos_];
  if (c == '(') {
    adv();
    for (;;) {
      skip();
      if (pos_ >= src_.size()) fail("unclosed parenthesis", e.line, e.col);
      if (src_[pos_] == ')') { adv(); return e; }
      e.kids.push_back(read(depth + 1));
    }
  }
  if (c == ')') { adv(); fail("unexpected ')'", e.line, e.col); }
  if (c == '"') {
    e.kind = SExpr::Str;
    adv();
    for (;;) {
      if (pos_ >= src_.size()) fail("unclosed string literal", e.line, e.col);
      if (src_[pos_] == '"') {
        if (pos_ + 1 < src_.size() && src_[pos_ + 1] == '"') adv();
        else { adv(); return e; }
      }
      e.text += src_[pos_];
      adv();
    }
  }
  if (c == '|') {
    e.kind = SExpr::Symbol;
    adv();
    while (pos_ < src_.size() && src_[pos_] != '|') { e.text += src_[pos_]; adv(); }
    if (pos_ >= src_.size()) fail("unclosed quoted symbol", e.line, e.col);
    adv();
    return e;
  }
  if (c == '#') {
    adv();
    char k = pos_ < src_.size() ? src_[pos_] : ' ';
    if (k != 'b' && k != 'x') fail("expected #b or #x literal", e.line, e.col);
    e.kind = k == 'b' ? SExpr::Bin : SExpr::Hex;
    adv();
    while (pos_ < src_.size() && isalnum(static_cast<unsigned char>(src_[pos_]))) {
      char d = src_[pos_];
      if (k == 'b' ? (d != '0' && d != '1') : !isxdigit(static_cast<unsigned char>(d)))
        fail(std::string("invalid digit '") + d + "' in literal", line_, col_);
      e.text += d;
      adv();
    }
    if (e.text.empty()) fail("empty literal", e.line, e.col);
    return e;
  }
  if (isdigit(static_cast<unsigned char>(c))) {
    e.kind = SExpr::Numeral;
    while (pos_ < src_.size() && isdigit(static_cast<unsigned char>(src_[pos_]))) { e.text += src_[pos_]; adv(); }
    if (pos_ < src_.size() && src_[pos_] == '.') {
      e.kind = SExpr::Decimal;
      e.text += '.';
      adv();
      size_t n = e.text.size();
      while (pos_ < src_.size() && isdigit(static_cast<unsigned char>(src_[pos_]))) { e.text += src_[pos_]; adv(); }
      if (e.text.size() == n) fail("digits expected after decimal point", line_, col_);
    }
    if (pos_ < src_.size() && symChar(src_[pos_])) fail("malformed number", e.line, e.col);
    if (e.text.size() > 1 && e.text[0] == '0' && e.kind == SExpr::Numeral) fail("numeral with leading zero", e.line, e.col);
    return e;
  }
  if (c == ':') { e.kind = SExpr::Keyword; e.text += c; adv(); } else e.kind = SExpr::Symbol;
  while (pos_ < src_.size() && symChar(src_[pos_])) { e.text += src_[pos_]; adv(); }
  if (e.text.empty() || e.text == ":") {
    adv();
    bool plain = c >= 32 && c < 127;
    fail(plain ? std::string("unexpected character '") + c + "'" : "unexpected byte " + std::to_string(static_cast<unsigned char>(c)), e.line, e.col);
  }
  return e;
}

std::string toString(const SExpr& e) {
  switch (e.kind) {
    case SExpr::List: {
      std::string r = "(";
      for (size_t i = 0; i < e.kids.size(); i++) r += (i ? " " : "") + toString(e.kids[i]);
      return r + ")";
    }
    case SExpr::Str: return "\"" + e.text + "\"";
    case SExpr::Hex: return "#x" + e.text;
    case SExpr::Bin: return "#b" + e.text;
    default: return e.text;
  }
}

void Elab::fail(const SExpr& at, const std::string& m) {
  throw Error("line " + std::to_string(at.line) + " column " + std::to_string(at.col) + ": " + m);
}
Elab::Entry* Elab::find(const std::string& n) {
  auto it = byName_.find(n);
  return it == byName_.end() || it->second.empty() ? nullptr : &entries_[size_t(it->second.back())];
}
void Elab::add(Entry e, const SExpr& at) {
  if (find(e.name)) fail(at, "symbol already declared: " + e.name);
  byName_[e.name].push_back(int(entries_.size()));
  entries_.push_back(std::move(e));
}
void Elab::popTo(size_t m) {
  while (entries_.size() > m) {
    byName_[entries_.back().name].pop_back();
    entries_.pop_back();
  }
}
std::vector<int> Elab::userFuncs() const {
  std::vector<int> r;
  for (auto& e : entries_)
    if (e.kind == 0 && T.func(e.func).kind == FK::Uf) r.push_back(e.func);
  return r;
}

static int parseInt(const SExpr& e, int maxv = 1 << 20) {
  if (e.kind != SExpr::Numeral) Elab::fail(e, "numeral expected");
  if (e.text.size() > 8) Elab::fail(e, "index too large");
  int v = std::stoi(e.text);
  if (v > maxv) Elab::fail(e, "index too large");
  return v;
}

Sort Elab::sortWith(const SExpr& e, const std::unordered_map<std::string, Sort>& params) {
  if (e.kind == SExpr::Symbol) {
    auto p = params.find(e.text);
    if (p != params.end()) return p->second;
    if (Entry* n = find(e.text)) {
      if (n->kind == 2) {
        if (n->arity) fail(e, "sort " + e.text + " expects " + std::to_string(n->arity) + " arguments");
        return n->sort;
      }
      if (n->kind == 3) {
        if (!n->sortParams.empty()) fail(e, "sort " + e.text + " expects arguments");
        return sortWith(SExpr(n->sortDef), {});
      }
    }
    if (e.text == "Bool") return T.boolS;
    if (e.text == "Int") return T.intS;
    if (e.text == "Real") return T.realS;
    if (e.text == "RoundingMode") return T.rmS;
    if (e.text == "String") return T.stringS;
    if (e.text == "RegLan") return T.reS;
    if (e.text == "Float16") return T.fp(5, 11);
    if (e.text == "Float32") return T.fp(8, 24);
    if (e.text == "Float64") return T.fp(11, 53);
    if (e.text == "Float128") return T.fp(15, 113);
    fail(e, "unknown sort " + e.text);
  }
  if (!e.isList() || e.kids.empty()) fail(e, "sort expected");
  const SExpr& h = e.kids[0];
  if (h.isSym("_")) {
    if (e.kids.size() == 3 && e.kids[1].isSym("BitVec")) {
      int w = parseInt(e.kids[2], 4096);
      if (w < 1) fail(e, "bit-vector width must be positive");
      return T.bv(w);
    }
    if (e.kids.size() == 4 && e.kids[1].isSym("FloatingPoint")) {
      int a = parseInt(e.kids[2], 15), b = parseInt(e.kids[3], 128);
      if (a < 2 || b < 2) fail(e, "floating-point widths must be at least 2");
      return T.fp(a, b);
    }
    fail(e, "unknown indexed sort");
  }
  if (h.isSym("Array")) {
    if (e.kids.size() != 3) fail(e, "Array expects two sorts");
    Sort i = sortWith(e.kids[1], params), v = sortWith(e.kids[2], params);
    return T.array(i, v);
  }
  if (h.kind == SExpr::Symbol) {
    Entry* n = find(h.text);
    if (n && n->kind == 2 && size_t(n->arity) == e.kids.size() - 1) {
      std::string nm = "(" + h.text;
      for (size_t i = 1; i < e.kids.size(); i++) nm += " " + T.sortStr(sortWith(e.kids[i], params));
      return T.uninterp(nm + ")");
    }
    if (n && n->kind == 3 && n->sortParams.size() == e.kids.size() - 1) {
      Entry d = *n;
      std::unordered_map<std::string, Sort> m;
      for (size_t i = 1; i < e.kids.size(); i++) m[d.sortParams[i - 1]] = sortWith(e.kids[i], params);
      return sortWith(d.sortDef, m);
    }
  }
  fail(e, "unknown sort " + toString(e));
}

int Elab::declareFun(const SExpr& at, const std::string& n, std::vector<Sort> args, Sort res) {
  if (T.sortData(res).kind == SK::RegLan) fail(at, "functions returning RegLan are not supported");
  Func f;
  f.name = n;
  f.args = std::move(args);
  f.res = res;
  Entry e{n, 0, 0, {}, 0, {}, {}, 0};
  if (find(n)) fail(at, "symbol already declared: " + n);
  e.func = T.newFunc(f);
  add(e, at);
  return e.func;
}
void Elab::declareSort(const SExpr& name, int arity) {
  add({name.text, 2, 0, {}, arity ? 0 : T.uninterp(name.text), {}, {}, arity}, name);
}
void Elab::defineSort(const SExpr& name, const SExpr& params, const SExpr& body) {
  Entry e{name.text, 3, 0, {}, 0, body, {}, 0};
  std::unordered_map<std::string, Sort> m;
  for (auto& p : params.kids) { e.sortParams.push_back(p.text); m[p.text] = T.boolS; }
  sortWith(body, m);
  add(e, name);
}
void Elab::defineFun(const SExpr& name, const SExpr& params, const SExpr& res, const SExpr& body, bool rec) {
  if (!params.isList()) fail(params, "parameter list expected");
  Macro m;
  std::vector<std::string> bound;
  Sort rs = sort(res);
  for (auto& p : params.kids) {
    if (!p.isList() || p.kids.size() != 2 || p.kids[0].kind != SExpr::Symbol) fail(p, "(name sort) expected");
    Term v = T.newBVar(p.kids[0].text, sort(p.kids[1]));
    m.params.push_back(v);
  }
  if (rec) fail(name, "recursive definitions are not supported; use declare-fun and a quantified axiom");
  for (size_t i = 0; i < m.params.size(); i++) locals_[params.kids[i].kids[0].text].push_back(m.params[i]);
  auto unbind = [&] { for (auto& p : params.kids) locals_[p.kids[0].text].pop_back(); };
  try {
    m.body = term(body);
  } catch (...) { unbind(); throw; }
  unbind();
  if (T.sort(m.body) == T.intS && rs == T.realS) m.body = T.mk(Op::ToReal, T.realS, {m.body});
  if (T.sort(m.body) != rs)
    fail(body, "body has sort " + T.sortStr(T.sort(m.body)) + " but " + T.sortStr(rs) + " was declared");
  add({name.text, 1, 0, m, 0, {}, {}, 0}, name);
}

void Elab::declareDatatypes(const std::vector<SExpr>& names, const std::vector<SExpr>& defs) {
  std::vector<int> ids;
  std::vector<Sort> sorts;
  size_t mk = mark();
  size_t dt0 = T.datatypes.size();
  try {
    for (auto& n : names) {
      if (n.kind != SExpr::Symbol) fail(n, "datatype name expected");
      int id = int(T.datatypes.size());
      T.datatypes.push_back({});
      Sort s = T.mkSort({SK::Data, id, 0, n.text});
      T.datatypes[size_t(id)].sort = s;
      ids.push_back(id);
      sorts.push_back(s);
      add({n.text, 2, 0, {}, s, {}, {}, 0}, n);
    }
    for (size_t k = 0; k < ids.size(); k++) {
      const SExpr& d = defs[k];
      if (!d.isList() || d.kids.empty()) fail(d, "constructor list expected");
      if (d.kids[0].isSym("par")) fail(d, "parametric datatypes are not supported");
      for (auto& c : d.kids) {
        const SExpr& cn = c.isList() ? (c.kids.empty() ? c : c.kids[0]) : c;
        if (cn.kind != SExpr::Symbol) fail(c, "constructor expected");
        Func f;
        f.name = cn.text;
        f.res = sorts[k];
        f.kind = FK::Ctor;
        f.index = int(T.datatypes[size_t(ids[k])].ctors.size());
        std::vector<std::string> sn;
        if (c.isList())
          for (size_t i = 1; i < c.kids.size(); i++) {
            if (!c.kids[i].isList() || c.kids[i].kids.size() != 2) fail(c.kids[i], "(selector sort) expected");
            sn.push_back(c.kids[i].kids[0].text);
            Sort as = sort(c.kids[i].kids[1]);
            SK ak = T.sortData(as).kind;
            if (ak == SK::RegLan) fail(c.kids[i], "RegLan fields are not supported");
            f.args.push_back(as);
          }
        int cf = T.newFunc(f);
        add({cn.text, 0, cf, {}, 0, {}, {}, 0}, cn);
        T.datatypes[size_t(ids[k])].ctors.push_back(cf);
        std::vector<int> sels;
        for (size_t i = 0; i < sn.size(); i++) {
          Func sf;
          sf.name = sn[i];
          sf.args = {sorts[k]};
          sf.res = f.args[i];
          sf.kind = FK::Sel;
          sf.ctor = cf;
          sf.index = int(i);
          int sid = T.newFunc(sf);
          add({sn[i], 0, sid, {}, 0, {}, {}, 0}, c.kids[i + 1]);
          sels.push_back(sid);
        }
        T.datatypes[size_t(ids[k])].sels.push_back(sels);
        Func tf;
        tf.name = "is-" + cn.text;
        tf.args = {sorts[k]};
        tf.res = T.boolS;
        tf.kind = FK::Tester;
        tf.ctor = cf;
        int tid = T.newFunc(tf);
        T.datatypes[size_t(ids[k])].testers.push_back(tid);
        if (!find(tf.name)) add({tf.name, 0, tid, {}, 0, {}, {}, 0}, cn);
      }
    }
    // Well-foundedness by fixpoint; constructors are ordered by depth.
    std::vector<int> rank(T.datatypes.size(), -1);
    for (size_t i = 0; i < T.datatypes.size(); i++) rank[i] = T.datatypes[i].rank;
    auto depth = [&](int c) {
      int m = 0;
      for (Sort s : T.func(c).args)
        for (SortData sd = T.sortData(s);; sd = T.sortData(sd.b)) {
          if (sd.kind == SK::Array) continue;
          if (sd.kind == SK::Data) {
            int r = rank[size_t(sd.a)];
            if (r < 0) return -1;
            m = std::max(m, r + 1);
          }
          break;
        }
      return m;
    };
    for (bool ch = true; ch;) {
      ch = false;
      for (int id : ids)
        for (int c : T.datatypes[size_t(id)].ctors) {
          int d = depth(c);
          if (d >= 0 && rank[size_t(id)] < 0) { rank[size_t(id)] = d; ch = true; }
        }
    }
    for (size_t k = 0; k < ids.size(); k++) {
      Datatype& D = T.datatypes[size_t(ids[k])];
      if (rank[size_t(ids[k])] < 0) fail(names[k], "datatype " + names[k].text + " has no finite values");
      D.rank = rank[size_t(ids[k])];
      D.baseOrder = D.ctors;
      std::stable_sort(D.baseOrder.begin(), D.baseOrder.end(), [&](int x, int y) {
        auto cost = [&](int c) {
          int m = 0;
          for (Sort s : T.func(c).args)
            if (T.sortData(s).kind == SK::Data) {
              bool mutualRec = std::find(sorts.begin(), sorts.end(), s) != sorts.end();
              m = std::max(m, 1 + rank[size_t(T.sortData(s).a)] + (mutualRec ? 100 : 0));
            }
          return m;
        };
        return cost(x) < cost(y);
      });
      // The first constructor must be one whose depth equals the rank, so default values terminate.
      for (size_t i = 0; i < D.baseOrder.size(); i++)
        if (depth(D.baseOrder[i]) == D.rank) {
          std::rotate(D.baseOrder.begin(), D.baseOrder.begin() + long(i), D.baseOrder.begin() + long(i) + 1);
          break;
        }
    }
  } catch (...) {
    popTo(mk);
    T.datatypes.resize(dt0);
    throw;
  }
}

Term Elab::boolTerm(const SExpr& e) {
  Term t = term(e);
  if (T.sort(t) != T.boolS) fail(e, "Bool expected, got " + T.sortStr(T.sort(t)));
  return t;
}

static std::vector<uint32_t> decodeStr(const SExpr& e) {
  std::vector<uint32_t> r;
  const std::string& s = e.text;
  for (size_t i = 0; i < s.size();) {
    if (s[i] == '\\' && i + 1 < s.size() && s[i + 1] == 'u') {
      size_t j = i + 2;
      std::string h;
      bool ok = false;
      if (j < s.size() && s[j] == '{') {
        j++;
        while (j < s.size() && isxdigit(static_cast<unsigned char>(s[j])) && h.size() < 6) h += s[j++];
        ok = j < s.size() && s[j] == '}' && !h.empty() && h.size() <= 5;
        j++;
      } else {
        while (j < s.size() && isxdigit(static_cast<unsigned char>(s[j])) && h.size() < 4) h += s[j++];
        ok = h.size() == 4;
      }
      if (ok) {
        uint32_t v = uint32_t(std::stoul(h, nullptr, 16));
        if (v <= 0x2FFFF) { r.push_back(v); i = j; continue; }
      }
    }
    r.push_back(static_cast<unsigned char>(s[i++]));
  }
  return r;
}

Term Elab::symbol(const SExpr& e) {
  auto l = locals_.find(e.text);
  if (l != locals_.end() && !l->second.empty()) return l->second.back();
  if (allowInternal) {
    auto r = refs_.find(e.text);
    if (r != refs_.end()) return r->second;
  }
  if (Entry* n = find(e.text)) {
    if (n->kind == 4) return n->macro.body;
    if (n->kind == 1) {
      if (!n->macro.params.empty()) fail(e, e.text + " expects " + std::to_string(n->macro.params.size()) + " arguments");
      return n->macro.body;
    }
    if (n->kind == 0) return applyFunc(e, n->func, {});
  }
  if (e.text == "true") return T.t_;
  if (e.text == "false") return T.f_;
  static const char* rm[][2] = {{"RNE", "roundNearestTiesToEven"}, {"RNA", "roundNearestTiesToAway"}, {"RTP", "roundTowardPositive"},
                                {"RTN", "roundTowardNegative"}, {"RTZ", "roundTowardZero"}};
  for (int i = 0; i < 5; i++)
    if (e.text == rm[i][0] || e.text == rm[i][1]) return T.mk(Op::RmConst, T.rmS, {}, i);
  if (e.text == "re.none" || e.text == "re.nostr") return T.mk(Op::ReNone, T.reS, {});
  if (e.text == "re.all") return T.mk(Op::ReAll, T.reS, {});
  if (e.text == "re.allchar") return T.mk(Op::ReAny, T.reS, {});
  fail(e, "unknown symbol " + e.text);
}

Term Elab::quant(const SExpr& e, bool forall) {
  if (e.kids.size() != 3 || !e.kids[1].isList() || e.kids[1].kids.empty()) fail(e, "malformed quantifier");
  Terms vars;
  auto& ps = e.kids[1].kids;
  for (auto& p : ps) {
    if (!p.isList() || p.kids.size() != 2 || p.kids[0].kind != SExpr::Symbol) fail(p, "(name sort) expected");
    std::string nm = p.kids[0].text;
    if (allowInternal) {  // drop the printed index suffix so names stay stable
      size_t k = nm.rfind('!');
      if (k != std::string::npos) nm = nm.substr(0, k);
    }
    vars.push_back(T.newBVar(nm, sort(p.kids[1])));
  }
  for (size_t i = 0; i < ps.size(); i++) locals_[ps[i].kids[0].text].push_back(vars[i]);
  auto unbind = [&] { for (auto& p : ps) locals_[p.kids[0].text].pop_back(); };
  Term body;
  std::vector<Terms> pats;
  try {
    const SExpr* b = &e.kids[2];
    if (b->isList() && b->kids.size() >= 2 && b->kids[0].isSym("!")) {
      for (size_t i = 2; i + 1 < b->kids.size(); i += 2)
        if (b->kids[i].kind == SExpr::Keyword && b->kids[i].text == ":pattern") {
          Terms p;
          for (auto& x : b->kids[i + 1].kids) p.push_back(term(x));
          pats.push_back(p);
        }
    }
    body = boolTerm(*b);
  } catch (...) { unbind(); throw; }
  unbind();
  Term q = T.mkForall(vars, forall ? body : T.mkNot(body));
  if (!pats.empty()) T.setPatterns(q, pats);
  return forall ? q : T.mkNot(q);
}

Term Elab::match(const SExpr& e) {
  if (e.kids.size() != 3 || !e.kids[2].isList() || e.kids[2].kids.empty()) fail(e, "malformed match");
  Term t = term(e.kids[1]);
  if (T.kind(t) != SK::Data) fail(e.kids[1], "match needs a datatype term");
  Datatype D = T.dt(T.sort(t));
  std::vector<std::pair<Term, Term>> cases;
  std::vector<bool> covered(D.ctors.size());
  for (auto& c : e.kids[2].kids) {
    if (!c.isList() || c.kids.size() != 2) fail(c, "(pattern term) expected");
    const SExpr& p = c.kids[0];
    const SExpr& h = p.isList() ? (p.kids.empty() ? p : p.kids[0]) : p;
    int ci = -1;
    for (size_t i = 0; i < D.ctors.size(); i++)
      if (T.func(D.ctors[i]).name == h.text) ci = int(i);
    std::vector<std::string> names;
    Terms vals;
    Term cond = T.t_;
    if (ci < 0) {
      if (p.isList()) fail(p, "unknown constructor " + h.text);
      names.push_back(h.text);
      vals.push_back(t);
      covered.assign(covered.size(), true);
    } else {
      covered[size_t(ci)] = true;
      cond = T.app(D.testers[size_t(ci)], {t});
      size_t n = D.sels[size_t(ci)].size();
      if ((p.isList() ? p.kids.size() - 1 : 0) != n) fail(p, "constructor pattern has the wrong number of variables");
      for (size_t i = 0; i < n; i++) {
        names.push_back(p.kids[i + 1].text);
        vals.push_back(T.app(D.sels[size_t(ci)][i], {t}));
      }
    }
    for (size_t i = 0; i < names.size(); i++) locals_[names[i]].push_back(vals[i]);
    auto unbind = [&] { for (auto& n : names) locals_[n].pop_back(); };
    Term b;
    try { b = term(c.kids[1]); } catch (...) { unbind(); throw; }
    unbind();
    cases.push_back({cond, b});
  }
  for (size_t i = 0; i < covered.size(); i++)
    if (!covered[i]) fail(e, "match does not cover constructor " + T.func(D.ctors[i]).name);
  Term r = cases.back().second;
  for (size_t i = cases.size() - 1; i--;) {
    if (T.sort(cases[i].second) != T.sort(r)) fail(e, "match branches have different sorts");
    r = cases[i].first == T.t_ ? cases[i].second : T.mkIte(cases[i].first, cases[i].second, r);
  }
  return r;
}

Term Elab::term(const SExpr& e) {
  struct D { int& d; explicit D(int& x) : d(x) { d++; } ~D() { d--; } } guard(depth_);
  if (depth_ > 2500) fail(e, "term nested too deeply");
  switch (e.kind) {
    case SExpr::Symbol: return symbol(e);
    case SExpr::Numeral: return T.intT(BigInt::parse(e.text));
    case SExpr::Decimal: {
      size_t k = e.text.find('.');
      std::string f = e.text.substr(k + 1);
      BigInt d = 1;
      for (size_t i = 0; i < f.size(); i++) d = d * BigInt(10);
      return T.num(Rat(BigInt::parse(e.text.substr(0, k) + f), d), T.realS);
    }
    case SExpr::Hex: case SExpr::Bin: {
      int per = e.kind == SExpr::Hex ? 4 : 1;
      BigInt v;
      for (char c : e.text) v = v * BigInt(1 << per) + BigInt(isdigit(static_cast<unsigned char>(c)) ? c - '0' : (c | 32) - 'a' + 10);
      int w = int(e.text.size()) * per;
      if (w > 4096) fail(e, "bit-vector literal too wide");
      return T.bvT(v, w);
    }
    case SExpr::Str: return T.strT(decodeStr(e));
    case SExpr::Keyword: fail(e, "unexpected keyword " + e.text);
    case SExpr::List: break;
  }
  if (e.kids.empty()) fail(e, "empty application");
  const SExpr& h = e.kids[0];
  if (h.isSym("let")) {
    if (e.kids.size() != 3 || !e.kids[1].isList()) fail(e, "malformed let");
    Terms vals;
    for (auto& b : e.kids[1].kids) {
      if (!b.isList() || b.kids.size() != 2 || b.kids[0].kind != SExpr::Symbol) fail(b, "(name term) expected");
      vals.push_back(term(b.kids[1]));
    }
    for (size_t i = 0; i < vals.size(); i++) locals_[e.kids[1].kids[i].kids[0].text].push_back(vals[i]);
    auto unbind = [&] { for (auto& b : e.kids[1].kids) locals_[b.kids[0].text].pop_back(); };
    Term r;
    try { r = term(e.kids[2]); } catch (...) { unbind(); throw; }
    unbind();
    return r;
  }
  if (h.isSym("forall") || h.isSym("exists")) return quant(e, h.text == "forall");
  if (h.isSym("match")) return match(e);
  if (h.isSym("!")) {
    if (e.kids.size() < 2) fail(e, "malformed annotation");
    Term t = term(e.kids[1]);
    for (size_t i = 2; i + 1 < e.kids.size(); i += 2)
      if (e.kids[i].kind == SExpr::Keyword && e.kids[i].text == ":named") {
        const SExpr& n = e.kids[i + 1];
        if (n.kind != SExpr::Symbol) fail(n, "name expected");
        std::unordered_map<Term, bool> cache;
        if (T.hasFreeBVar(t, cache)) fail(n, "a named term must not contain bound variables");
        add({n.text, 4, 0, {{}, t}, 0, {}, {}, 0}, n);
        named.push_back({n.text, t});
      }
    return t;
  }
  if (h.isSym("_")) {
    if (e.kids.size() < 3) fail(e, "malformed indexed identifier");
    const std::string& n = e.kids[1].text;
    if (n.size() > 2 && n.compare(0, 2, "bv") == 0 && isdigit(static_cast<unsigned char>(n[2]))) {
      int w = parseInt(e.kids[2], 4096);
      if (w < 1) fail(e, "bit-vector width must be positive");
      for (size_t i = 2; i < n.size(); i++)
        if (!isdigit(static_cast<unsigned char>(n[i]))) fail(e, "malformed literal");
      return T.bvT(BigInt::parse(n.substr(2)), w);
    }
    if (n == "char" || n == "Char") {
      if (e.kids[2].kind != SExpr::Hex) fail(e, "hex literal expected");
      uint32_t v = e.kids[2].text.size() > 5 ? 0x30000u : uint32_t(std::stoul(e.kids[2].text, nullptr, 16));
      if (v > 0x2FFFF) fail(e, "character out of range");
      return T.strT({v});
    }
    if (e.kids.size() == 4 && (n == "NaN" || n == "+oo" || n == "-oo" || n == "+zero" || n == "-zero")) {
      int eb = parseInt(e.kids[2], 15), sb = parseInt(e.kids[3], 128);
      if (eb < 2 || sb < 2) fail(e, "floating-point widths must be at least 2");
      BigInt sign = BigInt::pow2(unsigned(eb + sb - 1));
      BigInt inf = (BigInt::pow2(unsigned(eb)) - BigInt(1)) * BigInt::pow2(unsigned(sb - 1));
      BigInt b;
      if (n == "NaN") b = inf + BigInt(1);
      else if (n[1] == 'o') b = inf;
      if (n[0] == '-') b = b + sign;
      return T.fpBitsT(b, T.fp(eb, sb));
    }
    fail(e, "unknown indexed identifier " + n);
  }
  if (h.isSym("as")) {
    if (e.kids.size() != 3) fail(e, "malformed qualified identifier");
    if (allowInternal && e.kids[1].text.size() > 1 && e.kids[1].text[0] == '@' && isdigit(static_cast<unsigned char>(e.kids[1].text[1])))
      return T.uval(sort(e.kids[2]), std::stoi(e.kids[1].text.substr(1)));
    Term t = term(e.kids[1]);
    if (T.sort(t) != sort(e.kids[2])) fail(e, "qualified identifier has a different sort");
    return t;
  }
  Terms a;
  for (size_t i = 1; i < e.kids.size(); i++) a.push_back(term(e.kids[i]));
  if (h.kind == SExpr::Symbol) return apply(h, h.text, {}, a);
  if (h.isList() && h.kids.size() >= 2 && h.kids[0].isSym("_")) {
    if (h.kids[1].isSym("is") && h.kids.size() == 3) {
      Entry* c = find(h.kids[2].text);
      if (!c || c->kind != 0 || T.func(c->func).kind != FK::Ctor) fail(h, "unknown constructor " + h.kids[2].text);
      const Func& f = T.func(c->func);
      return applyFunc(h, T.dt(f.res).testers[size_t(f.index)], a);
    }
    std::vector<int> idx;
    for (size_t i = 2; i < h.kids.size(); i++) idx.push_back(parseInt(h.kids[i]));
    return apply(h, h.kids[1].text, idx, a);
  }
  if (h.isList() && h.kids.size() == 3 && h.kids[0].isSym("as")) {
    if (h.kids[1].isSym("const")) {
      Sort s = sort(h.kids[2]);
      if (T.sortData(s).kind != SK::Array || a.size() != 1) fail(h, "malformed constant array");
      if (T.sortData(s).b == T.realS && T.sort(a[0]) == T.intS) promote(a), a[0] = T.sort(a[0]) == T.realS ? a[0] : T.mk(Op::ToReal, T.realS, {a[0]});
      if (T.sort(a[0]) != T.sortData(s).b) fail(h, "constant array element has the wrong sort");
      return T.mk(Op::ConstArr, s, a);
    }
    Term t = apply(h, h.kids[1].text, {}, a);
    if (T.sort(t) != sort(h.kids[2])) fail(h, "qualified identifier has a different sort");
    return t;
  }
  fail(h, "function symbol expected");
}

}  // namespace entailer

#!/usr/bin/env python3
"""Random formulas per theory against brute-force oracles. usage: fuzz.py [scale] [seed] [theory...]"""
import itertools
import random
import sys
from fractions import Fraction

from harness import compare, fail, proofs, run, sx

R = random.Random(int(sys.argv[2]) if len(sys.argv) > 2 else 1)
SCALE = float(sys.argv[1]) if len(sys.argv) > 1 else 0.1


def combo(lits, depth=2):
    """Random Boolean combination of literals drawn from a callable."""
    if depth == 0 or R.random() < 0.25:
        a = lits()
        return ("not", a) if R.random() < 0.4 else a
    k = R.choice(["and", "or", "=>", "xor", "ite", "or", "and", "not"])
    if k == "not":
        return ("not", combo(lits, depth - 1))
    n = 3 if k == "ite" else 2
    return (k,) + tuple(combo(lits, depth - 1) for _ in range(n))


def bool_ev(e, atom):
    if not isinstance(e, tuple) or e[0] not in ("and", "or", "not", "=>", "xor", "ite"):
        return atom(e)
    v = [bool_ev(x, atom) for x in e[1:]] if e[0] != "ite" else None
    if e[0] == "ite":
        return bool_ev(e[2], atom) if bool_ev(e[1], atom) else bool_ev(e[3], atom)
    return {"and": all, "or": any, "not": lambda v: not v[0], "=>": lambda v: not v[0] or v[1], "xor": lambda v: v[0] != v[1]}[e[0]](v)


def script(decl, asserts):
    return decl + "".join(f"(assert {sx(a)})\n" for a in asserts) + "(check-sat)"


# ---- propositional ----
def gen_bool():
    vs = ["p", "q", "r", "s", "t"]
    fs = [combo(lambda: R.choice(vs), 3) for _ in range(R.randint(2, 7))]
    sat = any(all(bool_ev(f, lambda a, m=m: m[a]) for f in fs) for m in (dict(zip(vs, b)) for b in itertools.product([False, True], repeat=5)))
    return script("".join(f"(declare-const {v} Bool)" for v in vs), fs), "sat" if sat else "unsat"


# ---- EUF: every partition of the ground terms that respects congruence ----
def partitions(n):
    def go(i, cur, mx):
        if i == n:
            yield tuple(cur)
            return
        for k in range(mx + 1):
            cur.append(k)
            yield from go(i + 1, cur, max(mx, k + 1))
            cur.pop()
    yield from go(0, [], 0)


def gen_euf():
    consts = ["a", "b", "c"]
    terms = list(consts)
    for _ in range(R.randint(2, 4)):
        t = ("f", R.choice(terms)) if R.random() < 0.6 else ("g", R.choice(terms), R.choice(terms))
        if t not in terms:
            terms.append(t)
    lit = lambda: ("=", R.choice(terms), R.choice(terms)) if R.random() < 0.8 else ("p", R.choice(terms))
    fs = [combo(lit, R.choice([0, 1, 2])) for _ in range(R.randint(3, 6))]
    ix = {t: i for i, t in enumerate(terms)}
    apps = [t for t in terms if isinstance(t, tuple)]
    preds = []

    def walk(e):
        if isinstance(e, tuple):
            if e[0] == "p" and e not in preds:
                preds.append(e)
            for x in e[1:]:
                walk(x)
    for f in fs:
        walk(f)
    sat = False
    for part in partitions(len(terms)):
        seen, ok = {}, True
        for t in apps:
            k = (t[0],) + tuple(part[ix[x]] for x in t[1:])
            if seen.setdefault(k, part[ix[t]]) != part[ix[t]]:
                ok = False
                break
        if not ok:
            continue
        cls = sorted({part[ix[p[1]]] for p in preds})
        for bits in itertools.product([False, True], repeat=len(cls)):
            pv = dict(zip(cls, bits))
            at = lambda a: part[ix[a[1]]] == part[ix[a[2]]] if a[0] == "=" else pv[part[ix[a[1]]]]
            if all(bool_ev(f, at) for f in fs):
                sat = True
                break
        if sat:
            break
    d = "(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-const c U)(declare-fun f (U) U)(declare-fun g (U U) U)(declare-fun p (U) Bool)\n"
    return script(d, fs), "sat" if sat else "unsat"


# ---- linear real arithmetic: exact Fourier-Motzkin on every disjunct ----
def fm(cons, n):
    """cons: list of (coef list, const, strict) meaning sum + const <= 0 (or < 0)."""
    for v in range(n):
        lo, hi, rest = [], [], []
        for c in cons:
            (hi if c[0][v] > 0 else lo if c[0][v] < 0 else rest).append(c)
        for a in lo:
            for b in hi:
                k, m = b[0][v], -a[0][v]
                rest.append(([x * k + y * m for x, y in zip(a[0], b[0])], a[1] * k + b[1] * m, a[2] or b[2]))
        cons = rest
    return all(c[1] < 0 if c[2] else c[1] <= 0 for c in cons)


def gen_lra():
    n = R.randint(2, 3)
    names = ["x", "y", "z"][:n]
    atoms = []

    def lit():
        c = [R.randint(-3, 3) for _ in range(n)]
        k = R.randint(-6, 6)
        rel = R.choice(["<=", "<", "=", "<=", "<"])
        e = (rel, ("+",) + tuple(("*", ci, v) for ci, v in zip(c, names)) + (k,), Fraction(0))
        a = (rel, tuple(c), k)
        atoms.append(a)
        return a
    fs = [combo(lit, R.choice([0, 0, 1, 2])) for _ in range(R.randint(2, 6))]
    uniq = list(dict.fromkeys(atoms))
    if len(uniq) > 8:
        return gen_lra()

    def text(e):
        if isinstance(e, tuple) and e[0] in ("<=", "<", "="):
            return (e[0], ("+",) + tuple(("*", f"{ci}.0" if ci >= 0 else f"(- {-ci}.0)", v) for ci, v in zip(e[1], names)) + (f"{e[2]}.0" if e[2] >= 0 else f"(- {-e[2]}.0)",), "0.0")
        if isinstance(e, tuple):
            return (e[0],) + tuple(text(x) for x in e[1:])
        return e
    sat = False
    for bits in itertools.product([False, True], repeat=len(uniq)):
        m = dict(zip(uniq, bits))
        if not all(bool_ev(f, lambda a: m[a]) for f in fs):
            continue
        alts = [[]]
        for (rel, c, k), b in m.items():
            c = [Fraction(x) for x in c]
            nc = [-x for x in c]
            if rel == "=":
                opts = [[(c, Fraction(k), False), (nc, Fraction(-k), False)]] if b else [[(c, Fraction(k), True)], [(nc, Fraction(-k), True)]]
            elif b:
                opts = [[(c, Fraction(k), rel == "<")]]
            else:
                opts = [[(nc, Fraction(-k), rel == "<=")]]
            alts = [a + o for a in alts for o in opts]
        if any(fm(a, n) for a in alts):
            sat = True
            break
    return script("".join(f"(declare-const {v} Real)" for v in names) + "\n", [text(f) for f in fs]), "sat" if sat else "unsat"


# ---- integers ----
def int_ev(e, env):
    if isinstance(e, int):
        return e
    if isinstance(e, str):
        return env[e]
    o = e[0]
    if o == "ite":
        return int_ev(e[2], env) if bool_ev(e[1], lambda a: int_ev(a, env)) else int_ev(e[3], env)
    v = [int_ev(x, env) for x in e[1:]]
    if o == "+": return sum(v)
    if o == "-": return -v[0] if len(v) == 1 else v[0] - sum(v[1:])
    if o == "*":
        r = 1
        for x in v:
            r *= x
        return r
    if o == "abs": return abs(v[0])
    if o in ("div", "mod"):
        m = v[0] % abs(v[1])
        return m if o == "mod" else (v[0] - m) // v[1]
    if o == "f": return env["f"][v[0]]
    return {"<=": v[0] <= v[1], "<": v[0] < v[1], "=": v[0] == v[1], "distinct": v[0] != v[1]}[o]


def int_term(names, d, nl=False):
    if d == 0 or R.random() < 0.3:
        return R.choice(names) if R.random() < 0.7 else R.randint(-4, 4)
    k = R.choice(["+", "-", "*c", "div", "mod", "ite", "abs"] + (["*", "*"] if nl else []))
    s = lambda: int_term(names, d - 1, nl)
    if k == "*c": return ("*", R.randint(-3, 3), s())
    if k in ("div", "mod"): return (k, s(), R.choice([-3, -2, 2, 3, 5]))
    if k == "ite": return ("ite", (R.choice(["<=", "="]), s(), s()), s(), s())
    if k == "abs": return ("abs", s())
    return (k, s(), s())


def gen_lia(nl=False):
    names = ["x", "y", "z"][:R.randint(1, 2 if nl else 3)]
    B = 3
    lit = lambda: (R.choice(["<=", "<", "=", "distinct"]), int_term(names, 2, nl), int_term(names, 2, nl))
    fs = [combo(lit, R.choice([0, 1, 1])) for _ in range(R.randint(2, 5))]
    sat = any(all(bool_ev(f, lambda a: int_ev(a, env)) for f in fs) for env in (dict(zip(names, t)) for t in itertools.product(range(-B, B + 1), repeat=len(names))))
    d = "".join(f"(declare-const {v} Int)(assert (<= (- {B}) {v} {B}))" for v in names) + "\n"
    return script(d, fs), "sat" if sat else "unsat"


def gen_lia_unbounded():
    names = ["x", "y"]
    rows = [([R.randint(-4, 4) for _ in names], R.randint(-7, 7), R.choice(["<=", "=", "<=", "distinct"])) for _ in range(R.randint(2, 4))]
    B = 70
    sat = any(all((c[0] * x + c[1] * y <= k) if r == "<=" else (c[0] * x + c[1] * y == k) if r == "=" else (c[0] * x + c[1] * y != k) for c, k, r in rows)
              for x in range(-B, B + 1) for y in range(-B, B + 1))
    fs = [(r, ("+", ("*", c[0], "x"), ("*", c[1], "y")), k) for c, k, r in rows]
    return script("(declare-const x Int)(declare-const y Int)\n", fs), "sat" if sat else "unsat"


def gen_uflia():
    names = ["x", "y"]
    def tm(d):
        if d == 0 or R.random() < 0.3: return R.choice(names) if R.random() < 0.7 else R.randint(0, 2)
        k = R.choice(["f", "f", "+", "-"])
        return ("f", tm(d - 1)) if k == "f" else (k, tm(d - 1), tm(d - 1))
    lit = lambda: (R.choice(["<=", "=", "distinct", "="]), tm(2), tm(2))
    fs = [combo(lit, R.choice([0, 0, 1])) for _ in range(R.randint(2, 5))]
    dom = range(0, 3)
    args = []
    def walk(e):
        if isinstance(e, tuple):
            if e[0] == "f" and e[1] not in args: args.append(e[1])
            for x in e[1:]: walk(x)
    for f in fs: walk(f)
    sat = False
    for env in (dict(x=a, y=b, f=dict(zip(dom, t))) for a in dom for b in dom for t in itertools.product(dom, repeat=3)):
        try:
            if all(int_ev(a, env) in dom for a in args) and all(bool_ev(f, lambda a: int_ev(a, env)) for f in fs):
                sat = True
                break
        except KeyError:
            continue
    d = "(declare-const x Int)(declare-const y Int)(declare-fun f (Int) Int)(assert (<= 0 x 2))(assert (<= 0 y 2))\n"
    bounds = [("<=", 0, ("f", i), 2) for i in dom] + [("<=", 0, a, 2) for a in args]
    return script(d, bounds + fs), "sat" if sat else "unsat"


# ---- bit-vectors ----
BV2 = ["bvand", "bvor", "bvxor", "bvadd", "bvsub", "bvmul", "bvudiv", "bvurem", "bvsdiv", "bvsrem", "bvsmod", "bvshl", "bvlshr", "bvashr"]
BVP = ["bvult", "bvule", "bvugt", "bvuge", "bvslt", "bvsle", "bvsgt", "bvsge", "="]


def bv_op(o, w, *v):
    M = (1 << w) - 1
    s = lambda x: x - (1 << w) if x >> (w - 1) else x
    a = v[0]
    b = v[1] if len(v) > 1 else 0
    def tdiv(p, q): return abs(p) // abs(q) * (1 if (p < 0) == (q < 0) else -1)
    if o == "bvnot": return ~a & M
    if o == "bvneg": return -a & M
    if o == "bvand": return a & b
    if o == "bvor": return a | b
    if o == "bvxor": return a ^ b
    if o == "bvadd": return (a + b) & M
    if o == "bvsub": return (a - b) & M
    if o == "bvmul": return a * b & M
    if o == "bvudiv": return M if b == 0 else a // b
    if o == "bvurem": return a if b == 0 else a % b
    if o == "bvsdiv": return (1 if s(a) < 0 else M) if b == 0 else tdiv(s(a), s(b)) & M
    if o == "bvsrem": return a if b == 0 else (s(a) - s(b) * tdiv(s(a), s(b))) & M
    if o == "bvsmod": return a if b == 0 else (s(a) % s(b)) & M
    if o == "bvshl": return a << b & M if b < w else 0
    if o == "bvlshr": return a >> b if b < w else 0
    if o == "bvashr": return (s(a) >> min(b, w)) & M
    return {"bvult": a < b, "bvule": a <= b, "bvugt": a > b, "bvuge": a >= b, "bvslt": s(a) < s(b), "bvsle": s(a) <= s(b), "bvsgt": s(a) > s(b), "bvsge": s(a) >= s(b), "=": a == b}[o]


def bv_ev(e, env, w):
    if isinstance(e, str):
        return int(e[2:], 2) if e.startswith("#b") else env[e]
    if e[0] == "ite":
        return bv_ev(e[2], env, w) if bool_ev(e[1], lambda a: bv_ev(a, env, w)) else bv_ev(e[3], env, w)
    if e[0] == "rot":
        x = bv_ev(e[2], env, w)
        k = e[1] % w
        return (x << k | x >> (w - k)) & ((1 << w) - 1)
    return bv_op(e[0], w, *(bv_ev(x, env, w) for x in e[1:]))


def bv_text(e):
    if not isinstance(e, tuple): return e
    if e[0] == "rot": return (("_", "rotate_left", str(e[1])), bv_text(e[2]))
    return (e[0],) + tuple(bv_text(x) for x in e[1:])


def gen_bv():
    w = R.randint(1, 4)
    names = ["x", "y", "z"][:R.randint(1, 3 if w < 4 else 2)]
    def tm(d):
        if d == 0 or R.random() < 0.2:
            return R.choice(names) if R.random() < 0.75 else "#b" + format(R.randrange(1 << w), f"0{w}b")
        k = R.random()
        if k < 0.1: return ("bvnot", tm(d - 1))
        if k < 0.2: return ("bvneg", tm(d - 1))
        if k < 0.25: return ("rot", R.randint(0, 4), tm(d - 1))
        if k < 0.3: return ("ite", (R.choice(BVP), tm(d - 1), tm(d - 1)), tm(d - 1), tm(d - 1))
        return (R.choice(BV2), tm(d - 1), tm(d - 1))
    lit = lambda: (R.choice(BVP), tm(2), tm(2))
    fs = [combo(lit, R.choice([0, 1])) for _ in range(R.randint(1, 5))]
    sat = any(all(bool_ev(f, lambda a: bv_ev(a, env, w)) for f in fs) for env in (dict(zip(names, t)) for t in itertools.product(range(1 << w), repeat=len(names))))
    return script("".join(f"(declare-const {v} (_ BitVec {w}))" for v in names) + "\n", [bv_text(f) for f in fs]), "sat" if sat else "unsat"


# ---- arrays over 1-bit indices and 2-bit elements ----
def gen_array():
    idx, el, arr = ["i", "j"], ["u", "v"], ["a", "b"]
    def A(d):
        k = R.random()
        if d == 0 or k < 0.35: return R.choice(arr)
        if k < 0.45: return ("const", E(d - 1))
        return ("store", A(d - 1), I(), E(d - 1))
    def I(): return R.choice(idx) if R.random() < 0.8 else R.choice(["#b0", "#b1"])
    def E(d):
        return R.choice(el) if d == 0 or R.random() < 0.4 else ("select", A(d - 1), I())
    def lit():
        k = R.random()
        return ("=", A(2), A(2)) if k < 0.5 else ("=", E(2), E(2)) if k < 0.85 else ("=", I(), I())
    fs = [combo(lit, R.choice([0, 1])) for _ in range(R.randint(2, 5))]
    def ev(e, m):
        if isinstance(e, str): return int(e[2:], 2) if e.startswith("#b") else m[e]
        if e[0] == "const": x = ev(e[1], m); return (x, x)
        v = [ev(x, m) for x in e[1:]]
        if e[0] == "select": return v[0][v[1]]
        if e[0] == "store": r = list(v[0]); r[v[1]] = v[2]; return tuple(r)
        return v[0] == v[1]
    def text(e):
        if not isinstance(e, tuple): return e
        if e[0] == "const": return ("(as const (Array (_ BitVec 1) (_ BitVec 2)))", text(e[1]))
        return (e[0],) + tuple(text(x) for x in e[1:])
    arrs = list(itertools.product(range(4), repeat=2))
    sat = any(all(bool_ev(f, lambda x: ev(x, m)) for f in fs) for m in (dict(i=i, j=j, u=u, v=v, a=a, b=b) for i in (0, 1) for j in (0, 1) for u in range(4) for v in range(4) for a in arrs for b in arrs))
    d = "".join(f"(declare-const {v} (_ BitVec {1 if v in idx else 2}))" for v in idx + el) + "(declare-const a (Array (_ BitVec 1) (_ BitVec 2)))(declare-const b (Array (_ BitVec 1) (_ BitVec 2)))\n"
    return script(d, [text(f) for f in fs]), "sat" if sat else "unsat"


# ---- arrays over uninterpreted sorts: partition of indices and elements decides ----
def gen_array_u():
    def A(d): return R.choice(["a", "b"]) if d == 0 or R.random() < 0.4 else ("store", A(d - 1), R.choice("ijk"), E(d - 1))
    def E(d): return R.choice("uv") if d == 0 or R.random() < 0.4 else ("select", A(d - 1), R.choice("ijk"))
    def lit():
        k = R.random()
        return ("=", A(2), A(2)) if k < 0.4 else ("=", E(2), E(2)) if k < 0.8 else ("=", R.choice("ijk"), R.choice("ijk"))
    fs = [combo(lit, R.choice([0, 1])) for _ in range(R.randint(2, 5))]
    # Three named indices plus one spare position; elements 0..3 suffice for two names and spare values.
    def ev(e, m):
        if isinstance(e, str): return m[e]
        v = [ev(x, m) for x in e[1:]]
        if e[0] == "select": return v[0][v[1]]
        if e[0] == "store": r = list(v[0]); r[v[1]] = v[2]; return tuple(r)
        return v[0] == v[1]
    found = False
    for p in partitions(3):
        n = max(p) + 2
        for u, v in [(0, 0), (0, 1)]:
            for a in itertools.product(range(3), repeat=n):
                for b in itertools.product(range(3), repeat=n):
                    m = dict(i=p[0], j=p[1], k=p[2], u=u, v=v, a=a, b=b)
                    if all(bool_ev(f, lambda x: ev(x, m)) for f in fs):
                        found = True
                        break
                if found: break
            if found: break
        if found: break
    d = "(declare-sort I 0)(declare-sort E 0)" + "".join(f"(declare-const {v} I)" for v in "ijk") + "(declare-const u E)(declare-const v E)(declare-const a (Array I E))(declare-const b (Array I E))\n"
    # The small search is only complete for satisfiable verdicts.
    return script(d, fs), "sat" if found else None


# ---- datatypes ----
def gen_data():
    def L(d):
        k = R.random()
        if d == 0 or k < 0.4: return R.choice("lm")
        if k < 0.5: return "nil"
        return ("cons", E(d - 1), L(d - 1)) if k < 0.8 else ("tl", L(d - 1))
    def E(d): return R.choice("pq") if d == 0 or R.random() < 0.5 else ("hd", L(d - 1))
    def lit():
        k = R.random()
        return ("=", L(2), L(2)) if k < 0.5 else ("=", E(2), E(2)) if k < 0.75 else (R.choice(["is-nil", "is-cons"]), L(2))
    fs = [combo(lit, R.choice([0, 1])) for _ in range(R.randint(2, 5))]
    base = [()]
    for _ in range(3):
        base = [()] + [(h,) + t for h in (0, 1) for t in base]
    vals = list(dict.fromkeys(base))[:15]
    def ev(e, m):
        if e == "nil": return ()
        if isinstance(e, str): return m[e]
        v = [ev(x, m) for x in e[1:]]
        if e[0] == "cons": return (v[0],) + v[1]
        if e[0] == "hd": return v[0][0] if v[0] else m["hd0"]
        if e[0] == "tl": return v[0][1:] if v[0] else m["tl0"]
        if e[0] == "is-nil": return v[0] == ()
        if e[0] == "is-cons": return v[0] != ()
        return v[0] == v[1]
    sat = any(all(bool_ev(f, lambda x: ev(x, m)) for f in fs) for m in (dict(l=l, m=k, p=p, q=q, hd0=h, tl0=t) for l in vals for k in vals for p in (0, 1) for q in (0, 1) for h in (0, 1) for t in ((), (0,), (1, 0))))
    d = "(declare-datatype E ((e0) (e1)))(declare-datatypes ((L 0)) (((nil) (cons (hd E) (tl L)))))(declare-const l L)(declare-const m L)(declare-const p E)(declare-const q E)\n"
    return script(d, fs), "sat" if sat else None


# ---- quantifiers over an uninterpreted sort: finite models up to size 3 ----
def gen_quant():
    def tm(vs, d): return R.choice(vs + ["a", "b"]) if d == 0 or R.random() < 0.5 else ("f", tm(vs, d - 1))
    def lit(vs): return ("=", tm(vs, 1), tm(vs, 1)) if R.random() < 0.5 else ("r", tm(vs, 1), tm(vs, 1))
    def q():
        k = R.random()
        if k < 0.3: return ("forall", "((x U))", combo(lambda: lit(["x"]), 1))
        if k < 0.5: return ("forall", "((x U) (y U))", combo(lambda: lit(["x", "y"]), 1))
        if k < 0.65: return ("exists", "((x U))", combo(lambda: lit(["x"]), 1))
        if k < 0.8: return ("forall", "((x U))", ("exists", "((y U))", combo(lambda: lit(["x", "y"]), 1)))
        return combo(lambda: lit([]), 1)
    fs = [q() for _ in range(R.randint(2, 4))]
    sat = False
    def ev(e, m, n):
        if isinstance(e, str): return m[e]
        if e[0] in ("forall", "exists"):
            names = [s.split()[0] for s in e[1].strip("()").split(") (")]
            g = (ev(e[2], {**m, **dict(zip(names, t))}, n) for t in itertools.product(range(n), repeat=len(names)))
            return all(g) if e[0] == "forall" else any(g)
        if e[0] == "f": return m["F"][ev(e[1], m, n)]
        if e[0] == "r": return m["R"][(ev(e[1], m, n), ev(e[2], m, n))]
        if e[0] == "=": return ev(e[1], m, n) == ev(e[2], m, n)
        return bool_ev(e, lambda x: ev(x, m, n))
    for n in (1, 2):
        for f in itertools.product(range(n), repeat=n):
            for bits in itertools.product([False, True], repeat=n * n):
                r = {(i, j): bits[i * n + j] for i in range(n) for j in range(n)}
                for a in range(n):
                    for b in range(n):
                        if not sat and all(ev(x, dict(F=f, R=r, a=a, b=b), n) for x in fs):
                            sat = True
    d = "(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-fun f (U) U)(declare-fun r (U U) Bool)\n"
    return script(d, fs), "sat" if sat else None


# ---- strings over {a,b} ----
def gen_str(bounded=True):
    names = ["s", "t"]
    def S(d):
        k = R.random()
        if d == 0 or k < 0.35: return R.choice(names)
        if k < 0.55: return '"' + "".join(R.choice("ab") for _ in range(R.randint(0, 2))) + '"'
        if k < 0.8: return ("str.++", S(d - 1), S(d - 1))
        if k < 0.87: return ("str.at", S(d - 1), R.randint(-1, 3))
        if k < 0.94: return ("str.substr", S(d - 1), R.randint(0, 2), R.randint(0, 3))
        return ("str.replace", S(d - 1), S(d - 1), S(d - 1))
    def lit():
        k = R.random()
        if k < 0.35: return ("=", S(2), S(2))
        if k < 0.65: return (R.choice(["str.prefixof", "str.suffixof", "str.contains", "str.<", "str.<="]), S(1), S(1))
        if k < 0.85: return (R.choice(["<=", "="]), ("str.len", S(1)), R.randint(0, 4))
        return ("=", ("str.indexof", S(1), S(1), R.randint(0, 1)), R.randint(-1, 2))
    fs = [combo(lit, R.choice([0, 0, 1])) for _ in range(R.randint(1, 4))]
    def ev(e, m):
        if isinstance(e, int): return e
        if isinstance(e, str): return e[1:-1] if e.startswith('"') else m[e]
        v = [ev(x, m) for x in e[1:]]
        o = e[0]
        if o == "str.++": return v[0] + v[1]
        if o == "str.at": return v[0][v[1]] if 0 <= v[1] < len(v[0]) else ""
        if o == "str.substr": return v[0][v[1]:v[1] + v[2]] if 0 <= v[1] < len(v[0]) and v[2] > 0 else ""
        if o == "str.replace": return v[0].replace(v[1], v[2], 1) if v[1] else v[2] + v[0]
        if o == "str.prefixof": return v[1].startswith(v[0])
        if o == "str.suffixof": return v[1].endswith(v[0])
        if o == "str.contains": return v[1] in v[0]
        if o == "str.<": return v[0] < v[1]
        if o == "str.<=": return v[0] <= v[1]
        if o == "str.len": return len(v[0])
        if o == "str.indexof": return v[0].find(v[1], v[2]) if 0 <= v[2] <= len(v[0]) else -1
        return v[0] <= v[1] if o == "<=" else v[0] == v[1]
    words = ["".join(t) for n in range(4) for t in itertools.product("ab", repeat=n)]
    words1 = [w for w in words if len(w) <= 2]
    sat = any(all(bool_ev(f, lambda x: ev(x, dict(s=s, t=t))) for f in fs) for s in words for t in words)
    d = "(declare-const s String)(declare-const t String)\n"
    if bounded:
        d += "".join(f'(assert (str.in_re {v} (re.* (re.range "a" "b"))))(assert (<= (str.len {v}) 3))' for v in names) + "\n"
        return script(d, fs), "sat" if sat else "unsat"
    return script(d, fs), "sat" if sat else None


# ---- everything at once: integers, functions, arrays, bit-vectors, conversions and a record ----
def gen_mixed():
    dom = range(3)
    def I(d):
        k = R.random()
        if d == 0 or k < 0.25: return R.choice(["x", "y", R.randint(0, 2)])
        if k < 0.4: return ("f", I(d - 1))
        if k < 0.55: return ("select", A(d - 1), I(d - 1))
        if k < 0.65: return ("bv2nat", B(d - 1))
        if k < 0.75: return ("fst", P(d - 1))
        if k < 0.87: return ("+", I(d - 1), I(d - 1))
        return ("ite", (R.choice(["=", "<="]), I(d - 1), I(d - 1)), I(d - 1), I(d - 1))
    def B(d):
        k = R.random()
        if d == 0 or k < 0.4: return R.choice(["b", "#b01", "#b10"])
        if k < 0.6: return ("i2b", I(d - 1))
        if k < 0.8: return ("snd", P(d - 1))
        return (R.choice(["bvadd", "bvand", "bvmul"]), B(d - 1), B(d - 1))
    def A(d): return "a" if d == 0 or R.random() < 0.5 else ("store", A(d - 1), I(d - 1), I(d - 1))
    def P(d): return ("mkp", I(d - 1), B(d - 1)) if d > 0 and R.random() < 0.6 else "p"
    def lit():
        k = R.random()
        if k < 0.5: return (R.choice(["=", "<=", "distinct"]), I(2), I(2))
        if k < 0.7: return ("=", B(2), B(2))
        if k < 0.85: return ("=", P(2), P(2))
        return ("=", A(2), A(2))
    fs = [combo(lit, R.choice([0, 0, 1])) for _ in range(R.randint(2, 4))]
    def ev(e, m):
        if isinstance(e, int): return e
        if isinstance(e, str): return int(e[2:], 2) if e.startswith("#b") else m[e]
        o = e[0]
        if o == "ite": return ev(e[2], m) if ev(e[1], m) else ev(e[3], m)
        v = [ev(x, m) for x in e[1:]]
        if o == "f": return m["f"][v[0]] if v[0] in dom else m["big"].setdefault(("f", v[0]), None) or 0
        if o == "select": return dict(v[0]).get(v[1], 0)
        if o == "store":
            r = dict(v[0]); r[v[1]] = v[2]
            return tuple(sorted((k, x) for k, x in r.items() if k in dom or x))
        if o == "mkp": return (v[0], v[1])
        if o == "fst": return v[0][0]
        if o == "snd": return v[0][1]
        if o == "bv2nat": return v[0]
        if o == "i2b": return v[0] % 4
        if o == "+": return v[0] + v[1]
        if o == "bvadd": return (v[0] + v[1]) % 4
        if o == "bvand": return v[0] & v[1]
        if o == "bvmul": return v[0] * v[1] % 4
        return v[0] == v[1] if o == "=" else v[0] != v[1] if o == "distinct" else v[0] <= v[1]
    sat = False
    for _ in range(1500):  # sampled models only witness satisfiability
        m = dict(x=R.choice(dom), y=R.choice(dom), b=R.randrange(4), p=(R.choice(dom), R.randrange(4)), big={})
        m["f"] = {i: R.choice(dom) for i in dom}
        m["a"] = tuple((i, R.choice(dom)) for i in dom)
        if all(bool_ev(f, lambda a: ev(a, m)) for f in fs) and not m["big"]:
            sat = True
            break
    def text(e):
        if not isinstance(e, tuple): return e
        if e[0] == "i2b": return (("_", "int2bv", "2"), text(e[1]))
        return (e[0],) + tuple(text(x) for x in e[1:])
    d = "(declare-const x Int)(declare-const y Int)(declare-const b (_ BitVec 2))(declare-fun f (Int) Int)(declare-const a (Array Int Int))(declare-datatype Rec ((mkp (fst Int) (snd (_ BitVec 2)))))(declare-const p Rec)\n"
    return script(d, [text(f) for f in fs]), "sat" if sat else None


# ---- optimisation over bounded integers ----
def gen_opt():
    names = ["x", "y"]
    fs = [combo(lambda: ("<=", ("+", ("*", R.randint(-3, 3), "x"), ("*", R.randint(-3, 3), "y")), R.randint(-5, 5)), 1) for _ in range(3)]
    obj = ("+", ("*", R.randint(-3, 3), "x"), ("*", R.randint(-3, 3), "y"))
    softs = [(combo(lambda: (R.choice(["<=", "="]), R.choice(names), R.randint(-3, 3)), 1), R.randint(1, 4)) for _ in range(2)]
    best = None
    for x in range(-4, 5):
        for y in range(-4, 5):
            env = dict(x=x, y=y)
            if all(bool_ev(f, lambda a: int_ev(a, env)) for f in fs):
                v = (int_ev(obj, env), sum(w for s, w in softs if not bool_ev(s, lambda a: int_ev(a, env))))
                best = v if best is None or v < best else best
    d = "".join(f"(declare-const {v} Int)(assert (<= (- 4) {v} 4))" for v in names)
    s = d + "".join(f"(assert {sx(f)})" for f in fs) + f"(minimize {sx(obj)})" + "".join(f"(assert-soft {sx(f)} :weight {w} :id g)" for f, w in softs) + "(check-sat)(get-objectives)"
    return s, best


def run_opt(n):
    items = [gen_opt() for _ in range(n)]
    from harness import batch
    num = lambda t: -int(t[3:-1]) if t.startswith("(-") else int(t)
    ok = 0
    for (s, best), out in zip(items, batch([i[0] for i in items])):
        lines = out.split("\n")
        if best is None:
            if lines[0] != "unsat": fail("opt", s, "unsat", out)
            continue
        if lines[0] != "sat": fail("opt", s, best, out)
        got = (num(lines[2].strip()[1:-1].rsplit(") ", 1)[1]), num(lines[3].strip()[3:-1]))
        if got != best: fail("opt", s, best, got)
        ok += 1
    print(f"{'opt':18s} {n:6d} problems  optimal {ok}", flush=True)


THEORIES = {
    "bool": (gen_bool, 20000), "euf": (gen_euf, 20000), "lra": (gen_lra, 20000), "lia": (gen_lia, 20000),
    "lia-unbounded": (gen_lia_unbounded, 2000), "uflia": (gen_uflia, 20000), "nia": (lambda: gen_lia(True), 10000),
    "bv": (gen_bv, 20000), "array-bv": (gen_array, 20000), "array-uninterp": (gen_array_u, 10000), "datatypes": (gen_data, 20000),
    "mixed": (gen_mixed, 6000), "quantifiers": (gen_quant, 10000), "strings": (gen_str, 10000), "strings-unbounded": (lambda: gen_str(False), 4000),
}

if __name__ == "__main__":
    only = sys.argv[3:]
    total = 0
    for name, (g, n) in THEORIES.items():
        if only and name not in only:
            continue
        n = max(20, int(n * SCALE))
        compare(name, [g() for _ in range(n)])
        total += n
    if not only or "opt" in only:
        run_opt(max(20, int(3000 * SCALE)))
    print("total", total)

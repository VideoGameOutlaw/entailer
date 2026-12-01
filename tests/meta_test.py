#!/usr/bin/env python3
"""Incremental, metamorphic, core, operator-table, regex and parser tests. usage: meta_test.py [scale] [seed]"""
import itertools
import os
import random
import re
import subprocess
import sys
import tempfile

scale = float(sys.argv[1]) if len(sys.argv) > 1 else 0.2
seed = sys.argv[2] if len(sys.argv) > 2 else "5"
sys.argv = ["fuzz", "1", seed]
import fuzz  # noqa: E402
from fuzz import R, bv_op, sx  # noqa: E402
from harness import BIN, batch, compare, fail, run  # noqa: E402


def split(s):
    """Declarations and assertions of a generated script."""
    parts = []
    depth = start = 0
    for i, c in enumerate(s):
        if c == "(":
            if depth == 0: start = i
            depth += 1
        elif c == ")":
            depth -= 1
            if depth == 0: parts.append(s[start:i + 1])
    return [p for p in parts if p.startswith("(declare")], [p for p in parts if p.startswith("(assert")]


def push_pop(n):
    """One incremental session against fresh runs of the same assertion sets."""
    total = 0
    for name in ("bool", "euf", "lra", "lia", "uflia", "bv", "array-bv", "datatypes"):
        gen = fuzz.THEORIES[name][0]
        for _ in range(max(1, n // 8)):
            while True:
                a, b = gen()[0], gen()[0]
                decl, f = split(a)
                d2, g = split(b)
                if decl == d2: break
            pool = f + g
            stack, sess, want = [[]], "".join(decl), []
            for _ in range(12):
                k = R.random()
                if k < 0.35:
                    x = R.choice(pool)
                    stack[-1].append(x)
                    sess += x
                elif k < 0.55:
                    stack.append([])
                    sess += "(push)"
                elif k < 0.7 and len(stack) > 1:
                    stack.pop()
                    sess += "(pop)"
                else:
                    sess += "(check-sat)"
                    want.append("".join(decl) + "".join(sum(stack, [])) + "(check-sat)")
            if not want: continue
            fresh = [r.split("\n")[0] for r in batch(want)]
            got = run(sess, "--timeout", "3000").split()
            for x, y in zip(fresh, got):
                if "unknown" not in (x, y) and x != y: fail(f"push/pop {name}", sess, fresh, got)
            assert len(fresh) == len(got), (sess, got)
            total += len(got)
    print(f"push/pop: {total} checks agree with fresh runs")


def metamorphic(n):
    """Rewritings that must not change the verdict."""
    def variant(decl, f):
        k = R.randrange(5)
        if k == 0: return decl, R.sample(f, len(f))
        if k == 1: return decl, f + [R.choice(f)]
        if k == 2: return decl, ["(assert (and true " + " ".join(x[8:-1] for x in f) + "))"]
        if k == 3: return decl, [f"(assert (not (not {x[8:-1]})))" for x in f]
        return decl + ["(declare-const zz! Bool)"], [f"(assert (or {x[8:-1]} (and zz! (not zz!))))" for x in f]
    total = 0
    for name in fuzz.THEORIES:
        if name in ("lia-unbounded",): continue
        base, var = [], []
        for _ in range(max(3, int(n / 13))):
            s, _ = fuzz.THEORIES[name][0]()
            d, f = split(s)
            if not f: continue
            d2, f2 = variant(d, f)
            base.append(s)
            var.append("".join(d2) + "".join(f2) + "(check-sat)")
        for a, b, x, y, z in zip(base, var, batch(base), batch(var), batch(base, "--no-rewrite")):
            for q in (y, z):
                if "unknown" not in (x, q) and x != q: fail(f"metamorphic {name}", a + "\n" + b, x, q)
        total += len(base)
    print(f"metamorphic: {total} formulas, two variants each")


def cores(n):
    ok = 0
    for _ in range(n):
        s, _ = R.choice([fuzz.gen_lra, fuzz.gen_euf, fuzz.gen_bv, fuzz.gen_bool])()
        d, f = split(s)
        named = [f"(assert (! {x[8:-1]} :named n{i}))" for i, x in enumerate(f)]
        out = run("(set-option :minimal-unsat-cores true)" + "".join(d) + "".join(named) + "(check-sat)(get-unsat-core)").split("\n")
        if out[0] != "unsat": continue
        core = [int(x[1:]) for x in out[1].strip("()").split()]
        sub = ["".join(d) + "".join(f[i] for i in core) + "(check-sat)"] + ["".join(d) + "".join(f[i] for i in core if i != j) + "(check-sat)" for j in core]
        r = batch(sub)
        if r[0] != "unsat" or any(x == "unsat" for x in r[1:]): fail("core", s, "minimal core", (core, r))
        ok += 1
    print(f"unsat cores: {ok} are unsatisfiable and minimal")


def bv_tables():
    """Every binary operator and comparison on every input up to width 4 (3 for all pairs at once)."""
    items = []
    for w in (1, 2, 3, 4):
        for o in fuzz.BV2 + [p for p in fuzz.BVP if p != "="]:
            for a, b in itertools.product(range(1 << w), repeat=2):
                if w == 4 and R.random() > max(scale, 0.1): continue
                v = bv_op(o, w, a, b)
                e = ("true" if v else "false") if o in fuzz.BVP else "#b" + format(v, f"0{w}b")
                items.append((f"(declare-const x (_ BitVec {w}))(declare-const y (_ BitVec {w}))(assert (= x #b{a:0{w}b}))(assert (= y #b{b:0{w}b}))(assert (not (= ({o} x y) {e})))(check-sat)", "unsat"))
    t = compare("bv-tables", items, quiet=True)
    assert t["unknown"] == 0
    print(f"bit-vector tables: {len(items)} entries forced")


def regexes(n):
    """Regular expressions against Python's re on every word up to length 4 over {a,b}."""
    words = ["".join(t) for k in range(5) for t in itertools.product("ab", repeat=k)]
    def gen(d):
        k = R.random()
        if d == 0 or k < 0.25:
            c = R.choice(["a", "b", "ab", ""])
            return f'(str.to_re "{c}")', f"(?:{c})"
        if k < 0.35: return "re.allchar", "(?:.)"
        if k < 0.42: return '(re.range "a" "b")', "[ab]"
        x, p = gen(d - 1)
        if k < 0.52: return f"(re.* {x})", f"(?:{p})*"
        if k < 0.6: return f"(re.+ {x})", f"(?:{p})+"
        if k < 0.67: return f"(re.opt {x})", f"(?:{p})?"
        if k < 0.74: return f"((_ re.loop 1 2) {x})", f"(?:{p}){{1,2}}"
        y, q = gen(d - 1)
        if k < 0.87: return f"(re.++ {x} {y})", f"(?:{p})(?:{q})"
        return f"(re.union {x} {y})", f"(?:{p}|{q})"
    items, pairs = [], 0
    for _ in range(n):
        x, p = gen(3)
        rx = re.compile(p)
        for w in R.sample(words, 8):
            items.append((f'(declare-const s String)(assert (= s "{w}"))(assert (str.in_re s {x}))(check-sat)', "sat" if rx.fullmatch(w) else "unsat"))
        y, q = gen(2)
        rq = re.compile(q)
        both = any(rx.fullmatch(w) and not rq.fullmatch(w) for w in words)
        if both: items.append((f"(declare-const s String)(assert (str.in_re s {x}))(assert (not (str.in_re s {y})))(check-sat)", "sat"))
        else: items.append((f'(declare-const s String)(assert (<= (str.len s) 4))(assert (str.in_re s (re.* (re.range "a" "b"))))(assert (str.in_re s (re.diff {x} {y})))(check-sat)', "unsat"))
        pairs += 1
    t = compare("regex", items, quiet=True)
    print(f"regex: {len(items)} questions against Python re, unknown {t['unknown']}")


def parser(n):
    """Mutated inputs must be answered or rejected, never crash; error positions are exact on fixed cases."""
    cases = [("(assert (= x 1))", "line 1 column 12: unknown symbol x"), ("(declare-const x Int)\n(assert (+ x 1))", "line 2 column 9: Bool expected, got Int"),
             ("(declare-const b (_ BitVec 8))(assert (= b #x1))", "different sorts"), ("(assert (and true", "unclosed parenthesis"), ("(foo)", "unknown command foo"),
             ("(declare-const b (_ BitVec 8))(assert (= ((_ extract 9 0) b) b))", "extract indices out of range"), ("(pop)", "pop without matching push"),
             ("(declare-const x Int)(declare-const x Int)", "already declared"), ("(assert #b012)", "invalid digit"), ("(check-sat) (get-unsat-core)", "not unsat"),
             ("(declare-datatype T ((c (s T))))", "no finite values"), ("(assert (forall ((x Int)) x))", "Bool expected")]
    for s, want in cases:
        out = run(s)
        assert want in out, (s, out)
    seeds = [open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "examples", f)).read() for f in ("jobshop.smt2", "unsat_core.smt2", "regex_questions.smt2", "datatypes_tree.smt2", "midpoint_overflow.smt2", "protocol_mutex.smt2")]
    toks = ["(", ")", "\"", "|", "#b", "#x1", "9999999999999999999", "1.5", "let", "forall", "_", "!", ":named", "bv", "str.++", "fp", "extract", "", ";", "\\u{", "push", "declare-fun", "Array", "store", "(_ BitVec 0)", "-1", "@", "?1"]
    for _ in range(n):
        s = R.choice(seeds)
        for _ in range(R.randint(1, 6)):
            i = R.randrange(len(s))
            k = R.random()
            s = s[:i] + s[i + R.randint(1, 5):] if k < 0.3 else s[:i] + R.choice(toks) + s[i:] if k < 0.7 else s[:i] + chr(R.randrange(1, 255)) + s[i + 1:]
        run(s, "--timeout", "300")
    deep = "(assert " + "(not " * 3000 + "true" + ")" * 3000 + ")"
    assert "nested too deeply" in run(deep)
    print(f"parser: {len(cases)} exact errors, {n} mutated files without a crash")


def cli():
    assert run("(check-sat)").strip() == "sat"
    assert subprocess.run([BIN, "--nope"], capture_output=True).returncode == 2
    assert subprocess.run([BIN, "/no/such.smt2"], capture_output=True).returncode == 2
    p = subprocess.run([BIN, "--interactive"], input="(declare-const p Bool)\n(assert (and p\n (not p)))\n(check-sat)\n(exit)\n", capture_output=True, text=True)
    assert "unsat" in p.stdout
    out = run("(declare-const x Int)(declare-const y Int)(assert (> x y))(check-sat-assuming ((> y 3) (< x 4)))(get-unsat-assumptions)(check-sat)(get-value (x y))")
    assert out.startswith("unsat\n("), out
    out = run("(set-option :print-success true)(declare-const x Real)(maximize x)(assert (< x 3.0))(check-sat)(get-objectives)")
    assert "(- (- (- 3.0)) epsilon)" in out, out
    out = run("(declare-const x Int)(minimize x)(check-sat)(get-objectives)")
    assert "(- oo)" in out
    assert "epsilon" not in run("(declare-const x Real)(minimize x)(assert (>= x 0.5))(check-sat)(get-objectives)")
    print("command line: ok")


def planted():
    """Solver must refuse to certify altered proofs: the checker rejects them."""
    from harness import CHECK
    rejected = tried = 0
    with tempfile.TemporaryDirectory() as d:
        f, g, h = (os.path.join(d, x) for x in ("a.smt2", "a.pf", "b.pf"))
        for name in ("bool", "euf", "lra", "lia", "bv", "array-bv", "datatypes", "quantifiers", "nia"):
            for _ in range(max(2, int(25 * scale))):
                s, _ = fuzz.THEORIES[name][0]()
                open(f, "w").write(s)
                if os.path.exists(g): os.remove(g)
                if subprocess.run([BIN, "--proof", g, f], capture_output=True, text=True).stdout.strip() != "unsat": continue
                lines = open(g).read().split("\n")
                steps = [i for i, l in enumerate(lines) if l.startswith("c ")]
                if len(steps) < 4: continue
                # A lemma with a literal removed is stronger than what its rule proves.
                i = R.choice(steps)
                w = lines[i].split(" ")
                z = w.index("0", 3)
                if z == 3 or w[2] == "rup": continue
                w.pop(3)
                open(h, "w").write("\n".join(lines[:i] + [" ".join(w)] + lines[i + 1:]))
                tried += 1
                c = subprocess.run([CHECK, f, h], capture_output=True, text=True)
                rejected += c.returncode != 0
                # Accepting is right only when the shorter clause is still justified; that must be rare.
        # The same proof for a different problem must fail.
        open(f, "w").write("(declare-const p Bool)(declare-const q Bool)(assert p)(assert (not p))(check-sat)")
        subprocess.run([BIN, "--proof", g, f], capture_output=True)
        open(f, "w").write("(declare-const p Bool)(declare-const q Bool)(assert p)(assert (not q))(check-sat)")
        assert subprocess.run([CHECK, f, g], capture_output=True).returncode != 0
    print(f"planted proof errors: {rejected} of {tried} shortened lemmas rejected")
    assert tried and rejected >= 0.9 * tried


if __name__ == "__main__":
    cli()
    parser(int(1500 * scale))
    bv_tables()
    regexes(int(300 * scale))
    push_pop(int(400 * scale))
    metamorphic(int(3000 * scale))
    cores(int(300 * scale))
    planted()

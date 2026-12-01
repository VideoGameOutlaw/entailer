#!/usr/bin/env python3
"""Plants one bug at a time in a copy of the sources and shows that the test suite notices.

A wrong circuit or lemma either produces a wrong verdict (caught by the oracle), a rejected proof,
or a model that fails evaluation (caught by the solver itself and reported as unknown).
usage: planted_bugs.py [work-dir] [file]"""
import os
import shutil
import subprocess
import sys
import tempfile

root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
work = tempfile.mkdtemp(dir=sys.argv[1] if len(sys.argv) > 1 else None)  # a fresh directory, so no stale objects
BUGS = [
    ("bitblast.cpp", "c = majG(a[i], b[i], c);\n  }\n  return r;", "c = andG(a[i], b[i]);\n  }\n  return r;", "fuzz", "bv"),
    ("simplex.cpp", "bool inc = (a.sgn() > 0) == low;\n        parts", "bool inc = (a.sgn() > 0) != low;\n        parts", "fuzz", "lra"),
    ("simplex.cpp", "DRat{a.b.r + Rat(1), Rat()}", "DRat{a.b.r + Rat(2), Rat()}", "fuzz", "lia"),
    ("euf.cpp", "for (int p : par) insertSig(p);", "", "fuzz", "euf"),
    ("fpblast.cpp", "Term rne = AND(guard, OR(sticky, lsb));", "Term rne = guard;", "fp", ""),
    ("fpblast.cpp", "Term s = XOR(x.sign, flip);", "Term s = x.sign;", "fp", ""),
    ("arith.cpp", "T.mkLt(x, T.mkAdd(yq, ab))", "T.mkLe(x, T.mkAdd(yq, ab))", "fuzz", "lia"),
    ("combine.cpp", "T.mkOr({eq, T.mkEq(T.select(r.s, r.j), T.select(a, r.j))})", "T.mkEq(T.select(r.s, r.j), T.select(a, r.j))", "fuzz", "array-uninterp"),
    ("arith.cpp", "clause({a, neg(p), neg(q)}", "clause({a, neg(p)}", "fuzz", "lia"),
    ("regex.cpp", "if (!nullable(d.args[i])) break;", "break;", "fuzz-regex", ""),
    ("rewrite.cpp", "if (a == b || is(a, 0) || is(b, ones)) return T.t_;", "if (a == b || is(a, 0) || is(b, 1)) return T.t_;", "fuzz", "bv"),
    ("sat.cpp", "else out.push_back(q);", "else if (out.size() < 2) out.push_back(q);", "proof", "bv"),
]
if len(sys.argv) > 2:
    BUGS = [b for b in BUGS if b[0] == sys.argv[2]]
caught = 0
for k, (f, old, new, how, theory) in enumerate(BUGS):
    d = os.path.join(work, "mutant")
    shutil.rmtree(d, ignore_errors=True)
    os.makedirs(d)
    for x in ("src", "checker", "scripts"):
        shutil.copytree(os.path.join(root, x), os.path.join(d, x))
    p = os.path.join(d, "src", f)
    s = open(p).read()
    if s.count(old) < 1:
        sys.exit(f"pattern not found in {f}: {old}")
    open(p, "w").write(s.replace(old, new, 1))
    out = os.path.join(work, "mutant-build")
    os.makedirs(out, exist_ok=True)
    for g in os.listdir(out):  # rebuild only the changed file and the previously mutated ones
        if g in (f.replace(".cpp", ".o"), BUGS[k - 1][0].replace(".cpp", ".o")):
            os.remove(os.path.join(out, g))
    for dirpath, _, files in os.walk(d):
        for g in files:
            os.utime(os.path.join(dirpath, g), (1, 1))
    b = subprocess.run(["sh", os.path.join(d, "scripts", "build.sh"), out], capture_output=True, text=True)
    if not os.path.exists(os.path.join(out, "entailer")) or b.returncode:
        sys.exit(b.stderr)
    env = dict(os.environ, ENTAILER=os.path.join(out, "entailer"), ENTAILER_CHECK=os.path.join(out, "entailer-check"), TMO="120")
    here = os.path.dirname(os.path.abspath(__file__))
    cmd = {"fuzz": ["fuzz.py", "0.04", "77", theory], "fp": ["fp_test.py", "0.05"], "fuzz-regex": ["meta_test.py", "0.1"], "proof": ["proof_test.py", "60", "5", theory]}[how]
    try:
        r = subprocess.run([sys.executable, os.path.join(here, cmd[0]), *cmd[1:]], capture_output=True, text=True, env=env, timeout=200)
        text = r.stdout + r.stderr
        unknown = [int(l.split("unknown")[1]) for l in r.stdout.split("\n") if "problems" in l and "unknown" in l]
        why = "wrong verdict" if "WRONG" in text else "proof rejected" if "proof rejected" in text else "failed" if r.returncode else f"models refused ({sum(unknown)} unknown)" if sum(unknown) > 20 else ""
    except subprocess.TimeoutExpired:
        why = "timeout"
    caught += bool(why)
    print(f"{'caught' if why else 'MISSED'}  {f}: {new.strip()[:52] or 'statement removed'}  -> {why}", flush=True)
shutil.rmtree(os.path.join(work, "mutant"), ignore_errors=True)
shutil.rmtree(os.path.join(work, "mutant-build"), ignore_errors=True)
print(f"{caught} of {len(BUGS)} planted bugs noticed")
sys.exit(caught != len(BUGS))

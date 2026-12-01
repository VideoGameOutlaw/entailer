#!/usr/bin/env python3
"""Random Horn clauses over four-element domains against exact reachability, in both directions.

usage: horn_test.py [count] [seed]"""
import itertools
import random
import subprocess
import sys
import tempfile

from harness import BIN

SIZE = 4


def problem(r):
    bv = r.random() < 0.5
    sort = "(_ BitVec 2)" if bv else "Int"
    num = (lambda k: f"(_ bv{k} 2)") if bv else str
    arity = [r.choice([0, 1, 1, 2, 2]) for _ in range(r.choice([1, 1, 2, 3]))]
    text = "(reset)(set-logic HORN)" + "".join(f"(declare-fun p{i} ({' '.join([sort] * a)}) Bool)" for i, a in enumerate(arity))
    clauses = []
    for _ in range(r.randint(2, 6)):
        names = [f"x{j}" for j in range(r.randint(0, 3))]

        def term():
            if names and r.random() < 0.8:
                v = r.choice(names)
                if r.random() < 0.6:
                    return v, lambda e: e[v]
                k = r.randrange(1, SIZE)
                return (f"(bvadd {v} {num(k)})" if bv else f"(mod (+ {v} {k}) {SIZE})"), lambda e: (e[v] + k) % SIZE
            k = r.randrange(SIZE)
            return num(k), lambda e: k

        def app(p):
            return p, [term() for _ in range(arity[p])]

        def show(a):
            return f"(p{a[0]} {' '.join(t[0] for t in a[1])})" if a[1] else f"p{a[0]}"

        body = [app(r.randrange(len(arity))) for _ in range(r.choice([0, 0, 1, 1, 1, 2]))]
        goal = r.randrange(-1, len(arity))
        head = app(max(goal, 0)) if goal >= 0 or not body else None
        tests = []
        for _ in range(r.choice([0, 1, 1, 2])):
            a, b, op = term(), term(), r.choice(["=", "distinct", "bvult" if bv else "<"])
            holds = {"=": lambda u, v: u == v, "distinct": lambda u, v: u != v}.get(op, lambda u, v: u < v)
            tests.append((f"({op} {a[0]} {b[0]})", lambda e, a=a, b=b, holds=holds: holds(a[1](e), b[1](e))))
        parts = [show(a) for a in body] + [t[0] for t in tests] + ([] if bv else [f"(<= 0 {v} {SIZE - 1})" for v in names])
        f = show(head) if head else "false"
        if parts:
            f = f"(=> (and {' '.join(parts)}) {f})"
        if names:
            f = f"(forall ({' '.join(f'({v} {sort})' for v in names)}) {f})"
        text += f"\n(assert {f})"
        clauses.append((names, body, tests, head))
    facts, refuted, grew = set(), False, True
    while grew:
        grew = False
        for names, body, tests, head in clauses:
            for vals in itertools.product(range(SIZE), repeat=len(names)):
                e = dict(zip(names, vals))
                fact = lambda a: (a[0], tuple(t[1](e) for t in a[1]))
                if not all(t[1](e) for t in tests) or not all(fact(a) in facts for a in body):
                    continue
                if head is None:
                    refuted = True
                elif fact(head) not in facts:
                    facts.add(fact(head))
                    grew = True
    return text + "\n(check-sat)\n", "unsat" if refuted else "sat"


count, seed = int(sys.argv[1]) if len(sys.argv) > 1 else 300, int(sys.argv[2]) if len(sys.argv) > 2 else 1
rng = random.Random(seed)
tally, wrong = {"sat": 0, "unsat": 0, "unknown": 0}, 0
for start in range(0, count, 100):
    probs = [problem(rng) for _ in range(min(100, count - start))]
    with tempfile.NamedTemporaryFile("w", suffix=".smt2") as f:
        f.write("".join(p[0] for p in probs))
        f.flush()
        out = subprocess.run([BIN, "--timeout", "4000", f.name], capture_output=True, text=True).stdout.split("\n")
    got = [l for l in out if l in tally]
    assert len(got) == len(probs), [l for l in out if "error" in l][:3]
    for (text, want), g in zip(probs, got):
        tally[g] += 1
        if g not in (want, "unknown"):
            wrong += 1
            print("WRONG", g, "expected", want, text)
print(f"horn: {count} problems, {tally['sat']} sat, {tally['unsat']} unsat, {tally['unknown']} unknown, {wrong} wrong")
sys.exit(1 if wrong or tally["unknown"] > count / 4 else 0)

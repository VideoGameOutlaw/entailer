#!/usr/bin/env python3
"""Solves random problems with proofs on and validates every refutation. usage: proof_test.py [count per theory] [seed]"""
import sys

n = int(sys.argv[1]) if len(sys.argv) > 1 else 40
only = sys.argv[3:]
sys.argv = ["fuzz", "1", sys.argv[2] if len(sys.argv) > 2 else "11"]
import fuzz  # noqa: E402
from harness import fail, proofs  # noqa: E402

total = 0
for name, (gen, _) in fuzz.THEORIES.items():
    if only and name not in only:
        continue
    items = [gen() for _ in range(n)]
    verdicts, checked = proofs([s for s, _ in items])
    for (s, e), v in zip(items, verdicts):
        if v not in ("sat", "unsat", "unknown"):
            print("UNEXPECTED", v, s)
            sys.exit(1)
        if e is not None and v != "unknown" and v != e:
            fail(name, s, e, v)
    print(f"{name:18s} {n:5d} problems  proofs verified {checked:5d}  unknown {verdicts.count('unknown')}", flush=True)
    total += checked
print("proofs verified", total)

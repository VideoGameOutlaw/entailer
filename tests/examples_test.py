#!/usr/bin/env python3
"""Runs every example and regression file and compares verdicts with the '; expect' comments; checks proofs of refutations."""
import glob
import os
import re
import subprocess
import sys
import tempfile
import time

from harness import BIN, CHECK, ROOT

bad = 0
for f in sorted(glob.glob(os.path.join(ROOT, "examples", "*.smt2")) + glob.glob(os.path.join(ROOT, "tests", "regressions", "*.smt2"))):
    want = re.findall(r"; expect (\w+)", open(f).read())
    t = time.time()
    r = subprocess.run([BIN, "--timeout", "60000", f], capture_output=True, text=True, timeout=300)
    dt = time.time() - t
    got = [l for l in r.stdout.split("\n") if l in ("sat", "unsat", "unknown")]
    note = ""
    if "HORN" not in open(f).read() and "(minimize" not in open(f).read() and "assert-soft" not in open(f).read() and "unsat" in want:
        with tempfile.TemporaryDirectory() as d:
            p = os.path.join(d, "p")
            subprocess.run([BIN, "--timeout", "60000", "--proof", p, f], capture_output=True, text=True, timeout=300)
            c = subprocess.run([CHECK, f, p], capture_output=True, text=True, timeout=300)
            note = f"proofs {c.stdout.count('verified')}/{want.count('unsat')}"
            if c.returncode or c.stdout.count("verified") != want.count("unsat"):
                note += " REJECTED " + c.stdout
                bad += 1
    ok = got == want and r.returncode == 0
    bad += not ok
    print(f"{'ok  ' if ok else 'FAIL'} {os.path.basename(f):26s} {dt:6.2f}s {' '.join(got)} {note}")
    if not ok:
        print("   expected", want, r.stdout[-600:], r.stderr[-300:])
sys.exit(1 if bad else 0)

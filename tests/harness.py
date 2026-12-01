"""Shared helpers: running the solver on batches and evaluating small formulas in Python."""
import os
import subprocess
import sys
import tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
BIN = os.environ.get("ENTAILER", os.path.join(ROOT, "build", "entailer"))
CHECK = os.environ.get("ENTAILER_CHECK", os.path.join(os.path.dirname(BIN), "entailer-check"))


def run(text, *args, timeout=float(os.environ.get("TMO", "280"))):
    p = subprocess.run([BIN, *args], input=text, capture_output=True, text=True, errors="replace", timeout=timeout)
    if p.returncode < 0 or "Sanitizer" in p.stderr or "runtime error" in p.stderr:
        raise RuntimeError(f"solver crashed ({p.returncode}): {p.stderr[-2000:]}\n--- input\n{text[:4000]}")
    return p.stdout


def batch(problems, *args, size=200):
    """Verdicts for a list of scripts (each ends with check-sat)."""
    out = []
    for i in range(0, len(problems), size):
        part = problems[i:i + size]
        text = "".join(f'{p}\n(echo "#end")\n(reset)\n' for p in part)
        res = run(text, "--timeout", "2000", *args).split("#end\n")
        assert len(res) == len(part) + 1, "output does not match input:\n" + text[-2000:]
        out += [r.strip() for r in res[:-1]]
    return out


def proofs(problems):
    """Solves with proofs and validates every refutation. Returns (verdicts, checked)."""
    verdicts, checked = [], 0
    with tempfile.TemporaryDirectory() as d:
        for i in range(0, len(problems), 100):
            part = problems[i:i + 100]
            for j, p in enumerate(part):
                f, g = os.path.join(d, "p.smt2"), os.path.join(d, "p.proof")
                with open(f, "w") as h:
                    h.write(p)
                if os.path.exists(g):
                    os.remove(g)
                r = subprocess.run([BIN, "--proof", g, f], capture_output=True, text=True, timeout=120)
                v = r.stdout.strip().split("\n")[0]
                verdicts.append(v)
                if v == "unsat":
                    c = subprocess.run([CHECK, f, g], capture_output=True, text=True, timeout=120)
                    if c.returncode != 0 or "verified" not in c.stdout:
                        raise AssertionError(f"proof rejected: {c.stdout}{c.stderr}\n{p}")
                    checked += 1
    return verdicts, checked


def sx(e):
    """Nested tuples to SMT-LIB text."""
    if isinstance(e, tuple):
        return "(" + " ".join(sx(x) for x in e) + ")"
    if isinstance(e, bool):
        return "true" if e else "false"
    if isinstance(e, int):
        return str(e) if e >= 0 else f"(- {-e})"
    return e


def fail(theory, script, expected, got):
    print(f"WRONG [{theory}] expected {expected}, got {got}\n{script}")
    sys.exit(1)


def compare(theory, items, *args, quiet=False, exact=True):
    """items: (script, 'sat'|'unsat'|None). Counts agreement; a wrong answer stops the run."""
    res = batch([s for s, _ in items], *args)
    tally = {"sat": 0, "unsat": 0, "unknown": 0}
    for (s, exp), got in zip(items, res):
        g = got.split("\n")[0]
        if g not in tally:
            print(f"UNEXPECTED OUTPUT [{theory}]: {got}\n{s}")
            sys.exit(1)
        tally[g] += 1
        if g != "unknown" and exp is not None and g != exp:
            fail(theory, s, exp, g)
    if not quiet:
        print(f"{theory:18s} {len(items):6d} problems  sat {tally['sat']:6d}  unsat {tally['unsat']:6d}  unknown {tally['unknown']:5d}", flush=True)
    return tally

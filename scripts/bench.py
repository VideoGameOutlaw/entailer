#!/usr/bin/env python3
"""Small scaling benchmarks; prints wall time of the solver process for each instance (30 s limit)."""
import os
import subprocess
import sys
import time

root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
BIN = os.environ.get("ENTAILER", os.path.join(root, "build", "entailer"))


def php(n):
    s = "".join(f"(declare-const p{i}_{j} Bool)" for i in range(n + 1) for j in range(n))
    s += "".join("(assert (or " + " ".join(f"p{i}_{j}" for j in range(n)) + "))" for i in range(n + 1))
    return s + "".join(f"(assert (or (not p{a}_{j}) (not p{b}_{j})))" for j in range(n) for a in range(n + 1) for b in range(a))


def euf_diamond(n):
    s = "(declare-sort U 0)" + "".join(f"(declare-const {c}{i} U)" for i in range(n + 1) for c in "xyz")
    s += "".join(f"(assert (or (and (= x{i} y{i}) (= y{i} x{i + 1})) (and (= x{i} z{i}) (= z{i} x{i + 1}))))" for i in range(n))
    return s + f"(assert (not (= x0 x{n})))"


def jobs(n, bound):
    s = "(declare-const e Int)" + "".join(f"(declare-const t{i} Int)(assert (<= 0 t{i}))(assert (<= (+ t{i} {2 + i % 3}) e))" for i in range(n))
    s += "".join(f"(assert (or (<= (+ t{i} {2 + i % 3}) t{j}) (<= (+ t{j} {2 + j % 3}) t{i})))" for i in range(n) for j in range(i))
    return s + f"(assert (<= e {bound}))"


def mulcomm(w): return f"(declare-const a (_ BitVec {w}))(declare-const b (_ BitVec {w}))(declare-const c (_ BitVec {w}))(assert (not (= (bvmul a (bvadd b c)) (bvadd (bvmul a b) (bvmul a c)))))"
def factor(n, w): return f"(declare-const a (_ BitVec {w}))(declare-const b (_ BitVec {w}))(assert (= (bvmul (concat #b{'0' * w} a) (concat #b{'0' * w} b)) (_ bv{n} {2 * w})))(assert (bvult (_ bv1 {w}) a))(assert (bvule a b))"
def fpcomm(e, s): return f"(declare-const a (_ FloatingPoint {e} {s}))(declare-const b (_ FloatingPoint {e} {s}))(assert (not (= (fp.add RNE a b) (fp.add RNE b a))))"
def swaps(n):
    s = "(declare-const a (Array Int Int))" + "".join(f"(declare-const i{k} Int)(declare-const j{k} Int)" for k in range(n))
    cur = "a"
    for k in range(n): cur = f"(store (store {cur} i{k} (select {cur} j{k})) j{k} (select {cur} i{k}))"
    back = cur
    for k in reversed(range(n)): back = f"(let ((m{k} {back})) (store (store m{k} i{k} (select m{k} j{k})) j{k} (select m{k} i{k})))"
    return s + f"(assert (not (= a {back})))"
def knapsack(n, t): return "".join(f"(declare-const x{i} Int)(assert (<= 0 x{i} 1))" for i in range(n)) + "(assert (= (+ " + " ".join(f"(* {37 + 11 * i * i % 97} x{i})" for i in range(n)) + f") {t}))"


CASES = [("pigeonhole 6", php(6)), ("pigeonhole 7", php(7)), ("pigeonhole 8", php(8)), ("euf diamond 8", euf_diamond(8)), ("euf diamond 11", euf_diamond(11)), ("euf diamond 20", euf_diamond(20)),
         ("one machine, 7 jobs, tight", jobs(7, 20)), ("one machine, 6 jobs, one unit short", jobs(6, 17)), ("one machine, 7 jobs, one unit short", jobs(7, 19)),
         ("bv distributivity 5", mulcomm(5)), ("bv distributivity 6", mulcomm(6)), ("bv distributivity 8", mulcomm(8)), ("factor 24-bit semiprime", factor(4093 * 4091, 12)), ("prime 16-bit is prime", factor(65521, 12)),
         ("fp add commutes (3,4)", fpcomm(3, 4)), ("fp add commutes (4,6)", fpcomm(4, 6)), ("fp add commutes half", fpcomm(5, 11)),
         ("array swap and back 1", swaps(1)), ("array swap and back 2", swaps(2)), ("array swap and back 3", swaps(3)), ("subset sum 18", knapsack(18, 400)), ("sudoku", open(os.path.join(root, "examples", "sudoku.smt2")).read().replace("(get-value", ";"))]
only = sys.argv[1:]
for name, text in CASES:
    if only and not any(o in name for o in only): continue
    t = time.time()
    try:
        r = subprocess.run([BIN, "--timeout", "30000"], input=text + ("" if "check-sat" in text else "(check-sat)"), capture_output=True, text=True, timeout=100).stdout.strip().split("\n")[0]
    except subprocess.TimeoutExpired:
        r = "timeout"
    print(f"| {name} | {r} | {time.time() - t:.2f} s |", flush=True)

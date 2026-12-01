#!/usr/bin/env python3
"""Floating point: every result is computed by an independent oracle and must be forced by the solver.

For each case the script asserts (not (= (op args) expected)); anything but unsat is a failure unless the
solver reports unknown. The arguments are bound through constants so that the circuits are exercised, not
constant folding. usage: fp_test.py [scale] [seed]"""
import math
import random
import struct
import sys
from fractions import Fraction as F

from harness import batch, fail

SCALE = float(sys.argv[1]) if len(sys.argv) > 1 else 0.1
R = random.Random(int(sys.argv[2]) if len(sys.argv) > 2 else 7)
RMS = ["RNE", "RNA", "RTP", "RTN", "RTZ"]
NAN = "nan"


def dec(b, eb, sb):
    """('z'|'i', sign) or (Fraction) or NAN."""
    s, e, m = b >> (eb + sb - 1), b >> (sb - 1) & ((1 << eb) - 1), b & ((1 << (sb - 1)) - 1)
    if e == (1 << eb) - 1:
        return NAN if m else ("i", s)
    if e == 0 and m == 0:
        return ("z", s)
    bias = (1 << (eb - 1)) - 1
    v = F(m if e == 0 else m + (1 << (sb - 1))) * F(2) ** ((e or 1) - bias - sb + 1)
    return -v if s else v


def enc_nan(eb, sb):
    return (((1 << eb) - 1) << (sb - 1)) | 1 << (sb - 2)


def enc(x, eb, sb):
    if x == NAN:
        return enc_nan(eb, sb)
    if isinstance(x, tuple):
        return x[1] << (eb + sb - 1) | ((((1 << eb) - 1) << (sb - 1)) if x[0] == "i" else 0)
    raise ValueError


def up(rm, neg, odd, cmp_half, exact):
    if exact: return False
    return {"RNE": cmp_half > 0 or (cmp_half == 0 and odd), "RNA": cmp_half >= 0, "RTP": not neg, "RTN": neg, "RTZ": False}[rm]


def rnd(v, rm, eb, sb, zneg=False):
    if v == 0:
        return int(zneg) << (eb + sb - 1)
    neg, a = v < 0, abs(v)
    bias = (1 << (eb - 1)) - 1
    e = 0
    e = a.numerator.bit_length() - a.denominator.bit_length()
    if F(2) ** e > a: e -= 1
    e = max(e, 1 - bias)
    u = a / F(2) ** (e - sb + 1)
    q, f = u.numerator // u.denominator, u - u.numerator // u.denominator
    if up(rm, neg, q & 1, (f > F(1, 2)) - (f < F(1, 2)), f == 0): q += 1
    if q == 1 << sb: q >>= 1; e += 1
    sg = int(neg) << (eb + sb - 1)
    if e > bias:
        inf = ((1 << eb) - 1) << (sb - 1)
        return sg | (inf if rm in ("RNE", "RNA") or (rm == "RTP" and not neg) or (rm == "RTN" and neg) else inf - 1)
    return sg | (q if q < 1 << (sb - 1) else (e + bias) << (sb - 1) | (q - (1 << (sb - 1))))


def rint(v, rm):
    neg, a = v < 0, abs(v)
    q, f = a.numerator // a.denominator, a - a.numerator // a.denominator
    if up(rm, neg, q & 1, (f > F(1, 2)) - (f < F(1, 2)), f == 0): q += 1
    return -q if neg else q


def oracle(op, rm, args, eb, sb):
    v = [dec(a, eb, sb) for a in args]
    sg = [a >> (eb + sb - 1) for a in args]
    E = lambda x: enc(x, eb, sb)
    num = lambda x: 0 if isinstance(x, tuple) else x
    Z = lambda x: isinstance(x, tuple) and x[0] == "z"
    I = lambda x: isinstance(x, tuple) and x[0] == "i"
    if op == "fp.rem":
        x, y = v
        if NAN in v or I(x) or Z(y): return E(NAN)
        if I(y) or Z(x): return args[0]
        return rnd(x - y * rint(x / y, "RNE"), "RNE", eb, sb, sg[0])
    if op == "fp.abs": return args[0] if v[0] == NAN else args[0] & ~(1 << (eb + sb - 1))
    if op == "fp.neg": return args[0] if v[0] == NAN else args[0] ^ (1 << (eb + sb - 1))
    if NAN in v and op not in ("fp.min", "fp.max"): return E(NAN)
    if op in ("fp.min", "fp.max"):
        x, y = v
        if x == NAN: return E(NAN) if y == NAN else args[1]
        if y == NAN: return args[0]
        key = lambda x: (-1 if x[1] else 1, 0) if I(x) else (0, num(x))
        a, b = key(x), key(y)
        return args[0] if (a < b if op == "fp.min" else a > b) else args[1]
    if op in ("fp.add", "fp.sub"):
        x, y = v
        if op == "fp.sub":
            y = (y[0], 1 - y[1]) if isinstance(y, tuple) else -y
        s1, s2 = sg[0], sg[1] ^ (op == "fp.sub")
        if I(x) and I(y): return E(x) if s1 == s2 else E(NAN)
        if I(x): return E(x)
        if I(y): return E(y)
        if Z(x) and Z(y): return E(("z", s1 if s1 == s2 else int(rm == "RTN")))
        return rnd(num(x) + num(y), rm, eb, sb, rm == "RTN")
    if op == "fp.mul":
        x, y = v
        s = sg[0] ^ sg[1]
        if I(x) or I(y): return E(NAN) if Z(x) or Z(y) else E(("i", s))
        return rnd(F(num(x)) * num(y), rm, eb, sb, s)
    if op == "fp.div":
        x, y = v
        s = sg[0] ^ sg[1]
        if I(x): return E(NAN) if I(y) else E(("i", s))
        if I(y): return E(("z", s))
        if Z(y): return E(NAN) if Z(x) else E(("i", s))
        return rnd(F(num(x)) / num(y), rm, eb, sb, s)
    if op == "fp.fma":
        x, y, z = v
        s = sg[0] ^ sg[1]
        if I(x) or I(y):
            if Z(x) or Z(y) or (I(z) and z[1] != s): return E(NAN)
            return E(("i", s))
        if I(z): return E(z)
        p = F(num(x)) * num(y)
        if p == 0 and Z(z): return E(("z", s if s == sg[2] else int(rm == "RTN")))
        return rnd(p + num(z), rm, eb, sb, rm == "RTN")
    if op == "fp.sqrt":
        x = v[0]
        if Z(x): return args[0]
        if sg[0]: return E(NAN)
        if I(x): return args[0]
        # Scale so that an integer square root has many spare bits, then round with a sticky bit.
        k = 4 * (sb + (1 << min(eb, 12)))
        n = (x * F(4) ** k)
        n = n.numerator // n.denominator
        r = math.isqrt(n)
        return rnd((F(r) + (F(1, 2) if r * r != n or F(n) != x * F(4) ** k else 0)) / F(2) ** k, rm, eb, sb)
    if op == "fp.roundToIntegral":
        if isinstance(v[0], tuple): return args[0]
        return rnd(F(rint(v[0], rm)), "RNE", eb, sb, sg[0])
    raise ValueError(op)


def lit(b, w):
    return "#b" + format(b, f"0{w}b")


def case(op, rm, args, eb, sb, exp, via_bits=True):
    w = eb + sb
    s = f"(declare-const r RoundingMode)(assert (= r {rm}))"
    names = []
    for i, a in enumerate(args):
        s += f"(declare-const b{i} (_ BitVec {w}))(assert (= b{i} {lit(a, w)}))"
        names.append(f"((_ to_fp {eb} {sb}) b{i})")
    has_rm = op in ("fp.add", "fp.sub", "fp.mul", "fp.div", "fp.fma", "fp.sqrt", "fp.roundToIntegral")
    t = f"({op} {'r ' if has_rm else ''}{' '.join(names)})"
    return s + f"(assert (not (= {t} ((_ to_fp {eb} {sb}) {lit(exp, w)}))))(check-sat)"


ARITY = {"fp.add": 2, "fp.sub": 2, "fp.mul": 2, "fp.div": 2, "fp.fma": 3, "fp.sqrt": 1, "fp.rem": 2, "fp.roundToIntegral": 1,
         "fp.min": 2, "fp.max": 2, "fp.abs": 1, "fp.neg": 1}


def special(eb, sb):
    w = eb + sb
    inf = ((1 << eb) - 1) << (sb - 1)
    k = R.random()
    if k < 0.25:
        b = R.choice([0, inf, inf - 1, 1, (1 << (sb - 1)) - 1, 1 << (sb - 1), ((1 << (eb - 1)) - 1) << (sb - 1), enc_nan(eb, sb)])
        return b | R.randint(0, 1) << (w - 1) if b != enc_nan(eb, sb) else b
    if k < 0.6:  # close exponents provoke cancellation and ties
        e = (1 << (eb - 1)) - 1 + R.randint(-3, 3)
        return R.randint(0, 1) << (w - 1) | (e & ((1 << eb) - 1)) << (sb - 1) | R.getrandbits(sb - 1) & R.choice([-1, 3, ~3]) & ((1 << (sb - 1)) - 1)
    return R.getrandbits(w)


def canon(b, eb, sb):
    return enc_nan(eb, sb) if dec(b, eb, sb) == NAN else b


def run_group(name, items):
    res = batch([s for s, _ in items], size=100)
    bad = [r for r in res if r == "unknown"]
    for (s, e), r in zip(items, res):
        if r not in ("unsat", "unknown"): fail(name, s, "unsat", r)
    print(f"{name:34s} {len(items):7d} cases  unknown {len(bad)}", flush=True)
    # A wrong circuit usually shows as a model that fails evaluation, which the solver reports as unknown.
    if bad:
        fail(name, next(s for (s, _), r in zip(items, res) if r == "unknown"), "unsat", f"unknown in {len(bad)} cases")
    return len(items)


def check_float64(op, rm, args, exp):
    """Cross-check the oracle itself against the machine's doubles (round to nearest even)."""
    if rm != "RNE": return
    d = [struct.unpack("<d", struct.pack("<Q", a))[0] for a in args]
    try:
        if op == "fp.add": r = d[0] + d[1]
        elif op == "fp.sub": r = d[0] - d[1]
        elif op == "fp.mul": r = d[0] * d[1]
        elif op == "fp.div": r = d[0] / d[1]
        elif op == "fp.sqrt": r = math.sqrt(d[0])
        elif op == "fp.rem": r = math.remainder(d[0], d[1])
        elif op == "fp.fma" and hasattr(math, "fma"): r = math.fma(*d)
        else: return
    except (ZeroDivisionError, ValueError, OverflowError):
        return
    b = struct.unpack("<Q", struct.pack("<d", r))[0]
    assert canon(b, 11, 53) == canon(exp, 11, 53), (op, args, b, exp)


def main():
    total = 0
    # Exhaustive on a tiny format: all operand pairs, sampled rounding modes; unary operators in every mode.
    eb, sb = 3, 3
    allb = sorted({canon(b, eb, sb) for b in range(1 << (eb + sb))})
    for op, n in ARITY.items():
        items = []
        for rm in RMS if op in ("fp.add", "fp.sub", "fp.mul", "fp.div", "fp.fma", "fp.sqrt", "fp.roundToIntegral") else ["RNE"]:
            if n == 1: tup = [(a,) for a in allb]
            elif n == 2: tup = [(a, b) for a in allb for b in allb]
            else: tup = [tuple(R.choice(allb) for _ in range(3)) for _ in range(600)]
            keep = tup if n == 1 else [t for t in tup if R.random() < max(SCALE, 0.02)]
            for t in keep:
                e = oracle(op, rm, t, eb, sb)
                items.append((case(op, rm, t, eb, sb, e), e))
        total += run_group(f"{op} on (3,3)", items)
    for (eb, sb), n in (((5, 11), int(400 * SCALE)), ((8, 24), int(150 * SCALE)), ((11, 53), int(60 * SCALE))):
        for op, k in ARITY.items():
            if op == "fp.rem" and eb > 8:
                continue
            items = []
            m = max(3, n // (6 if op == "fp.rem" and eb == 8 else 1))
            for _ in range(m):
                rm = R.choice(RMS)
                a = [canon(special(eb, sb), eb, sb) for _ in range(k)]
                e = oracle(op, rm, a, eb, sb)
                if eb == 11: check_float64(op, rm, a, e)
                items.append((case(op, rm, a, eb, sb, e), e))
            total += run_group(f"{op} on ({eb},{sb})", items)
    # Conversions between formats and integers.
    items = []
    for _ in range(int(1500 * SCALE) + 20):
        rm = R.choice(RMS)
        (e1, s1), (e2, s2) = R.choice([((5, 11), (8, 24)), ((8, 24), (5, 11)), ((3, 3), (5, 11)), ((5, 11), (3, 3)), ((11, 53), (8, 24))])
        a = canon(special(e1, s1), e1, s1)
        v = dec(a, e1, s1)
        x = enc(v, e2, s2) if v == NAN or isinstance(v, tuple) else rnd(v, rm, e2, s2)
        w = e1 + s1
        items.append((f"(declare-const b (_ BitVec {w}))(assert (= b {lit(a, w)}))(assert (not (= ((_ to_fp {e2} {s2}) {rm} ((_ to_fp {e1} {s1}) b)) ((_ to_fp {e2} {s2}) {lit(x, e2 + s2)}))))(check-sat)", x))
        iw = R.choice([4, 8, 16])
        n = R.getrandbits(iw)
        for sgn in (False, True):
            sv = n - (1 << iw) if sgn and n >> (iw - 1) else n
            x = rnd(F(sv), rm, e2, s2)
            f = f"(_ to_fp {e2} {s2})" if sgn else f"(_ to_fp_unsigned {e2} {s2})"
            items.append((f"(declare-const b (_ BitVec {iw}))(assert (= b {lit(n, iw)}))(assert (not (= ({f} {rm} b) ((_ to_fp {e2} {s2}) {lit(x, e2 + s2)}))))(check-sat)", x))
            lo, hi = (-(1 << (iw - 1)), 1 << (iw - 1)) if sgn else (0, 1 << iw)
            y = (1 << iw) - 1
            if v != NAN and not (isinstance(v, tuple) and v[0] == "i"):
                i = rint(F(0 if isinstance(v, tuple) else v), rm)
                if lo <= i < hi: y = i & ((1 << iw) - 1)
            g = "fp.to_sbv" if sgn else "fp.to_ubv"
            items.append((f"(declare-const b (_ BitVec {w}))(assert (= b {lit(a, w)}))(assert (not (= ((_ {g} {iw}) {rm} ((_ to_fp {e1} {s1}) b)) {lit(y, iw)})))(check-sat)", y))
    total += run_group("conversions", items)
    # Comparisons and classification on the tiny format.
    items = []
    for a in allb:
        for b in allb:
            if R.random() > max(SCALE, 0.05): continue
            p, q = dec(a, 3, 3), dec(b, 3, 3)
            key = lambda x: (-1 if x[1] else 1, 0) if isinstance(x, tuple) and x[0] == "i" else (0, 0 if isinstance(x, tuple) else x)
            nan = NAN in (p, q)
            for rel, val in (("fp.lt", not nan and key(p) < key(q)), ("fp.leq", not nan and key(p) <= key(q)), ("fp.eq", not nan and key(p) == key(q)), ("=", a == b)):
                items.append((f"(declare-const x (_ BitVec 6))(declare-const y (_ BitVec 6))(assert (= x {lit(a, 6)}))(assert (= y {lit(b, 6)}))(assert (not (= ({rel} ((_ to_fp 3 3) x) ((_ to_fp 3 3) y)) {'true' if val else 'false'})))(check-sat)", val))
    total += run_group("comparisons", items)
    print("total", total)


if __name__ == "__main__":
    main()

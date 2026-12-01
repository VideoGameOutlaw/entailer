// Linear forms over opaque leaves, shared by the solver and the proof checker.
import { Q } from "./rational.js";
import { Term } from "./terms.js";

export interface Linear { c: Map<number, Q>; k: Q; leaf: Map<number, Term> }

export function linear(t: Term): Linear {
  const r: Linear = { c: new Map(), k: Q.zero, leaf: new Map() };
  const go = (x: Term, f: Q): void => {
    if (x.num) { r.k = r.k.add(x.num.mul(f)); return; }
    if (x.op === "+") { x.args.forEach((a) => go(a, f)); return; }
    if (x.op === "to_real") { go(x.args[0]!, f); return; }
    if (x.op === "*") {
      const nums = x.args.filter((a) => a.num), rest = x.args.filter((a) => !a.num);
      const k = nums.reduce((q, a) => q.mul(a.num!), f);
      if (rest.length === 0) { r.k = r.k.add(k); return; }
      if (rest.length === 1) { go(rest[0]!, k); return; }
      throw new Error("nonlinear term");
    }
    r.leaf.set(x.id, x);
    const n = (r.c.get(x.id) ?? Q.zero).add(f);
    if (n.sgn() === 0) r.c.delete(x.id); else r.c.set(x.id, n);
  };
  go(t, Q.one);
  return r;
}

/** form + k <= 0 (or < 0). */
export interface Ineq { c: Map<number, Q>; k: Q; strict: boolean; eq: boolean; ints: boolean }

export function atomIneq(t: Term, positive: boolean): Ineq {
  if (t.op !== "<=" && t.op !== "<" && t.op !== "=") throw new Error("not an arithmetic atom");
  const a = linear(t.args[0]!), b = linear(t.args[1]!);
  const c = new Map(a.c);
  let ints = true;
  for (const [v, q] of b.c) {
    const n = (c.get(v) ?? Q.zero).sub(q);
    if (n.sgn() === 0) c.delete(v); else c.set(v, n);
  }
  for (const v of c.keys()) if ((a.leaf.get(v) ?? b.leaf.get(v))!.sort !== "Int") ints = false;
  let r: Ineq = { c, k: a.k.sub(b.k), strict: t.op === "<", eq: t.op === "=", ints };
  if (!positive) {
    if (r.eq) throw new Error("disequality in an arithmetic step");
    r = { ...r, c: new Map([...c].map(([v, q]) => [v, q.neg()])), k: r.k.neg(), strict: !r.strict };
  }
  return tighten(r);
}

export function tighten(q: Ineq): Ineq {
  if (q.c.size === 0) return q;
  let den = 1n, g = 0n;
  const gcd = (a: bigint, b: bigint): bigint => { a = a < 0n ? -a : a; b = b < 0n ? -b : b; while (b) [a, b] = [b, a % b]; return a; };
  for (const v of q.c.values()) den = (den / gcd(den, v.d)) * v.d;
  for (const v of q.c.values()) g = gcd(g, v.n * (den / v.d));
  const f = new Q(den, g);
  const c = new Map([...q.c].map(([v, x]) => [v, x.mul(f)] as [number, Q]));
  let k = q.k.mul(f), strict = q.strict;
  if (q.ints && !q.eq) {
    k = strict ? k.floor().add(Q.one) : k.ceil();
    strict = false;
  }
  return { c, k, strict, eq: q.eq, ints: q.ints };
}

export function combine(parts: { q: Ineq; k: Q }[]): Ineq {
  const c = new Map<number, Q>();
  let k = Q.zero, strict = false, ints = true;
  for (const p of parts) {
    for (const [v, x] of p.q.c) {
      const n = (c.get(v) ?? Q.zero).add(x.mul(p.k));
      if (n.sgn() === 0) c.delete(v); else c.set(v, n);
    }
    k = k.add(p.q.k.mul(p.k));
    if (p.q.strict && p.k.sgn() !== 0) strict = true;
    ints = ints && p.q.ints;
  }
  return { c, k, strict, eq: false, ints };
}

export function absurd(q: Ineq): boolean {
  return q.c.size === 0 && (q.k.sgn() > 0 || (q.k.sgn() === 0 && q.strict));
}

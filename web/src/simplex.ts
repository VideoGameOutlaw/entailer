// General simplex with bounds; every state change can be stepped.
import { Delta, Q } from "./rational.js";

export interface Bound { at: Delta; tag: number }
export type LinForm = Map<number, Q>;
export type SimplexStep =
  | { kind: "pivot"; leave: number; enter: number }
  | { kind: "feasible" }
  | { kind: "conflict"; row: number; farkas: { tag: number; k: Q }[] };

export class Simplex {
  readonly lo: (Bound | null)[] = [];
  readonly hi: (Bound | null)[] = [];
  readonly beta: Delta[] = [];
  readonly names: string[] = [];
  /** basic variable -> row over nonbasic variables */
  readonly rows = new Map<number, LinForm>();
  readonly forms: LinForm[] = [];
  private slacks = new Map<string, number>();

  newVar(name: string): number {
    this.lo.push(null);
    this.hi.push(null);
    this.beta.push(new Delta(Q.zero));
    this.names.push(name);
    const v = this.names.length - 1;
    this.forms.push(new Map([[v, Q.one]]));
    return v;
  }
  slack(f: LinForm, name: string): number {
    if (f.size === 1) {
      const [v, c] = [...f][0]!;
      if (c.eq(Q.one)) return v;
    }
    const key = [...f].sort((a, b) => a[0] - b[0]).map(([v, c]) => `${v}:${c}`).join();
    const old = this.slacks.get(key);
    if (old !== undefined) return old;
    const s = this.newVar(name);
    this.forms[s] = new Map(f);
    const row: LinForm = new Map();
    let val = new Delta(Q.zero);
    for (const [v, c] of f) {
      val = val.add(this.beta[v]!.scale(c));
      const r = this.rows.get(v);
      if (r) for (const [x, k] of r) addTo(row, x, k.mul(c));
      else addTo(row, v, c);
    }
    this.rows.set(s, row);
    this.beta[s] = val;
    this.slacks.set(key, s);
    return s;
  }
  /** Returns a Farkas certificate when the new bound clashes with the opposite one. */
  assert(v: number, upper: boolean, at: Delta, tag: number): { tag: number; k: Q }[] | null {
    const cur = upper ? this.hi[v]! : this.lo[v]!, other = upper ? this.lo[v]! : this.hi[v]!;
    if (cur && (upper ? cur.at.cmp(at) <= 0 : cur.at.cmp(at) >= 0)) return null;
    if (other && (upper ? at.cmp(other.at) < 0 : at.cmp(other.at) > 0)) return [{ tag, k: Q.one }, { tag: other.tag, k: Q.one }];
    (upper ? this.hi : this.lo)[v] = { at, tag };
    if (!this.rows.has(v) && (upper ? this.beta[v]!.cmp(at) > 0 : this.beta[v]!.cmp(at) < 0)) this.update(v, at);
    return null;
  }
  private update(v: number, to: Delta): void {
    const d = to.sub(this.beta[v]!);
    for (const [b, r] of this.rows) {
      const c = r.get(v);
      if (c) this.beta[b] = this.beta[b]!.add(d.scale(c));
    }
    this.beta[v] = to;
  }
  violated(): { v: number; low: boolean } | null {
    for (const v of [...this.rows.keys()].sort((a, b) => a - b)) {
      const l = this.lo[v], h = this.hi[v];
      if (l && this.beta[v]!.cmp(l.at) < 0) return { v, low: true };
      if (h && this.beta[v]!.cmp(h.at) > 0) return { v, low: false };
    }
    return null;
  }
  step(): SimplexStep {
    const bad = this.violated();
    if (!bad) return { kind: "feasible" };
    const row = this.rows.get(bad.v)!;
    const cols = [...row].sort((a, b) => a[0] - b[0]);
    for (const [x, c] of cols) {
      const inc = c.sgn() > 0 === bad.low;
      const b = inc ? this.hi[x] : this.lo[x];
      if (b && (inc ? this.beta[x]!.cmp(b.at) >= 0 : this.beta[x]!.cmp(b.at) <= 0)) continue;
      this.pivot(bad.v, x, (bad.low ? this.lo[bad.v]! : this.hi[bad.v]!).at);
      return { kind: "pivot", leave: bad.v, enter: x };
    }
    const farkas = [{ tag: (bad.low ? this.lo[bad.v]! : this.hi[bad.v]!).tag, k: Q.one }];
    for (const [x, c] of cols) {
      const inc = c.sgn() > 0 === bad.low;
      farkas.push({ tag: (inc ? this.hi[x]! : this.lo[x]!).tag, k: c.abs() });
    }
    return { kind: "conflict", row: bad.v, farkas };
  }
  private pivot(b: number, x: number, target: Delta): void {
    const row = this.rows.get(b)!;
    const a = row.get(x)!;
    const th = target.sub(this.beta[b]!).scale(Q.one.div(a));
    this.beta[b] = target;
    this.beta[x] = this.beta[x]!.add(th);
    for (const [o, r] of this.rows) {
      const c = r.get(x);
      if (o !== b && c) this.beta[o] = this.beta[o]!.add(th.scale(c));
    }
    const n: LinForm = new Map([[b, Q.one.div(a)]]);
    for (const [v, c] of row) if (v !== x) n.set(v, c.div(a).neg());
    this.rows.delete(b);
    for (const r of this.rows.values()) {
      const c = r.get(x);
      if (!c) continue;
      r.delete(x);
      for (const [v, k] of n) addTo(r, v, k.mul(c));
    }
    this.rows.set(x, n);
  }
  /** Concrete values with the infinitesimal replaced by a small enough rational. */
  concrete(): Q[] {
    let d = Q.one;
    this.beta.forEach((b, i) => {
      const lim = (x: Delta, y: Delta): void => {
        if (x.r.cmp(y.r) < 0 && x.k.cmp(y.k) > 0) {
          const m = y.r.sub(x.r).div(x.k.sub(y.k));
          if (m.cmp(d) < 0) d = m;
        }
      };
      const l = this.lo[i], h = this.hi[i];
      if (l) lim(l.at, b);
      if (h) lim(b, h.at);
    });
    return this.beta.map((b) => b.r.add(b.k.mul(d)));
  }
}

export function addTo(f: LinForm, v: number, c: Q): void {
  const n = (f.get(v) ?? Q.zero).add(c);
  if (n.sgn() === 0) f.delete(v); else f.set(v, n);
}

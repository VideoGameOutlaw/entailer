// Congruence closure with a proof forest and a step log.
import type { Term } from "./terms.js";

export type Why = { kind: "asserted"; tag: number } | { kind: "congruence"; a: Term; b: Term };
export interface Merge { a: Term; b: Term; why: Why }

export class Congruence {
  private up = new Map<number, number>();
  private byId = new Map<number, Term>();
  private forest = new Map<number, { to: number; why: Why }>();
  readonly terms: Term[] = [];
  readonly log: Merge[] = [];
  add(t: Term): void {
    if (this.byId.has(t.id)) return;
    t.args.forEach((a) => this.add(a));
    this.byId.set(t.id, t);
    this.up.set(t.id, t.id);
    this.terms.push(t);
  }
  find(t: Term): number {
    let x = t.id;
    while (this.up.get(x)! !== x) x = this.up.get(x)!;
    return x;
  }
  same(a: Term, b: Term): boolean { return this.find(a) === this.find(b); }
  /** Asserts an equality without closing; returns false when already equal. */
  link(a: Term, b: Term, why: Why): boolean {
    const ra = this.find(a), rb = this.find(b);
    if (ra === rb) return false;
    let prev: { to: number; why: Why } | undefined, x = a.id;
    for (;;) {
      const next = this.forest.get(x);
      if (prev) this.forest.set(x, prev); else this.forest.delete(x);
      if (!next) break;
      prev = { to: x, why: next.why };
      x = next.to;
    }
    this.forest.set(a.id, { to: b.id, why });
    this.up.set(ra, rb);
    this.log.push({ a, b, why });
    return true;
  }
  /** Finds one pair of congruent terms that are not merged yet. */
  nextCongruence(): Merge | null {
    const sig = new Map<string, Term>();
    for (const t of this.terms) {
      if (!t.args.length) continue;
      const k = `${t.op}:${t.args.map((a) => this.find(a)).join(",")}`;
      const o = sig.get(k);
      if (!o) sig.set(k, t);
      else if (!this.same(o, t)) return { a: o, b: t, why: { kind: "congruence", a: o, b: t } };
    }
    return null;
  }
  close(): void {
    for (let m = this.nextCongruence(); m; m = this.nextCongruence()) this.link(m.a, m.b, m.why);
  }
  assertEq(a: Term, b: Term, tag: number): void {
    this.add(a);
    this.add(b);
    this.link(a, b, { kind: "asserted", tag });
  }
  path(a: Term, b: Term): { from: Term; to: Term; why: Why }[] {
    const chain = (t: Term): number[] => {
      const r = [t.id];
      for (let e = this.forest.get(t.id); e; e = this.forest.get(e.to)) r.push(e.to);
      return r;
    };
    const ca = chain(a), cb = new Set(chain(b));
    const lca = ca.find((x) => cb.has(x));
    if (lca === undefined) throw new Error("terms are not equal");
    const walk = (t: Term): { from: Term; to: Term; why: Why }[] => {
      const r: { from: Term; to: Term; why: Why }[] = [];
      for (let x = t.id; x !== lca; ) {
        const e = this.forest.get(x)!;
        r.push({ from: this.byId.get(x)!, to: this.byId.get(e.to)!, why: e.why });
        x = e.to;
      }
      return r;
    };
    return [...walk(a), ...walk(b).reverse().map((e) => ({ from: e.to, to: e.from, why: e.why }))];
  }
  explain(a: Term, b: Term): number[] {
    const tags = new Set<number>(), done = new Set<string>(), todo: [Term, Term][] = [[a, b]];
    while (todo.length) {
      const [x, y] = todo.pop()!;
      const k = x.id < y.id ? `${x.id},${y.id}` : `${y.id},${x.id}`;
      if (x === y || done.has(k)) continue;
      done.add(k);
      for (const e of this.path(x, y)) {
        const w = e.why;
        if (w.kind === "asserted") tags.add(w.tag);
        else w.a.args.forEach((p, i) => todo.push([p, w.b.args[i]!]));
      }
    }
    return [...tags];
  }
  classes(): Map<number, Term[]> {
    const m = new Map<number, Term[]>();
    for (const t of this.terms) {
      const r = this.find(t);
      const c = m.get(r);
      if (c) c.push(t); else m.set(r, [t]);
    }
    return m;
  }
}

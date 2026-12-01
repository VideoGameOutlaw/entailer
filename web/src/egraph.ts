// A tiny e-graph with equality saturation over arithmetic patterns.
import type { Sx } from "./terms.js";

export interface ENode { op: string; kids: number[] }
export interface Rule { name: string; lhs: Sx; rhs: Sx }

export class EGraph {
  private up: number[] = [];
  private memo = new Map<string, number>();
  readonly nodes = new Map<number, ENode[]>();
  find(x: number): number {
    while (this.up[x] !== x) x = this.up[x]!;
    return x;
  }
  private key(n: ENode): string { return `${n.op}(${n.kids.map((k) => this.find(k)).join(",")})`; }
  addNode(n: ENode): number {
    const k = this.key(n), old = this.memo.get(k);
    if (old !== undefined) return this.find(old);
    const id = this.up.length;
    this.up.push(id);
    this.memo.set(k, id);
    this.nodes.set(id, [{ op: n.op, kids: n.kids.map((x) => this.find(x)) }]);
    return id;
  }
  add(e: Sx, env: Map<string, number> = new Map()): number {
    if (typeof e === "string") return e.startsWith("?") ? env.get(e)! : this.addNode({ op: e, kids: [] });
    return this.addNode({ op: e[0] as string, kids: e.slice(1).map((x) => this.add(x, env)) });
  }
  merge(a: number, b: number): boolean {
    a = this.find(a);
    b = this.find(b);
    if (a === b) return false;
    const [keep, drop] = a < b ? [a, b] : [b, a];
    this.up[drop] = keep;
    this.nodes.get(keep)!.push(...this.nodes.get(drop)!);
    this.nodes.delete(drop);
    return true;
  }
  /** Restores congruence: equal applications share a class. */
  rebuild(): number {
    let merged = 0;
    for (let again = true; again; ) {
      again = false;
      this.memo.clear();
      for (const [id, list] of [...this.nodes]) {
        for (const n of list) {
          const k = this.key(n), o = this.memo.get(k);
          if (o !== undefined && this.find(o) !== this.find(id)) { this.merge(o, id); merged++; again = true; }
          else this.memo.set(k, this.find(id));
        }
      }
    }
    for (const [id, list] of this.nodes) {
      const uniq = new Map(list.map((n) => [this.key(n), { op: n.op, kids: n.kids.map((x) => this.find(x)) }]));
      this.nodes.set(id, [...uniq.values()]);
    }
    return merged;
  }
  match(p: Sx, cls: number, env: Map<string, number>): Map<string, number>[] {
    cls = this.find(cls);
    if (typeof p === "string") {
      if (p.startsWith("?")) {
        const b = env.get(p);
        if (b !== undefined) return this.find(b) === cls ? [env] : [];
        return [new Map(env).set(p, cls)];
      }
      return this.nodes.get(cls)!.some((n) => n.op === p && !n.kids.length) ? [env] : [];
    }
    const out: Map<string, number>[] = [];
    for (const n of this.nodes.get(cls)!) {
      if (n.op !== p[0] || n.kids.length !== p.length - 1) continue;
      let envs = [env];
      n.kids.forEach((k, i) => { envs = envs.flatMap((e) => this.match(p[i + 1]!, k, e)); });
      out.push(...envs);
    }
    return out;
  }
  apply(r: Rule): number {
    const hits: [number, Map<string, number>][] = [];
    for (const id of [...this.nodes.keys()]) for (const e of this.match(r.lhs, id, new Map())) hits.push([id, e]);
    let n = 0;
    for (const [id, e] of hits) if (this.merge(id, this.add(r.rhs, e))) n++;
    this.rebuild();
    return n;
  }
  /** Smallest term per class. */
  extract(root: number): { text: string; cost: number; picks: Map<number, number> } {
    const best = new Map<number, { cost: number; text: string; pick: number }>();
    for (let again = true; again; ) {
      again = false;
      for (const [id, list] of this.nodes)
        list.forEach((n, i) => {
          const kids = n.kids.map((k) => best.get(this.find(k)));
          if (kids.some((k) => !k)) return;
          const cost = 1 + kids.reduce((s, k) => s + k!.cost, 0);
          const old = best.get(id);
          if (!old || cost < old.cost) {
            best.set(id, { cost, text: kids.length ? `(${kids.length === 2 ? `${kids[0]!.text} ${n.op} ${kids[1]!.text}` : `${n.op} ${kids.map((k) => k!.text).join(" ")}`})` : n.op, pick: i });
            again = true;
          }
        });
    }
    const b = best.get(this.find(root))!;
    return { text: b.text, cost: b.cost, picks: new Map([...best].map(([k, v]) => [k, v.pick])) };
  }
}

// A small CDCL solver that can be single-stepped. Literals are +-(variable), variables start at 1.
export type Clause = number[];

export interface Assigned { lit: number; level: number; reason: number | null }
export interface Analysis {
  conflict: number;          // clause index
  learnt: Clause;
  uip: number;               // literal that is true on the trail
  resolved: number[];        // variables resolved away
  back: number;
}
export type Step =
  | { kind: "decide"; lit: number }
  | { kind: "propagate"; lit: number; clause: number }
  | { kind: "conflict"; analysis: Analysis }
  | { kind: "backjump"; level: number; clause: number }
  | { kind: "sat" }
  | { kind: "unsat"; clause: number | null };

export class Cdcl {
  readonly clauses: Clause[] = [];
  trail: Assigned[] = [];
  level = 0;
  done: "sat" | "unsat" | null = null;
  conflicts = 0;
  private value = new Map<number, boolean>();
  private where = new Map<number, number>();
  private pending: Analysis | null = null;
  private activity = new Map<number, number>();
  private inc = 1;
  constructor(public nVars: number, clauses: Clause[] = [], private order: number[] | null = null) {
    clauses.forEach((c) => this.clauses.push([...new Set(c)]));
  }
  newVar(): number { return ++this.nVars; }
  addClause(c: Clause): void {
    this.clauses.push([...new Set(c)]);
    this.reset();
  }
  reset(): void {
    this.trail = [];
    this.value.clear();
    this.where.clear();
    this.level = 0;
    this.pending = null;
    if (this.done === "sat") this.done = null;
  }
  val(l: number): boolean | undefined {
    const v = this.value.get(Math.abs(l));
    return v === undefined ? undefined : v === l > 0;
  }
  private assign(lit: number, reason: number | null): void {
    this.value.set(Math.abs(lit), lit > 0);
    this.where.set(Math.abs(lit), this.trail.length);
    this.trail.push({ lit, level: this.level, reason });
  }
  private info(v: number): Assigned { return this.trail[this.where.get(v)!]!; }

  step(): Step {
    if (this.done) return this.done === "sat" ? { kind: "sat" } : { kind: "unsat", clause: null };
    if (this.pending) {
      const a = this.pending;
      this.pending = null;
      this.clauses.push(a.learnt);
      const idx = this.clauses.length - 1;
      while (this.trail.length && this.trail[this.trail.length - 1]!.level > a.back) {
        const x = this.trail.pop()!;
        this.value.delete(Math.abs(x.lit));
        this.where.delete(Math.abs(x.lit));
      }
      this.level = a.back;
      this.assign(a.learnt[0]!, idx);
      return { kind: "backjump", level: a.back, clause: idx };
    }
    for (let i = 0; i < this.clauses.length; i++) {
      const c = this.clauses[i]!;
      let open = 0, unit = 0, sat = false;
      for (const l of c) {
        const v = this.val(l);
        if (v === true) { sat = true; break; }
        if (v === undefined) { open++; unit = l; }
      }
      if (sat) continue;
      if (open === 0) {
        this.conflicts++;
        if (this.level === 0) { this.done = "unsat"; return { kind: "unsat", clause: i }; }
        this.pending = this.analyze(i);
        return { kind: "conflict", analysis: this.pending };
      }
      if (open === 1) {
        this.assign(unit, i);
        return { kind: "propagate", lit: unit, clause: i };
      }
    }
    let pick = 0, best = -1;
    if (this.order) pick = this.order.find((l) => this.val(l) === undefined) ?? 0;
    if (!pick)
      for (let v = 1; v <= this.nVars; v++) {
        if (this.value.has(v)) continue;
        const a = this.activity.get(v) ?? 0;
        if (a > best) { best = a; pick = -v; }
      }
    if (!pick) { this.done = "sat"; return { kind: "sat" }; }
    this.level++;
    this.assign(pick, null);
    return { kind: "decide", lit: pick };
  }

  private analyze(ci: number): Analysis {
    const seen = new Set<number>(), out: number[] = [], resolved: number[] = [];
    let open = 0;
    const visit = (c: Clause, skip: number): void => {
      for (const l of c) {
        const v = Math.abs(l);
        if (v === skip || seen.has(v)) continue;
        seen.add(v);
        this.activity.set(v, (this.activity.get(v) ?? 0) + this.inc);
        const lv = this.info(v).level;
        if (lv === this.level) open++;
        else if (lv > 0) out.push(l);
      }
    };
    visit(this.clauses[ci]!, 0);
    let i = this.trail.length - 1;
    for (;;) {
      while (!seen.has(Math.abs(this.trail[i]!.lit))) i--;
      const x = this.trail[i]!;
      if (--open === 0) {
        const back = Math.max(0, ...out.map((l) => this.info(Math.abs(l)).level));
        this.inc /= 0.95;
        return { conflict: ci, learnt: [-x.lit, ...out], uip: x.lit, resolved, back };
      }
      resolved.push(Math.abs(x.lit));
      visit(this.clauses[x.reason!]!, Math.abs(x.lit));
      i--;
    }
  }

  solve(limit = 200000): "sat" | "unsat" | "unknown" {
    for (let i = 0; i < limit; i++) {
      const s = this.step();
      if (s.kind === "sat") return "sat";
      if (s.kind === "unsat") return "unsat";
    }
    return "unknown";
  }
}

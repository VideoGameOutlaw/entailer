// Lazy SMT: CDCL over atoms, congruence closure and simplex as theory checks.
import { Cdcl, Clause } from "./cdcl.js";
import { Congruence } from "./congruence.js";
import { atomIneq, linear } from "./linear.js";
import { Delta, Q } from "./rational.js";
import { LinForm, Simplex } from "./simplex.js";
import { parseSx, show, Sx, Term, Terms } from "./terms.js";

export interface Verdict { result: "sat" | "unsat" | "unknown"; values: [string, string][]; note: string }

const isArith = (s: string): boolean => s === "Int" || s === "Real";

export class Solver {
  readonly T = new Terms();
  readonly sat = new Cdcl(0);
  private lits = new Map<number, number>();
  private atoms = new Map<number, Term>(); // variable -> theory atom
  private shared = new Set<Term>();
  private consts: Term[] = [];
  theoryConflicts = 0;

  run(text: string): Verdict[] {
    const out: Verdict[] = [];
    for (const cmd of parseSx(text)) {
      const r = this.command(cmd);
      if (r) out.push(r);
    }
    return out;
  }
  private sort(e: Sx): string {
    if (typeof e !== "string") throw new Error("this core supports Bool, Int, Real and declared sorts");
    return e;
  }
  command(e: Sx): Verdict | null {
    if (typeof e === "string" || typeof e[0] !== "string") throw new Error("command expected");
    const T = this.T;
    switch (e[0]) {
      case "declare-const": case "declare-fun": {
        const args = e[0] === "declare-fun" ? (e[2] as Sx[]).map((s) => this.sort(s)) : [];
        const res = this.sort(e[e.length - 1]!);
        T.declare(e[1] as string, args, res);
        if (!args.length) this.consts.push(T.app(e[1] as string, []));
        return null;
      }
      case "declare-sort": case "set-logic": case "set-option": case "set-info": case "exit": case "get-model": return null;
      case "assert": {
        const f = T.elab(e[1]!);
        if (f.sort !== "Bool") throw new Error("Bool expected");
        this.sat.addClause([this.lit(f)]);
        return null;
      }
      case "check-sat": return this.check();
      default: throw new Error(`unsupported command ${e[0]}`);
    }
  }
  private fresh(t: Term): number {
    const v = this.sat.newVar();
    this.lits.set(t.id, v);
    return v;
  }
  private gate(c: Clause[]): void { c.forEach((x) => this.sat.addClause(x)); }
  private lit(t: Term): number {
    const old = this.lits.get(t.id);
    if (old !== undefined) return old;
    const T = this.T;
    if (t.op === "not") return -this.lit(t.args[0]!);
    if (t === T.t || t === T.f) {
      const v = this.fresh(T.t);
      this.gate([[v]]);
      this.lits.set(T.f.id, -v);
      return t === T.t ? v : -v;
    }
    if (t.op === "and" || t.op === "or") {
      const k = t.args.map((a) => this.lit(a)), v = this.fresh(t), s = t.op === "and" ? 1 : -1;
      k.forEach((x) => this.sat.addClause([-v * s, x * s]));
      this.sat.addClause([v * s, ...k.map((x) => -x * s)]);
      return v;
    }
    if (t.op === "xor" || (t.op === "=" && t.args[0]!.sort === "Bool")) {
      const a = this.lit(t.args[0]!), b = this.lit(t.args[1]!), v = this.fresh(t), o = t.op === "xor" ? v : -v;
      this.gate([[-o, a, b], [-o, -a, -b], [o, -a, b], [o, a, -b]]);
      return v;
    }
    if (t.op === "ite") {
      const [c, a, b] = t.args.map((x) => this.lit(x)) as [number, number, number], v = this.fresh(t);
      this.gate([[-v, -c, a], [-v, c, b], [v, -c, -a], [v, c, -b]]);
      return v;
    }
    const v = this.fresh(t);
    t.args.forEach((a) => this.visit(a));
    if (t.op === "=" && isArith(t.args[0]!.sort)) {
      const [x, y] = [t.args[0]!, t.args[1]!];
      const p = this.lit(T.mk("<=", [x, y], "Bool")), q = this.lit(T.mk("<=", [y, x], "Bool"));
      this.gate([[-v, p], [-v, q], [v, -p, -q]]);
    }
    this.atoms.set(v, t);
    return v;
  }
  /** Finds uninterpreted applications and conditional terms inside theory terms. */
  private visited = new Set<number>();
  private visit(t: Term): void {
    if (this.visited.has(t.id)) return;
    this.visited.add(t.id);
    const T = this.T;
    if (t.sort === "Bool" && (t.op === "and" || t.op === "or" || t.op === "not" || t.op === "ite" || t.op === "=")) this.lit(t);
    t.args.forEach((a) => this.visit(a));
    if (t.op === "ite" && t.sort !== "Bool") {
      const c = this.lit(t.args[0]!);
      this.sat.addClause([-c, this.lit(T.mk("=", [t, t.args[1]!], "Bool"))]);
      this.sat.addClause([c, this.lit(T.mk("=", [t, t.args[2]!], "Bool"))]);
    }
    if (t.op.startsWith("@") && t.args.length) {
      const add = (x: Term): void => {
        if (!isArith(x.sort) || this.shared.has(x)) return;
        // Every pair of shared arithmetic terms gets an equality atom, so both theories agree on it.
        for (const o of this.shared) if (o.sort === x.sort) this.lit(T.mk("=", o.id < x.id ? [o, x] : [x, o], "Bool"));
        this.shared.add(x);
      };
      t.args.forEach(add);
      add(t);
    }
  }
  private check(): Verdict {
    for (let round = 0; round < 3000; round++) {
      this.sat.reset();
      const r = this.sat.solve();
      if (r === "unsat") return { result: "unsat", values: [], note: `${this.theoryConflicts} theory conflicts` };
      if (r === "unknown") return { result: "unknown", values: [], note: "search limit" };
      const model = [...this.atoms].map(([v, t]) => ({ lit: this.sat.val(v) ? v : -v, t }));
      const bad = this.euf(model) ?? this.arith(model);
      if (!bad) return { result: "sat", values: this.values, note: `${this.theoryConflicts} theory conflicts` };
      if (bad.length) this.theoryConflicts++;
      if (bad.length) this.sat.addClause(bad);
    }
    return { result: "unknown", values: [], note: "theory round limit" };
  }
  private values: [string, string][] = [];
  private classes: Congruence | null = null;
  private euf(model: { lit: number; t: Term }[]): Clause | null {
    const T = this.T, cc = new Congruence();
    cc.add(T.t);
    cc.add(T.f);
    const diff: { a: Term; b: Term; lit: number }[] = [];
    for (const { lit, t } of model) {
      cc.add(t);
      if (t.op === "=") {
        if (lit > 0) cc.assertEq(t.args[0]!, t.args[1]!, lit);
        else diff.push({ a: t.args[0]!, b: t.args[1]!, lit });
      } else if (t.op.startsWith("@")) cc.assertEq(t, lit > 0 ? T.t : T.f, lit);
    }
    cc.close();
    this.classes = cc;
    for (const d of [...diff, { a: T.t, b: T.f, lit: 0 }])
      if (cc.same(d.a, d.b)) return [...cc.explain(d.a, d.b).map((l) => -l), ...(d.lit ? [-d.lit] : [])];
    return null;
  }
  private arith(model: { lit: number; t: Term }[]): Clause | null {
    const S = new Simplex(), vars = new Map<number, number>(), leaves = new Map<number, Term>();
    const varOf = (id: number, t: Term): number => {
      let v = vars.get(id);
      if (v === undefined) { v = S.newVar(show(t)); vars.set(id, v); leaves.set(v, t); }
      return v;
    };
    for (const { lit, t } of model) {
      if (t.op !== "<=" && t.op !== "<") continue;
      const q = atomIneq(t, lit > 0);
      if (!q.c.size) {
        if (q.k.sgn() > 0 || (q.k.sgn() === 0 && q.strict)) return [-lit];
        continue;
      }
      const la = linear(t.args[0]!), lb = linear(t.args[1]!);
      const ids = [...q.c.keys()].sort((a, b) => a - b);
      ids.forEach((id) => varOf(id, (la.leaf.get(id) ?? lb.leaf.get(id))!));
      const flip = q.c.get(ids[0]!)!.sgn() < 0;
      const f: LinForm = new Map(ids.map((id) => [vars.get(id)!, flip ? q.c.get(id)!.neg() : q.c.get(id)!]));
      const s = S.slack(f, show(t.args[0]!));
      const at = flip ? new Delta(q.k, q.strict ? Q.one : Q.zero) : new Delta(q.k.neg(), q.strict ? new Q(-1) : Q.zero);
      const c = S.assert(s, !flip, at, lit);
      if (c) return [...new Set(c.map((x) => -x.tag))];
    }
    for (;;) {
      const st = S.step();
      if (st.kind === "conflict") return [...new Set(st.farkas.map((x) => -x.tag))];
      if (st.kind === "feasible") break;
    }
    const vals = S.concrete();
    for (const [v, t] of leaves)
      if (t.sort === "Int" && !vals[v]!.isInt()) {
        // Branch: a new atom t <= floor(value) excludes the fractional point either way.
        this.lit(this.T.mk("<=", [t, this.T.num(vals[v]!.floor(), "Int")], "Bool"));
        return [];
      }
    this.values = this.consts.map((c) => {
      const v = vars.get(c.id);
      if (isArith(c.sort)) return [show(c), v === undefined ? "0" : vals[v]!.toString()];
      if (c.sort === "Bool") { const l = this.lits.get(c.id); return [show(c), l !== undefined && this.sat.val(l) ? "true" : "false"]; }
      return [show(c), `${c.sort}#${this.classes ? [...this.classes.classes().keys()].indexOf(this.classes.terms.includes(c) ? this.classes.find(c) : -1) + 1 : 0}`];
    });
    return null;
  }
}

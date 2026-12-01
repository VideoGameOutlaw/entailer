// Reads and checks the proof format for the Boolean, congruence and linear-arithmetic rules.
import { Congruence } from "./congruence.js";
import { absurd, atomIneq, combine, tighten } from "./linear.js";
import { Q } from "./rational.js";
import { parseSx, Sx, Term, Terms } from "./terms.js";

export interface Step { id: number; rule: string; lits: number[]; hints: number[]; coefs: Q[]; terms: Term[]; raw: string }
export interface Report { ok: boolean; step: Step; message: string; detail: string[] }

export class ProofFile {
  readonly T = new Terms();
  readonly atoms = new Map<number, Term>();
  private litByTerm = new Map<number, number>();
  readonly steps: Step[] = [];
  readonly byId = new Map<number, Step>();
  private inputs = new Set<number>();
  conclusion = -1;

  constructor(script: string, proof: string) {
    for (const c of parseSx(script)) {
      if (typeof c === "string") continue;
      const name = c[0];
      if (name === "declare-const") this.T.declare(c[1] as string, [], c[2] as string);
      else if (name === "declare-fun") this.T.declare(c[1] as string, c[2] as string[], c[3] as string);
      else if (name === "assert") this.inputs.add(this.T.elab(c[1]!).id);
    }
    const refs = new Map<string, Term>();
    for (const line of proof.split("\n")) {
      const w = line.trim().split(/\s+/);
      if (w[0] === "d") refs.set(`?${w[1]}`, this.T.elab(parseSx(line.trim().replace(/^d \S+ /, ""))[0] as Sx, refs));
      else if (w[0] === "a") {
        const v = Number(w[1]), t = refs.get(`?${w[2]}`);
        if (!t || this.atoms.has(v)) throw new Error("malformed atom line");
        this.atoms.set(v, t);
        if (!this.litByTerm.has(t.id)) this.litByTerm.set(t.id, v + 1);
      } else if (w[0] === "c") {
        const z = w.indexOf("0", 3);
        const rest = w.slice(z + 1), rule = w[2]!;
        const st: Step = { id: Number(w[1]), rule, lits: w.slice(3, z).map(Number), hints: [], coefs: [], terms: [], raw: line };
        for (const a of rest) {
          if (a.startsWith("?")) {
            const t = refs.get(a);
            if (!t) throw new Error("unknown term reference");
            st.terms.push(t);
          } else if (rule === "rup") st.hints.push(Number(a));
          else st.coefs.push(Q.parse(a));
        }
        this.steps.push(st);
        this.byId.set(st.id, st);
      } else if (w[0] === "q") this.conclusion = Number(w[1]);
    }
  }

  litTerm(l: number): Term {
    const t = this.atoms.get(Math.abs(l) - 1);
    if (!t) throw new Error(`variable ${Math.abs(l) - 1} has no atom`);
    return l > 0 ? t : this.T.not(t);
  }
  private litOf(t: Term): number {
    if (t.op === "not") return -this.litOf(t.args[0]!);
    if (t === this.T.f) return -this.litOf(this.T.t);
    return this.litByTerm.get(t.id) ?? 0;
  }
  checkAll(): Report[] {
    const seen = new Set<number>();
    const out = this.steps.map((s) => {
      const r = this.check(s, seen);
      seen.add(s.id);
      return r;
    });
    const last = this.byId.get(this.conclusion);
    if (!last || last.lits.length) out.push({ ok: false, step: this.steps[this.steps.length - 1]!, message: "the proof does not end in the empty clause", detail: [] });
    return out;
  }
  check(s: Step, seen: Set<number>): Report {
    const detail: string[] = [];
    try {
      const message = this.rule(s, seen, detail);
      return { ok: true, step: s, message, detail };
    } catch (e) {
      return { ok: false, step: s, message: (e as Error).message, detail };
    }
  }
  private rule(s: Step, seen: Set<number>, detail: string[]): string {
    const m = new Map<number, boolean>();
    for (const l of s.lits) m.set(Math.abs(l), l < 0);
    m.set(1, true);
    const val = (l: number): boolean | undefined => {
      const v = l ? m.get(Math.abs(l)) : undefined;
      return v === undefined ? undefined : v === l > 0;
    };
    switch (s.rule) {
      case "true": return "the constant true";
      case "input":
        if (!this.inputs.has(s.terms[0]!.id)) throw new Error("not one of the asserted formulas");
        if (s.lits.length !== 1 || s.lits[0] !== this.litOf(s.terms[0]!)) throw new Error("clause differs from the assertion");
        return "asserted in the problem";
      case "cnf": {
        const t = s.terms[0]!, self = val(this.litOf(t)), k = t.args.map((a) => val(this.litOf(a)));
        let v: boolean | undefined;
        if (t.op === "and" || t.op === "or") {
          const z = t.op === "or";
          if (k.includes(z)) v = z; else if (k.every((x) => x === !z)) v = !z;
        } else if (t.op === "xor" || t.op === "=") { if (k[0] !== undefined && k[1] !== undefined) v = t.op === "xor" ? k[0] !== k[1] : k[0] === k[1]; }
        else if (t.op === "ite") v = k[0] === undefined ? undefined : k[0] ? k[1] : k[2];
        if (v === undefined || self === undefined || v === self) throw new Error("clause does not follow from the connective");
        return `definition of "${t.op}"`;
      }
      case "rup": {
        for (const h of s.hints) {
          const c = this.byId.get(h);
          if (!c || !seen.has(h)) throw new Error(`step ${h} is not established yet`);
          const open = c.lits.filter((l) => val(l) === undefined);
          if (c.lits.some((l) => val(l) === true)) continue;
          if (open.length === 0) { detail.push(`step ${h} is falsified: contradiction`); return "unit propagation reaches a contradiction"; }
          if (open.length > 1) throw new Error(`step ${h} is not unit`);
          m.set(Math.abs(open[0]!), open[0]! > 0);
          detail.push(`step ${h} forces ${open[0]! > 0 ? "" : "¬"}[${Math.abs(open[0]!) - 1}]`);
        }
        throw new Error("the chain does not close");
      }
      case "la": case "cg": {
        const cut = s.rule === "cg", n = s.lits.length - (cut ? 1 : 0);
        if (s.coefs.length !== n) throw new Error("wrong number of coefficients");
        for (const flip of [false, true]) {
          const parts = s.lits.slice(0, n).map((l, i) => {
            const k = s.coefs[i]!;
            if (k.sgn() < 0) throw new Error("negative coefficient");
            const t = this.atoms.get(Math.abs(l) - 1)!;
            const q = atomIneq(t, l < 0);
            return { q, k: q.eq && flip ? k.neg() : k };
          });
          let sum = combine(parts);
          if (cut) {
            const l = s.lits[n]!;
            sum = combine([{ q: tighten(sum), k: Q.one }, { q: atomIneq(this.atoms.get(Math.abs(l) - 1)!, l < 0), k: Q.one }]);
          }
          if (absurd(sum)) {
            detail.push(...parts.map((p, i) => `${p.k} × [${Math.abs(s.lits[i]!) - 1}] ${s.lits[i]! < 0 ? "held" : "denied"}`));
            detail.push(`sum: ${sum.k} ${sum.strict ? "<" : "≤"} 0, which is absurd`);
            return cut ? "rounded combination of bounds" : "Farkas combination";
          }
        }
        throw new Error("the weighted sum is not contradictory");
      }
      case "trich": {
        const t = s.terms[0]!, [x, y] = [t.args[0]!, t.args[1]!];
        const want = [this.litOf(t), -this.litOf(this.T.mk("<=", [x, y], "Bool")), -this.litOf(this.T.mk("<=", [y, x], "Bool"))].sort().join();
        if ([...s.lits].sort().join() !== want) throw new Error("trichotomy clause mismatch");
        return "two opposite inequalities give equality";
      }
      case "euf": {
        const cc = new Congruence(), diff: [Term, Term][] = [[this.T.t, this.T.f]];
        cc.add(this.T.t);
        cc.add(this.T.f);
        for (const l of s.lits) {
          const t = this.atoms.get(Math.abs(l) - 1)!;
          cc.add(t);
          if (t.op === "=") { if (l < 0) cc.assertEq(t.args[0]!, t.args[1]!, l); else diff.push([t.args[0]!, t.args[1]!]); }
          else cc.assertEq(t, l < 0 ? this.T.t : this.T.f, l);
        }
        cc.close();
        for (const [a, b] of diff)
          if (cc.same(a, b)) {
            for (const e of cc.path(a, b)) detail.push(e.why.kind === "asserted" ? `asserted [${Math.abs(e.why.tag) - 1}]` : "equal arguments, equal applications");
            return "congruence closure merges a forbidden pair";
          }
        throw new Error("no contradiction by congruence");
      }
      default: throw new Error(`rule ${s.rule} is checked by the C++ checker only`);
    }
  }
}

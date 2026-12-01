// S-expressions, hash-consed terms and elaboration of a small SMT-LIB subset.
import { Q } from "./rational.js";

export type Sx = string | Sx[];

export function parseSx(text: string): Sx[] {
  const toks = text.replace(/;[^\n]*/g, "").match(/\(|\)|"(?:[^"]|"")*"|[^\s()]+/g) ?? [];
  let i = 0;
  const read = (): Sx => {
    const t = toks[i++];
    if (t === undefined) throw new Error("unexpected end of input");
    if (t === ")") throw new Error("unexpected )");
    if (t !== "(") return t;
    const out: Sx[] = [];
    while (toks[i] !== ")") {
      if (i >= toks.length) throw new Error("missing )");
      out.push(read());
    }
    i++;
    return out;
  };
  const all: Sx[] = [];
  while (i < toks.length) all.push(read());
  return all;
}

export interface Term {
  readonly id: number;
  readonly op: string;
  readonly args: readonly Term[];
  readonly sort: string;
  readonly num?: Q;
}

export class Terms {
  readonly all: Term[] = [];
  private index = new Map<string, Term>();
  readonly funs = new Map<string, { args: string[]; res: string }>();
  readonly t = this.mk("true", [], "Bool");
  readonly f = this.mk("false", [], "Bool");

  mk(op: string, args: Term[], sort: string, num?: Q): Term {
    const key = `${op}|${sort}|${num ?? ""}|${args.map((a) => a.id).join(",")}`;
    const old = this.index.get(key);
    if (old) return old;
    const t: Term = num ? { id: this.all.length, op, args, sort, num } : { id: this.all.length, op, args, sort };
    this.all.push(t);
    this.index.set(key, t);
    return t;
  }
  num(q: Q, sort: string): Term { return this.mk("num", [], sort, q); }
  not(a: Term): Term {
    if (a === this.t) return this.f;
    if (a === this.f) return this.t;
    return a.op === "not" ? a.args[0]! : this.mk("not", [a], "Bool");
  }
  app(name: string, args: Term[]): Term {
    const f = this.funs.get(name);
    if (!f) throw new Error(`unknown symbol ${name}`);
    if (f.args.length !== args.length) throw new Error(`${name} expects ${f.args.length} arguments`);
    args.forEach((a, i) => { if (a.sort !== f.args[i]) throw new Error(`${name}: argument ${i + 1} has sort ${a.sort}`); });
    return this.mk(`@${name}`, args, f.res);
  }
  declare(name: string, args: string[], res: string): void {
    if (this.funs.has(name)) throw new Error(`${name} is already declared`);
    this.funs.set(name, { args, res });
  }

  elab(e: Sx, env: Map<string, Term> = new Map()): Term {
    if (typeof e === "string") {
      const v = env.get(e);
      if (v) return v;
      if (e === "true") return this.t;
      if (e === "false") return this.f;
      if (/^\d+$/.test(e)) return this.num(Q.parse(e), "Int");
      if (/^\d+\.\d+$/.test(e)) return this.num(Q.parse(e), "Real");
      return this.app(e, []);
    }
    const head = e[0];
    if (typeof head !== "string") throw new Error("function symbol expected");
    if (head === "let") {
      const inner = new Map(env);
      for (const b of e[1] as Sx[][]) inner.set(b[0] as string, this.elab(b[1]!, env));
      return this.elab(e[2]!, inner);
    }
    if (head === "!") return this.elab(e[1]!, env);
    let a = e.slice(1).map((x) => this.elab(x, env));
    const bool = (): void => { for (const x of a) if (x.sort !== "Bool") throw new Error(`${head} needs Bool arguments`); };
    const promote = (): void => {
      if (a.some((x) => x.sort === "Real") && a.every((x) => x.sort === "Real" || x.sort === "Int"))
        a = a.map((x) => (x.sort === "Int" ? (x.num ? this.num(x.num, "Real") : this.mk("to_real", [x], "Real")) : x));
    };
    const chain = (f: (x: Term, y: Term) => Term): Term => {
      const cs: Term[] = [];
      for (let i = 0; i + 1 < a.length; i++) cs.push(f(a[i]!, a[i + 1]!));
      return cs.length === 1 ? cs[0]! : this.mk("and", cs, "Bool");
    };
    switch (head) {
      case "not": bool(); return this.not(a[0]!);
      case "and": case "or": bool(); return a.length === 1 ? a[0]! : this.mk(head, a, "Bool");
      case "xor": bool(); return a.reduce((x, y) => this.mk("xor", [x, y], "Bool"));
      case "=>": bool(); return a.reduceRight((r, x) => this.mk("or", [this.not(x), r], "Bool"));
      case "ite": {
        const b = a[0]!;
        a = a.slice(1);
        promote();
        if (a[0]!.sort !== a[1]!.sort) throw new Error("ite branches differ in sort");
        return this.mk("ite", [b, ...a], a[0]!.sort);
      }
      case "=": promote(); if (a.some((x) => x.sort !== a[0]!.sort)) throw new Error("= on different sorts"); return chain((x, y) => this.mk("=", [x, y], "Bool"));
      case "distinct": {
        promote();
        const cs: Term[] = [];
        a.forEach((x, i) => a.slice(i + 1).forEach((y) => cs.push(this.not(this.mk("=", [x, y], "Bool")))));
        return cs.length === 1 ? cs[0]! : this.mk("and", cs, "Bool");
      }
      case "+": case "-": case "*": case "/": case "<=": case "<": case ">=": case ">": {
        promote();
        const s = a[0]!.sort;
        if ((s !== "Int" && s !== "Real") || a.some((x) => x.sort !== s)) throw new Error(`${head} needs arithmetic arguments`);
        const neg = (x: Term): Term => (x.num ? this.num(x.num.neg(), s) : this.mk("*", [this.num(new Q(-1), s), x], s));
        if (head === "+") return a.length === 1 ? a[0]! : this.mk("+", a, s);
        if (head === "-") return a.length === 1 ? neg(a[0]!) : this.mk("+", [a[0]!, ...a.slice(1).map((x) => (x.num ? this.mk("*", [this.num(new Q(-1), s), x], s) : neg(x)))], s);
        if (head === "*") return this.mk("*", a, s);
        if (head === "/") {
          const [x, y] = [a[0]!, a[1]!];
          if (!x.num || !y.num || y.num.sgn() === 0) throw new Error("/ is supported on constants");
          return this.num(x.num.div(y.num), "Real");
        }
        const op = head === "<=" || head === ">=" ? "<=" : "<";
        return chain((x, y) => (head === "<=" || head === "<" ? this.mk(op, [x, y], "Bool") : this.mk(op, [y, x], "Bool")));
      }
      default: return this.app(head, a);
    }
  }
}

export function show(t: Term): string {
  if (t.num) return t.num.sgn() < 0 ? `(- ${t.num.abs()})` : t.num.toString();
  const name = t.op.startsWith("@") ? t.op.slice(1) : t.op;
  return t.args.length ? `(${name} ${t.args.map(show).join(" ")})` : name;
}

/** Infix rendering for the views. */
export function pretty(t: Term): string {
  if (t.num) return t.num.toString();
  const name = t.op.startsWith("@") ? t.op.slice(1) : t.op;
  if (!t.args.length) return name;
  if (t.op.startsWith("@")) return `${name}(${t.args.map(pretty).join(", ")})`;
  const p = (x: Term): string => (x.args.length > 1 && !x.op.startsWith("@") ? `(${pretty(x)})` : pretty(x));
  switch (t.op) {
    case "not": return t.args[0]!.op === "=" ? `${p(t.args[0]!.args[0]!)} ≠ ${p(t.args[0]!.args[1]!)}` : `¬${p(t.args[0]!)}`;
    case "and": return t.args.map(p).join(" ∧ ");
    case "or": return t.args.map(p).join(" ∨ ");
    case "xor": return t.args.map(p).join(" ⊕ ");
    case "<=": return t.args.map(p).join(" ≤ ");
    case "<": return t.args.map(p).join(" < ");
    case "=": return t.args.map(p).join(" = ");
    case "+": return t.args.map(p).join(" + ");
    case "*": return t.args.map(p).join("·");
    case "ite": return `if ${p(t.args[0]!)} then ${p(t.args[1]!)} else ${p(t.args[2]!)}`;
    default: return `${name}(${t.args.map(pretty).join(", ")})`;
  }
}

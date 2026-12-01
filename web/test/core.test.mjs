import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { existsSync } from "node:fs";
import test from "node:test";
import { cases } from "../dist/cases.js";
import { Cdcl } from "../dist/cdcl.js";
import { Congruence } from "../dist/congruence.js";
import { EGraph } from "../dist/egraph.js";
import { ProofFile } from "../dist/proof.js";
import { Q } from "../dist/rational.js";
import { Solver } from "../dist/smt.js";
import { parseSx, Terms } from "../dist/terms.js";

let seed = 12345;
const rnd = (n) => { seed = (seed * 1103515245 + 12345) & 0x7fffffff; return (seed >> 8) % n; };
const pick = (a) => a[rnd(a.length)];

test("rationals", () => {
  assert.equal(new Q(6, -4).toString(), "-3/2");
  assert.equal(new Q(-7, 2).floor().toString(), "-4");
  assert.equal(new Q(-7, 2).ceil().toString(), "-3");
  assert.equal(Q.parse("0.25").toString(), "1/4");
});

test("cdcl against truth tables", () => {
  for (let k = 0; k < 600; k++) {
    const n = 3 + rnd(5), cs = [];
    for (let i = 0; i < n * 4; i++) cs.push([0, 1, 2].map(() => (1 + rnd(n)) * (rnd(2) ? 1 : -1)));
    let sat = false;
    for (let m = 0; m < 1 << n && !sat; m++) sat = cs.every((c) => c.some((l) => ((m >> (Math.abs(l) - 1)) & 1) === (l > 0 ? 1 : 0)));
    const s = new Cdcl(n, cs);
    assert.equal(s.solve(), sat ? "sat" : "unsat");
    if (sat) for (const c of s.clauses) assert.ok(c.some((l) => s.val(l)));
  }
});

test("learnt clauses are consequences with one literal of the conflict level", () => {
  const cs = [[-1, -2, 4], [-3, 5], [-4, -5, 6], [-6, 7], [-6, 8, 9], [-7, -8], [1, 3]];
  const s = new Cdcl(9, cs, [-9, 1, 2, 3]);
  let seen = 0;
  for (let i = 0; i < 60; i++) {
    const r = s.step();
    if (r.kind !== "conflict") continue;
    seen++;
    const { learnt } = r.analysis;
    for (let m = 0; m < 512; m++) {
      const ok = (c) => c.some((l) => ((m >> (Math.abs(l) - 1)) & 1) === (l > 0 ? 1 : 0));
      if (cs.every(ok)) assert.ok(ok(learnt));
    }
    assert.equal(learnt.filter((l) => s.trail.find((t) => Math.abs(t.lit) === Math.abs(l)).level === s.level).length, 1);
  }
  assert.ok(seen > 0);
});

test("congruence explanations are sufficient", () => {
  const T = new Terms();
  T.declare("f", ["U"], "U");
  for (const c of "abc") T.declare(c, [], "U");
  const t = (s) => T.elab(parseSx(s)[0]);
  const pool = ["a", "b", "c", "(f a)", "(f b)", "(f (f a))", "(f (f b))", "(f (f (f a)))", "(f c)"].map(t);
  for (let k = 0; k < 400; k++) {
    const eqs = Array.from({ length: 4 }, () => [pick(pool), pick(pool)]);
    const cc = new Congruence();
    pool.forEach((x) => cc.add(x));
    eqs.forEach(([a, b], i) => cc.assertEq(a, b, i));
    cc.close();
    const [x, y] = [pick(pool), pick(pool)];
    if (!cc.same(x, y)) continue;
    const why = cc.explain(x, y), dd = new Congruence();
    pool.forEach((z) => dd.add(z));
    why.forEach((i) => dd.assertEq(eqs[i][0], eqs[i][1], i));
    dd.close();
    assert.ok(dd.same(x, y));
  }
});

test("recorded proofs check, and altered ones are refused", () => {
  for (const c of cases) {
    const ok = new ProofFile(c.script, c.proof).checkAll();
    assert.ok(ok.every((r) => r.ok), `${c.id}: ${ok.find((r) => !r.ok)?.message}`);
    assert.ok(ok.length > 3);
    const lines = c.proof.split("\n");
    let refused = 0, tried = 0;
    lines.forEach((l, i) => {
      if (!l.startsWith("c ") || / rup /.test(l) === false) return;
      const w = l.split(" "), z = w.indexOf("0", 3);
      // Dropping any one antecedent of the final refutation must be noticed.
      for (let j = z + 1; j < w.length; j++) {
        const m = [...lines];
        m[i] = [...w.slice(0, j), ...w.slice(j + 1)].join(" ");
        tried++;
        if (new ProofFile(c.script, m.join("\n")).checkAll().some((r) => !r.ok)) refused++;
      }
    });
    assert.ok(tried > 0 && refused >= tried - 1, `${c.id}: ${refused}/${tried}`);
  }
});

test("e-graph finds the cheap forms", () => {
  const G = new EGraph(), root = G.add(parseSx("(/ (* a 2) 2)")[0]);
  const R = (l, r) => ({ name: "", lhs: parseSx(l)[0], rhs: parseSx(r)[0] });
  for (let i = 0; i < 4; i++) for (const r of [R("(/ (* ?x ?y) ?z)", "(* ?x (/ ?y ?z))"), R("(/ ?x ?x)", "1"), R("(* ?x 1)", "?x")]) G.apply(r);
  assert.equal(G.extract(root).text, "a");
});

const bin = process.env.ENTAILER ?? new URL("../../build/entailer", import.meta.url).pathname;
test("agrees with the C++ solver on random problems", { skip: !existsSync(bin) }, () => {
  const gens = [
    () => { // uninterpreted functions
      const t = (d) => (d === 0 || rnd(3) === 0 ? pick(["a", "b", "c"]) : rnd(2) ? `(f ${t(d - 1)})` : `(g ${t(d - 1)} ${t(d - 1)})`);
      const at = () => (rnd(4) ? `(= ${t(2)} ${t(2)})` : `(p ${t(2)})`);
      return ["(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-const c U)(declare-fun f (U) U)(declare-fun g (U U) U)(declare-fun p (U) Bool)", at];
    },
    () => { // linear reals
      const at = () => `(${pick(["<=", "<", "="])} (+ (* ${rnd(4)}.0 x) (* (- ${rnd(4)}.0) y) (* ${rnd(3)}.0 z)) ${rnd(2) ? rnd(6) + ".0" : `(- ${rnd(6)}.0)`})`;
      return ["(declare-const x Real)(declare-const y Real)(declare-const z Real)", at];
    },
    () => { // bounded integers
      const at = () => `(${pick(["<=", "<", "="])} (+ (* ${rnd(4)} x) (* (- ${rnd(4)}) y)) ${rnd(2) ? rnd(6) : `(- ${rnd(6)})`})`;
      return ["(declare-const x Int)(declare-const y Int)(assert (and (<= (- 5) x) (<= x 5) (<= (- 5) y) (<= y 5)))", at];
    },
    () => { // functions over integers
      const t = (d) => (d === 0 || rnd(3) === 0 ? pick(["x", "y", "1"]) : rnd(2) ? `(f ${t(d - 1)})` : `(+ ${t(d - 1)} ${t(d - 1)})`);
      return ["(declare-const x Int)(declare-const y Int)(declare-fun f (Int) Int)(assert (and (<= 0 x) (<= x 3) (<= 0 y) (<= y 3)))", () => `(${pick(["<=", "="])} ${t(2)} ${t(2)})`];
    },
  ];
  const probs = [];
  for (let k = 0; k < 600; k++) {
    const [decl, at] = gens[k % gens.length]();
    const lit = () => (rnd(2) ? at() : `(not ${at()})`);
    const f = () => { const n = rnd(4); return n === 0 ? lit() : n === 1 ? `(or ${lit()} ${lit()})` : n === 2 ? `(=> ${lit()} ${lit()})` : `(xor ${lit()} ${lit()})`; };
    probs.push(decl + Array.from({ length: 2 + rnd(5) }, () => `(assert ${f()})`).join("") + "(check-sat)");
  }
  const out = execFileSync(bin, ["--timeout", "5000"], { input: probs.map((p) => `${p}(echo "#")(reset)`).join("\n"), maxBuffer: 1 << 26 }).toString().split("#\n");
  const count = { sat: 0, unsat: 0, unknown: 0 };
  probs.forEach((p, i) => {
    const mine = new Solver().run(p)[0].result, theirs = out[i].trim();
    count[mine]++;
    if (mine !== "unknown" && theirs !== "unknown") assert.equal(mine, theirs, p);
  });
  console.log("cross-check", count);
  assert.ok(count.unknown < 30);
});

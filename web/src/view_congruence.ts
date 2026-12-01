// Congruence classes merging, with the proof forest drawn as ribbons.
import { arrow, controls, el, fitText, picker, ribbon, ribbons, seal, sheet, View, wax, faint, ink } from "./canvas.js";
import { Congruence, Why } from "./congruence.js";
import { parseSx, pretty, Term, Terms } from "./terms.js";

interface Scene { title: string; eqs: string[]; neq: string }
const scenes: Scene[] = [
  { title: "f³(a) = a and f⁵(a) = a force f(a) = a", eqs: ["(= (f (f (f a))) a)", "(= (f (f (f (f (f a))))) a)"], neq: "(= (f a) a)" },
  { title: "Equal arguments, equal results", eqs: ["(= a b)", "(= b c)", "(= (f c) d)"], neq: "(= (f a) d)" },
  { title: "Two ways around a square", eqs: ["(= (f a) b)", "(= (f b) c)", "(= (f c) d)", "(= (f d) a)", "(= a c)"], neq: "(= b d)" },
];

export function congruenceView(): View {
  const canvas = el("canvas", { role: "img", "aria-label": "Terms as nodes; merged classes share a color and are joined by ribbons" });
  const log = el("ol", { class: "ledger", "aria-live": "polite" });
  let T = new Terms(), cc = new Congruence(), todo: [Term, Term][] = [], neq: [Term, Term], which = 0, verdict = "", path = new Set<string>(), edges: { a: Term; b: Term; why: Why }[] = [];
  const restart = (): void => {
    const s = scenes[which]!;
    T = new Terms();
    T.declare("f", ["U"], "U");
    for (const c of "abcd") T.declare(c, [], "U");
    cc = new Congruence();
    const eq = (x: string): [Term, Term] => { const t = T.elab(parseSx(x)[0]!); return [t.args[0]!, t.args[1]!]; };
    todo = s.eqs.map(eq);
    neq = eq(s.neq);
    [...todo, neq].flat().forEach((t) => cc.add(t));
    verdict = "";
    path = new Set();
    edges = [];
    log.replaceChildren(el("li", {}, `Charge: ${pretty(neq[0])} ≠ ${pretty(neq[1])}`));
    draw();
  };
  const note = (t: string): void => { log.append(el("li", {}, t)); };
  const step = (): boolean => {
    if (verdict) return false;
    const m = cc.nextCongruence();
    if (m) {
      cc.link(m.a, m.b, m.why);
      edges.push(m);
      note(`Congruence: ${pretty(m.a)} = ${pretty(m.b)}`);
    } else if (todo.length) {
      const [a, b] = todo.shift()!;
      const why: Why = { kind: "asserted", tag: edges.length };
      if (cc.link(a, b, why)) edges.push({ a, b, why });
      note(`Asserted: ${pretty(a)} = ${pretty(b)}`);
    } else {
      verdict = cc.same(neq[0], neq[1]) ? "unsat" : "sat";
      if (verdict === "unsat") cc.path(neq[0], neq[1]).forEach((e) => path.add(`${Math.min(e.from.id, e.to.id)}-${Math.max(e.from.id, e.to.id)}`));
      note(verdict === "unsat" ? "Verdict: the charge contradicts the classes (unsat)" : "Verdict: no contradiction (sat)");
    }
    if (!verdict && cc.same(neq[0], neq[1])) note("The two sides of the charge are now one class.");
    draw();
    return !verdict;
  };
  const draw = (): void => {
    const { g, w, h } = sheet(canvas, w375() ? 400 : 440);
    const depth = new Map<number, number>();
    for (const t of cc.terms) depth.set(t.id, t.args.length ? 1 + Math.max(...t.args.map((a) => depth.get(a.id)!)) : 0);
    const layers: Term[][] = [];
    for (const t of cc.terms) (layers[depth.get(t.id)!] ??= []).push(t);
    const pos = new Map<number, [number, number]>(), top = 34, r = Math.min(27, (h - 60) / layers.length / 2.5, w / 13);
    layers.forEach((l, d) => l.forEach((t, i) => {
      const zig = l.length === 1 ? (d % 2 ? -1 : 1) * Math.min(w * 0.2, 130) : 0;
      pos.set(t.id, [(w * (i + 1)) / (l.length + 1) + zig, h - 34 - d * ((h - top - 36) / Math.max(1, layers.length - 1))]);
    }));
    for (const t of cc.terms) for (const a of t.args) arrow(g, ...pos.get(t.id)!, ...pos.get(a.id)!, "rgba(141,122,102,.55)", r + 2);
    const roots = [...cc.classes().keys()], color = (t: Term): string => ribbons[roots.indexOf(cc.find(t)) % ribbons.length]!;
    for (const e of edges) {
      const hot = path.has(`${Math.min(e.a.id, e.b.id)}-${Math.max(e.a.id, e.b.id)}`);
      ribbon(g, ...pos.get(e.a.id)!, ...pos.get(e.b.id)!, hot ? wax : color(e.a), hot ? 6 : 3.5, 0.22);
    }
    for (const t of cc.terms) {
      const [x, y] = pos.get(t.id)!;
      seal(g, x, y, r, color(t), t.args.length ? t.op.slice(1) : pretty(t));
      g.fillStyle = ink;
      if (t.args.length) fitText(g, pretty(t), x, y + r + 9, w / Math.max(2, layers[depth.get(t.id)!]!.length) - 8, 12);
    }
    g.fillStyle = verdict === "unsat" ? wax : faint;
    fitText(g, verdict ? `verdict: ${verdict}` : `${roots.length} classes`, 12, 14, w / 2, 14, "left", "italic");
  };
  const root = el("div", {}, picker("Case", scenes.map((s) => s.title), (i) => { which = i; restart(); }), controls(step, restart), el("div", { class: "frame" }, canvas), log);
  const view = { root, draw, help: "Each seal is a term; grey arrows lead to arguments. Merged terms share a color. Ribbons are the proof forest: the crimson ones explain the contradiction." };
  restart();
  return view;
}
export const w375 = (): boolean => window.innerWidth < 600;

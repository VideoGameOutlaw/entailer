// E-graph: equality saturation round by round.
import { arrow, controls, el, faint, fitText, gold, ink, picker, ribbons, sheet, View } from "./canvas.js";
import { EGraph, Rule } from "./egraph.js";
import { parseSx, Sx } from "./terms.js";
import { w375 } from "./view_congruence.js";

const R = (name: string, l: string, r: string): Rule => ({ name, lhs: parseSx(l)[0]!, rhs: parseSx(r)[0]! });
const rules = [
  R("x·2 = x≪1", "(* ?x 2)", "(<< ?x 1)"),
  R("(x·y)/z = x·(y/z)", "(/ (* ?x ?y) ?z)", "(* ?x (/ ?y ?z))"),
  R("x/x = 1", "(/ ?x ?x)", "1"),
  R("x·1 = x", "(* ?x 1)", "?x"),
  R("x+0 = x", "(+ ?x 0)", "?x"),
  R("x−x = 0", "(- ?x ?x)", "0"),
  R("x+y = y+x", "(+ ?x ?y)", "(+ ?y ?x)"),
];
const scenes: { title: string; e: string }[] = [
  { title: "(a·2)/2", e: "(/ (* a 2) 2)" },
  { title: "(b − b) + a·1", e: "(+ (- b b) (* a 1))" },
  { title: "(a + b) − (b + a)", e: "(- (+ a b) (+ b a))" },
];

export function egraphView(): View {
  const canvas = el("canvas", { role: "img", "aria-label": "E-classes as boxes holding operators, with arrows to argument classes" });
  const log = el("ol", { class: "ledger", "aria-live": "polite" });
  let G = new EGraph(), root0 = 0, which = 0, k = 0, idle = 0;
  const restart = (): void => {
    G = new EGraph();
    const e: Sx = parseSx(scenes[which]!.e)[0]!;
    root0 = G.add(e);
    k = idle = 0;
    log.replaceChildren(el("li", {}, `Filed: ${scenes[which]!.title}`));
    draw();
  };
  const step = (): boolean => {
    if (idle >= rules.length) return false;
    // Skip rules that find nothing, so that each press shows a change.
    while (idle < rules.length) {
      const r = rules[k++ % rules.length]!, n = G.apply(r);
      if (n) {
        idle = 0;
        log.append(el("li", {}, `${r.name}: ${n} class ${n === 1 ? "merge" : "merges"}`));
        break;
      }
      idle++;
    }
    if (idle >= rules.length) {
      const b = G.extract(root0);
      log.append(el("li", {}, `Saturated. Cheapest form: ${b.text} (cost ${b.cost})`));
    }
    log.scrollTop = log.scrollHeight;
    draw();
    return idle < rules.length;
  };
  const draw = (): void => {
    const { g, w, h } = sheet(canvas, w375() ? 420 : 440);
    const best = G.extract(root0), top = G.find(root0);
    // Layer classes by shortest distance from the root class.
    const layer = new Map<number, number>([[top, 0]]), queue = [top];
    for (let i = 0; i < queue.length; i++)
      for (const n of G.nodes.get(queue[i]!)!) for (const c of n.kids) if (!layer.has(G.find(c))) { layer.set(G.find(c), layer.get(queue[i]!)! + 1); queue.push(G.find(c)); }
    const rows: number[][] = [];
    for (const [c, l] of layer) (rows[l] ??= []).push(c);
    const pos = new Map<number, [number, number]>(), bw = Math.min(150, w / Math.max(...rows.map((r) => r.length)) - 10), bh = 44;
    rows.forEach((r, l) => r.forEach((c, i) => pos.set(c, [(w * (i + 0.5)) / r.length, 64 + l * Math.min(100, (h - 110) / Math.max(1, rows.length - 1))])));
    for (const [c, [x, y]] of pos)
      G.nodes.get(c)!.forEach((n, i) => {
        const sx = x - bw / 2 + ((i + 0.5) * bw) / G.nodes.get(c)!.length;
        n.kids.forEach((kid, j) => {
          const p = pos.get(G.find(kid));
          if (!p) return;
          const hot = best.picks.get(c) === i;
          if (G.find(kid) === c) { g.strokeStyle = faint; g.beginPath(); g.arc(x + bw / 2, y, 12, -1.6, 1.6); g.stroke(); } else arrow(g, sx, y + 8, p[0] + (j - (n.kids.length - 1) / 2) * 16, p[1] - bh / 2 + 4, hot ? gold : "rgba(141,122,102,.6)", 4);
        });
      });
    let idx = 0;
    for (const [c, [x, y]] of pos) {
      g.fillStyle = "#fffaf0";
      g.strokeStyle = ribbons[idx++ % ribbons.length]!;
      g.lineWidth = c === top ? 3.5 : 1.8;
      g.beginPath();
      g.roundRect(x - bw / 2, y - bh / 2, bw, bh, 8);
      g.fill();
      g.stroke();
      const list = G.nodes.get(c)!;
      list.forEach((n, i) => {
        g.fillStyle = best.picks.get(c) === i ? gold : ink;
        fitText(g, n.op === "*" ? "·" : n.op === "<<" ? "≪" : n.op === "-" ? "−" : n.op, x - bw / 2 + ((i + 0.5) * bw) / list.length, y, bw / list.length - 4, 18, "center", best.picks.get(c) === i ? "bold" : "");
      });
    }
    g.fillStyle = faint;
    fitText(g, `${pos.size} classes · cheapest: ${best.text}`, 12, 14, w - 24, 14, "left", "italic");
  };
  const root = el("div", {}, picker("Case", scenes.map((s) => s.title), (i) => { which = i; restart(); }), controls(step, restart), el("div", { class: "frame" }, canvas), log);
  const view = { root, draw, help: "Each box is a class of equal expressions, listing its operators. Rules only add and merge. The gold choices form the cheapest expression of the top class." };
  restart();
  return view;
}

// CDCL implication graph with the first-UIP cut.
import { arrow, controls, el, faint, fitText, gold, ink, picker, seal, sheet, View, wax } from "./canvas.js";
import { Analysis, Cdcl, Clause } from "./cdcl.js";
import { w375 } from "./view_congruence.js";

interface Scene { title: string; n: number; clauses: Clause[]; order: number[] }
const scenes: Scene[] = [
  { title: "Seven clauses, one backjump", n: 9, order: [-9, 1, 2, 3], clauses: [[-1, -2, 4], [-3, 5], [-4, -5, 6], [-6, 7], [-6, 8, 9], [-7, -8], [1, 3]] },
  { title: "Pigeons: three into two", n: 6, order: [1, 4], clauses: [[1, 2], [3, 4], [5, 6], [-1, -3], [-1, -5], [-3, -5], [-2, -4], [-2, -6], [-4, -6]] },
  { title: "A chain that folds back", n: 8, order: [1, 2], clauses: [[-1, 3], [-3, 4], [-2, -4, 5], [-5, 6], [-5, 7], [-6, -7, 8], [-8, -3]] },
];

export function implicationView(): View {
  const canvas = el("canvas", { role: "img", "aria-label": "Implication graph: one column per decision level, the conflict at the right" });
  const log = el("ol", { class: "ledger", "aria-live": "polite" });
  let s: Cdcl, which = 0, hit: Analysis | null = null, over = "";
  const name = (l: number): string => `${l < 0 ? "¬" : ""}x${Math.abs(l)}`;
  const text = (c: Clause): string => c.map(name).join(" ∨ ");
  const restart = (): void => {
    const z = scenes[which]!;
    s = new Cdcl(z.n, z.clauses, z.order);
    hit = null;
    over = "";
    log.replaceChildren(el("li", {}, `${z.clauses.length} clauses: ${z.clauses.map((c) => `(${text(c)})`).join(" ")}`));
    for (let i = 0; i < 4; i++) step(); // open with something on the bench
    draw();
  };
  const step = (): boolean => {
    if (over) return false;
    const r = s.step();
    hit = null;
    let m = "";
    if (r.kind === "decide") m = `Decide ${name(r.lit)} at level ${s.level}`;
    if (r.kind === "propagate") m = `${name(r.lit)} follows from (${text(s.clauses[r.clause]!)})`;
    if (r.kind === "conflict") { hit = r.analysis; m = `Conflict in (${text(s.clauses[hit.conflict]!)}); first UIP ${name(hit.uip)}; learn (${text(hit.learnt)})`; }
    if (r.kind === "backjump") m = `Backjump to level ${r.level} and assert ${name(s.clauses[r.clause]![0]!)}`;
    if (r.kind === "sat") m = "Verdict: satisfiable";
    if (r.kind === "unsat") m = "Verdict: unsatisfiable at level 0";
    if (r.kind === "sat" || r.kind === "unsat") over = r.kind;
    log.append(el("li", {}, m));
    log.scrollTop = log.scrollHeight;
    draw();
    return !over;
  };
  const draw = (): void => {
    const { g, w, h } = sheet(canvas, w375() ? 380 : 420);
    const levels = new Map<number, number[]>();
    s.trail.forEach((x, i) => { const l = levels.get(x.level); if (l) l.push(i); else levels.set(x.level, [i]); });
    const cols = [...levels.keys()].sort((a, b) => a - b), nc = cols.length + (hit ? 1 : 0) || 1;
    const pos = new Map<number, [number, number]>(), r = Math.min(22, w / nc / 3.4, 22);
    cols.forEach((lv, c) => {
      const ids = levels.get(lv)!;
      ids.forEach((id, k) => pos.set(Math.abs(s.trail[id]!.lit), [((c + 0.5) * w) / nc + (k % 2 ? 1 : -1) * Math.min(w / nc / 6, 26) * (ids.length > 2 ? 1 : 0), 62 + (k + 0.5) * ((h - 80) / ids.length)]));
      g.fillStyle = faint;
      fitText(g, `level ${lv}`, ((c + 0.5) * w) / nc, 34, w / nc - 4, 13, "center", "italic");
      g.strokeStyle = "rgba(141,122,102,.35)";
      g.setLineDash([3, 5]);
      g.beginPath();
      g.moveTo(((c + 1) * w) / nc, 26);
      g.lineTo(((c + 1) * w) / nc, h - 8);
      g.stroke();
      g.setLineDash([]);
    });
    const conflictSide = new Set<number>(hit?.resolved ?? []);
    if (hit) {
      // Shade the conflict side of the cut.
      for (const v of conflictSide) {
        const p = pos.get(v);
        if (!p) continue;
        g.fillStyle = "rgba(156,31,43,.13)";
        g.beginPath();
        g.arc(p[0], p[1], r * 1.9, 0, 7);
        g.fill();
      }
    }
    for (const x of s.trail) {
      if (x.reason === null) continue;
      const to = pos.get(Math.abs(x.lit))!;
      for (const l of s.clauses[x.reason]!) {
        const v = Math.abs(l);
        if (v === Math.abs(x.lit)) continue;
        const from = pos.get(v);
        if (from) arrow(g, ...from, ...to, conflictSide.has(Math.abs(x.lit)) && !conflictSide.has(v) ? wax : faint, r + 2);
      }
    }
    if (hit) {
      const cx = w - w / nc / 2, cy = h / 2;
      for (const l of s.clauses[hit.conflict]!) { const p = pos.get(Math.abs(l)); if (p) arrow(g, ...p, cx, cy, wax, r + 3); }
      seal(g, cx, cy, r + 3, wax, "✕");
    }
    for (const x of s.trail) {
      const p = pos.get(Math.abs(x.lit))!, uip = hit?.uip === x.lit;
      if (uip) { g.strokeStyle = gold; g.lineWidth = 4; g.beginPath(); g.arc(p[0], p[1], r + 6, 0, 7); g.stroke(); }
      seal(g, p[0], p[1], r, uip ? gold : x.reason === null ? "#1f5f5b" : "#5b4636", name(x.lit));
    }
    g.fillStyle = ink;
    fitText(g, over ? `verdict: ${over}` : hit ? `learn ${text(hit.learnt)}` : s.trail.length ? `${s.trail.length} literals on the trail` : "press Next step to open the hearing", 12, 13, w - 24, 14, "left", "italic");
  };
  const root = el("div", {}, picker("Case", scenes.map((x) => x.title), (i) => { which = i; restart(); }), controls(step, restart), el("div", { class: "frame" }, canvas), log);
  const view = { root, draw, help: "Columns are decision levels; green seals are decisions, brown ones implied. On a conflict the shaded seals lie on the conflict side of the cut, the gold ring marks the first unique implication point, and crimson arrows cross the cut." };
  restart();
  return view;
}

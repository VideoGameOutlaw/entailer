// Simplex: the feasible region, the moving point, the tableau and the Farkas conflict.
import { controls, el, faint, fitText, gold, ink, picker, ribbons, sheet, View, wax } from "./canvas.js";
import { Delta, Q } from "./rational.js";
import { Simplex } from "./simplex.js";
import { w375 } from "./view_congruence.js";

interface Con { a: number; b: number; k: number; up: boolean; strict?: boolean }
interface Scene { title: string; cons: Con[] }
const scenes: Scene[] = [
  { title: "Four bounds that meet", cons: [{ a: 1, b: 1, k: 2, up: false }, { a: 1, b: -1, k: 1, up: true }, { a: 1, b: 3, k: 9, up: true }, { a: 1, b: 0, k: 1, up: false }] },
  { title: "Three bounds that cannot", cons: [{ a: 1, b: 1, k: 4, up: true }, { a: 1, b: -1, k: 2, up: false }, { a: 0, b: 1, k: 2, up: false }] },
  { title: "A strict edge", cons: [{ a: 1, b: 2, k: 4, up: true }, { a: 1, b: 2, k: 4, up: false, strict: true }, { a: 1, b: 0, k: 0, up: false }] },
];
const show = (c: Con): string => {
  const p = (k: number, v: string, first: boolean): string => (k === 0 ? "" : `${k < 0 ? (first ? "−" : " − ") : first ? "" : " + "}${Math.abs(k) === 1 ? "" : Math.abs(k)}${v}`);
  const l = p(c.a, "x", true);
  return `${l}${p(c.b, "y", l === "")} ${c.up ? (c.strict ? "<" : "≤") : c.strict ? ">" : "≥"} ${c.k}`;
};

export function tableauView(): View {
  const canvas = el("canvas", { role: "img", "aria-label": "Constraint lines in the plane with the current simplex point" });
  const table = el("div", { class: "tableau" });
  const log = el("ol", { class: "ledger", "aria-live": "polite" });
  let S: Simplex, which = 0, next = 0, over = "", trail: [number, number][] = [], blame: number[] = [];
  const restart = (): void => {
    S = new Simplex();
    S.newVar("x");
    S.newVar("y");
    next = 0;
    over = "";
    blame = [];
    trail = [[0, 0]];
    log.replaceChildren(el("li", {}, "The point starts at the origin with no bounds."));
    step();
    step();
  };
  const step = (): boolean => {
    if (over) return false;
    const cons = scenes[which]!.cons;
    const bad = S.violated();
    let m = "";
    if (bad) {
      const r = S.step();
      if (r.kind === "pivot") m = `Pivot: ${S.names[r.leave]} leaves the basis, ${S.names[r.enter]} enters`;
      if (r.kind === "conflict") {
        over = "unsat";
        blame = r.farkas.map((f) => f.tag);
        m = `No column can help row ${S.names[r.row]}. Farkas: ${r.farkas.map((f) => `${f.k} × (${show(cons[f.tag]!)})`).join(" + ")}`;
      }
    } else if (next < cons.length) {
      const c = cons[next]!;
      const f = new Map<number, Q>();
      if (c.a) f.set(0, new Q(c.a));
      if (c.b) f.set(1, new Q(c.b));
      const v = S.slack(f, `s${next + 1}`);
      const clash = S.assert(v, c.up, new Delta(new Q(c.k), c.strict ? new Q(c.up ? -1 : 1) : Q.zero), next);
      m = `Bound entered: ${show(c)}${f.size > 1 ? ` on ${S.names[v]}` : ""}`;
      if (clash) { over = "unsat"; blame = clash.map((x) => x.tag); m += ", which clashes with the opposite bound"; }
      next++;
    } else {
      over = "sat";
      const v = S.concrete();
      m = `All bounds hold at x = ${v[0]}, y = ${v[1]}`;
    }
    const v = S.beta;
    trail.push([Number(v[0]!.r.n) / Number(v[0]!.r.d), Number(v[1]!.r.n) / Number(v[1]!.r.d)]);
    log.append(el("li", {}, m));
    log.scrollTop = log.scrollHeight;
    draw();
    return !over;
  };
  const draw = (): void => {
    const { g, w, h } = sheet(canvas, w375() ? 300 : 360);
    const u = Math.min(w, h) / 9, ox = w / 2 - 2 * u, oy = h / 2 + 1.6 * u;
    const X = (x: number): number => ox + x * u, Y = (y: number): number => oy - y * u;
    const cons = scenes[which]!.cons.slice(0, next);
    // Shade the region by testing a grid of cells.
    g.fillStyle = "rgba(31,95,91,.16)";
    const q = 6;
    if (cons.length)
      for (let px = 0; px < w; px += q)
        for (let py = 0; py < h; py += q) {
          const x = (px + q / 2 - ox) / u, y = (oy - py - q / 2) / u;
          if (cons.every((c) => (c.up ? c.a * x + c.b * y <= c.k : c.a * x + c.b * y >= c.k))) g.fillRect(px, py, q, q);
        }
    g.strokeStyle = faint;
    g.lineWidth = 1;
    g.beginPath();
    g.moveTo(0, oy);
    g.lineTo(w, oy);
    g.moveTo(ox, 0);
    g.lineTo(ox, h);
    g.stroke();
    g.fillStyle = faint;
    for (let i = -4; i <= 8; i++) {
      if (i === 0) continue;
      fitText(g, String(i), X(i), oy + 9, 20, 10);
      fitText(g, String(i), ox - 9, Y(i), 20, 10);
    }
    cons.forEach((c, i) => {
      const n = Math.hypot(c.a, c.b), px = (c.a * c.k) / n / n, py = (c.b * c.k) / n / n, dx = -c.b / n, dy = c.a / n;
      g.strokeStyle = blame.includes(i) ? wax : ribbons[(i + 1) % ribbons.length]!;
      g.lineWidth = blame.includes(i) ? 4 : 2.2;
      g.setLineDash(c.strict ? [7, 5] : []);
      g.beginPath();
      g.moveTo(X(px - 20 * dx), Y(py - 20 * dy));
      g.lineTo(X(px + 20 * dx), Y(py + 20 * dy));
      g.stroke();
      g.setLineDash([]);
    });
    g.strokeStyle = gold;
    g.lineWidth = 2;
    g.beginPath();
    trail.forEach(([x, y], i) => (i ? g.lineTo(X(x), Y(y)) : g.moveTo(X(x), Y(y))));
    g.stroke();
    const [x, y] = trail[trail.length - 1]!;
    g.fillStyle = over === "unsat" ? wax : gold;
    g.beginPath();
    g.arc(X(x), Y(y), 7, 0, 7);
    g.fill();
    g.fillStyle = ink;
    fitText(g, over ? `verdict: ${over}` : `point (${S.beta[0]}, ${S.beta[1]})`, 12, 14, w - 24, 14, "left", "italic");
    const head = el("tr", {}, el("th", { scope: "col" }, "variable"), el("th", { scope: "col" }, "low"), el("th", { scope: "col" }, "value"), el("th", { scope: "col" }, "high"), el("th", { scope: "col" }, "row"));
    const body = S.names.map((n, v) => {
      const r = S.rows.get(v), b = S.beta[v]!, lo = S.lo[v], hi = S.hi[v];
      const out = (lo && b.cmp(lo.at) < 0) || (hi && b.cmp(hi.at) > 0);
      const row = r ? [...r].sort((p, t) => p[0] - t[0]).map(([x2, c]) => `${c.eq(Q.one) ? "" : c.eq(new Q(-1)) ? "−" : c.toString().replace("-", "−")}${S.names[x2]}`).join(" + ").replace(/\+ −/g, "− ") : "nonbasic";
      return el("tr", out ? { class: "breach" } : {}, el("th", { scope: "row" }, n), el("td", {}, lo ? lo.at.toString() : "−∞"), el("td", {}, b.toString()), el("td", {}, hi ? hi.at.toString() : "∞"), el("td", {}, row));
    });
    table.replaceChildren(el("table", {}, el("thead", {}, head), el("tbody", {}, ...body)));
  };
  const root = el("div", {}, picker("Case", scenes.map((s) => s.title), (i) => { which = i; restart(); }), controls(step, restart), el("div", { class: "frame" }, canvas), table, log);
  const view = { root, draw, help: "Bounds arrive one at a time. A row marked in crimson breaks a bound and is repaired by a pivot; when no column can move, the bounds with Farkas multipliers add up to a contradiction. δ is an infinitesimal that encodes strict bounds." };
  restart();
  return view;
}

// Proof explorer: dependency graph, step detail, checking and forgery.
import { cases } from "./cases.js";
import { el, faint, fitText, gold, ink, picker, sheet, View, wax } from "./canvas.js";
import { ProofFile, Report, Step } from "./proof.js";
import { pretty } from "./terms.js";
import { w375 } from "./view_congruence.js";

const forged = (proof: string): { text: string; what: string } => {
  const lines = proof.split("\n");
  const i = lines.findIndex((l) => / la .* 0 .*\d/.test(l)), j = lines.findIndex((l) => / euf /.test(l));
  if (i >= 0) { lines[i] = lines[i]!.replace(/\S+$/, (x) => String(Number(x) + 3)); return { text: lines.join("\n"), what: "a Farkas multiplier was altered" }; }
  if (j >= 0) { const w = lines[j]!.split(" "); w.splice(w.length - 2, 1); lines[j] = w.join(" "); return { text: lines.join("\n"), what: "a premise was struck from a congruence step" }; }
  const k = lines.map((l) => / rup /.test(l)).lastIndexOf(true);
  const w = lines[k]!.split(" ");
  w.pop();
  lines[k] = w.join(" ");
  return { text: lines.join("\n"), what: "the last antecedent was removed" };
};

export function proofView(): View {
  const canvas = el("canvas", { role: "img", "aria-label": "Proof steps as seals; lines connect each step to its antecedents" });
  const list = el("ol", { class: "steps" }), detail = el("div", { class: "detail", "aria-live": "polite" }), verdict = el("p", { class: "verdict", role: "status" });
  let file: ProofFile, reports: Report[] = [], which = 0, forge = false, sel = 0;
  const lit = (l: number): string => { try { return pretty(file.litTerm(l)); } catch { return `?${l}`; } };
  const clause = (s: Step): string => (s.lits.length ? s.lits.map(lit).join("  ∨  ") : "⊥ (the empty clause)");
  const load = (): void => {
    const c = cases[which]!, f = forge ? forged(c.proof) : { text: c.proof, what: "" };
    file = new ProofFile(c.script, f.text);
    reports = file.checkAll();
    sel = forge ? Math.max(0, reports.findIndex((r) => !r.ok)) : reports.length - 1;
    const bad = reports.filter((r) => !r.ok).length;
    verdict.textContent = bad ? `Rejected: ${f.what}; ${bad} ${bad === 1 ? "step fails" : "steps fail"}.` : `Accepted: all ${reports.length} steps verified in this page.`;
    verdict.className = `verdict ${bad ? "bad" : "good"}`;
    list.replaceChildren(...reports.map((r, i) => {
      const b = el("button", { type: "button" }, `${r.ok ? "✓" : "✗"} ${r.step.id} ${r.step.rule}`);
      b.onclick = () => { sel = i; show(); };
      return el("li", {}, b);
    }));
    show();
  };
  const show = (): void => {
    const r = reports[sel]!;
    [...list.children].forEach((li, i) => (li.firstElementChild as HTMLElement).setAttribute("aria-current", String(i === sel)));
    detail.replaceChildren(
      el("h3", {}, `Step ${r.step.id}: ${r.step.rule}`),
      el("p", { class: "clause" }, clause(r.step)),
      el("p", {}, r.message),
      ...(r.detail.length ? [el("ul", {}, ...r.detail.map((d) => el("li", {}, d)))] : []),
      el("code", {}, r.step.raw));
    draw();
  };
  const draw = (): void => {
    const { g, w, h } = sheet(canvas, w375() ? 260 : 300);
    const depth = new Map<number, number>();
    for (const r of reports) depth.set(r.step.id, r.step.hints.length ? 1 + Math.max(...r.step.hints.map((x) => depth.get(x) ?? 0)) : 0);
    const rows: Report[][] = [];
    for (const r of reports) (rows[depth.get(r.step.id)!] ??= []).push(r);
    const pos = new Map<number, [number, number]>();
    rows.forEach((row, d) => row.forEach((r, i) => pos.set(r.step.id, [(w * (i + 0.5)) / row.length, 44 + d * ((h - 84) / Math.max(1, rows.length - 1)) + (rows[d]!.length > 6 ? (i % 2) * 16 : 0)])));
    const cur = reports[sel]!.step;
    for (const r of reports)
      for (const x of r.step.hints) {
        const a = pos.get(x), b = pos.get(r.step.id)!;
        if (!a) continue;
        g.strokeStyle = r.step === cur ? gold : "rgba(141,122,102,.5)";
        g.lineWidth = r.step === cur ? 2.4 : 1.2;
        g.beginPath();
        g.moveTo(...a);
        g.bezierCurveTo(a[0], (a[1] + b[1]) / 2, b[0], (a[1] + b[1]) / 2, ...b);
        g.stroke();
      }
    const colors: Record<string, string> = { input: "#5b4636", cnf: "#8d7a66", rup: "#1f5f5b", la: "#b07d1e", euf: "#4a3a8c", trich: "#b07d1e" };
    for (const r of reports) {
      const [x, y] = pos.get(r.step.id)!;
      g.fillStyle = r.ok ? colors[r.step.rule] ?? "#5b4636" : wax;
      g.beginPath();
      g.arc(x, y, r.step === cur ? 12 : 9, 0, 7);
      g.fill();
      g.fillStyle = "#fff8ea";
      fitText(g, r.ok ? String(r.step.id) : "✕", x, y + 0.5, 17, 10);
    }
    g.fillStyle = ink;
    fitText(g, "premises and lemmas", 10, 14, w / 2 - 10, 12, "left", "italic");
    g.fillStyle = faint;
    fitText(g, "⊥", w - 12, h - 12, 20, 14, "right");
  };
  const box = el("input", { type: "checkbox" });
  box.onchange = () => { forge = box.checked; load(); };
  const root = el("div", {}, picker("Record", cases.map((c) => c.title), (i) => { which = i; load(); }), el("label", { class: "pick" }, box, " Tamper with this record"), verdict, el("div", { class: "frame" }, canvas), el("div", { class: "split" }, list, detail));
  load();
  return { root, draw, help: "These records were written by the C++ solver. The page re-checks every step: unit propagation along antecedents, Farkas sums, and congruence closure. Tamper with a record and the court must refuse it." };
}

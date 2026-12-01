// Free-form input for the TypeScript core.
import { el, faint, fitText, gold, sheet, seal, View, wax } from "./canvas.js";
import { Solver, Verdict } from "./smt.js";

const sample = `; Functions over integers: is this consistent?
(declare-fun f (Int) Int)
(declare-const x Int)
(declare-const y Int)
(assert (and (<= x y) (<= y x)))
(assert (not (= (f x) (f y))))
(check-sat)`;

export function petitionView(): View {
  const canvas = el("canvas", { role: "img", "aria-label": "Seal showing the verdict" });
  const area = el("textarea", { rows: "11", spellcheck: "false", "aria-label": "SMT-LIB text", autocapitalize: "off" });
  area.value = sample;
  const out = el("pre", { class: "answer", role: "status" });
  let last: Verdict[] = [];
  const solve = (): void => {
    const t0 = performance.now();
    try {
      const s = new Solver();
      last = s.run(area.value);
      out.textContent = last.length
        ? last.map((v) => `${v.result}  (${v.note})${v.values.length ? "\n" + v.values.map(([a, b]) => `  ${a} = ${b}`).join("\n") : ""}`).join("\n") + `\n${(performance.now() - t0).toFixed(1)} ms`
        : "no (check-sat) in the petition";
    } catch (e) {
      last = [];
      out.textContent = `refused: ${(e as Error).message}`;
    }
    draw();
  };
  const go = el("button", { type: "button", class: "primary" }, "Submit petition");
  go.onclick = solve;
  area.addEventListener("keydown", (e) => { if (e.key === "Enter" && (e.ctrlKey || e.metaKey)) solve(); });
  const draw = (): void => {
    const { g, w, h } = sheet(canvas, 130);
    const v = last[last.length - 1]?.result ?? "pending";
    seal(g, w / 2, h / 2 - 6, 42, v === "unsat" ? wax : v === "sat" ? "#1f5f5b" : gold, v);
    g.fillStyle = faint;
    fitText(g, v === "unsat" ? "no interpretation satisfies the petition" : v === "sat" ? "an interpretation is entered below" : "awaiting a verdict", w / 2, h - 14, w - 20, 13, "center", "italic");
  };
  const root = el("div", {}, area, el("div", { class: "controls" }, go), el("div", { class: "frame" }, canvas), out);
  solve();
  return { root, draw, help: "The small TypeScript core handles Boolean structure, uninterpreted functions and linear arithmetic over Int and Real. Ctrl+Enter submits." };
}

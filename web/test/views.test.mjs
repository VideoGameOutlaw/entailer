// Runs every view against a recording canvas at phone and desktop widths: each must draw, in bounds.
import assert from "node:assert/strict";
import test from "node:test";

let width = 375;
const calls = [];
class Node_ {
  constructor(tag) { this.tag = tag; this.children = []; this.style = {}; this.attrs = {}; this.dataset = {}; this.className = ""; this._t = ""; this.value = "0"; this.isConnected = true; this.handlers = {}; }
  append(...k) { for (const c of k) { const n = typeof c === "string" ? Object.assign(new Node_("#text"), { _t: c }) : c; n.parentElement = this; this.children.push(n); } }
  replaceChildren(...k) { this.children = []; this.append(...k); }
  setAttribute(k, v) { this.attrs[k] = v; if (k.startsWith("data-")) this.dataset[k.slice(5)] = v; }
  addEventListener(k, f) { this.handlers[k] = f; }
  querySelectorAll() { return this.children; }
  focus() {}
  get firstElementChild() { return this.children[0]; }
  get textContent() { return this._t + this.children.map((c) => c.textContent).join(""); }
  set textContent(v) { this._t = v; this.children = []; }
  get clientWidth() { return width - 24; }
  getContext() {
    const rec = (n) => (...a) => { calls.push([n, a, this.w2d]); };
    const g = { measureText: (t) => ({ width: t.length * parseFloat(/([\d.]+)px/.exec(g.font)?.[1] ?? 12) * 0.5 }) };
    for (const n of ["setTransform", "fillRect", "beginPath", "moveTo", "lineTo", "stroke", "fill", "arc", "quadraticCurveTo", "bezierCurveTo", "fillText", "setLineDash", "roundRect", "strokeRect"]) g[n] = rec(n);
    return g;
  }
}
globalThis.document = { createElement: (t) => new Node_(t) };
globalThis.window = { devicePixelRatio: 2, get innerWidth() { return width; }, setInterval: () => 0 };

const mods = {
  congruence: (await import("../dist/view_congruence.js")).congruenceView,
  tableau: (await import("../dist/view_tableau.js")).tableauView,
  implication: (await import("../dist/view_implication.js")).implicationView,
  egraph: (await import("../dist/view_egraph.js")).egraphView,
  proofs: (await import("../dist/view_proof.js")).proofView,
  petition: (await import("../dist/view_petition.js")).petitionView,
};
const find = (n, p) => (p(n) ? [n] : []).concat(...n.children.map((c) => find(c, p)));

for (const [name, make] of Object.entries(mods))
  for (const w of [375, 1024])
    test(`${name} at ${w}px`, () => {
      width = w;
      const v = make();
      const check = (what) => {
        calls.length = 0;
        v.draw();
        const marks = calls.filter(([n]) => ["arc", "lineTo", "roundRect", "bezierCurveTo"].includes(n)).length;
        const texts = calls.filter(([n]) => n === "fillText");
        assert.ok(marks > 15 && texts.length > 0, `${what}: ${marks} marks, ${texts.length} texts`);
        for (const [, [t, x, y]] of texts) assert.ok(Number.isFinite(x) && Number.isFinite(y), `bad position for ${t}`);
        for (const [n, a] of calls) if (n === "arc") assert.ok(a[2] > 0 && Number.isFinite(a[0]), "bad arc");
        const seals = texts.filter(([, [, x]]) => x >= 0 && x <= w);
        assert.ok(seals.length >= texts.length * 0.7, `${what}: most labels lie inside the sheet`);
      };
      check("start");
      const selects = find(v.root, (n) => n.tag === "select"), next = find(v.root, (n) => n.tag === "button" && n.textContent === "Next step")[0];
      for (const i of selects.length ? [0, 1, 2] : [0]) {
        if (selects.length) { selects[0].value = String(i); selects[0].onchange(); }
        for (let k = 0; next && k < 30; k++) next.onclick();
        check(`case ${i}`);
        if (next) assert.match(v.root.textContent, /Verdict|All bounds hold|Farkas|clash|Saturated/);
      }
      if (name === "proofs") {
        assert.match(v.root.textContent, /Accepted: all/);
        const box = find(v.root, (n) => n.tag === "input")[0];
        for (const i of [0, 1, 2, 3]) {
          selects[0].value = String(i);
          selects[0].onchange();
          box.checked = true;
          box.onchange();
          assert.match(v.root.textContent, /Rejected/);
          box.checked = false;
          box.onchange();
          assert.match(v.root.textContent, /Accepted/);
        }
      }
      if (name === "petition") assert.match(v.root.textContent, /^[\s\S]*unsat/);
    });

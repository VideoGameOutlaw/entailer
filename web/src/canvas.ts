// Canvas helpers: high-density sizing, the palette and text that fits.
export const ink = "#2b1d16", faint = "#8d7a66", rule = "#cdb995", paper = "#fbf4e3", wax = "#9c1f2b", gold = "#b07d1e";
export const ribbons = ["#9c1f2b", "#1f5f5b", "#b07d1e", "#4a3a8c", "#3f6b2a", "#a6527a", "#2f5f94", "#7a4a1d"];

export interface Sheet { g: CanvasRenderingContext2D; w: number; h: number }

export function sheet(c: HTMLCanvasElement, height: number): Sheet {
  const w = Math.max(240, Math.floor(c.parentElement!.clientWidth)), d = window.devicePixelRatio || 1;
  c.style.width = `${w}px`;
  c.style.height = `${height}px`;
  c.width = Math.round(w * d);
  c.height = Math.round(height * d);
  const g = c.getContext("2d")!;
  g.setTransform(d, 0, 0, d, 0, 0);
  g.fillStyle = paper;
  g.fillRect(0, 0, w, height);
  // Ledger lines
  g.strokeStyle = "rgba(176,125,30,.18)";
  g.lineWidth = 1;
  for (let y = 24.5; y < height; y += 24) { g.beginPath(); g.moveTo(0, y); g.lineTo(w, y); g.stroke(); }
  return { g, w, h: height };
}

export function fitText(g: CanvasRenderingContext2D, t: string, x: number, y: number, max: number, size = 13, align: CanvasTextAlign = "center", style = ""): void {
  let s = size;
  g.textAlign = align;
  g.textBaseline = "middle";
  do g.font = `${style} ${s}px "Iowan Old Style", Palatino, Georgia, serif`; while (g.measureText(t).width > max && --s > 8);
  if (g.measureText(t).width > max) {
    while (t.length > 1 && g.measureText(`${t}…`).width > max) t = t.slice(0, -1);
    t += "…";
  }
  g.fillText(t, x, y);
}

/** A wax seal: an irregular disc with a lighter inner ring. */
export function seal(g: CanvasRenderingContext2D, x: number, y: number, r: number, color: string, label: string): void {
  g.beginPath();
  for (let i = 0; i <= 36; i++) {
    const a = (i / 36) * Math.PI * 2, q = r * (1 + 0.05 * Math.sin(5 * a + x) + 0.03 * Math.sin(9 * a));
    if (i) g.lineTo(x + q * Math.cos(a), y + q * Math.sin(a)); else g.moveTo(x + q * Math.cos(a), y + q * Math.sin(a));
  }
  g.fillStyle = color;
  g.fill();
  g.strokeStyle = "rgba(255,255,255,.35)";
  g.lineWidth = 1.2;
  g.beginPath();
  g.arc(x, y, r * 0.76, 0, 7);
  g.stroke();
  g.fillStyle = "#fff8ea";
  fitText(g, label, x, y + 0.5, r * 1.4, Math.min(14, r));
}

export function ribbon(g: CanvasRenderingContext2D, x1: number, y1: number, x2: number, y2: number, color: string, width = 3, bend = 0.18): void {
  const mx = (x1 + x2) / 2 - (y2 - y1) * bend, my = (y1 + y2) / 2 + (x2 - x1) * bend;
  g.strokeStyle = color;
  g.lineWidth = width;
  g.lineCap = "round";
  g.beginPath();
  g.moveTo(x1, y1);
  g.quadraticCurveTo(mx, my, x2, y2);
  g.stroke();
}

export function arrow(g: CanvasRenderingContext2D, x1: number, y1: number, x2: number, y2: number, color: string, pad: number): void {
  const d = Math.hypot(x2 - x1, y2 - y1) || 1, ux = (x2 - x1) / d, uy = (y2 - y1) / d;
  const ax = x1 + ux * pad, ay = y1 + uy * pad, bx = x2 - ux * pad, by = y2 - uy * pad;
  g.strokeStyle = g.fillStyle = color;
  g.lineWidth = 1.4;
  g.beginPath();
  g.moveTo(ax, ay);
  g.lineTo(bx, by);
  g.stroke();
  g.beginPath();
  g.moveTo(bx, by);
  g.lineTo(bx - 7 * ux + 3.5 * uy, by - 7 * uy - 3.5 * ux);
  g.lineTo(bx - 7 * ux - 3.5 * uy, by - 7 * uy + 3.5 * ux);
  g.fill();
}

export function el<K extends keyof HTMLElementTagNameMap>(tag: K, attrs: Record<string, string> = {}, ...kids: (Node | string)[]): HTMLElementTagNameMap[K] {
  const e = document.createElement(tag);
  for (const [k, v] of Object.entries(attrs)) e.setAttribute(k, v);
  e.append(...kids);
  return e;
}

export interface View { root: HTMLElement; draw(): void; help: string }

/** Buttons shared by the stepping views. */
export function controls(step: () => boolean, restart: () => void): HTMLElement {
  const run = el("button", { type: "button" }, "Proceed");
  let timer = 0;
  const stop = (): void => { clearInterval(timer); timer = 0; run.textContent = "Proceed"; };
  run.onclick = () => {
    if (timer) { stop(); return; }
    run.textContent = "Adjourn";
    timer = window.setInterval(() => { if (!step() || !run.isConnected) stop(); }, 700);
  };
  const one = el("button", { type: "button", class: "primary" }, "Next step");
  one.onclick = () => { stop(); step(); };
  const again = el("button", { type: "button" }, "Rehear");
  again.onclick = () => { stop(); restart(); };
  return el("div", { class: "controls" }, one, run, again);
}

export function picker(label: string, names: string[], pick: (i: number) => void): HTMLElement {
  const s = el("select");
  names.forEach((n, i) => s.append(el("option", { value: String(i) }, n)));
  s.onchange = () => pick(Number(s.value));
  return el("label", { class: "pick" }, `${label} `, s);
}

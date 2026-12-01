import { el, View } from "./canvas.js";
import { congruenceView } from "./view_congruence.js";
import { egraphView } from "./view_egraph.js";
import { implicationView } from "./view_implication.js";
import { petitionView } from "./view_petition.js";
import { proofView } from "./view_proof.js";
import { tableauView } from "./view_tableau.js";

const rooms: { id: string; name: string; make: () => View }[] = [
  { id: "congruence", name: "Congruence", make: congruenceView },
  { id: "tableau", name: "Tableau", make: tableauView },
  { id: "implication", name: "Implication", make: implicationView },
  { id: "egraph", name: "E-graph", make: egraphView },
  { id: "proofs", name: "Proofs", make: proofView },
  { id: "petition", name: "Petition", make: petitionView },
];
const tabs = document.getElementById("tabs")!, panel = document.getElementById("panel")!;
const built = new Map<string, View>();
let current: View | null = null;

function open(id: string, focus = false): void {
  const r = rooms.find((x) => x.id === id) ?? rooms[0]!;
  let v = built.get(r.id);
  for (const b of tabs.querySelectorAll("button")) {
    const on = b.dataset["id"] === r.id;
    b.setAttribute("aria-selected", String(on));
    b.tabIndex = on ? 0 : -1;
    if (on && focus) b.focus();
  }
  if (!v) {
    v = r.make();
    built.set(r.id, v);
  }
  panel.replaceChildren(el("p", { class: "help" }, v.help), v.root);
  panel.setAttribute("aria-labelledby", `tab-${r.id}`);
  current = v;
  v.draw();
  if (location.hash !== `#${r.id}`) history.replaceState(null, "", `#${r.id}`);
}

for (const r of rooms) {
  const b = el("button", { type: "button", role: "tab", id: `tab-${r.id}`, "data-id": r.id, "aria-controls": "panel" }, r.name);
  b.onclick = () => open(r.id);
  tabs.append(b);
}
tabs.addEventListener("keydown", (e) => {
  const i = rooms.findIndex((r) => r.id === (document.activeElement as HTMLElement).dataset["id"]);
  const n = rooms.length;
  const to = e.key === "ArrowRight" ? (i + 1) % n : e.key === "ArrowLeft" ? (i + n - 1) % n : e.key === "Home" ? 0 : e.key === "End" ? n - 1 : -1;
  if (i < 0 || to < 0) return;
  e.preventDefault();
  open(rooms[to]!.id, true);
});
window.addEventListener("resize", () => current?.draw());
window.addEventListener("hashchange", () => {
  const id = location.hash.slice(1);
  if (rooms.some((r) => r.id === id)) open(id);
});
open(location.hash.slice(1));

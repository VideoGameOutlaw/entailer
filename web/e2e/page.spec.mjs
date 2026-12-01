// Browser checks for CI: every view at 375 and 1024 px, no sideways overflow, keyboard tabs, drawn pixels.
import assert from "node:assert/strict";
import { createReadStream, existsSync } from "node:fs";
import { createServer } from "node:http";
import { extname, join } from "node:path";
import { chromium } from "playwright";

const root = new URL("..", import.meta.url).pathname;
const types = { ".html": "text/html", ".js": "text/javascript", ".css": "text/css" };
const server = createServer((q, r) => {
  const f = join(root, q.url === "/" ? "index.html" : q.url.split("?")[0]);
  if (!f.startsWith(root) || !existsSync(f)) { r.writeHead(404).end(); return; }
  r.writeHead(200, { "content-type": types[extname(f)] ?? "application/octet-stream" });
  createReadStream(f).pipe(r);
}).listen(0);
const url = `http://127.0.0.1:${server.address().port}/`;
const browser = await chromium.launch();
try {
  for (const width of [375, 1024]) {
    const page = await browser.newPage({ viewport: { width, height: 800 } });
    const errors = [];
    page.on("pageerror", (e) => errors.push(e.message));
    await page.goto(url);
    for (let i = 0; i < 6; i++) {
      const id = await page.locator('[role=tab][aria-selected=true]').getAttribute("data-id");
      const next = page.getByRole("button", { name: "Next step" });
      if (await next.count()) for (let k = 0; k < 8; k++) await next.click();
      const overflow = await page.evaluate(() => document.documentElement.scrollWidth - document.documentElement.clientWidth);
      assert.ok(overflow <= 0, `${id} overflows by ${overflow}px at ${width}`);
      const colors = await page.evaluate(() => {
        const c = document.querySelector("#panel canvas"), d = c.getContext("2d").getImageData(0, 0, c.width, c.height).data, s = new Set();
        for (let k = 0; k < d.length; k += 4) s.add((d[k] << 16) | (d[k + 1] << 8) | d[k + 2]);
        return s.size;
      });
      assert.ok(colors > 10, `${id} drew only ${colors} colors at ${width}`);
      await page.locator('[role=tab][aria-selected=true]').focus();
      await page.keyboard.press("ArrowRight");
    }
    assert.deepEqual(errors, []);
    await page.close();
  }
  console.log("page checks passed");
} finally {
  await browser.close();
  server.close();
}

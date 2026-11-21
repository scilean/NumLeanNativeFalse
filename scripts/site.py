#!/usr/bin/env python3
"""The overview of the runs: one self-contained HTML page from results/*.json.

    python3 scripts/site.py                 writes _site/index.html (a whole document, for GitHub Pages)
    python3 scripts/site.py --body FILE     writes only the page content (no <html>, <head>, <body>)

No dependencies. The page holds its data; it loads nothing but two fonts.
"""
import glob
import json
import os
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


def field(lines, key):
    for line in lines:
        if line.startswith(key + ":"):
            return line[len(key) + 1:].strip()
    return ""


def load():
    runs, tests, cells = [], [], {}
    seen = {}
    for path in sorted(glob.glob(os.path.join(ROOT, "results", "*.json"))):
        with open(path) as f:
            d = json.load(f)
        env = d.get("environment", {})
        dev, host, build = env.get("device", {}), env.get("host", {}), env.get("build", {})
        sel = dev.get("selected", [])
        rid = os.path.basename(path)[:-5]
        pk = build.get("packages", {})
        runs.append({
            "id": rid,
            "device": field(sel, "device") or rid,
            "platform": field(sel, "platform"),
            "version": field(sel, "version"),
            "divsqrt": field(sel, "fp32 correctly rounded divide/sqrt"),
            "maxgroup": field(sel, "max work-group size"),
            "fma": field(sel, "fma in reductions"),
            "driver": dev.get("nvidia_driver", ""),
            "cpu": host.get("cpu", ""),
            "system": host.get("system", ""),
            "libc": host.get("c_library", "") or host.get("c_library_ldd", ""),
            "cc": build.get("cc", ""),
            "leanc": build.get("leanc", "").split(" (")[0],
            "lean": build.get("lean", ""),
            "flags": build.get("flags", ""),
            "rev": build.get("NumLeanFalse", "")[:8],
            "modified": bool(build.get("NumLeanFalse_modified", False)),
            "kernel": pk.get("NumLeanKernel", "")[:8],
            "opencl": pk.get("NumLeanOpenCL", "")[:8],
            "numlean": pk.get("NumLean", "")[:8],
            "date": env.get("date", ""),
            "fuzz": d.get("arguments", {}).get("fuzz", ""),
            "seed": d.get("arguments", {}).get("seed", ""),
        })
        for t in d.get("tests", []):
            name = t["name"]
            if name not in seen:
                seen[name] = True
                tests.append({k: t.get(k, "") for k in
                              ("name", "target", "breaks", "layer", "layer_name", "doc", "assumes")})
            detail = t.get("detail", "")
            if len(detail) > 2400:
                detail = detail[:2400] + "\n… (cut; the whole text is in the result file)"
            cells.setdefault(name, {})[rid] = {"o": t.get("outcome", ""), "d": detail}
    return {"runs": runs, "tests": tests, "cells": cells}


PAGE = r"""<title>NumLeanFalse</title>
<meta name="claude:viewport-fit-sides" content="cover">
<link rel="stylesheet" href="https://fonts.googleapis.com/css2?family=IBM+Plex+Mono:wght@400;500;600&family=IBM+Plex+Sans:wght@400;500;600&display=swap">
<style>
/* Layout: a lab register. A short statement, the runs as columns of one matrix (tests down, machines across),
   the cell is the verdict; everything else is detail on demand. */
:root {
  --bg: #f6f6f9; --surface: #ffffff; --sunk: #eeeef3; --line: #dcdce6; --fg: #1b1b26; --dim: #5d5d70;
  --accent: #3a3fa8;
  --holds: #1f7a5c; --holds-bg: #e3f3ec;
  --false: #b3261e; --false-bg: #fbe6e3;
  --wait: #8a5a00; --wait-bg: #fbefd2;
  --skip: #6b6b7c; --skip-bg: #ececf1;
  --sans: "IBM Plex Sans", system-ui, -apple-system, "Segoe UI", sans-serif;
  --mono: "IBM Plex Mono", ui-monospace, "SF Mono", Menlo, Consolas, monospace;
}
@media (prefers-color-scheme: dark) { :root:not([data-theme="light"]) {
  --bg: #14141b; --surface: #1c1c26; --sunk: #232330; --line: #33334a; --fg: #e8e8f0; --dim: #a0a0b6;
  --accent: #a3a8ff;
  --holds: #6fd3ae; --holds-bg: #17352c;
  --false: #ff9a8f; --false-bg: #45201d;
  --wait: #f0c56a; --wait-bg: #3d3016;
  --skip: #a0a0b6; --skip-bg: #2a2a38;
  color-scheme: dark } }
:root[data-theme="dark"] {
  --bg: #14141b; --surface: #1c1c26; --sunk: #232330; --line: #33334a; --fg: #e8e8f0; --dim: #a0a0b6;
  --accent: #a3a8ff;
  --holds: #6fd3ae; --holds-bg: #17352c;
  --false: #ff9a8f; --false-bg: #45201d;
  --wait: #f0c56a; --wait-bg: #3d3016;
  --skip: #a0a0b6; --skip-bg: #2a2a38;
  color-scheme: dark }
body { background: var(--bg); color: var(--fg); font-family: var(--sans); font-size: 15px; line-height: 1.5; }
.wrap { max-width: 1180px; margin: 0 auto; padding-block: 2.2rem 4rem;
  padding-left: max(16px, env(safe-area-inset-left, 0px)); padding-right: max(16px, env(safe-area-inset-right, 0px));
  display: flex; flex-direction: column; gap: 2.2rem; }
h1 { font-family: var(--mono); font-weight: 600; font-size: 1.7rem; letter-spacing: -0.02em; margin: 0; }
h1 .turn { color: var(--false); }
h2 { font-size: 0.78rem; font-weight: 600; text-transform: uppercase; letter-spacing: 0.08em; color: var(--dim); margin: 0 0 0.8rem; }
p { margin: 0; }
.lede { max-width: 65ch; color: var(--dim); margin-top: 0.6rem; }
.lede code, .mono { font-family: var(--mono); font-size: 0.92em; }
header .facts { display: flex; flex-wrap: wrap; gap: 0.4rem 2rem; margin-top: 1.1rem; font-variant-numeric: tabular-nums; }
header .facts b { font-family: var(--mono); font-weight: 600; font-size: 1.25rem; margin-right: 0.35rem; }
header .facts span { color: var(--dim); }

.runs { display: grid; grid-template-columns: repeat(auto-fill, minmax(300px, 1fr)); gap: 0.9rem; }
.run { background: var(--surface); border: 1px solid var(--line); border-radius: 6px; padding: 0.95rem 1.05rem; min-width: 0;
  display: flex; flex-direction: column; gap: 0.7rem; }
.run h3 { margin: 0; font-size: 1rem; font-weight: 600; overflow-wrap: anywhere; }
.run .sub { color: var(--dim); font-size: 0.85rem; overflow-wrap: anywhere; }
.run dl { margin: 0; display: grid; grid-template-columns: max-content 1fr; gap: 0.15rem 0.8rem; font-size: 0.82rem; }
.run dt { color: var(--dim); }
.run dd { margin: 0; font-family: var(--mono); font-size: 0.78rem; overflow-wrap: anywhere; min-width: 0; }
.layers { display: grid; grid-template-columns: max-content 1fr; gap: 0.25rem 0.7rem; font-size: 0.82rem; align-items: center; }
.layers .ln { color: var(--dim); }
.tally { display: flex; flex-wrap: wrap; gap: 0.3rem; }

.pill { display: inline-flex; align-items: center; gap: 0.3rem; font-family: var(--mono); font-size: 0.76rem; font-weight: 500;
  padding: 0.08rem 0.45rem; border-radius: 3px; white-space: nowrap; border: 1px solid transparent; font-variant-numeric: tabular-nums; }
.pill.holds { color: var(--holds); background: var(--holds-bg); }
.pill.refuted { color: var(--false); background: var(--false-bg); font-weight: 600; }
.pill.refuted.soft { background: transparent; border-color: var(--false); font-weight: 500; }
.pill.timeout, .pill.crashed, .pill.error { color: var(--wait); background: var(--wait-bg); }
.pill.skipped, .pill.none { color: var(--skip); background: var(--skip-bg); }

.controls { display: flex; flex-wrap: wrap; gap: 0.5rem 1.2rem; align-items: center; margin-bottom: 0.8rem; font-size: 0.86rem; }
.chips { display: flex; flex-wrap: wrap; gap: 0.35rem; }
.chip { font: inherit; font-size: 0.82rem; cursor: pointer; padding: 0.22rem 0.6rem; border-radius: 3px;
  border: 1px solid var(--line); background: var(--surface); color: var(--dim); }
.chip[aria-pressed="true"] { border-color: var(--accent); color: var(--accent); font-weight: 600; }
.chip:focus-visible, td.cell button:focus-visible { outline: 2px solid var(--accent); outline-offset: 2px; }
label.check { display: inline-flex; gap: 0.4rem; align-items: center; cursor: pointer; }

.scroll { overflow-x: auto; border: 1px solid var(--line); border-radius: 6px; background: var(--surface); }
table { border-collapse: collapse; width: 100%; font-size: 0.86rem; }
th, td { text-align: left; padding: 0.38rem 0.7rem; border-bottom: 1px solid var(--line); vertical-align: middle; }
thead th { font-weight: 600; font-size: 0.8rem; vertical-align: bottom; min-width: 7.5rem; max-width: 13rem; overflow-wrap: anywhere; background: var(--surface); }
thead th small { display: block; font-weight: 400; color: var(--dim); }
th.name, td.name { position: sticky; left: 0; background: var(--surface); z-index: 1; min-width: 12rem; }
td.name { font-family: var(--mono); font-size: 0.8rem; }
td.name .lay { color: var(--dim); margin-right: 0.55rem; font-size: 0.74rem; }
tr.group td { background: var(--sunk); font-size: 0.8rem; color: var(--dim); position: sticky; left: 0; }
tr.group td b { font-family: var(--mono); font-weight: 600; color: var(--fg); }
tbody tr:last-child td { border-bottom: 0; }
td.cell button { font: inherit; background: none; border: 0; padding: 0; cursor: pointer; }
tr.sel td.name { color: var(--accent); font-weight: 600; }

.detail { background: var(--surface); border: 1px solid var(--line); border-radius: 6px; padding: 1rem 1.1rem; margin-top: 0.9rem;
  display: flex; flex-direction: column; gap: 0.6rem; }
.detail .head { display: flex; flex-wrap: wrap; gap: 0.4rem 0.8rem; align-items: baseline; }
.detail .head .mono { font-weight: 600; }
.detail .doc { max-width: 75ch; }
.detail .meta { color: var(--dim); font-size: 0.85rem; overflow-wrap: anywhere; }
.detail pre { margin: 0; background: var(--sunk); border-radius: 4px; padding: 0.7rem 0.8rem; font-family: var(--mono); font-size: 0.78rem;
  white-space: pre-wrap; overflow-wrap: anywhere; max-height: 22rem; overflow-y: auto; }

.legend { display: grid; grid-template-columns: repeat(auto-fit, minmax(240px, 1fr)); gap: 0.7rem 1.6rem; font-size: 0.86rem; }
.legend div { min-width: 0; }
.legend b { font-family: var(--mono); font-weight: 600; }
.legend span { color: var(--dim); display: block; }
footer { color: var(--dim); font-size: 0.85rem; max-width: 70ch; }
footer code { font-family: var(--mono); font-size: 0.92em; color: var(--fg); }
</style>

<div class="wrap">
  <header>
    <h1>NumLean<span class="turn">False</span></h1>
    <p class="lede">A definition with <code>@[implemented_by]</code> or <code>@[extern]</code> has a logical body and a body that runs.
      Each test runs one and compares it with the other. Where they differ, a theorem that holds by <code>rfl</code> is false of
      what runs, and <code>native_decide</code> proves <code>False</code>. Whether they differ depends on the machine: one column per run.</p>
    <div class="facts" id="facts"></div>
  </header>

  <section>
    <h2>Runs</h2>
    <div class="runs" id="runs"></div>
  </section>

  <section>
    <h2>Tests by target</h2>
    <div class="controls">
      <div class="chips" id="layerChips" role="group" aria-label="Layers"></div>
      <label class="check"><input type="checkbox" id="onlyFalse"> only refuted somewhere</label>
      <label class="check"><input type="checkbox" id="onlyDiff"> only where runs disagree</label>
    </div>
    <div class="scroll"><table id="matrix"></table></div>
    <div class="detail" id="detail" hidden></div>
  </section>

  <section>
    <h2>Layers: what a refutation means</h2>
    <div class="legend">
      <div><b>L0 plumbing</b><span>No floating-point arithmetic: reals are moved, integers computed, launches set up. A refutation is a bug on every device.</span></div>
      <div><b>L1 exact core</b><span><code class="mono">+ − ×</code>, comparisons, min, max, abs give the host's bits. A refutation is a bug, or a device that does not follow IEEE 754.</span></div>
      <div><b>L2 claimed</b><span><code class="mono">/</code> and sqrt give the host's bits. Expected to fail on a device without correctly rounded division.</span></div>
      <div><b>L3 lawful</b><span>Only NumLean's rounding laws, not the bits. No test yet.</span></div>
      <div><b>L4 unspecified</b><span>exp, log, sin, cos give the host's bits. Expected to fail nearly everywhere: no standard fixes them. Shown outlined.</span></div>
    </div>
  </section>

  <footer>
    Add your machine: run <code>lake exe numleanfalse</code> and open a pull request with the file it writes under
    <code>results/</code>. All NaNs count as one value. A filled <span class="pill refuted">⊢ False</span> is a refutation in layers 0 to 2;
    an outlined one is in layer 4.
  </footer>
</div>

<script>
const DATA = /*DATA*/;
const $ = (id) => document.getElementById(id);
const el = (tag, cls, text) => { const e = document.createElement(tag); if (cls) e.className = cls; if (text != null) e.textContent = text; return e; };
const WORD = { holds: "holds", refuted: "⊢ False", timeout: "timeout", crashed: "crashed", error: "error", skipped: "skipped" };
const cellOf = (t, r) => (DATA.cells[t.name] || {})[r.id];
const pill = (o, layer, n) => {
  const p = el("span", "pill " + (o || "none") + (o === "refuted" && layer >= 3 ? " soft" : ""));
  p.textContent = (n != null ? n + " " : "") + (o ? WORD[o] || o : "not run");
  return p;
};
const state = { layers: new Set(DATA.tests.map(t => t.layer)), onlyFalse: false, onlyDiff: false, sel: null };
try { const s = JSON.parse(localStorage.getItem("nlf") || "{}"); if (s.layers) state.layers = new Set(s.layers); state.onlyFalse = !!s.onlyFalse; state.onlyDiff = !!s.onlyDiff; } catch (e) {}
const save = () => { try { localStorage.setItem("nlf", JSON.stringify({ layers: [...state.layers], onlyFalse: state.onlyFalse, onlyDiff: state.onlyDiff })); } catch (e) {} };

// the headline facts
(() => {
  const everywhere = DATA.tests.filter(t => DATA.runs.length && DATA.runs.every(r => (cellOf(t, r) || {}).o === "refuted"));
  const hard = everywhere.filter(t => t.layer === 0).length;
  const targets = new Set(DATA.tests.map(t => t.target)).size;
  const facts = [[DATA.runs.length, DATA.runs.length === 1 ? "run" : "runs"], [DATA.tests.length, "tests"], [targets, "targets"],
    [everywhere.length, "refuted on every run"], [hard, "of those without floating point"]];
  for (const [n, w] of facts) { const d = el("div"); d.append(el("b", null, n), el("span", null, w)); $("facts").append(d); }
})();

// one card per run
for (const r of DATA.runs) {
  const c = el("article", "run");
  const h = el("div"); h.append(el("h3", null, r.device), el("div", "sub", [r.platform, r.version].filter(Boolean).join(" · ")));
  const lay = el("div", "layers");
  for (const L of [0, 1, 2, 3, 4]) {
    const ts = DATA.tests.filter(t => t.layer === L && cellOf(t, r));
    if (!ts.length) continue;
    const tally = el("div", "tally"); const count = {};
    for (const t of ts) { const o = cellOf(t, r).o; count[o] = (count[o] || 0) + 1; }
    for (const o of ["holds", "refuted", "timeout", "crashed", "error", "skipped"]) if (count[o]) tally.append(pill(o, L, count[o]));
    lay.append(el("span", "ln", "L" + L + " " + ts[0].layer_name), tally);
  }
  const dl = el("dl");
  const rows = [["driver", r.driver], ["correct / and sqrt", r.divsqrt], ["largest work-group", r.maxgroup], ["host", r.cpu],
    ["system", r.system], ["C library", r.libc], ["cc", r.cc], ["leanc", r.leanc], ["Lean", r.lean], ["flags", r.flags],
    ["NumLeanFalse", r.rev + (r.modified ? " (modified)" : "")], ["NumLeanKernel", r.kernel], ["NumLeanOpenCL", r.opencl], ["NumLean", r.numlean],
    ["random kernels", r.fuzz !== "" ? r.fuzz + " from seed " + r.seed : ""], ["date", r.date]];
  for (const [k, v] of rows) if (v) dl.append(el("dt", null, k), el("dd", null, v));
  c.append(h, lay, dl); $("runs").append(c);
}

// the layer chips
const LAYERS = [...new Set(DATA.tests.map(t => t.layer))].sort();
for (const L of LAYERS) {
  const name = (DATA.tests.find(t => t.layer === L) || {}).layer_name || "";
  const b = el("button", "chip", "L" + L + " " + name); b.type = "button"; b.id = "layer" + L;
  b.setAttribute("aria-pressed", state.layers.has(L));
  b.onclick = () => { state.layers.has(L) ? state.layers.delete(L) : state.layers.add(L); b.setAttribute("aria-pressed", state.layers.has(L)); save(); draw(); };
  $("layerChips").append(b);
}
$("onlyFalse").checked = state.onlyFalse; $("onlyDiff").checked = state.onlyDiff;
$("onlyFalse").onchange = (e) => { state.onlyFalse = e.target.checked; save(); draw(); };
$("onlyDiff").onchange = (e) => { state.onlyDiff = e.target.checked; save(); draw(); };

function showDetail(t, r) {
  const c = cellOf(t, r); const d = $("detail"); d.replaceChildren(); d.hidden = false;
  const head = el("div", "head"); head.append(el("span", "mono", t.name), pill(c && c.o, t.layer), el("span", "meta", "on " + r.device));
  d.append(head, el("p", "doc", t.doc));
  d.append(el("div", "meta", "layer " + t.layer + " (" + t.layer_name + ") · target " + t.target + (t.breaks ? " · refutes " + t.breaks : "")));
  if (t.assumes) d.append(el("div", "meta", "Assumes, without a proof: " + t.assumes + "."));
  if (c && c.d) d.append(el("pre", null, c.d));
}

function draw() {
  const table = $("matrix"); table.replaceChildren();
  const thead = el("thead"); const hr = el("tr"); hr.append(el("th", "name", "test"));
  for (const r of DATA.runs) { const th = el("th", null, r.device); th.append(el("small", null, [r.platform, r.driver].filter(Boolean).join(" · "))); hr.append(th); }
  thead.append(hr); table.append(thead);
  const tbody = el("tbody"); let group = null; let shown = 0;
  for (const t of DATA.tests) {
    if (!state.layers.has(t.layer)) continue;
    const os = DATA.runs.map(r => (cellOf(t, r) || {}).o || "");
    if (state.onlyFalse && !os.includes("refuted")) continue;
    if (state.onlyDiff && new Set(os).size < 2) continue;
    const g = t.target + "|" + t.breaks;
    if (g !== group) {
      group = g; const tr = el("tr", "group"); const td = el("td"); td.colSpan = DATA.runs.length + 1;
      td.append("target ", el("b", null, t.target));
      if (t.breaks) td.append(" · a difference refutes ", el("b", null, t.breaks));
      tr.append(td); tbody.append(tr);
    }
    const tr = el("tr"); if (state.sel && state.sel[0] === t.name) tr.className = "sel";
    const name = el("td", "name"); name.append(el("span", "lay", "L" + t.layer), t.name.split("/").slice(1).join("/")); name.title = t.doc; tr.append(name);
    for (const r of DATA.runs) {
      const c = cellOf(t, r); const td = el("td", "cell"); const b = el("button"); b.type = "button";
      b.append(pill(c && c.o, t.layer)); b.title = c ? (c.d || "").split("\n")[0].slice(0, 200) : "this run has no such test";
      b.setAttribute("aria-label", t.name + " on " + r.device + ": " + (c ? c.o : "not run"));
      b.onclick = () => { state.sel = [t.name, r.id]; draw(); showDetail(t, r); };
      td.append(b); tr.append(td);
    }
    tbody.append(tr); shown++;
  }
  if (!shown) { const tr = el("tr"); const td = el("td", null, DATA.runs.length ? "No test matches these filters." : "No result files yet."); td.colSpan = DATA.runs.length + 1; tr.append(td); tbody.append(tr); }
  table.append(tbody);
}
draw();
</script>
"""


def main():
    data = json.dumps(load(), ensure_ascii=False).replace("</", "<\\/")
    body = PAGE.replace("/*DATA*/", data)
    args = sys.argv[1:]
    if args[:1] == ["--body"]:
        out = args[1]
        text = body
    else:
        out = os.path.join(ROOT, "_site", "index.html")
        text = ('<!doctype html>\n<html lang="en">\n<head>\n<meta charset="utf-8">\n'
                '<meta name="viewport" content="width=device-width, initial-scale=1">\n</head>\n<body style="margin:0">\n'
                + body + "</body>\n</html>\n")
    os.makedirs(os.path.dirname(os.path.abspath(out)), exist_ok=True)
    with open(out, "w") as f:
        f.write(text)
    print(f"written: {out}")


if __name__ == "__main__":
    main()

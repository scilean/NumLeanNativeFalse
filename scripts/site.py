#!/usr/bin/env python3
"""The overview of the runs: one self-contained HTML page from results/*.json and inventory.json.

    python3 scripts/site.py                 writes _site/index.html (a whole document)
    python3 scripts/site.py --body FILE     writes only the page content (no <html>, <head>, <body>)

No dependencies. The page holds its data and loads nothing.
"""
import glob
import json
import os
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))

# Where the sources are: the root name of a module, its repository, and the package whose revision a run records.
REPOS = {
    "NumLeanNativeFalse": ("https://github.com/scilean/NumLeanNativeFalse", None),
    "Certified": ("https://github.com/scilean/NumLeanNativeFalse", None),
    "Misconfigured": ("https://github.com/scilean/NumLeanNativeFalse", None),
    "MisconfiguredContract": ("https://github.com/scilean/NumLeanNativeFalse", None),
    "MisconfiguredFinite": ("https://github.com/scilean/NumLeanNativeFalse", None),
    "MisconfiguredGcc": ("https://github.com/scilean/NumLeanNativeFalse", None),
    "NumLeanOpenCL": ("https://github.com/scilean/NumLeanOpenCL", "NumLeanOpenCL"),
    "NumLean": ("https://github.com/scilean/NumLean", "NumLean"),
}
DETAIL = 700  # characters of an outcome's detail kept in the page; the result file has all of it


def field(lines, key):
    for line in lines:
        if line.startswith(key + ":"):
            return line[len(key) + 1:].strip()
    return ""


def module_link(module, line, revs):
    """The URL of a line of a module, at the revision the newest run was built with."""
    if not module:
        return ""
    root = module.split(".")[0]
    if root not in REPOS:
        return ""
    repo, pkg = REPOS[root]
    rev = revs.get(pkg) if pkg else None
    return f"{repo}/blob/{rev or 'main'}/{module.replace('.', '/')}.lean" + (f"#L{line}" if line else "")


def load():
    runs, tests, cells, seen, gaps = [], [], {}, {}, {}
    paths = sorted(glob.glob(os.path.join(ROOT, "results", "*.json")))
    loaded = []
    for path in paths:
        with open(path) as f:
            loaded.append((os.path.basename(path)[:-5], json.load(f)))
    # the newest run first: its description of a test is the one shown
    loaded.sort(key=lambda x: x[1].get("environment", {}).get("date", ""), reverse=True)
    revs = {}
    for rid, d in loaded:
        env = d.get("environment", {})
        dev, host, build = env.get("device", {}), env.get("host", {}), env.get("build", {})
        sel = dev.get("selected", [])
        feats = host.get("cpu_features", [])
        pk = build.get("packages", {})
        if not revs:
            revs = dict(pk)
        for g in d.get("gaps", []):
            if g["id"] not in gaps:
                gaps[g["id"]] = {
                    "id": g["id"], "claim": g.get("claim", ""), "kind": g.get("kind", ""), "doc": g.get("doc", ""),
                    "status": g.get("status", "open"),
                    "decls": [{
                        "name": x.get("name", ""), "trusted": x.get("trusted", ""),
                        "url": module_link(x.get("module", ""), x.get("line", 0), revs),
                        "body": x.get("runtime_body", ""),
                        "body_url": module_link(x.get("runtime_body_module", ""), x.get("runtime_body_line", 0), revs),
                    } for x in g.get("declarations", [])]}
        runs.append({
            "id": rid,
            # a run is a machine (its CPU, what vectors it has: a kernel's wide build runs on AVX-512, its C library)
            # and the OpenCL device selected on it
            "device": field(sel, "device") or "no OpenCL device",
            "platform": field(sel, "platform"),
            "version": field(sel, "version"),
            "driver": dev.get("nvidia_driver", ""),
            "vectors": "AVX-512" if "avx512f" in feats else ("AVX2" if "avx2" in feats else ""),
            "features": " ".join(feats),
            "compiler": build.get("leanc", "").split(" (")[0],
            "cpu": host.get("cpu", ""),
            "system": host.get("system", ""),
            "libc": host.get("c_library", "") or host.get("c_library_ldd", ""),
            "cc": build.get("cc", ""),
            "leanc": build.get("leanc", "").split(" (")[0],
            "lean": build.get("lean", ""),
            "flags": build.get("flags", ""),
            "rev": build.get("NumLeanNativeFalse", "")[:8],
            "modified": bool(build.get("NumLeanNativeFalse_modified", False)),
            "kernel": pk.get("NumLean", "")[:8],
            "numlean": pk.get("NumLean", "")[:8],
            "opencl": pk.get("NumLeanOpenCL", "")[:8],
            "date": env.get("date", ""),
            "tuning": build.get("NUMLEAN_TUNING_HOST", "") or build.get("NUMLEAN_TUNING", ""),
        })
        for t in d.get("tests", []):
            name = t["name"]
            if name not in seen:
                seen[name] = True
                src = t.get("source", "")
                sfile, _, sline = src.partition(":")
                tests.append({
                    "name": name, "layer": t.get("layer", 0), "layer_name": t.get("layer_name", ""),
                    "doc": t.get("doc", ""), "assumes": t.get("assumes", ""), "gap": t.get("gap", ""),
                    "certified": t.get("certified", ""),
                    # "native ⊢ False" without an assumption below layer 4, "differs" otherwise (Basic.refutedLabel)
                    "soft": bool(t.get("assumes", "")) or t.get("layer", 0) >= 4,
                    "target": t.get("target", ""), "kind": t.get("target_kind", ""), "breaks": t.get("breaks", ""),
                    "body": t.get("runtime_body", ""),
                    "src": src,
                    "src_url": f"{REPOS['NumLeanNativeFalse'][0]}/blob/main/{sfile}" + (f"#L{sline}" if sline else "") if src else "",
                    "target_url": module_link(t.get("target_module", ""), t.get("target_line", 0), revs),
                    "body_url": module_link(t.get("runtime_body_module", ""), t.get("runtime_body_line", 0), revs),
                })
            detail = t.get("detail", "")
            if len(detail) > DETAIL:
                detail = detail[:DETAIL] + " …"
            cells.setdefault(name, {})[rid] = [t.get("outcome", ""), detail]
    inventory = []
    inv_path = os.path.join(ROOT, "inventory.json")
    if os.path.exists(inv_path):
        with open(inv_path) as f:
            counts = {}
            for x in json.load(f):
                key = (x["module"].split(".")[0], x["kind"])
                c = counts.setdefault(key, [0, 0])
                c[0] += 1
                c[1] += 1 if x.get("tests", 0) else 0
            inventory = [{"lib": k[0], "kind": k[1], "n": v[0], "tested": v[1]} for k, v in sorted(counts.items())]
    return {"runs": runs, "tests": tests, "cells": cells, "inventory": inventory, "gaps": gaps,
            "results_url": f"{REPOS['NumLeanNativeFalse'][0]}/blob/main/results/"}


PAGE = r"""<title>Native soundness</title>
<meta name="claude:viewport-fit-sides" content="cover">
<!-- scilean.github.io publishes this page at /nativefalse/. It takes the main element, the styles and the script,
     and adds its own header, footer, fonts and colours (scripts/frame_page.py there). What is marked
     data-standalone is a copy of its colours, for looking at the page in this repository. -->
<style data-standalone>
:root {
  --bg: #fcfcfd; --band: #f4f6fa; --surface: #ffffff; --line: #e2e6ee; --fg: #172033; --muted: #5a6377; --accent: #2251b8;
  --shadow: 0 1px 2px rgba(23,32,51,.06), 0 12px 32px -12px rgba(23,32,51,.18);
  --serif: "Source Serif 4", Georgia, "Times New Roman", serif;
  --sans: "Source Sans 3", system-ui, -apple-system, "Segoe UI", sans-serif;
  --mono: "Source Code Pro", ui-monospace, Menlo, Consolas, monospace;
}
[data-theme="dark"] {
  --bg: #0f1420; --band: #131a28; --surface: #161d2c; --line: #263049; --fg: #e5e9f1; --muted: #9aa3b6; --accent: #86a8ff;
  --shadow: 0 1px 2px rgba(0,0,0,.3), 0 16px 36px -14px rgba(0,0,0,.6);
  color-scheme: dark }
* { box-sizing: border-box; }
body { margin: 0; background: var(--bg); color: var(--fg); font: 17px/1.6 var(--sans); }
main { max-width: 74rem; margin: 0 auto; padding: 0 1.5rem; }
h1, h2 { font-family: var(--serif); font-weight: 600; letter-spacing: -0.01em; line-height: 1.15; }
.page-head { padding-top: 4rem; }
.page-head h1 { font-size: clamp(2.4rem, 5vw, 3.4rem); margin: 0 0 .5rem; }
#themeBtn { position: absolute; top: 1rem; right: 1.5rem; }
</style>
<style>
/* Layout: a lab register. Pick machines in the upper table, read the tests against them in the lower one;
   a row is a test, a column a machine, a cell the verdict. Everything else is detail on demand.
   The colours that are not set here are the variables of scilean.github.io (assets/site.css). */
:root {
  --holds: #1f7a5c; --holds-bg: #e3f3ec;
  --false: #b3261e; --false-bg: #fbe6e3;
  --wait: #8a5a00; --wait-bg: #fbefd2;
  --skip: #5a6377; --skip-bg: #f0f2f7;
}
[data-theme="dark"] {
  --holds: #6fd3ae; --holds-bg: #17352c;
  --false: #ff9a8f; --false-bg: #45201d;
  --wait: #f0c56a; --wait-bg: #3d3016;
  --skip: #9aa3b6; --skip-bg: #222b3f;
}
main, main.wrap { padding-bottom: 5rem; }
main h2 { font-size: clamp(1.6rem, 2.8vw, 2rem); margin: 0 0 0.9rem; }
main p { margin: 0; }
main a { color: var(--accent); }
.page-head { padding-bottom: 0; }
.page-head .lede { max-width: 46rem; color: var(--muted); font-size: 1.05rem; margin: 0 0 0.7rem; }
.page-head .lede:first-of-type { font-size: 1.15rem; }
.page-head .lede b { color: var(--fg); }
main section { padding: 3.5rem 0 0; }
.mono, code { font-family: var(--mono); font-size: 0.92em; }
.facts { display: flex; flex-wrap: wrap; gap: 0.3rem 1.8rem; margin-top: 1.4rem; font-variant-numeric: tabular-nums; }
.facts b { font-weight: 600; font-size: 1.35rem; margin-right: 0.35rem; }
.facts span { color: var(--muted); }

.controls { display: flex; flex-wrap: wrap; gap: 0.5rem 0.9rem; align-items: center; margin-bottom: 0.7rem; font-size: 0.95rem; }
.controls input[type="search"], .controls select { font: inherit; font-size: 0.95rem; padding: 0.35rem 0.65rem; border: 1px solid var(--line);
  border-radius: .4rem; background: var(--surface); color: var(--fg); max-width: 100%; }
.controls input[type="search"] { width: 15rem; }
.controls select { max-width: 13rem; }
.chips { display: flex; flex-wrap: wrap; gap: 0.35rem; }
.chip, .btn { font: inherit; font-size: 0.95rem; cursor: pointer; padding: 0.35rem 0.65rem; border-radius: .4rem;
  border: 1px solid var(--line); background: var(--surface); color: var(--muted); }
.chip[aria-pressed="true"] { border-color: var(--accent); color: var(--accent); font-weight: 600; }
.btn { color: var(--fg); }
:focus-visible { outline: 2px solid var(--accent); outline-offset: 2px; }
label.check { display: inline-flex; gap: 0.4rem; align-items: center; cursor: pointer; }
.note { color: var(--muted); font-size: 0.92rem; }

.scroll { overflow-x: auto; border: 1px solid var(--line); border-radius: .6rem; background: var(--surface); box-shadow: var(--shadow); }
.scroll.tall { max-height: 27rem; overflow-y: auto; }
table { border-collapse: collapse; width: 100%; font-size: 0.9rem; }
th, td { text-align: left; padding: 0.4rem 0.55rem; border-bottom: 1px solid var(--line); vertical-align: middle; }
thead th { font-weight: 600; font-size: 0.86rem; color: var(--muted); background: var(--surface); position: sticky; top: 0; z-index: 2; white-space: nowrap; }
thead th button { font: inherit; color: inherit; background: none; border: 0; padding: 0; cursor: pointer; }
tbody tr:last-child td { border-bottom: 0; }
#runs td { white-space: nowrap; font-variant-numeric: tabular-nums; }
#runs td:nth-child(4) { white-space: normal; min-width: 9rem; }
#runs td.dev { font-weight: 600; white-space: normal; min-width: 11rem; }
#runs td.dev small, #runs td small { display: block; font-weight: 400; color: var(--muted); }
#runs tr.on td { background: var(--band); }
#runs td.m { font-family: var(--mono); font-size: 0.78rem; }
.tally { display: inline-flex; gap: 0.25rem; }

.pill { display: inline-flex; align-items: center; font-family: var(--mono); font-size: 0.75rem; font-weight: 500;
  padding: 0.06rem 0.42rem; border-radius: 3px; white-space: nowrap; border: 1px solid transparent; font-variant-numeric: tabular-nums; }
.pill.holds { color: var(--holds); background: var(--holds-bg); }
.pill.refuted { color: var(--false); background: var(--false-bg); font-weight: 600; }
.pill.refuted.soft { background: transparent; border-color: var(--false); font-weight: 500; }
.pill.timeout, .pill.crashed, .pill.error { color: var(--wait); background: var(--wait-bg); }
.pill.skipped, .pill.none { color: var(--skip); background: var(--skip-bg); }

#matrix thead th { vertical-align: bottom; white-space: normal; min-width: 7rem; max-width: 12rem; overflow-wrap: anywhere; color: var(--fg); }
#matrix thead th small { display: block; font-weight: 400; color: var(--muted); }
#matrix th.name, #matrix td.name { position: sticky; left: 0; background: var(--surface); z-index: 1; min-width: 13rem; }
#matrix thead th.name { z-index: 3; }
#matrix td.name button { font-family: var(--mono); font-size: 0.8rem; background: none; border: 0; padding: 0; cursor: pointer; color: var(--fg); text-align: left; }
#matrix td.name .lay { color: var(--muted); margin-right: 0.5rem; font-size: 0.72rem; font-family: var(--mono); }
#matrix tr.group td { background: var(--band); font-size: 0.8rem; color: var(--muted); }
#matrix tr.group td b { font-family: var(--mono); font-weight: 600; color: var(--fg); }
#matrix td.cell button { font: inherit; background: none; border: 0; padding: 0; cursor: pointer; }
#matrix tr.sel td.name button { color: var(--accent); font-weight: 600; }
.dist { display: flex; align-items: center; gap: 0.5rem; white-space: nowrap; font-variant-numeric: tabular-nums; }
.bar { display: flex; gap: 2px; width: 84px; height: 9px; flex: none; }
.bar i { display: block; height: 100%; border-radius: 2px; min-width: 2px; }
.bar .holds { background: var(--holds); } .bar .refuted { background: var(--false); }
.bar .other { background: var(--wait); } .bar .none { background: var(--line); }
.dist span { font-family: var(--mono); font-size: 0.76rem; color: var(--muted); }

#tip { position: fixed; z-index: 20; max-width: 26rem; background: var(--fg); color: var(--bg); border-radius: 5px;
  padding: 0.6rem 0.75rem; font-size: 0.82rem; line-height: 1.45; pointer-events: none; box-shadow: 0 6px 22px rgba(0,0,0,0.25); }
#tip b { display: block; font-family: var(--mono); font-weight: 600; margin-bottom: 0.25rem; }
#tip em { display: block; font-style: normal; opacity: 0.75; margin-top: 0.35rem; }

.detail { background: var(--surface); border: 1px solid var(--line); border-radius: .6rem; box-shadow: var(--shadow); padding: 1rem 1.1rem; margin-top: 0.9rem;
  display: flex; flex-direction: column; gap: 0.7rem; }
.detail[hidden] { display: none; }
.detail .head { display: flex; flex-wrap: wrap; gap: 0.4rem 0.8rem; align-items: baseline; }
.detail .head .mono { font-weight: 600; font-size: 1rem; }
.detail .doc { max-width: 75ch; }
.detail dl { margin: 0; display: grid; grid-template-columns: max-content 1fr; gap: 0.25rem 1rem; font-size: 0.95rem; }
.detail dt { color: var(--muted); }
.detail dd { margin: 0; min-width: 0; overflow-wrap: anywhere; }
.detail dd a, .detail dd span.mono { font-family: var(--mono); font-size: 0.82rem; }
.detail pre { margin: 0; background: var(--band); border-radius: 4px; padding: 0.7rem 0.8rem; font-family: var(--mono); font-size: 0.78rem;
  white-space: pre-wrap; overflow-wrap: anywhere; max-height: 20rem; overflow-y: auto; }
.detail .across { display: flex; flex-direction: column; gap: 0.3rem; font-size: 0.95rem; }
.detail .across div { display: flex; gap: 0.6rem; align-items: baseline; }
.detail .across span.who { color: var(--muted); min-width: 0; overflow-wrap: anywhere; }

#gaps td.claim { min-width: 16rem; max-width: 34rem; }
#gaps td.claim button { font: inherit; font-weight: 600; background: none; border: 0; padding: 0; cursor: pointer; color: var(--fg); text-align: left; }
#gaps td.claim small { display: block; color: var(--muted); font-weight: 400; }
#gaps tr.on td { background: var(--band); }
.kind { font-family: var(--mono); font-size: 0.76rem; color: var(--muted); }
.decls { display: flex; flex-direction: column; gap: 0.2rem; }
.decls div { overflow-wrap: anywhere; }
.decls small { color: var(--muted); }
.two { display: grid; grid-template-columns: repeat(auto-fit, minmax(300px, 1fr)); gap: 2.2rem; }
.two { padding-top: 3.5rem; }
.two > * { min-width: 0; }
main .two section { padding: 0; }
.legend { display: flex; flex-direction: column; gap: 0.6rem; font-size: 0.95rem; }
.legend b { font-family: var(--mono); font-weight: 600; }
.legend span { color: var(--muted); display: block; }
#inv td, #inv th { font-variant-numeric: tabular-nums; }
#inv td.n { text-align: right; font-family: var(--mono); font-size: 0.8rem; }
main .add { color: var(--muted); font-size: 0.95rem; max-width: 46rem; margin-top: 3rem; }
.add code { color: var(--fg); }
</style>

<button id="themeBtn" type="button" onclick="const d = document.documentElement.dataset; d.theme = d.theme === 'dark' ? 'light' : 'dark'">Light / dark</button>

<main>
  <div class="page-head">
    <h1>Native soundness</h1>
    <p class="lede">Where the compiled code of NumLean and NumLeanOpenCL differs from what their theorems say, machine by machine.
      A row is a test, a column is a machine.</p>
    <p class="lede"><b>Lean's kernel is not affected.</b> A <span class="pill refuted">native ⊢ False</span> means that compiled code
      contradicts a theorem of the library with nothing assumed: a proof which trusts this code, through
      <code>native_decide</code>, can prove <code>False</code> (a test marked ✓ has one in <code>Certified/</code>), and a
      program computes something its theorems do not describe. An outlined <span class="pill refuted soft">differs</span>
      is a disagreement where nobody promised agreement, or under an assumption the test does not prove. Proofs checked by
      the kernel alone stand.</p>
    <div class="facts" id="facts"></div>
  </div>

  <section>
    <h2>Runs</h2>
    <div class="controls">
      <input type="search" id="q" placeholder="Search device, CPU, C library, driver…" aria-label="Search the runs">
      <span id="facets" class="controls" style="margin:0"></span>
      <label class="check"><input type="checkbox" id="latest"> newest per machine</label>
    </div>
    <div class="controls">
      <span class="note" id="runCount"></span>
      <button class="btn" type="button" id="cmpShown">Compare the ones shown</button>
      <button class="btn" type="button" id="cmpNone">Compare none</button>
      <span class="note">Tick runs to put them side by side below.</span>
    </div>
    <div class="scroll tall"><table id="runs"></table></div>
  </section>

  <section>
    <h2>Beliefs under test: what the compiled code is trusted to do</h2>
    <div class="scroll"><table id="gaps"></table></div>
    <p class="note" style="margin-top:0.5rem">Click a belief for the declarations it involves, and to see only its tests.</p>
  </section>

  <section>
    <h2>Tests</h2>
    <div class="controls">
      <div class="chips" id="layerChips" role="group" aria-label="Layers"></div>
      <label>group by <select id="groupBy"><option value="gap">belief</option><option value="target">function called</option><option value="layer">layer</option></select></label>
      <label class="check"><input type="checkbox" id="onlyFalse"> refuted somewhere</label>
      <label class="check"><input type="checkbox" id="onlyDiff"> runs disagree</label>
      <button class="btn" type="button" id="gapClear" hidden>All gaps</button>
    </div>
    <div class="scroll"><table id="matrix"></table></div>
    <div class="detail" id="detail" hidden></div>
  </section>

  <div class="two">
    <section>
      <h2>Layers: what a refutation means</h2>
      <div class="legend">
        <div><b>L0 plumbing</b><span>No floating-point arithmetic: reals are moved, integers computed, launches set up. A refutation is a bug on every machine.</span></div>
        <div><b>L1 exact core</b><span><code>+ − ×</code>, comparisons, min, max, abs give the bits of the semantics. A refutation is a bug, or C compiled with flags that break IEEE 754.</span></div>
        <div><b>L2 correctly rounded</b><span><code>/</code>, sqrt and an unfused <code>a × b + c</code>: correctly rounded on every CPU, broken by contraction.</span></div>
        <div><b>L3 lawful</b><span>Only NumLean's rounding laws, not the bits. No test yet.</span></div>
        <div><b>L4 unspecified</b><span>exp, log, sin, cos, the payloads of NaNs: no standard fixes them. A refutation is labelled <i>differs</i>, outlined.</span></div>
      </div>
    </section>
    <section>
      <h2>Trusted declarations and their tests</h2>
      <div class="scroll"><table id="inv"></table></div>
      <p class="note" style="margin-top:0.6rem">Found by attribute. Not everything trusted has one: a printer whose output is compiled and run,
        a string a backend prints, a constructor whose fields the run-time code believes, an attribute of a library that attaches code.
        A gap lists such declarations with <code>trusted%</code>; a declaration counts as tested when a gap with a test names it.</p>
    </section>
  </div>

  <p class="add">
    Add your machine to <a href="https://github.com/scilean/NumLeanNativeFalse">NumLeanNativeFalse</a>: run <code>lake exe nativefalse</code> and open a pull request with the file it writes under
    <code>results/</code>. A value is compared by its <code>toBits</code>, which in core Lean is one NaN for every NaN.
    A refutation found by the runner is of the compiled program; <code>native_decide</code> runs the interpreter, so only a
    module of <code>Certified/</code> that builds is the proof.
  </p>
  <div id="tip" hidden></div>
</main>

<script>
const DATA = /*DATA*/;
const REPO = "https://github.com/scilean/NumLeanNativeFalse";
const $ = (id) => document.getElementById(id);
const el = (tag, cls, text) => { const e = document.createElement(tag); if (cls) e.className = cls; if (text != null) e.textContent = text; return e; };
const WORD = { holds: "holds", refuted: "native ⊢ False", timeout: "timeout", crashed: "crashed", error: "error", skipped: "skipped" };
const ORDER = ["refuted", "timeout", "crashed", "error", "holds", "skipped"];
const outcome = (t, r) => { const c = (DATA.cells[t.name] || {})[r.id]; return c ? c[0] : ""; };
const detailOf = (t, r) => { const c = (DATA.cells[t.name] || {})[r.id]; return c ? c[1] : ""; };
const pill = (o, layer, n, soft) => {
  const isSoft = o === "refuted" && (soft != null ? soft : layer >= 4);
  const p = el("span", "pill " + (o || "none") + (isSoft ? " soft" : ""));
  p.textContent = (n != null ? n + " " : "") + (o ? (isSoft ? "differs" : WORD[o] || o) : "not run");
  return p;
};
const machine = (r) => [r.device, r.platform, r.cpu, r.libc].join("|");
const day = (r) => (r.date || "").slice(0, 10);

// ---- state
const FACETS = [["platform", "Platform"], ["device", "Device"], ["cpu", "CPU"], ["numlean", "NumLean"], ["libc", "C library"]];
const state = { q: "", facet: {}, latest: false, cmp: null, layers: null, groupBy: "gap", gap: null, onlyFalse: false, onlyDiff: false,
  sort: "date", sel: null };
try {
  const s = JSON.parse(localStorage.getItem("nlf3") || "{}");
  for (const k of ["groupBy", "onlyFalse", "onlyDiff", "latest"]) if (k in s) state[k] = s[k];
  if (s.layers) state.layers = new Set(s.layers);
  if (s.cmp) state.cmp = new Set(s.cmp.filter(id => DATA.runs.some(r => r.id === id)));
} catch (e) {}
if (!state.layers) state.layers = new Set(DATA.tests.map(t => t.layer));
if (!state.cmp || !state.cmp.size) {
  // by default: the newest run of each machine, at most six
  state.cmp = new Set(); const seen = new Set();
  for (const r of DATA.runs) if (!seen.has(machine(r)) && state.cmp.size < 6) { seen.add(machine(r)); state.cmp.add(r.id); }
}
const save = () => { try { localStorage.setItem("nlf3", JSON.stringify({ groupBy: state.groupBy, onlyFalse: state.onlyFalse,
  onlyDiff: state.onlyDiff, latest: state.latest, layers: [...state.layers], cmp: [...state.cmp] })); } catch (e) {} };

function shownRuns() {
  const q = state.q.trim().toLowerCase();
  let rs = DATA.runs.filter(r => {
    for (const [k] of FACETS) if (state.facet[k] && r[k] !== state.facet[k]) return false;
    if (!q) return true;
    return [r.device, r.platform, r.version, r.driver, r.cpu, r.system, r.libc, r.cc, r.leanc, r.lean, r.kernel, r.opencl, r.numlean, r.date, r.id]
      .join(" ").toLowerCase().includes(q);
  });
  if (state.latest) { const seen = new Set(); rs = rs.filter(r => !seen.has(machine(r)) && seen.add(machine(r))); }
  if (state.sort === "device") rs = [...rs].sort((a, b) => a.device.localeCompare(b.device));
  if (state.sort === "false") rs = [...rs].sort((a, b) => count(b, 0, "refuted") - count(a, 0, "refuted"));
  return rs;
}
const count = (r, layer, o) => DATA.tests.filter(t => (layer === null || t.layer === layer) && outcome(t, r) === o).length;
const comparedRuns = () => DATA.runs.filter(r => state.cmp.has(r.id));

// ---- the headline facts
(() => {
  const all = DATA.tests.filter(t => DATA.runs.length && DATA.runs.every(r => outcome(t, r) === "refuted"));
  const machines = new Set(DATA.runs.map(machine)).size;
  const facts = [[DATA.runs.length, DATA.runs.length === 1 ? "run" : "runs"], [machines, machines === 1 ? "machine" : "machines"],
    [DATA.tests.length, "tests"], [all.length, "refuted on every run"], [all.filter(t => t.layer === 0).length, "of those without floating point"]];
  for (const [n, w] of facts) { const d = el("div"); d.append(el("b", null, n), el("span", null, w)); $("facts").append(d); }
})();

// ---- the facets
for (const [k, label] of FACETS) {
  const values = [...new Set(DATA.runs.map(r => r[k]).filter(Boolean))].sort();
  if (values.length < 2) continue;
  const s = el("select"); s.id = "facet-" + k; s.setAttribute("aria-label", label);
  s.append(new Option(label + ": all", ""));
  for (const v of values) s.append(new Option(v, v));
  s.onchange = () => { state.facet[k] = s.value; drawRuns(); drawGaps(); drawTests(); };
  $("facets").append(s);
}
$("q").oninput = (e) => { state.q = e.target.value; drawRuns(); drawGaps(); drawTests(); };
$("latest").checked = state.latest;
$("latest").onchange = (e) => { state.latest = e.target.checked; save(); drawRuns(); drawGaps(); drawTests(); };
$("cmpShown").onclick = () => { state.cmp = new Set(shownRuns().slice(0, 12).map(r => r.id)); save(); drawRuns(); drawGaps(); drawTests(); };
$("cmpNone").onclick = () => { state.cmp = new Set(); save(); drawRuns(); drawGaps(); drawTests(); };

// ---- the runs
function drawRuns() {
  const rs = shownRuns(); const table = $("runs"); table.replaceChildren();
  $("runCount").textContent = rs.length + " of " + DATA.runs.length + " runs shown, " + state.cmp.size + " compared.";
  const head = el("tr");
  const cols = [["", null], ["Device", "device"], ["Driver", null], ["CPU", null], ["C library", null], ["Lean", null], ["NumLean", null],
    ["Date", "date"], ["L0", "false"], ["L1–2", null], ["L4", null]];
  for (const [label, sort] of cols) {
    const th = el("th");
    if (sort) { const b = el("button", null, label + (state.sort === sort ? " ↓" : "")); b.type = "button"; b.title = "Sort by this column";
      b.onclick = () => { state.sort = sort; drawRuns(); }; th.append(b); }
    else th.textContent = label;
    head.append(th);
  }
  const thead = el("thead"); thead.append(head); table.append(thead);
  const tbody = el("tbody");
  for (const r of rs) {
    const tr = el("tr", state.cmp.has(r.id) ? "on" : "");
    const box = el("input"); box.type = "checkbox"; box.id = "cmp-" + r.id; box.checked = state.cmp.has(r.id);
    box.setAttribute("aria-label", "Compare " + r.device);
    box.onchange = () => { box.checked ? state.cmp.add(r.id) : state.cmp.delete(r.id); save(); drawRuns(); drawGaps(); drawTests(); };
    const c0 = el("td"); c0.append(box);
    const dev = el("td", "dev", r.device); dev.append(el("small", null, [r.platform, r.version].filter(Boolean).join(" · ")));
    const tally = (layers) => {
      const td = el("td"); const w = el("span", "tally"); const n = {};
      for (const t of DATA.tests) if (layers.includes(t.layer)) { const o = outcome(t, r); if (o) n[o] = (n[o] || 0) + 1; }
      for (const o of ORDER) if (n[o] && o !== "skipped") w.append(pill(o, layers[0], n[o], layers.includes(4)));
      td.append(w); return td;
    };
    const cpu = el("td", null, r.cpu || "–"); if (r.vectors) cpu.append(el("small", null, r.vectors));
    tr.append(c0, dev, el("td", "m", r.driver || "–"), cpu, el("td", "m", r.libc || "–"), el("td", "m", r.lean || "–"),
      el("td", "m", r.kernel || "–"), el("td", "m", day(r) || "–"), tally([0]), tally([1, 2]), tally([3, 4]));
    tr.title = ["system " + r.system, "cc " + r.cc, "leanc " + r.leanc, "flags " + r.flags, "NumLeanNativeFalse " + r.rev + (r.modified ? " (modified)" : ""),
      "NumLean " + r.numlean, "NumLeanOpenCL " + (r.opencl || "–"), "C compiler " + r.compiler, "CPU features " + r.features,
      "tuning " + (r.tuning || "default")].join("\n");
    tbody.append(tr);
  }
  if (!rs.length) { const tr = el("tr"); const td = el("td", null, DATA.runs.length ? "No run matches." : "No result files yet."); td.colSpan = cols.length; tr.append(td); tbody.append(tr); }
  table.append(tbody);
}

// ---- the tests
const LAYERS = [...new Set(DATA.tests.map(t => t.layer))].sort();
for (const L of LAYERS) {
  const name = (DATA.tests.find(t => t.layer === L) || {}).layer_name || "";
  const b = el("button", "chip", "L" + L + " " + name); b.type = "button"; b.id = "layer" + L;
  b.setAttribute("aria-pressed", state.layers.has(L));
  b.onclick = () => { state.layers.has(L) ? state.layers.delete(L) : state.layers.add(L); b.setAttribute("aria-pressed", state.layers.has(L)); save(); drawTests(); };
  $("layerChips").append(b);
}
$("groupBy").value = state.groupBy; $("onlyFalse").checked = state.onlyFalse; $("onlyDiff").checked = state.onlyDiff;
$("groupBy").onchange = (e) => { state.groupBy = e.target.value; save(); drawTests(); };
$("onlyFalse").onchange = (e) => { state.onlyFalse = e.target.checked; save(); drawTests(); };
$("onlyDiff").onchange = (e) => { state.onlyDiff = e.target.checked; save(); drawTests(); };

const tip = $("tip");
function showTip(t, at) {
  const g = DATA.gaps[t.gap];
  tip.replaceChildren(document.createTextNode(t.doc));
  if (g) tip.append(el("em", null, "It tests the belief: " + g.claim + "."));
  tip.append(el("em", null, "Click for details and the code."));
  tip.hidden = false;
  const b = at.getBoundingClientRect(); const w = Math.min(416, window.innerWidth - 24);
  tip.style.left = Math.max(12, Math.min(b.left, window.innerWidth - w - 12)) + "px";
  const below = b.bottom + 8; tip.style.top = (below + tip.offsetHeight > window.innerHeight ? Math.max(8, b.top - tip.offsetHeight - 8) : below) + "px";
}
const hideTip = () => { tip.hidden = true; };

function distribution(t, rs) {
  const n = { holds: 0, refuted: 0, other: 0, none: 0 };
  for (const r of rs) { const o = outcome(t, r); n[o === "holds" || o === "refuted" ? o : o ? "other" : "none"]++; }
  const d = el("div", "dist"); const bar = el("div", "bar");
  for (const k of ["refuted", "other", "holds", "none"]) if (n[k]) { const i = el("i", k); i.style.flex = n[k]; bar.append(i); }
  const ran = rs.length - n.none;
  d.append(bar, el("span", null, n.refuted ? n.refuted + "/" + ran + (t.soft ? " differ" : " native ⊢ False") : n.other ? n.other + "/" + ran + " no answer" : ran ? "holds on " + ran : "not run"));
  d.title = n.refuted + " refuted, " + n.holds + " hold, " + n.other + " timed out or crashed, " + n.none + " not run, of " + rs.length + " runs shown";
  return d;
}

function declList(g) {
  const w = el("div", "decls"); w.append(el("div", "note", "Declarations of this gap:"));
  for (const x of g.decls) { const line = el("div");
    const a = el(x.url ? "a" : "span", "mono", x.name); if (x.url) { a.href = x.url; a.target = "_blank"; a.rel = "noopener"; } line.append(a);
    line.append(el("small", null, "  " + (["implemented_by", "extern", "axiom"].includes(x.trusted) ? "@[" + x.trusted + "]" : x.trusted)));
    if (x.body) { line.append(el("small", null, ", runs ")); const b = el(x.body_url ? "a" : "span", "mono", x.body); if (x.body_url) { b.href = x.body_url; b.target = "_blank"; b.rel = "noopener"; } line.append(b); }
    w.append(line); }
  return w;
}

function showGap(g) {
  const d = $("detail"); d.replaceChildren(); d.hidden = false;
  const head = el("div", "head"); head.append(el("span", "mono", g.id), el("span", "note", g.kind), el("span", "note", g.status || "open"));
  d.append(head, el("p", "doc", g.claim + "."), el("p", "doc note", g.doc), declList(g));
}

function drawGaps() {
  const table = $("gaps"); table.replaceChildren(); const shown = shownRuns();
  const head = el("tr"); for (const h of ["What is believed", "Kind", "Status", "Tests", "Refuted in the " + shown.length + " runs shown"]) head.append(el("th", null, h));
  const thead = el("thead"); thead.append(head); const tbody = el("tbody");
  for (const g of Object.values(DATA.gaps)) {
    const ts = DATA.tests.filter(t => t.gap === g.id);
    const tr = el("tr", state.gap === g.id ? "on" : ""); const c = el("td", "claim"); const b = el("button", null, g.claim); b.type = "button";
    b.onclick = () => { state.gap = state.gap === g.id ? null : g.id; drawGaps(); drawTests(); if (state.gap) showGap(g); };
    c.append(b, el("small", null, g.decls.length + " declarations")); 
    // a run refutes the gap when one of its tests is refuted there; layers above 2 are counted apart
    const hard = shown.filter(r => ts.some(t => !t.soft && outcome(t, r) === "refuted")).length;
    const soft = shown.filter(r => ts.some(t => t.soft && outcome(t, r) === "refuted")).length;
    const stuck = shown.filter(r => ts.some(t => ["timeout", "crashed"].includes(outcome(t, r)))).length;
    const v = el("td"); const w = el("span", "tally");
    if (hard) w.append(pill("refuted", 0, hard + "/" + shown.length));
    if (soft) w.append(pill("refuted", 4, soft + "/" + shown.length));
    if (stuck) w.append(pill("timeout", 0, stuck + "/" + shown.length));
    if (!hard && !soft && !stuck) w.append(pill(shown.length ? "holds" : "", 0));
    v.append(w);
    const n = el("td", "m", ts.length); n.style.fontFamily = "var(--mono)";
    tr.append(c, el("td", "kind", g.kind), el("td", "kind", g.status || "open"), n, v); tbody.append(tr);
  }
  table.append(thead, tbody);
}

function showDetail(t, r) {
  const d = $("detail"); d.replaceChildren(); d.hidden = false;
  const head = el("div", "head"); head.append(el("span", "mono", t.name), el("span", "note", "layer " + t.layer + ", " + t.layer_name));
  d.append(head, el("p", "doc", t.doc));
  const dl = el("dl");
  const row = (k, text, url, mono) => { if (!text) return; const dd = el("dd");
    if (url) { const a = el("a", null, text); a.href = url; a.target = "_blank"; a.rel = "noopener"; dd.append(a); } else dd.append(el("span", mono ? "mono" : null, text));
    dl.append(el("dt", null, k), dd); };
  const g = DATA.gaps[t.gap];
  if (g) row("the belief it tests", g.claim);
  row("the test", t.src, t.src_url, true);
  row("what it calls", t.target, t.target_url, true);
  row("the compiled code behind it", t.body, t.body_url, true);
  row("the theorem a difference contradicts", t.breaks, null, true);
  row("assumes, without a proof", t.assumes);
  row("a proof of False from it", t.certified ? t.certified + " (lake build " + t.certified + ")" : "", t.certified ? REPO + "/blob/main/" + t.certified.replace(/\./g, "/") + ".lean" : null, true);
  d.append(dl);
  if (g) d.append(declList(g));
  if (r) {
    const h = el("div", "head"); h.append(pill(outcome(t, r), t.layer, null, t.soft), el("span", "note", "on " + r.device + (day(r) ? ", " + day(r) : "")));
    const a = el("a", "note", "whole result file"); a.href = DATA.results_url + r.id + ".json"; a.target = "_blank"; a.rel = "noopener"; h.append(a);
    d.append(h); const text = detailOf(t, r); if (text) d.append(el("pre", null, text));
  }
  const rs = shownRuns(); const by = {};
  for (const x of rs) { const o = outcome(t, x) || "none"; (by[o] = by[o] || []).push(x.device + (day(x) ? " (" + day(x) + ")" : "")); }
  const across = el("div", "across"); across.append(el("div", "note", "Across the " + rs.length + " runs shown above:"));
  for (const o of [...ORDER, "none"]) if (by[o]) { const line = el("div"); line.append(pill(o === "none" ? "" : o, t.layer, by[o].length, t.soft), el("span", "who", by[o].slice(0, 30).join(", ") + (by[o].length > 30 ? ", …" : ""))); across.append(line); }
  d.append(across);
}

function drawTests() {
  const table = $("matrix"); table.replaceChildren();
  const shown = shownRuns(); const cmp = comparedRuns();
  const hr = el("tr"); hr.append(el("th", "name", "test"), el("th", null, "the " + shown.length + " runs shown"));
  for (const r of cmp) { const th = el("th", null, r.device); th.append(el("small", null, [r.driver, r.lean && "Lean " + r.lean, day(r)].filter(Boolean).join(" · "))); hr.append(th); }
  const thead = el("thead"); thead.append(hr); table.append(thead);
  const key = (t) => state.groupBy === "target" ? t.target + "|" + t.breaks : state.groupBy === "gap" ? t.gap : "L" + t.layer;
  let tests = DATA.tests.filter(t => state.layers.has(t.layer) && (!state.gap || t.gap === state.gap));
  $("gapClear").hidden = !state.gap;
  if (state.onlyFalse) tests = tests.filter(t => shown.concat(cmp).some(r => outcome(t, r) === "refuted"));
  if (state.onlyDiff) tests = tests.filter(t => new Set((cmp.length > 1 ? cmp : shown).map(r => outcome(t, r))).size > 1);
  { const first = {}; tests.forEach((t, i) => { if (!(key(t) in first)) first[key(t)] = i; });
    tests = [...tests].sort((a, b) => first[key(a)] - first[key(b)]); }
  const tbody = el("tbody"); let group = null;
  for (const t of tests) {
    if (key(t) !== group) {
      group = key(t); const tr = el("tr", "group"); const td = el("td"); td.colSpan = cmp.length + 2;
      if (state.groupBy === "target") { td.append("through ", el("b", null, t.target)); if (t.breaks) td.append(" · a difference refutes ", el("b", null, t.breaks)); }
      else if (state.groupBy === "gap") { const g = DATA.gaps[t.gap]; td.append(el("b", null, g ? g.claim : t.gap)); if (g) td.append(" · " + g.kind); }
      else td.append(el("b", null, "L" + t.layer + " " + t.layer_name));
      tr.append(td); tbody.append(tr);
    }
    const tr = el("tr", state.sel === t.name ? "sel" : "");
    const name = el("td", "name"); const nb = el("button"); nb.type = "button";
    nb.append(el("span", "lay", "L" + t.layer), t.name + (t.certified ? " ✓" : ""));
    nb.onclick = () => { state.sel = t.name; hideTip(); drawTests(); showDetail(t, null); };
    nb.onmouseenter = nb.onfocus = () => showTip(t, nb); nb.onmouseleave = nb.onblur = hideTip;
    name.append(nb); tr.append(name);
    const dc = el("td"); dc.append(distribution(t, shown)); tr.append(dc);
    for (const r of cmp) {
      const td = el("td", "cell"); const b = el("button"); b.type = "button"; const o = outcome(t, r);
      b.append(pill(o, t.layer, null, t.soft)); b.title = o ? detailOf(t, r).split("\n")[0].slice(0, 220) : "this run has no such test";
      b.setAttribute("aria-label", t.name + " on " + r.device + ": " + (o || "not run"));
      b.onclick = () => { state.sel = t.name; drawTests(); showDetail(t, r); };
      td.append(b); tr.append(td);
    }
    tbody.append(tr);
  }
  if (!tests.length) { const tr = el("tr"); const td = el("td", null, "No test matches these filters."); td.colSpan = cmp.length + 2; tr.append(td); tbody.append(tr); }
  table.append(tbody);
}

// ---- the inventory
(() => {
  const table = $("inv"); const head = el("tr");
  for (const h of ["Library", "Trusted by", "Declarations", "With a test"]) head.append(el("th", null, h));
  const thead = el("thead"); thead.append(head); const tbody = el("tbody");
  let n = 0, k = 0;
  for (const x of DATA.inventory) { const tr = el("tr"); tr.append(el("td", null, x.lib), el("td", "mono", "@[" + x.kind + "]"), el("td", "n", x.n), el("td", "n", x.tested)); tbody.append(tr); n += x.n; k += x.tested; }
  const tr = el("tr"); tr.append(el("td", null, "all"), el("td"), el("td", "n", n), el("td", "n", k)); tbody.append(tr);
  table.append(thead, tbody);
})();

$("gapClear").onclick = () => { state.gap = null; drawGaps(); drawTests(); };
drawRuns(); drawGaps(); drawTests();
window.addEventListener("scroll", hideTip, true);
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
                '<meta name="viewport" content="width=device-width, initial-scale=1">\n</head>\n<body>\n'
                + body + "</body>\n</html>\n")
    os.makedirs(os.path.dirname(os.path.abspath(out)), exist_ok=True)
    with open(out, "w") as f:
        f.write(text)
    print(f"written: {out}")


if __name__ == "__main__":
    main()

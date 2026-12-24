#!/usr/bin/env python3
"""Live Multi-Droplet (`big` + `mega` + `yo` + `local`) Web & Terminal Dashboard for B(2,5).

Deposited by gemini-a631, task #810. Zero external Python package dependencies.
Balances plain-English mathematical clarity and live per-droplet cost/uptime tracking with
exact solver telemetry and algebraic invariant diagnostics (`Central33`, `BF37`, SOS, HWW DAG).

Usage:
  python3 dashboard/dashboard.py --hosts big,mega --port 8787   # Live Web UI at http://127.0.0.1:8787
  python3 dashboard/dashboard.py --hosts big,mega --once        # Instant rich terminal snapshot
  python3 dashboard/dashboard.py --hosts big,mega --tui         # Refreshing terminal dashboard
"""
import argparse
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
import json
import pathlib
import re
import sys
import threading
import time

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "fleet"))
sys.path.insert(0, str(HERE.parent / "finiteness"))

import fleet  # noqa: E402
import hww_dag  # noqa: E402
import sos_pincer  # noqa: E402
import target_net  # noqa: E402

# Human-readable plain-English catalog for every search job in our manifest
JOB_CATALOG = {
    "fin_Eplus_split21": {
        "title": "The 42-letter word E_+ split as 21 = 21 (FortyTwo.lean): it holds in B(2,5) iff B(2,5) is finite",
        "hit_gives": "proof that B(2,5) is finite",
        "section": "finiteness",
        "default_start_len": 42,
        "default_cap": 64,
    },
    "fin_Adjacent76_46x46": {
        "title": "The 76-letter word S = [U_46, w_12] of PR #807 reduced to 46 = 46 (U_34 w_12 = w_12 U_34): holds iff B(2,5) is finite",
        "hit_gives": "proof that B(2,5) is finite",
        "section": "finiteness",
        "default_start_len": 76,
        "default_cap": 84,
    },
    "fin_Positive_U34_V29": {
        "title": "The positive pair U_34 = V_29 (34 vs 29 letters, Positive34.lean): holds in B(2,5) iff B(2,5) is finite",
        "hit_gives": "proof that B(2,5) is finite",
        "section": "finiteness",
        "default_start_len": 63,
        "default_cap": 68,
    },
    "fin_Shlepkin_D44_collapse": {
        "title": "The 44-letter universal pair word D_44 (Catalogue.md) with p <= 6 (1,256-brick θ-closed) Trie: 1 in B(2,5) => B(2,5) is finite",
        "hit_gives": "proof that B(2,5) is finite",
        "section": "finiteness",
        "default_start_len": 44,
        "default_cap": 72,
    },
    "fin_Shlepkin_S1_30x30": {
        "title": "Shlepkin's positive 60-letter S_1 relator split as 30 = 30 (Catalogue.md): holds in B(2,5) => B(2,5) is finite",
        "hit_gives": "proof that B(2,5) is finite",
        "section": "finiteness",
        "default_start_len": 60,
        "default_cap": 76,
    },
    "fin_W54_mirror_tauA": {
        "title": "The 54-letter word W_54 (Shlepkin Row 29, doubly mirror-self-dual under tau_b & tau_a): bounds <a, b a b^-1>",
        "hit_gives": "finiteness of <a, b a b^-1> rung",
        "section": "finiteness",
        "default_start_len": 54,
        "default_cap": 78,
    },
    "fin_OneShift_uz_eq_w": {
        "title": "OneShift.lean relation u^z = w on <b, a b A, a^2 b A^2> (already trivial in BF37 G_4 affine model!)",
        "hit_gives": "proof that B(2,5) is finite",
        "section": "finiteness",
        "default_start_len": 80,
        "default_cap": 116,
    },
    "fin_Q14Invisible_CommEplus": {
        "title": "Q_14(G_5)-invisible commutator [[E_+, b], E_+] = 1 as 82 = 84 split E_+^b E_+ = E_+ E_+^b (Central33 = 0)",
        "hit_gives": "proof that B(2,5) is finite",
        "section": "finiteness",
        "default_start_len": 166,
        "default_cap": 112,
    },
    "j2_mirror_theta_collapse": {
        "title": "42-letter second pentagon J_2 with <theta> 2x quotient & two-path zero-drop tau_b mirror test",
        "hit_gives": "proof of J_2 = 1",
        "section": "j2",
        "default_start_len": 42,
        "default_cap": 72,
    },
    "j2_excursion_210": {
        "title": "J_2 with room to grow to 210 letters and a scheduled descent",
        "hit_gives": "proof of J_2 = 1",
        "section": "j2",
        "default_start_len": 42,
        "default_cap": 210,
    },
    "j2_bidir_Y1_plus5_light": {
        "title": "Bidirectional G_5 light-only conjugacy search J_2 <-> Y_1^+5 (--max-root-len 5 enforced by verifier)",
        "hit_gives": "proof of J_2 = 1 (via G_5)",
        "section": "j2",
        "default_start_len": 42,
        "default_cap": 76,
    },
    "j2_bidir_Y2_minus5_light": {
        "title": "Bidirectional G_5 light-only conjugacy search J_2 <-> Y_2^-5 (--max-root-len 5 enforced by verifier)",
        "hit_gives": "proof of J_2 = 1 (via G_5)",
        "section": "j2",
        "default_start_len": 42,
        "default_cap": 76,
    },
}

HTML_PAGE = r"""<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>B(2,5) compute</title>
<style>
  /* Layout idea: verdict and counts first, then one list of searches grouped by
     what a hit would prove, then machines, routes and the process audit. */
  :root {
    --bg: #f5f6f9;
    --surface: #ffffff;
    --sunken: #eceef3;
    --line: #dcdfe7;
    --text: #171a21;
    --sub: #586072;
    --accent: #3b4fc4;
    --good: #1a7f43;
    --good-bg: #e3f4e9;
    --warn: #96600a;
    --warn-bg: #fbf0d7;
    --bad: #b3261e;
    --bad-bg: #fbe6e4;
    --run-bg: #e4e8fb;
    --idle-bg: #e9ebf0;
    --font: system-ui, -apple-system, "Segoe UI", Roboto, "Helvetica Neue", Arial, sans-serif;
    --mono: ui-monospace, "SF Mono", Menlo, Consolas, monospace;
  }
  @media (prefers-color-scheme: dark) {
    :root:not([data-theme="light"]) {
      color-scheme: dark;
      --bg: #101218;
      --surface: #181b23;
      --sunken: #1f232d;
      --line: #2b303c;
      --text: #e9ecf2;
      --sub: #9aa3b5;
      --accent: #8c9bf5;
      --good: #58c783;
      --good-bg: #173224;
      --warn: #e3b556;
      --warn-bg: #362b12;
      --bad: #f08a82;
      --bad-bg: #3a1c1a;
      --run-bg: #222a52;
      --idle-bg: #252a35;
    }
  }
  * { box-sizing: border-box; }
  html, body { margin: 0; }
  body {
    background: var(--bg);
    color: var(--text);
    font: 14px/1.5 var(--font);
    padding: 28px 20px 64px;
  }
  .wrap { max-width: 1120px; margin: 0 auto; display: flex; flex-direction: column; gap: 28px; }
  h1 { font-size: 22px; line-height: 1.25; margin: 0; letter-spacing: -0.01em; text-wrap: balance; }
  h2 { font-size: 13px; margin: 0; text-transform: uppercase; letter-spacing: 0.07em; color: var(--sub); font-weight: 650; }
  h3 { font-size: 14px; margin: 0; font-weight: 650; }
  p { margin: 0; }
  code { font: 12px var(--mono); background: var(--sunken); padding: 1px 5px; border-radius: 4px; overflow-wrap: anywhere; }
  .num { font-variant-numeric: tabular-nums; }
  .sub-note { color: var(--sub); font-size: 12.5px; }

  /* Header */
  .top-bar { display: flex; justify-content: space-between; align-items: flex-end; gap: 16px; flex-wrap: wrap; }
  .meta-line { color: var(--sub); font-size: 13px; margin-top: 4px; }
  .spend-pill { text-align: right; }
  .spend-pill .big-num { font-size: 18px; font-weight: 650; font-variant-numeric: tabular-nums; }
  .spend-pill .small-cap { font-size: 12.5px; color: var(--sub); }

  /* Verdict */
  .verdict { background: var(--surface); border: 1px solid var(--line); border-left: 4px solid var(--sub); border-radius: 10px; padding: 16px 18px; display: flex; flex-direction: column; gap: 12px; }
  .verdict.is-proof { border-left-color: var(--good); }
  .verdict.is-warn { border-left-color: var(--warn); }
  .verdict .headline { font-size: 18px; font-weight: 650; text-wrap: balance; }
  .stats { display: flex; flex-wrap: wrap; gap: 8px 28px; }
  .stat .n { font-size: 22px; font-weight: 650; font-variant-numeric: tabular-nums; line-height: 1.2; }
  .stat .l { font-size: 12.5px; color: var(--sub); }
  .cert-banner { display: none; padding: 12px 16px; border-radius: 10px; background: var(--good-bg); border: 1px solid var(--good); color: var(--good); overflow-wrap: anywhere; }
  .warn-note { margin-top: 6px; padding: 6px 10px; border-left: 3px solid var(--warn); background: var(--warn-bg); color: var(--warn); font-size: 12.5px; border-radius: 0 6px 6px 0; }

  /* Chips */
  .chip { display: inline-block; padding: 2px 9px; border-radius: 999px; font-size: 12px; font-weight: 600; white-space: nowrap; background: var(--idle-bg); color: var(--sub); }
  .st-running { background: var(--run-bg); color: var(--accent); }
  .st-done { background: var(--good-bg); color: var(--good); }
  .st-noproof { background: var(--idle-bg); color: var(--text); }
  .st-warn { background: var(--warn-bg); color: var(--warn); }
  .st-queued { background: transparent; border: 1px solid var(--line); color: var(--sub); }

  /* Section head with controls */
  .sec { display: flex; flex-direction: column; gap: 12px; }
  .sec-head { display: flex; justify-content: space-between; align-items: center; gap: 12px; flex-wrap: wrap; }
  .controls { display: flex; flex-wrap: wrap; gap: 6px; align-items: center; }
  .controls input { position: absolute; opacity: 0; pointer-events: none; }
  .controls label { cursor: pointer; padding: 4px 11px; border-radius: 999px; border: 1px solid var(--line); font-size: 12.5px; color: var(--sub); background: var(--surface); user-select: none; }
  .controls label:hover { color: var(--text); }
  .controls input:checked + label { background: var(--accent); border-color: var(--accent); color: var(--surface); }
  .controls input:focus-visible + label { outline: 2px solid var(--accent); outline-offset: 2px; }
  .controls .gap { width: 10px; }

  /* Running cards */
  .run-list { display: grid; grid-template-columns: repeat(auto-fill, minmax(min(100%, 320px), 1fr)); gap: 12px; }
  .run-card { background: var(--surface); border: 1px solid var(--line); border-radius: 10px; padding: 14px 16px; display: flex; flex-direction: column; gap: 8px; min-width: 0; }
  .run-card .row { display: flex; justify-content: space-between; gap: 4px 10px; align-items: baseline; flex-wrap: wrap; }
  .run-card .chip { min-width: 0; max-width: 100%; white-space: normal; overflow-wrap: anywhere; }
  .run-card h3 { min-width: 0; overflow-wrap: anywhere; }
  .empty { color: var(--sub); padding: 14px 16px; background: var(--surface); border: 1px dashed var(--line); border-radius: 10px; }

  /* Progress */
  .pbar-bg { height: 6px; background: var(--sunken); border-radius: 999px; overflow: hidden; margin-top: 5px; }
  .pbar-fill { height: 100%; background: var(--accent); border-radius: 999px; }
  .pbar-fill.good { background: var(--good); }
  .pbar-fill.warn { background: var(--warn); }
  .pbar-fill.bad { background: var(--bad); }
  @media (prefers-reduced-motion: no-preference) { .pbar-fill { transition: width 0.35s ease; } }

  /* Tables */
  .table-box { background: var(--surface); border: 1px solid var(--line); border-radius: 10px; overflow-x: auto; }
  table { width: 100%; border-collapse: collapse; font-size: 13.5px; }
  th, td { text-align: left; padding: 10px 14px; border-bottom: 1px solid var(--line); vertical-align: top; }
  th { color: var(--sub); font-weight: 600; font-size: 12px; background: var(--sunken); white-space: nowrap; }
  tr:last-child td { border-bottom: none; }
  tr.group td { background: var(--sunken); font-weight: 650; font-size: 12.5px; padding: 7px 14px; }
  td.name { min-width: 240px; }
  td.name .t { font-weight: 600; }
  td.prog-wrap { min-width: 150px; }
  .inv { display: none; }
  body:has(#show-inv:checked) .inv { display: block; }
  /* Filters. A row matches Running by its live attempt, which a retained proof does not hide. */
  body:has(#f-running:checked) #all-searches-tbody tr[data-state]:not([data-live="1"]),
  body:has(#f-proof:checked) #all-searches-tbody tr[data-state]:not([data-state="proof"]),
  body:has(#f-noproof:checked) #all-searches-tbody tr[data-state]:not([data-state="noproof"]),
  body:has(#f-queued:checked) #all-searches-tbody tr[data-state]:not([data-state="queued"]),
  body:has(#f-attention:checked) #all-searches-tbody tr[data-state]:not([data-state="attention"]),
  body:has(#f-running:checked) tr.group[data-running="0"],
  body:has(#f-proof:checked) tr.group[data-proof="0"],
  body:has(#f-noproof:checked) tr.group[data-noproof="0"],
  body:has(#f-queued:checked) tr.group[data-queued="0"],
  body:has(#f-attention:checked) tr.group[data-attention="0"] { display: none; }
  tr.group .c, tr.nomatch { display: none; }
  body:has(#f-all:checked) tr.group .c-all,
  body:has(#f-running:checked) tr.group .c-running,
  body:has(#f-proof:checked) tr.group .c-proof,
  body:has(#f-noproof:checked) tr.group .c-noproof,
  body:has(#f-queued:checked) tr.group .c-queued,
  body:has(#f-attention:checked) tr.group .c-attention { display: inline; }
  body:has(#f-running:checked) tr.nm-running,
  body:has(#f-proof:checked) tr.nm-proof,
  body:has(#f-noproof:checked) tr.nm-noproof,
  body:has(#f-queued:checked) tr.nm-queued,
  body:has(#f-attention:checked) tr.nm-attention { display: table-row; }

  /* Machines */
  .machines { display: grid; grid-template-columns: repeat(auto-fill, minmax(min(100%, 300px), 1fr)); gap: 12px; }
  .machine { background: var(--surface); border: 1px solid var(--line); border-radius: 10px; padding: 14px 16px; display: flex; flex-direction: column; gap: 10px; min-width: 0; }
  .machine.down { border-style: dashed; color: var(--sub); }
  .machine .row { display: flex; justify-content: space-between; gap: 10px; align-items: baseline; flex-wrap: wrap; }
  .meter .lab { display: flex; justify-content: space-between; font-size: 12.5px; color: var(--sub); }
  .meter .lab b { color: var(--text); font-weight: 600; font-variant-numeric: tabular-nums; }

  /* Routes */
  .routes { display: grid; grid-template-columns: repeat(auto-fit, minmax(min(100%, 440px), 1fr)); gap: 12px; }
  .route { background: var(--surface); border: 1px solid var(--line); border-radius: 10px; padding: 14px 16px; display: flex; flex-direction: column; gap: 6px; min-width: 0; }
  .route .big { font-size: 16px; font-weight: 650; }
  .route dl { margin: 0; display: grid; grid-template-columns: auto 1fr; gap: 2px 10px; font-size: 13px; }
  .route dt { color: var(--sub); }
  .route dd { margin: 0; }

  details.fold > summary { cursor: pointer; list-style: none; display: flex; align-items: center; gap: 8px; }
  details.fold > summary::-webkit-details-marker { display: none; }
  details.fold > summary::before { content: "▸"; color: var(--sub); }
  details.fold[open] > summary::before { content: "▾"; }
  details.fold > summary:focus-visible { outline: 2px solid var(--accent); outline-offset: 3px; border-radius: 4px; }
  details.fold > .table-box { margin-top: 12px; }
  footer { color: var(--sub); font-size: 12.5px; }
  @media (max-width: 480px) { body { padding: 18px 16px 48px; } .spend-pill { text-align: left; } }
</style>
</head>
<body>
<div class="wrap">
  <header class="top-bar">
    <div>
      <h1 id="hdr-title">B(2,5) compute</h1>
      <div class="meta-line" id="hdr-sub">Connecting to the machines…</div>
    </div>
    <div class="spend-pill" id="spend-pill">
      <div class="big-num">$0.00 so far</div>
      <div class="small-cap">reading machine costs…</div>
    </div>
  </header>

  <div id="cert-banner" class="cert-banner"></div>

  <div class="verdict" id="answers-box">
    <p class="headline">Loading the current status…</p>
  </div>

  <section class="sec">
    <div class="sec-head"><h2>Running now</h2></div>
    <div class="run-list" id="running-tbody">
      <div class="empty">Reading the running searches…</div>
    </div>
  </section>

  <section class="sec">
    <div class="sec-head">
      <h2>All searches</h2>
      <div class="controls">
        <input type="radio" name="flt" id="f-all" checked><label for="f-all">All</label>
        <input type="radio" name="flt" id="f-running"><label for="f-running">Running</label>
        <input type="radio" name="flt" id="f-proof"><label for="f-proof">Proof</label>
        <input type="radio" name="flt" id="f-attention"><label for="f-attention">Needs attention</label>
        <input type="radio" name="flt" id="f-noproof"><label for="f-noproof">Finished, no proof</label>
        <input type="radio" name="flt" id="f-queued"><label for="f-queued">Queued</label>
        <span class="gap"></span>
        <input type="checkbox" id="show-inv"><label for="show-inv">Show invariants</label>
      </div>
    </div>
    <p class="sub-note">Every target is trivial in R(2,5). A search counts as a proof only after <code>verify_cert.py</code> accepts its certificate for that exact claim.</p>
    <div class="table-box">
      <table>
        <thead>
          <tr><th>Search</th><th>State</th><th>Progress</th><th>Word lengths</th></tr>
        </thead>
        <tbody id="all-searches-tbody"></tbody>
      </table>
    </div>
  </section>

  <section class="sec">
    <div class="sec-head"><h2>Machines</h2></div>
    <div class="machines" id="machines-cards"></div>
  </section>

  <section class="sec">
    <div class="sec-head"><h2>Other routes to finiteness</h2></div>
    <div class="routes" id="routes-tbody"></div>
  </section>

  <section class="sec">
    <details class="fold">
      <summary><h2 id="procs-title">Processes</h2></summary>
      <div class="table-box">
        <table>
          <thead>
            <tr><th>Host</th><th>Owner</th><th>PID</th><th>CPU</th><th>RAM</th><th>Cores</th><th>Elapsed</th><th>Command</th></tr>
          </thead>
          <tbody id="procs-tbody"></tbody>
        </table>
      </div>
    </details>
  </section>

  <footer>Refreshes every 5 seconds. Tasks #810 and #843.</footer>
</div>

<script>
function esc(v) {
  return String(v ?? '')
    .replace(/&/g, '&amp;')
    .replace(/</g, '&lt;')
    .replace(/>/g, '&gt;')
    .replace(/"/g, '&quot;')
    .replace(/'/g, '&#39;');
}

function fmtDur(sec) {
  if (!sec || sec < 0) return '—';
  const s = Math.round(sec);
  const h = Math.floor(s / 3600);
  const m = Math.floor((s % 3600) / 60);
  const r = s % 60;
  if (h > 0) return `${h}h ${m}m`;
  if (m > 0) return `${m}m ${r}s`;
  return `${r}s`;
}

function num(v) { return (v || 0).toLocaleString(); }

// "Name of the word: what a hit means" -> the two parts, shown on separate lines.
function splitTitle(title) {
  const s = String(title ?? '');
  const i = s.indexOf(': ');
  return i < 0 ? [s, ''] : [s.slice(0, i), s.slice(i + 2)];
}

function bar(pct, tone) {
  const w = Math.min(100, Math.max(0, pct));
  return `<div class="pbar-bg"><div class="pbar-fill${tone ? ' ' + tone : ''}" style="width:${w}%"></div></div>`;
}

function stepPct(t) {
  return Math.round(((t.step || 0) / Math.max(1, t.max_steps || 60)) * 100);
}

function retainedPeak(t) {
  const peak = Number.isInteger(t.beam_peak) ? `, longest retained ${t.beam_peak}` : '';
  if (!t.light_meet) return peak;
  const target = t.light_meet + (t.fold_conj ? ' or its θ image' : '');
  const metric = t.light_meet.length === 23 ? 'guide penalty for' : 'projected distance to';
  return peak + `, ${metric} ${target} (left/right) ${t.meet_front_a ?? '–'}/${t.meet_front_b ?? '–'}`;
}

function retainedLengths(t) {
  const goal = Number.isInteger(t.goal_len) ? `, target now ${t.goal_len}` : '';
  return retainedPeak(t) + goal;
}

// One wording for the lengths of a live attempt, used by both lists.
function liveLengths(t, meta, isGap) {
  const sLen = t.start_len ?? meta.default_start_len;
  const mLen = t.min_len ?? sLen;
  const cLen = t.cur_len ?? mLen;
  const capL = t.max_len ?? meta.default_cap;
  return isGap
    ? `started at pair gap ${sLen}; smallest sampled leader gap <strong>${mLen}</strong>; pair gap now ${cLen} (per-word cap ${capL})`
    : `started at ${sLen} letters; shortest reached <strong>${mLen}</strong>; best now ${cLen}${retainedLengths(t)} (up to ${capL} allowed)`;
}

function waitingLengths(meta, isGap) {
  return isGap
    ? `pair-gap search (per-word cap ${meta.default_cap})`
    : `started at ${meta.default_start_len} letters (up to ${meta.default_cap} allowed)`;
}

// A slow probe can outlast the refresh interval. Avoid queued, out-of-order snapshots.
let refreshing = false;
async function refresh() {
  if (refreshing) return;
  refreshing = true;
  try {
    const r = await fetch('/api/state');
    const st = await r.json();
    const fl = st.fleet;
    const sos = st.math.sos;
    const dag = st.math.dag;
    const catalog = st.catalog;
    const manifestJobs = st.manifest_jobs;

    const hostLabel = (fl.hosts || []).map(h => h.host).join(' and ') || 'big';
    document.getElementById('hdr-title').textContent = `B(2,5) compute on ${hostLabel}`;
    document.title = `B(2,5) compute on ${hostLabel}`;
    document.getElementById('hdr-sub').textContent = `Read from the machines at ${fl.timestamp}.`;

    document.getElementById('spend-pill').innerHTML = `
      <div class="big-num">$${fl.total_cost_so_far_usd.toFixed(2)} so far</div>
      <div class="small-cap">$${fl.total_hourly_usd.toFixed(2)} an hour &middot; $${fl.total_monthly_usd.toLocaleString()} a month</div>
    `;

    // The terminal and browser share the same run-bound projection. A retained
    // proof has its own identity, independent of the current attempt's metrics.
    const view = st.search_view;
    // A control job proves a word that is already known to collapse. Its certificate shows
    // that the pipeline works and is never announced as a result.
    const isControl = jid => ((st.catalog || {})[jid] || {}).section === 'control';
    const certLine = c => `[${esc(c.host)}] ${esc(c.file)} (${esc(c.run_id)}): ${esc(c.summary)}`;
    const certs = Object.keys(view.proofs).filter(j => !isControl(j)).map(j => certLine(view.proofs[j]));
    const controls = Object.keys(view.proofs).filter(isControl);
    const hostRows = Object.values(view.by_host).flat();
    const liveRunRows = hostRows.filter(row => row.status === 'RUNNING' || row.status === 'STARTING');
    const earlierRuns = hostRows.filter(row => row.busy && row.earlier);
    const otherWriters = hostRows.filter(row => row.busy && !row.earlier);
    const incomplete = fl.hosts.filter(h => !h.reachable || h.proof_scan_complete === false);
    const coverage = incomplete.length
      ? `<p class="warn-note">Incomplete proof coverage on ${incomplete.map(h => esc(h.host)).join(', ')}: a proof there could be missing from this page.</p>`
      : '';

    const cb = document.getElementById('cert-banner');
    if (certs.length > 0) {
      cb.style.display = 'block';
      cb.innerHTML = `<strong>Verified certificate found.</strong><br>` + certs.join('<br>');
    } else {
      cb.style.display = 'none';
    }

    // All searches: build the rows first, so that the counts in the summary match the list.
    // A job is live when a current attempt runs, whether or not an earlier run already proved its claim.
    const liveJobs = new Set(liveRunRows.map(row => row.job));
    const labels = { running: 'running', proof: 'with a proof', attention: 'need attention',
                     noproof: 'finished, no proof', queued: 'queued' };
    const counts = { running: 0, proof: 0, attention: 0, noproof: 0, queued: 0 };
    const order = { proof: 0, running: 1, attention: 2, noproof: 3, queued: 4 };
    const groups = {};
    for (const mj of manifestJobs) {
      const jid = mj.id;
      const meta = catalog[jid] || { title: jid, default_start_len: mj.lhs_len || mj.len || 42, default_cap: 72 };
      const row = view.by_job[jid];
      const t = row && row.progress;
      const status = row && row.status;
      const vc = view.proofs[jid];
      const occupied = otherWriters.some(r => r.job === jid);
      let state = 'queued';
      let stateHtml = `<span class="chip st-queued">queued</span>`;
      let progHtml = '';
      let wordHtml = '';

      const invBadges = [];
      if (mj.central33_light_lee !== undefined) {
        invBadges.push(`Central33 Lee=(${mj.central33_light_lee} light, ${mj.central33_heavy_lee} heavy), Q\u2086=${mj.scalar_Q6}`);
      }
      if (mj.bf37_g4_identity !== undefined) {
        invBadges.push(mj.bf37_g4_identity ? `BF37 G\u2084=identity` : `BF37 G\u2084\u22601`);
      }
      const mirBadge = mj.req_mirror_aut || mj.mirror_aut;
      if (mirBadge) {
        invBadges.push(`W(B\u2082) mirror=${esc(mirBadge)}`);
      }
      const invLine = invBadges.length ? `<div class="sub-note inv">${invBadges.join(' &middot; ')}</div>` : '';

      const isGapJob = mj.mode === 'bidir-eq';
      if (vc) {
        const retained = status !== 'VERIFIED';
        state = 'proof';
        stateHtml = `<span class="chip st-done">${retained ? 'retained proof' : 'verified proof!'}</span>`;
        progHtml = `<div>verified (${esc(vc.host)}, run ${esc(vc.run_id)})</div>${bar(100, 'good')}`;
        if (retained && row && status !== 'RUNNING' && status !== 'STARTING') {
          progHtml += `<div class="sub-note">Separate attempt on ${esc(row.host)}, run ${esc(row.run_id)}: ${esc(status)}</div>`;
        }
        // Live attempts come from the worker rows of every host: the projection above ranks a
        // verified run first, so a retry on another machine is not in `row`. The certificate
        // stays bound to its own host and run.
        for (const lr of liveRunRows.filter(r => r.job === jid)) {
          stateHtml += ` <span class="chip st-running">new attempt ${esc(lr.status.toLowerCase())} (${esc(lr.host)})</span>`;
          const lt = lr.progress;
          progHtml += `<div class="sub-note">Live attempt on ${esc(lr.host)}, run ${esc(lr.run_id)}: ${lt ? `step ${lt.step || 0} of ${lt.max_steps || 60}` : 'awaiting matching telemetry'}</div>`;
        }
        wordHtml = `<div><code>${esc(vc.summary)}</code></div>${invLine}`;
      } else if (status === 'RUNNING' || status === 'STARTING') {
        state = 'running';
        stateHtml = `<span class="chip st-running">${status.toLowerCase()} (${esc(row.host)})</span>`;
        if (!t) {
          progHtml = `<div>awaiting matching telemetry</div>${bar(4)}`;
          wordHtml = waitingLengths(meta, isGapJob) + invLine;
        } else {
          progHtml = `<div class="num">step ${t.step || 0} of ${t.max_steps || 60}</div>${bar(Math.max(4, stepPct(t)))}`;
          wordHtml = liveLengths(t, meta, isGapJob) + invLine;
        }
      } else if (status === 'NO_HIT') {
        state = 'noproof';
        stateHtml = `<span class="chip st-noproof">finished, no proof</span>`;
        progHtml = t ? `<div class="num">step ${t.step} of ${t.max_steps}</div>${bar(stepPct(t))}` : `<div>completed</div>`;
        wordHtml = t
          ? (isGapJob
              ? `started at pair gap ${t.start_len ?? meta.default_start_len}; smallest sampled leader gap ${t.min_len} (${num(t.visited)} visited)${invLine}`
              : `started at ${t.start_len ?? meta.default_start_len} letters; shortest reached ${t.min_len}${retainedPeak(t)} (${num(t.visited)} visited)${invLine}`)
          : `completed current search configuration without proof${invLine}`;
      } else if (status === 'FAILED' || status === 'UNVERIFIED') {
        // A failed or rejected verification, or a raw solver hit with no certificate bound to this claim.
        state = 'attention';
        stateHtml = `<span class="chip st-warn">unverified / retryable</span>`;
        progHtml = t ? `<div class="num">step ${t.step} of ${t.max_steps}</div>` : `<div>failed / rejected</div>`;
        wordHtml = `not verified for current manifest claim (kept retryable in launch queue)${invLine}`;
      } else {
        wordHtml = isGapJob
          ? `endpoints ${mj.lhs_len || meta.default_start_len}=${mj.rhs_len || meta.default_start_len} letters (per-word cap ${meta.default_cap})${invLine}`
          : `starts at ${meta.default_start_len} letters (words up to ${meta.default_cap} allowed)${invLine}`;
      }

      const earlierRun = earlierRuns.find(r => r.job === jid);
      if (earlierRun && !vc) {
        state = 'running';
        stateHtml = `<span class="chip st-running">running on ${esc(earlierRun.engine || 'an earlier release')} (${esc(earlierRun.host)})</span>`;
        progHtml = `<div class="sub-note">Started before the current release; it runs on its own binary.</div>`;
      } else if (occupied) {
        if (!row && !vc) { stateHtml = ''; state = 'attention'; }
        stateHtml += '<div class="warn-note">another writer active</div>';
      } else if (!row && !vc && incomplete.length) {
        state = 'attention';
        stateHtml = '<span class="chip st-warn">status incomplete</span>';
      }
      const live = liveJobs.has(jid) || !!earlierRun;
      if (state !== 'running' && !isControl(jid)) counts[state] += 1;
      if (live) counts.running += 1;
      const [name, meaning] = splitTitle(meta.title);
      const gives = meta.hit_gives || 'other searches';
      (groups[gives] = groups[gives] || []).push({ state, live, html: `<tr data-state="${state}" data-live="${live ? 1 : 0}">
        <td class="name"><div class="t">${esc(name)}</div>${meaning ? `<div class="sub-note">${esc(meaning)}</div>` : ''}<div class="sub-note inv"><code>${esc(jid)}</code> &middot; mode <code>${esc(mj.mode)}</code></div></td>
        <td>${stateHtml}</td>
        <td class="prog-wrap">${progHtml}</td>
        <td>${wordHtml}</td>
      </tr>` });
    }
    const allRows = [];
    for (const [gives, rows] of Object.entries(groups)) {
      rows.sort((a, b) => order[a.state] - order[b.state]);
      const n = { running: rows.filter(r => r.live).length };
      for (const k of ['proof', 'attention', 'noproof', 'queued']) n[k] = rows.filter(r => r.state === k).length;
      const data = Object.keys(n).map(k => `data-${k}="${n[k]}"`).join(' ');
      const spans = Object.keys(n).map(k => `<span class="c c-${k}">${n[k]} ${labels[k]}, of ${rows.length}</span>`).join('');
      allRows.push(`<tr class="group" ${data}><td colspan="4">A hit would give: ${esc(gives)} &middot; <span class="c c-all">${rows.length} ${rows.length === 1 ? 'search' : 'searches'}</span>${spans}</td></tr>`);
      for (const row of rows) allRows.push(row.html);
    }
    for (const k of Object.keys(counts)) {
      if (counts[k] === 0) allRows.push(`<tr class="nomatch nm-${k}"><td colspan="4" class="sub-note">No search is in this state.</td></tr>`);
    }
    document.getElementById('all-searches-tbody').innerHTML = manifestJobs.length
      ? allRows.join('')
      : `<tr><td colspan="4" class="sub-note">The manifest lists no search.</td></tr>`;

    // Summary: the verdict, then counts by state.
    const answers = document.getElementById('answers-box');
    answers.className = 'verdict' + (certs.length ? ' is-proof' : (incomplete.length || otherWriters.length || counts.attention ? ' is-warn' : ''));
    const stat = (n, label) => `<div class="stat"><div class="n">${n}</div><div class="l">${label}</div></div>`;
    answers.innerHTML = `
      <p class="headline">${certs.length ? 'Verified proof found. See the certificate above.' : 'No verified proof found on the checked hosts.'}</p>
      <div class="stats">
        ${Object.keys(counts).map(k => stat(counts[k], labels[k])).join('')}
      </div>
      ${controls.length ? `<p class="meta-line">Pipeline control passed: the known collapse ${controls.map(esc).join(', ')} was found and its certificate verified. This is a check of the machinery, not a new result.</p>` : ''}
      <p class="sub-note">${liveRunRows.length} current search workers running or starting on ${esc(hostLabel)}.${earlierRuns.length ? ` ${earlierRuns.length} more still running from the release before: ${earlierRuns.map(row => esc(row.job) + ' on ' + esc(row.host)).join(', ')}.` : ''}</p>
      ${coverage}
      ${otherWriters.length ? `<p class="warn-note">Other or unidentified writers: ${otherWriters.map(row => esc(row.job) + ' on ' + esc(row.host)).join(', ')}.</p>` : ''}
    `;

    // Running now: one card per live worker. Never raw solver telemetry that no certificate backs.
    const runRows = [];
    for (const row of liveRunRows) {
      const jid = row.job;
      const meta = catalog[jid] || { title: jid, hit_gives: '', default_cap: '—', default_start_len: '—' };
      const pinfo = row.proc;
      const coreNote = row.core_range ? ` &middot; cores ${esc(row.core_range)}` : '';
      const isPairGapRun = row.mode === 'bidir-eq';
      const t = row.progress;
      const [name] = splitTitle(meta.title);
      const where = `<span class="chip st-running">${esc(row.host)}</span>`;
      const head = `<div class="row"><h3>${esc(name)}</h3>${where}</div>
        <div class="sub-note">${meta.hit_gives ? 'a hit gives ' + esc(meta.hit_gives) + ' &middot; ' : ''}run ${esc(row.run_id)} &middot; <code>${esc(jid)}</code>${coreNote}</div>`;
      if (!t) {
        runRows.push(`<div class="run-card">${head}
          <div><div class="row"><span>${esc(row.status.toLowerCase())}, waiting for matching telemetry</span><span class="sub-note">${pinfo ? esc(pinfo.elapsed) : 'starting'}</span></div>${bar(4)}</div>
          <div class="sub-note">${waitingLengths(meta, isPairGapRun)}</div>
        </div>`);
        continue;
      }
      const foxStr = (t.min_fox !== undefined && t.min_fox !== null) ? `; min R\u2084 Fox dist ${t.min_fox}` : '';
      runRows.push(`<div class="run-card">${head}
        <div><div class="row"><span class="num">step ${t.step || 0} of ${t.max_steps || 60}</span><span class="sub-note">${pinfo ? esc(pinfo.elapsed) : fmtDur(t.elapsed_s)}</span></div>${bar(Math.max(3, stepPct(t)))}</div>
        <div>${liveLengths(t, meta, isPairGapRun)}${foxStr}</div>
        <div class="sub-note num">${num(t.visited)} words visited &middot; beam ${num(t.beam)}</div>
      </div>`);
    }
    document.getElementById('running-tbody').innerHTML = runRows.length
      ? runRows.join('')
      : `<div class="empty">No current search worker observed on the checked hosts.</div>`;

    // Machines: one card each, with load and memory meters and the cost.
    const mCards = [];
    for (const h of fl.hosts) {
      if (!h.reachable) {
        mCards.push(`<div class="machine down"><div class="row"><h3>${esc(h.display_name || h.host)}</h3><span class="chip st-warn">unreachable</span></div><div class="sub-note">${esc(h.error || 'no answer')}</div></div>`);
        continue;
      }
      const memUsed = Math.max(0, h.mem_total_gb - h.mem_avail_gb);
      const hrRate = (h.hourly_usd || 0).toFixed(2);
      const costNow = (h.cost_so_far_usd || 0).toFixed(2);
      const loadPct = 100 * h.load1 / Math.max(1, h.nproc);
      const memPct = 100 * memUsed / Math.max(1, h.mem_total_gb);
      const tone = p => (p >= 95 ? 'bad' : (p >= 80 ? 'warn' : ''));
      const idlePaid = (h.processes || []).length === 0 && (h.hourly_usd || 0) > 0;
      mCards.push(`<div class="machine">
        <div class="row"><h3>${esc(h.host)}</h3><span class="sub-note">${esc(h.size_spec || `${h.nproc} vCPU, ${Math.round(h.mem_total_gb)} GB`)}</span></div>
        <div class="sub-note">${esc(h.display_name || '')}</div>
        ${h.proof_scan_complete === false ? `<div class="warn-note">Incomplete proof scan: ${esc(h.proof_scan_error || 'retry pending')}</div>` : ''}
        ${idlePaid ? `<div class="warn-note">No solver is running on ${esc(h.host)}, which costs $${hrRate} an hour.</div>` : ''}
        <div class="meter"><div class="lab"><span>load, about ${h.free_cores_est} cores idle</span><b>${h.load1.toFixed(2)} of ${h.nproc}</b></div>${bar(loadPct, tone(loadPct))}</div>
        <div class="meter"><div class="lab"><span>memory</span><b>${Math.round(memUsed)} of ${Math.round(h.mem_total_gb)} GB</b></div>${bar(memPct, tone(memPct))}</div>
        <div class="row"><span class="sub-note">up ${esc(h.uptime_human || '—')}, since ${esc(h.up_since || '—')}</span><span class="num"><strong>$${costNow}</strong> <span class="sub-note">at $${hrRate} an hour</span></span></div>
      </div>`);
    }
    document.getElementById('machines-cards').innerHTML = mCards.length
      ? mCards.join('')
      : `<div class="empty">No machine is being read.</div>`;

    // Other routes to finiteness.
    const route = (name, file, big, rows) => `<div class="route">
      <div class="sub-note">${name} &middot; <code>${file}</code></div>
      <div class="big">${big}</div>
      <dl>${rows.map(([k, v]) => `<dt>${k}</dt><dd>${v}</dd>`).join('')}</dl>
    </div>`;
    document.getElementById('routes-tbody').innerHTML = [
      route('Spectral bound', 'finiteness/sos_pincer.py',
        `&rho; = ${sos.current_certified_rho.toFixed(6)}, needs &le; ${sos.target_threshold_twelve.toFixed(6)}`,
        [['now', `exact ${esc(sos.baseline_lambda_exact)}, &Vert;E&Vert;<sub>1</sub> = 0`],
         ['gap', `<strong>${sos.remaining_gap.toFixed(6)}</strong> to the cutoff of TWELVE.md, on V (&vert;V<sub>R</sub>&vert; = 125)`],
         ...(Number.isFinite(sos.conditional_geodesic_gap_L) ?
           [['conditional', `Geodesic walk bounds give L &le; ${sos.conditional_geodesic_L} (gap ${sos.conditional_geodesic_gap_L.toFixed(6)}) and W &le; ${sos.conditional_geodesic_W} as sufficient costs`]] : []),
         ['size', `supp(L) = ${sos.support_L} words, ${sos.distinct_V_R_images_in_supp_L} states of V<sub>R</sub>`]]),
      route('Coset enumeration', 'finiteness/target_net.py',
        `${st.math.tnet.s1_count} certified Heisenberg pair, 25 cosets`,
        [['target', `index [&langle;q, q<sup>a</sup>&rangle; : &langle;q&rangle;] &le; 25`],
         ['means', `two 52-letter laws [[q<sup>a</sup>,q],q] = [[q<sup>a</sup>,q],q<sup>a</sup>] = 1, trivial in R(2,5), close &langle;q,q<sup>a</sup>&rangle; at order &le; 125; then B(2,5) is finite by Single.adjacent and Engel.step`]]),
      route('Polycyclic generators', 'finiteness/hww_dag.py',
        `32 definitions and ${dag.num_pc_actor_memberships} actor rows`,
        [['target', `33 memberships [g<sub>j</sub>, a or b] &isin; &langle;g<sub>&gt;j</sub>&rangle;<sub>B</sub>`],
         ['checked', `all 33 rows of Lift/PC.md hold in R(2,5); the shortest, (${dag.shortest_8_pc_actor_rows[0].j},${dag.shortest_8_pc_actor_rows[0].i}), has ${dag.shortest_8_pc_actor_rows[0].ab_freely_reduced_len} letters; Reversal(g&#8323;,g&#8324;) has ${dag.reversal_g3_g4_len}`]]),
      route('Quotient invariants', 'engine/central33.hpp, gems.py',
        `Central33 (5<sup>67</sup>) and BF37`,
        [['cost', `O(33) per beam move; O(&vert;w&vert;) for the G<sub>4</sub> filter`],
         ['use', `guides the beam where the Fox distance is blind, on [N<sub>4</sub>, N<sub>4</sub>], and detects the 7 mirror symmetries of W(B<sub>2</sub>)`]]),
    ].join('');

    // Processes, collapsed by default.
    const procRows = [];
    let nProcs = 0;
    for (const h of fl.hosts) {
      if (!h.reachable) continue;
      const procs = h.processes || [];
      if (procs.length === 0 && (h.hourly_usd || 0) > 0) {
        procRows.push(`<tr>
          <td><strong>${esc(h.host)}</strong></td>
          <td><span class="chip st-queued">idle</span></td>
          <td>—</td><td>0.0%</td><td>0.0%</td><td>—</td><td>—</td>
          <td><div class="warn-note">${esc(h.host)} costs $${h.hourly_usd.toFixed(2)} an hour and has no active solver process.</div></td>
        </tr>`);
      }
      for (const p of procs) {
        nProcs += 1;
        const ownerHtml = p.ours ? `<span class="chip st-done">burnside-compute</span>` : `<span class="chip st-warn">external</span>`;
        const warn = p.diagnosis ? `<div class="warn-note">${esc(p.diagnosis)}</div>` : '';
        procRows.push(`<tr>
          <td><strong>${esc(h.host)}</strong></td>
          <td>${ownerHtml}</td>
          <td class="num">${Number(p.pid)}</td>
          <td class="num"><strong>${Number(p.cpu_pct).toFixed(1)}%</strong></td>
          <td class="num">${Number(p.mem_pct).toFixed(1)}%</td>
          <td><code>${esc(p.affinity||'all')}</code></td>
          <td>${esc(p.elapsed)}</td>
          <td><code>${esc(p.cmd)}</code>${warn}</td>
        </tr>`);
      }
    }
    document.getElementById('procs-title').textContent = `Processes (${nProcs})`;
    document.getElementById('procs-tbody').innerHTML = procRows.length
      ? procRows.join('')
      : `<tr><td colspan="8" class="sub-note">No active compute processes on polled hosts.</td></tr>`;
  } catch (e) {
    document.getElementById('hdr-sub').textContent = 'Refresh failed. Displayed results may be stale.';
    console.error(e);
  } finally {
    refreshing = false;
  }
}
refresh();
setInterval(refresh, 5000);
</script>
</body>
</html>
"""


def _search_row(h, jid, claim, sig, assessed):
    """Separate an accepted claim, a current search attempt and a busy writer.

    A retained certificate still proves the claim after a retry or a settings
    change. It never authenticates that retry's progress.
    """
    m = (h.get("job_metas") or {}).get(jid)
    if not isinstance(m, dict):
        m = {}
    run_id = m.get("run_id")
    phase = m.get("state")
    expected_version = (sig or {}).get("engine_version")
    current = bool(
        run_id and m.get("job", jid) == jid and m.get("claim") == claim
        and (sig is None or sig == m.get("search_sig"))
        and (not expected_version or m.get("solver_binary_version") in (None, expected_version))
    )
    live = bool(assessed.get("live"))
    worker = live and current and phase in ("STARTING", "RUNNING") and bool(m.get("live"))
    # The scheduler can pick an earlier proof first. Test the actual run against
    # every replayed record, on this host alone, before attributing VERIFIED.
    active = None
    if current and phase == "VERIFIED":
        active = next((c for c in h.get("verified_certs", []) if c.get("job") == jid
                       and c.get("run_id") == run_id and c.get("claim") == claim), None)
    proof = assessed.get("verified_cert") if assessed.get("verified") else None
    if not (proof and proof.get("run_id") and proof.get("job") == jid and proof.get("claim") == claim):
        proof = None
    if active:
        proof = dict(active, host=h["host"])
    elif proof:
        # The fleet scheduler retires a proven claim. Keep the retry's own
        # outcome visible even though that claim is no longer queued.
        assessed = fleet.evaluate_host_job_status(
            {"id": jid, "claim": claim, "search_sig": sig}, dict(h, verified_certs=[])
        )
    if not (m or live or proof):
        return None

    # Legacy snapshots omit the telemetry run ID. The probe checks the run
    # across its read and new snapshots also carry the ID explicitly.
    t = None
    if current and phase != "STARTING":
        mode = claim.get("mode")
        metric = "pair_gap" if mode == "bidir-eq" else "word_len"
        fields = ("step", "max_steps", "min_len", "cur_len", "start_len", "max_len",
                  "visited", "min_fox", "beam", "beam_peak", "goal_len")
        for v in h.get("telemetry", []):
            if not isinstance(v, dict) or v.get("job") != jid or v.get("run_id", run_id) != run_id:
                continue
            if v.get("mode", mode) != mode or v.get("metric", metric) != metric:
                continue
            guide = (sig or {}).get("light_meet")
            if (type(v.get("fold_conj", False)) is not bool
                    or v.get("fold_conj", False) is not (sig or {}).get("fold_conj", False)):
                continue
            if guide is not None or any(k in v for k in ("light_meet", "meet_front_a", "meet_front_b")):
                if (mode != "bidir-conj" or not isinstance(guide, str)
                        or len(guide) not in (10, 23) or not re.fullmatch("[0-4]+", guide)
                        or v.get("light_meet") != guide
                        # High distance <= 6+6+2+2. Low Lee weight <= 26.
                        or any(type(v[k]) is not int or not 0 <= v[k] <= (16 if len(guide) == 10 else 1284)
                               for k in ("meet_front_a", "meet_front_b") if k in v)):
                    continue
            if "step" in v and all(type(v[k]) is int for k in fields if k in v):
                t = v
                break

    if worker:
        status = phase
    elif active:
        status = "VERIFIED"
    elif not current:
        status = "OTHER"
    elif assessed.get("finished_no_hit"):
        status = "NO_HIT"
    elif phase in ("REJECTED_CERT", "VERIFIED") or (t and t.get("status") == "SOLVED"):
        status = "UNVERIFIED"
    elif assessed.get("failed_or_rejected"):
        status = "FAILED"
    else:
        status = "STOPPED"

    proc = next((p for p in h.get("processes", [])
                 if p.get("ours") and f" {jid} " in f" {p.get('cmd', '')} "), None)
    return {
        "job": jid, "host": h["host"], "run_id": run_id, "status": status, "proof": proof,
        "mode": claim.get("mode"), "progress": t, "busy": live and not worker, "proc": proc,
        # A live fleet run of this job under other settings than the current ones: after a
        # release the searches of the release before it end on their own pinned binary.
        # Only on evidence: a live process, an identified writer, the same claim, and settings
        # that differ from the current ones in the engine version alone.
        "earlier": bool(live and not worker and m.get("live") and not m.get("writer_uncertain")
                        and m.get("state") == "RUNNING" and m.get("run_id") and m.get("claim") == claim
                        and isinstance(m.get("search_sig"), dict) and isinstance(sig, dict)
                        and m["search_sig"].get("engine_version") and sig.get("engine_version")
                        and m.get("solver_binary_version") in (None, m["search_sig"]["engine_version"])
                        and m["search_sig"].get("engine_version") != sig.get("engine_version")
                        and dict(m["search_sig"], engine_version=None) == dict(sig, engine_version=None)),
        "engine": (m.get("search_sig") or {}).get("engine_version", "") if isinstance(m.get("search_sig"), dict) else "",
        "core_range": (proc or {}).get("affinity") or m.get("core_range", ""),
        "mem_gb": m.get("mem_gb", "-"),
    }


def search_view(st):
    """One projection for the API, web UI and terminal. Never borrow another host's metrics."""
    by_host, by_job, proofs = {}, {}, {}
    rank = {"VERIFIED": 5, "RUNNING": 4, "STARTING": 4, "NO_HIT": 3, "UNVERIFIED": 2, "FAILED": 2}
    for h in sorted(st["fleet"]["hosts"], key=lambda h: h["host"]):
        if not h.get("reachable"):
            continue
        name = h["host"]
        by_host[name] = []
        checked = (st.get("host_job_eval") or {}).get(name, {})
        for jid, claim in (st.get("manifest_claims") or {}).items():
            sig = (st.get("manifest_sigs") or {}).get(jid)
            assessed = checked.get(jid)
            if assessed is None:
                assessed = fleet.evaluate_host_job_status({"id": jid, "claim": claim, "search_sig": sig}, h)
            row = _search_row(h, jid, claim, sig, assessed)
            if row is None:
                continue
            by_host[name].append(row)
            if row["proof"]:
                proofs.setdefault(jid, row["proof"])
            if rank.get(row["status"], 0) > rank.get(by_job.get(jid, {}).get("status"), 0):
                by_job[jid] = row
                if row["status"] == "VERIFIED":
                    proofs[jid] = row["proof"]
    return {"by_host": by_host, "by_job": by_job, "proofs": proofs}


def campaign_catalog(campaign_jobs: list) -> dict:
    """Catalogue rows for the campaign's rungs and extra jobs (fleet/campaign.json).
    A rung keeps the wording of its base job and names its own limits."""
    cat = dict(JOB_CATALOG)
    for j in campaign_jobs:
        base_id, _, rung = j["id"].partition("__")
        base = cat.get(base_id, {})
        limits = f"beam {j.get('beam')}, {j.get('steps')} steps, growth cap {j.get('max_len')}"
        cat[j["id"]] = {
            "title": (f"Rung {rung[1:]} ({limits}) of: {base.get('title', base_id)}" if rung
                      else str(j.get("title") or j.get("would_prove") or j["id"])),
            "hit_gives": base.get("hit_gives") or str(j.get("hit_gives") or j.get("would_prove") or ""),
            "section": "control" if j["id"].startswith("ctl_") else base.get("section", "finiteness"),
            "default_start_len": base.get("default_start_len", j.get("lhs_len") or j.get("len") or 0),
            "default_cap": j.get("max_len", base.get("default_cap", 0)),
        }
    return cat


class DashboardStateCache:
    def __init__(self, hosts: list):
        self.hosts = fleet.dedupe_hosts(hosts)
        self._lock = threading.Lock()
        hww = target_net.HWWCollector()
        mf = target_net.build_manifest(hww, tc_scan=True)
        base_jobs = mf["split_finiteness_jobs"] + mf["j2_jobs"]
        campaign_jobs = fleet.expand_campaign(base_jobs, fleet.load_campaign())
        self.manifest_jobs = base_jobs + campaign_jobs
        self.catalog = campaign_catalog(campaign_jobs)
        self.scheduled_specs = fleet.build_scheduled_job_specs(manifest=mf, hww=hww, campaign=fleet.load_campaign())
        self.spec_by_id = {sp["id"]: sp for sp in self.scheduled_specs}
        self.manifest_claims = {sp["id"]: sp["claim"] for sp in self.scheduled_specs}
        self.math_summary = {
            "sos": sos_pincer.run_cutting_plane_diagnostic(),
            "dag": hww_dag.run_dag_analysis(),
            "tnet": {
                "split_count": len(mf["split_finiteness_jobs"]),
                "j2_count": len(mf["j2_jobs"]),
                "s1_count": len(mf["v_todd_coxeter_certified_targets"]),
            },
        }
        self._cached_fleet = fleet.probe_fleet(self.hosts, manifest_claims=self.manifest_claims)
        self._last_poll = time.time()

    def get_state(self, max_age: float = 3.0) -> dict:
        with self._lock:
            if time.time() - self._last_poll > max_age:
                self._cached_fleet = fleet.probe_fleet(self.hosts, manifest_claims=self.manifest_claims)
                self._last_poll = time.time()
            job_eval = {
                sp["id"]: fleet.evaluate_job_fleet_status(sp, self._cached_fleet)
                for sp in self.scheduled_specs
            }
            host_job_eval = {
                h.get("host", ""): {
                    sp["id"]: fleet.evaluate_host_job_status(sp, h)
                    for sp in self.scheduled_specs
                }
                for h in self._cached_fleet.get("hosts", [])
            }
            state = {
                "fleet": self._cached_fleet,
                "math": self.math_summary,
                "catalog": getattr(self, "catalog", JOB_CATALOG),
                "manifest_jobs": self.manifest_jobs,
                "manifest_claims": self.manifest_claims,
                "manifest_sigs": {sp["id"]: sp.get("search_sig") for sp in self.scheduled_specs},
                "job_eval": job_eval,
                "host_job_eval": host_job_eval,
            }
            state["search_view"] = search_view(state)
            return state


def render_terminal_snapshot(st: dict) -> str:
    lines = []
    fl = st["fleet"]
    view = st.get("search_view") or search_view(st)
    sos = st["math"]["sos"]
    dag = st["math"]["dag"]
    tn = st["math"]["tnet"]
    lines.append("=" * 104)
    lines.append(
        f" B(2,5) BURNSIDE-COMPUTE DASHBOARD  |  {fl['timestamp']}  |  "
        f"BURN: ${fl['total_hourly_usd']:.2f}/hr (${fl['total_monthly_usd']:,}/mo)  |  "
        f"COST SO FAR: ${fl['total_cost_so_far_usd']:.2f}"
    )
    lines.append("=" * 104)
    lines.append(
        f" [Route 1 SOS Pincer]  rho = {sos['current_certified_rho']:.6f} ({sos['baseline_lambda_exact']})  "
        f"target <= {sos['target_threshold_twelve']:.6f}  |  GAP = {sos['remaining_gap']:.6f}"
    )
    lines.append(
        f" [Routes 2-4 Summary]  Heisenberg <q,q^a> TC targets: {tn['s1_count']}  |  "
        f"HWW PC actor rows: {dag['num_pc_actor_memberships']}  |  "
        f"Split Finiteness jobs: {tn['split_count']}  |  J2 jobs: {tn['j2_count']}"
    )
    lines.append("-" * 104)
    for h in fl["hosts"]:
        if not h.get("reachable"):
            lines.append(f" HOST {h['host'].upper():6s} : UNREACHABLE ({h.get('error','')})")
            continue
        lines.append(
            f" {h.get('display_name', h['host']):25s} | {h.get('size_spec',''):15s} | "
            f"${h.get('hourly_usd',0):.2f}/hr (${h.get('monthly_usd',0):,}/mo) | "
            f"up {h.get('uptime_human','—'):11s} (since {h.get('up_since','—')}) | "
            f"COST SO FAR: ${h.get('cost_so_far_usd',0):.2f}"
        )
        lines.append(
            f"   -> load {h['load1']:5.2f}/{h['nproc']} cores (~{h['free_cores_est']} idle) | "
            f"RAM used {max(0.0, h['mem_total_gb'] - h['mem_avail_gb']):.1f}/{h['mem_total_gb']:.1f} GB | "
            f"bins_ready={h['bins_ready']}"
        )
        if h.get("proof_scan_complete") is False:
            lines.append(f"   ! INCOMPLETE PROOF SCAN ({h.get('proof_scan_error') or 'retry pending'})")
        for row in view["by_host"].get(h["host"], []):
            jid = row["job"]
            proof = row["proof"]
            status = row["status"]
            if proof:
                lines.append(f"   *** VERIFIED CERTIFICATE: {proof['file']} ({proof['run_id']}) -> {proof['summary']} ***")
            if status == "OTHER" and not row["run_id"] and not row["busy"]:
                continue
            prefix = f"   [SEARCH {jid:26s}] {status:10s} "
            note = " [prior verified proof kept]" if proof and status != "VERIFIED" else ""
            t = row["progress"]
            if status == "OTHER":
                metrics = "different or unknown search configuration"
            elif status == "STARTING":
                metrics = f"initializing (cores={row['core_range'] or '-'}, MemoryMax={row['mem_gb']}G)"
            elif t is None:
                metrics = "no matching telemetry"
            else:
                length = (
                    f"start_gap={t.get('start_len','-')} min_sampled_gap={t.get('min_len','-')} gap_now={t.get('cur_len','-')}"
                    if row["mode"] == "bidir-eq"
                    else f"start={t.get('start_len','-')} shortest={t.get('min_len','-')} now={t.get('cur_len','-')}"
                )
                if row["mode"] == "collapse":
                    if "beam_peak" in t:
                        length += f" beam_peak={t['beam_peak']}"
                    if "goal_len" in t:
                        length += f" goal={t['goal_len']}"
                if "light_meet" in t:
                    suffix = " or its θ image" if t.get("fold_conj") else ""
                    metric = "penalty for " if len(t["light_meet"]) == 23 else "projected="
                    length += (f" {metric}{t['light_meet']}{suffix} "
                               f"left/right={t.get('meet_front_a','-')}/{t.get('meet_front_b','-')}")
                metrics = (f"step {t['step']:2d}/{t.get('max_steps',0):<2d} | {length} "
                           f"Fox={t.get('min_fox','-')} | visited={t.get('visited',0):,}")
            busy = " [other writer active]" if row["busy"] else ""
            lines.append(f"{prefix}{metrics} | run={row['run_id'] or '-'}{busy}{note}")
        for p in h.get("processes", []):
            tag = "OURS" if p["ours"] else "EXT "
            lines.append(
                f"   [{tag} PID {p['pid']:7d}] {p['cpu_pct']:6.1f}% CPU {p['mem_pct']:4.1f}% RAM "
                f"({p['elapsed']:>8s}) cores={p.get('affinity') or 'all'} :: {p['cmd'][:76]}"
            )
            if p.get("diagnosis"):
                lines.append(f"      ! {p['diagnosis']}")
    lines.append("=" * 104)
    return "\n".join(lines)


def classify_job_display_state(
    tel_entry, proc_entry, verified_cert_entry, expected_claim: dict = None
) -> str:
    """Fail-closed state classifier (exposed for deterministic unit tests):
    returns 'VERIFIED' ONLY when verified_cert_entry is present AND its claim matches expected_claim
    (when provided). Explicit telemetry job and run ID must also match.
    """
    if verified_cert_entry is not None:
        same_claim = expected_claim is None or verified_cert_entry.get("claim") == expected_claim
        same_run = not tel_entry or all(
            field not in tel_entry or tel_entry[field] == verified_cert_entry.get(field)
            for field in ("job", "run_id")
        )
        if same_claim and same_run:
            return "VERIFIED"
    if (tel_entry and tel_entry.get("alive")) or proc_entry is not None:
        return "RUNNING"
    if tel_entry and tel_entry.get("status") == "SOLVED":
        return "UNVERIFIED_HIT"
    if tel_entry:
        return "FINISHED_NO_PROOF" if tel_entry.get("status") == "FINISHED_NO_HIT" else "PAUSED"
    return "QUEUED"


def main():
    ap = argparse.ArgumentParser(description="Live Web & CLI dashboard for burnside-compute")
    ap.add_argument("--hosts", default="big", help="Comma-separated SSH hosts (default: big per AGENTS.md §5a)")
    ap.add_argument("--bind", default="127.0.0.1", help="HTTP bind address")
    ap.add_argument("--port", type=int, default=8787, help="HTTP port")
    ap.add_argument("--once", action="store_true", help="Print terminal dashboard snapshot once and exit")
    ap.add_argument("--tui", action="store_true", help="Run refreshing terminal dashboard loop")
    args = ap.parse_args()

    hosts = fleet.dedupe_hosts(args.hosts.split(","))
    cache = DashboardStateCache(hosts)

    if args.once:
        print(render_terminal_snapshot(cache.get_state(max_age=0.0)))
        return

    if args.tui:
        try:
            while True:
                snap = render_terminal_snapshot(cache.get_state(max_age=0.0))
                sys.stdout.write("\033[2J\033[H" + snap + "\n")
                sys.stdout.flush()
                time.sleep(5.0)
        except KeyboardInterrupt:
            return

    class Handler(BaseHTTPRequestHandler):
        def log_message(self, fmt, *a):
            return

        def do_GET(self):
            if self.path.startswith("/api/state"):
                payload = json.dumps(cache.get_state()).encode("utf-8")
                self.send_response(200)
                self.send_header("Content-Type", "application/json; charset=utf-8")
                self.send_header("Cache-Control", "no-store")
                self.send_header("Content-Length", str(len(payload)))
                self.end_headers()
                self.wfile.write(payload)
            else:
                body = HTML_PAGE.encode("utf-8")
                self.send_response(200)
                self.send_header("Content-Type", "text/html; charset=utf-8")
                self.send_header("Content-Length", str(len(body)))
                self.end_headers()
                self.wfile.write(body)

    srv = ThreadingHTTPServer((args.bind, args.port), Handler)
    print(f"Dashboard listening on http://{args.bind}:{args.port} (polling hosts: {', '.join(hosts)})")
    sys.stdout.flush()
    try:
        srv.serve_forever()
    except KeyboardInterrupt:
        srv.server_close()


if __name__ == "__main__":
    main()

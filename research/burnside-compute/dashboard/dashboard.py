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
<title>What is being computed on big and mega — B(2,5) Dashboard</title>
<style>
  :root {
    --bg: #0f1115;
    --card: #16191f;
    --card-alt: #13161b;
    --border: #262b34;
    --rule: #22262e;
    --text: #eceff4;
    --sub: #949dab;
    --muted: #6c7583;
    --blue: #58a6ff;
    --green: #3fb950;
    --amber: #d29922;
    --red: #f85149;
  }
  * { box-sizing: border-box; }
  body {
    margin: 0;
    padding: 34px 28px 60px;
    background: var(--bg);
    color: var(--text);
    font-family: -apple-system, BlinkMacSystemFont, "Inter", "Segoe UI", Roboto, Helvetica, Arial, sans-serif;
    line-height: 1.48;
  }
  .wrap { max-width: 1180px; margin: 0 auto; }
  .top-bar {
    display: flex;
    justify-content: space-between;
    align-items: flex-start;
    gap: 20px;
    flex-wrap: wrap;
    padding-bottom: 18px;
    border-bottom: 1px solid var(--rule);
  }
  h1 { font-size: 24px; font-weight: 700; margin: 0 0 6px 0; letter-spacing: -0.015em; }
  h2 { font-size: 16.5px; font-weight: 650; margin: 0 0 12px 0; color: #f0f4f8; letter-spacing: -0.01em; }
  .meta-line { color: var(--sub); font-size: 13px; }
  .spend-pill {
    background: var(--card);
    border: 1px solid var(--border);
    border-radius: 10px;
    padding: 10px 16px;
    text-align: right;
    min-width: 245px;
  }
  .spend-pill .big-num { font-size: 20px; font-weight: 700; color: #ffffff; }
  .spend-pill .small-cap { font-size: 12px; color: var(--sub); margin-top: 2px; }
  section {
    padding: 22px 0;
    border-bottom: 1px solid var(--rule);
  }
  section:last-child { border-bottom: none; }
  .answers-list p { margin: 7px 0; font-size: 15px; color: #e2e7ee; }
  .answers-list .dim { color: var(--sub); font-size: 13.5px; }
  .cert-banner {
    display: none;
    padding: 14px 18px;
    margin: 18px 0 4px;
    border-radius: 10px;
    background: rgba(63, 185, 80, 0.14);
    border: 1px solid var(--green);
    color: #b7f5c4;
    font-size: 14px;
  }

  /* Machine 4-tile cards (matching the classic UI) */
  .machine-block { margin-bottom: 18px; }
  .machine-title { font-size: 14px; color: var(--sub); margin: 0 0 9px 0; }
  .machine-title strong { color: var(--text); font-weight: 600; }
  .tiles-4 {
    display: grid;
    grid-template-columns: repeat(4, minmax(170px, 1fr));
    gap: 12px;
  }
  @media (max-width: 820px) { .tiles-4 { grid-template-columns: repeat(2, 1fr); } }
  .tile {
    background: var(--card);
    border: 1px solid var(--border);
    border-radius: 10px;
    padding: 14px 16px;
  }
  .tile .val { font-size: 24px; font-weight: 650; color: #ffffff; letter-spacing: -0.02em; }
  .tile .cap { font-size: 12.5px; color: var(--sub); margin-top: 4px; }

  /* Tables */
  table { width: 100%; border-collapse: collapse; font-size: 13.5px; }
  th, td {
    text-align: left;
    padding: 11px 10px;
    border-bottom: 1px solid var(--rule);
    vertical-align: top;
  }
  th { color: var(--sub); font-weight: 500; font-size: 12.5px; padding-top: 6px; padding-bottom: 8px; }
  tr:last-child td { border-bottom: none; }
  .prog-wrap { min-width: 135px; }
  .pbar-bg {
    width: 118px;
    height: 7px;
    background: #252b35;
    border-radius: 999px;
    overflow: hidden;
    margin-top: 6px;
  }
  .pbar-fill { height: 100%; background: var(--blue); border-radius: 999px; transition: width 0.35s ease; }
  .st-running { color: var(--blue); font-weight: 550; }
  .st-queued { color: var(--muted); }
  .st-done { color: var(--green); font-weight: 600; }
  .st-noproof { color: #56b6c2; }
  .sub-note { color: var(--sub); font-size: 12px; margin-top: 3px; }
  code {
    font-family: "JetBrains Mono", "SFMono-Regular", Menlo, Consolas, monospace;
    font-size: 12px;
    background: #181c23;
    border: 1px solid #262c36;
    padding: 1px 5px;
    border-radius: 4px;
    color: #c9d6ea;
  }
  .warn-note {
    margin-top: 5px;
    padding: 5px 8px;
    border-left: 2px solid var(--amber);
    background: rgba(210, 153, 34, 0.1);
    color: #e8c468;
    font-size: 12px;
  }
  .cost-table-box {
    margin-top: 16px;
    background: var(--card-alt);
    border: 1px solid var(--border);
    border-radius: 10px;
    padding: 10px 14px;
  }
</style>
</head>
<body>
<div class="wrap">
  <div class="top-bar">
    <div>
      <h1 id="hdr-title">What is being computed</h1>
      <div class="meta-line" id="hdr-sub">Connecting to droplets...</div>
    </div>
    <div class="spend-pill" id="spend-pill">
      <div class="big-num">$0.00 so far</div>
      <div class="small-cap">calculating droplet burn rate...</div>
    </div>
  </div>

  <div id="cert-banner" class="cert-banner"></div>

  <section>
    <h2>The questions, and the answers so far</h2>
    <div class="answers-list" id="answers-box">
      <p>Loading live status...</p>
    </div>
  </section>

  <section>
    <h2>Running now</h2>
    <table>
      <thead>
        <tr>
          <th style="width:36%">computation</th>
          <th style="width:16%">what a hit would give</th>
          <th style="width:15%">progress</th>
          <th style="width:23%">word lengths &amp; invariants</th>
          <th style="width:10%">running for</th>
        </tr>
      </thead>
      <tbody id="running-tbody">
        <tr><td colspan="5" class="sub-note">Polling active computations...</td></tr>
      </tbody>
    </table>
  </section>

  <section>
    <h2>Machines &amp; live droplet cost</h2>
    <div id="machines-cards"></div>
    <div class="cost-table-box">
      <table>
        <thead>
          <tr>
            <th>Droplet</th>
            <th>Size</th>
            <th>Per hour</th>
            <th>Per month</th>
            <th>Up since</th>
            <th>Machine up</th>
            <th>Cost so far</th>
          </tr>
        </thead>
        <tbody id="pricing-tbody"></tbody>
      </table>
    </div>
  </section>

  <section>
    <h2>A. Is B(2,5) finite? Full finiteness &amp; J&#8322; search queue</h2>
    <div class="meta-line" style="margin-bottom:12px;">
      Every target below is pre-verified trivial in R(2,5) (order 5<sup>34</sup>). Any single finiteness hit certifies that B(2,5) is finite via [verify_cert.py]; any J&#8322; hit returns a verified chain of fifth-power steps for the 42-letter second pentagon (BIDIR_EQ jobs can additionally export the explicit F&#8322; factor list via <code>verify_cert.py --emit-factors</code>).
    </div>
    <table>
      <thead>
        <tr>
          <th style="width:38%">search</th>
          <th style="width:12%">state</th>
          <th style="width:16%">progress</th>
          <th style="width:34%">word lengths &amp; algebraic profile</th>
        </tr>
      </thead>
      <tbody id="all-searches-tbody"></tbody>
    </table>
  </section>

  <section>
    <h2>B. Algebraic finiteness routes &amp; mined research invariants</h2>
    <table>
      <thead>
        <tr>
          <th style="width:24%">route / engine</th>
          <th style="width:20%">current bound / size</th>
          <th style="width:20%">finiteness target</th>
          <th style="width:36%">status &amp; mathematical significance</th>
        </tr>
      </thead>
      <tbody id="routes-tbody"></tbody>
    </table>
  </section>

  <section>
    <h2>C. Live process &amp; cost-efficiency audit</h2>
    <table>
      <thead>
        <tr>
          <th>host</th>
          <th>owner</th>
          <th>pid</th>
          <th>cpu</th>
          <th>ram</th>
          <th>cores</th>
          <th>elapsed</th>
          <th>command &amp; diagnosis</th>
        </tr>
      </thead>
      <tbody id="procs-tbody"></tbody>
    </table>
  </section>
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

function retainedPeak(t) {
  return Number.isInteger(t.beam_peak) ? `, longest retained ${t.beam_peak}` : '';
}

function retainedLengths(t) {
  const goal = Number.isInteger(t.goal_len) ? `, target now ${t.goal_len}` : '';
  return retainedPeak(t) + goal;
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
    document.getElementById('hdr-title').textContent = `What is being computed on ${hostLabel}`;
    document.title = `What is being computed on ${hostLabel} — B(2,5) Dashboard`;
    document.getElementById('hdr-sub').textContent =
      `Read from the machines at ${fl.timestamp} (live). Auto-refreshes every 5s. Task #810, agent gemini-a631.`;

    document.getElementById('spend-pill').innerHTML = `
      <div class="big-num">$${fl.total_cost_so_far_usd.toFixed(2)} so far</div>
      <div class="small-cap">$${fl.total_hourly_usd.toFixed(2)} / hr &middot; $${fl.total_monthly_usd.toLocaleString()} / mo combined</div>
    `;

    // The terminal and browser share the same run-bound projection. A retained
    // proof has its own identity, independent of the current attempt's metrics.
    const view = st.search_view;
    const certs = Object.values(view.proofs).map(c =>
      `[${esc(c.host)}] ${esc(c.file)} (${esc(c.run_id)}): ${esc(c.summary)}`);
    const hostRows = Object.values(view.by_host).flat();
    const liveRunRows = hostRows.filter(row => row.status === 'RUNNING' || row.status === 'STARTING');
    const otherWriters = hostRows.filter(row => row.busy);
    const incomplete = fl.hosts.filter(h => !h.reachable || h.proof_scan_complete === false);
    const coverage = incomplete.length
      ? `<p class="warn-note">Incomplete proof coverage on ${incomplete.map(h => esc(h.host)).join(', ')}.</p>`
      : '';

    const cb = document.getElementById('cert-banner');
    if (certs.length > 0) {
      cb.style.display = 'block';
      cb.innerHTML = `<strong>VERIFIED CERTIFICATE FOUND!</strong><br>` + certs.join('<br>');
    } else {
      cb.style.display = 'none';
    }

    // Top plain-English answers
    document.getElementById('answers-box').innerHTML = `
      <p><strong>${certs.length ? 'Verified proof found. See the certificate above.' : 'No verified proof found on the checked hosts.'}</strong></p>
      ${coverage}
      <p>${liveRunRows.length} current search workers running or starting on ${esc(hostLabel)}.</p>
      ${otherWriters.length ? `<p class="warn-note">Other or unidentified writers: ${otherWriters.map(row => esc(row.job) + ' on ' + esc(row.host)).join(', ')}.</p>` : ''}
      <p class="dim">Spectral SOS finiteness gap on V (&vert;V<sub>R</sub>&vert; = 125): certified &rho; = 16/3 (5.333333) vs TWELVE.md cutoff 5.061238 (remaining gap 0.272095). Control pentagon J&#8321; = 1 verified in both 23+23 zero-drop &tau;<sub>b</sub>-mirror and direct collapse modes.</p>
    `;

    // Running now table (ONLY live per-host running/initializing workers — never unverified raw SOLVED telemetry!)
    const runRows = [];
    for (const row of liveRunRows) {
      const jid = row.job;
      const meta = catalog[jid] || { title: jid, hit_gives: '', default_cap: '—', default_start_len: '—' };
      const pinfo = row.proc;
      const coreNote = row.core_range ? `, cores ${esc(row.core_range)}` : '';
      const isPairGapRun = row.mode === 'bidir-eq';
      const t = row.progress;
      if (!t) {
        const initDesc = isPairGapRun
          ? `pair-gap search (per-word cap ${meta.default_cap})`
          : `started at ${meta.default_start_len} letters (up to ${meta.default_cap} allowed)`;
        runRows.push(`<tr>
          <td><div>${esc(meta.title)} <strong>(${esc(row.host)}${coreNote}, run ${esc(row.run_id)})</strong></div><div class="sub-note">job <code>${esc(jid)}</code> &middot; waiting for matching telemetry</div></td>
          <td>${esc(meta.hit_gives)}</td>
          <td class="prog-wrap"><div>${esc(row.status.toLowerCase())}</div><div class="pbar-bg"><div class="pbar-fill" style="width:4%"></div></div></td>
          <td>${initDesc}</td>
          <td>${pinfo ? esc(pinfo.elapsed) : 'starting'}</td>
        </tr>`);
        continue;
      }
      const step = t.step || 0;
      const maxS = t.max_steps || 60;
      const pct = Math.min(100, Math.max(3, Math.round((step / Math.max(1, maxS)) * 100)));
      const sLen = t.start_len ?? meta.default_start_len;
      const mLen = t.min_len ?? sLen;
      const cLen = t.cur_len ?? mLen;
      const capL = t.max_len ?? meta.default_cap;
      const foxStr = (t.min_fox !== undefined && t.min_fox !== null) ? `; min R\u2084 Fox dist ${t.min_fox}` : '';
      const runLenHtml = isPairGapRun
        ? `started at pair gap ${sLen}; smallest sampled leader gap <strong>${mLen}</strong>; pair gap now ${cLen} (per-word cap ${capL})${foxStr}`
        : `started at ${sLen} letters; shortest reached <strong>${mLen}</strong>; best now ${cLen}${retainedLengths(t)} (up to ${capL} allowed)${foxStr}`;
      runRows.push(`<tr>
        <td>
          <div>${esc(meta.title)} <strong>(${esc(row.host)}${coreNote}, run ${esc(row.run_id)})</strong></div>
          <div class="sub-note">job <code>${esc(jid)}</code> &middot; ${(t.visited||0).toLocaleString()} words visited &middot; beam ${(t.beam||0).toLocaleString()}</div>
        </td>
        <td>${esc(meta.hit_gives)}</td>
        <td class="prog-wrap">
          <div>step ${step} of ${maxS}</div>
          <div class="pbar-bg"><div class="pbar-fill" style="width:${pct}%"></div></div>
        </td>
        <td>
          ${runLenHtml}
        </td>
        <td>${pinfo ? esc(pinfo.elapsed) : fmtDur(t.elapsed_s)}</td>
      </tr>`);
    }
    document.getElementById('running-tbody').innerHTML = runRows.length
      ? runRows.join('')
      : `<tr><td colspan="5" class="sub-note">No current search worker observed on the checked hosts.</td></tr>`;

    // Machines 4-tile cards + pricing summary table
    const mCards = [];
    const pRows = [];
    for (const h of fl.hosts) {
      if (!h.reachable) {
        mCards.push(`<div class="machine-block"><div class="machine-title"><strong>${esc(h.display_name || h.host)}</strong>: unreachable (${esc(h.error||'')})</div></div>`);
        continue;
      }
      const memUsed = Math.max(0, h.mem_total_gb - h.mem_avail_gb);
      const hrRate = (h.hourly_usd || 0).toFixed(2);
      const costNow = (h.cost_so_far_usd || 0).toFixed(2);
      mCards.push(`<div class="machine-block">
        <div class="machine-title"><strong>${esc(h.host)}</strong> (${h.nproc} cores, ${Math.round(h.mem_total_gb)} GB, $${hrRate} an hour &middot; ${esc(h.display_name)}):</div>
        ${h.proof_scan_complete === false ? `<div class="warn-note">Incomplete proof scan: ${esc(h.proof_scan_error || 'retry pending')}</div>` : ''}
        <div class="tiles-4">
          <div class="tile">
            <div class="val">${h.load1.toFixed(2)}</div>
            <div class="cap">load (of ${h.nproc} cores &middot; ~${h.free_cores_est} idle)</div>
          </div>
          <div class="tile">
            <div class="val">${Math.round(memUsed)} GB</div>
            <div class="cap">memory used of ${Math.round(h.mem_total_gb)} GB</div>
          </div>
          <div class="tile">
            <div class="val">${esc(h.uptime_human || '—')}</div>
            <div class="cap">machine up (since ${esc(h.up_since || '—')})</div>
          </div>
          <div class="tile">
            <div class="val">$${costNow}</div>
            <div class="cap">cost so far, at $${hrRate} an hour</div>
          </div>
        </div>
      </div>`);

      pRows.push(`<tr>
        <td><strong>${esc(h.display_name || h.host)}</strong></td>
        <td>${esc(h.size_spec || `${h.nproc} vCPU, ${Math.round(h.mem_total_gb)} GB`)}</td>
        <td>$${hrRate}</td>
        <td>$${(h.monthly_usd || 0).toLocaleString()}</td>
        <td>${esc(h.up_since || '—')}</td>
        <td>${esc(h.uptime_human || '—')}</td>
        <td><strong>$${costNow}</strong></td>
      </tr>`);
    }
    pRows.push(`<tr style="border-top: 1px solid var(--border);">
      <td><strong>Total active cluster</strong></td>
      <td>${fl.hosts.reduce((a,h)=>a+(h.nproc||0),0)} vCPU, ${Math.round(fl.hosts.reduce((a,h)=>a+(h.mem_total_gb||0),0))} GB</td>
      <td><strong>$${fl.total_hourly_usd.toFixed(2)}</strong></td>
      <td><strong>$${fl.total_monthly_usd.toLocaleString()}</strong></td>
      <td>—</td>
      <td>—</td>
      <td><strong style="color:#ffffff">$${fl.total_cost_so_far_usd.toFixed(2)}</strong></td>
    </tr>`);
    document.getElementById('machines-cards').innerHTML = mCards.join('');
    document.getElementById('pricing-tbody').innerHTML = pRows.join('');

    // Section A: All searches & queue
    const allRows = [];
    for (const mj of manifestJobs) {
      const jid = mj.id;
      const meta = catalog[jid] || { title: jid, default_start_len: mj.lhs_len || mj.len || 42, default_cap: 72 };
      const row = view.by_job[jid];
      const t = row && row.progress;
      const status = row && row.status;
      const vc = view.proofs[jid];
      const occupied = otherWriters.some(r => r.job === jid);
      let stateHtml = `<span class="st-queued">queued</span>`;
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
      const invLine = invBadges.length ? `<div class="sub-note">${invBadges.join(' &middot; ')}</div>` : '';

      const isGapJob = mj.mode === 'bidir-eq';
      if (vc) {
        const retained = status !== 'VERIFIED';
        stateHtml = `<span class="st-done">${retained ? 'retained proof' : 'verified proof!'}</span>`;
        progHtml = `<div>verified (${esc(vc.host)}, run ${esc(vc.run_id)})</div><div class="pbar-bg"><div class="pbar-fill" style="width:100%;background:var(--green)"></div></div>`;
        if (retained && row) {
          progHtml += `<div class="sub-note">Separate attempt on ${esc(row.host)}, run ${esc(row.run_id)}: ${esc(status)}</div>`;
        }
        wordHtml = `<div><code>${esc(vc.summary)}</code></div>${invLine}`;
      } else if (status === 'RUNNING' || status === 'STARTING') {
        const hostName = row.host;
        stateHtml = `<span class="st-running">${status.toLowerCase()} (${esc(hostName)})</span>`;
        if (!t) {
          progHtml = `<div>awaiting matching telemetry</div><div class="pbar-bg"><div class="pbar-fill" style="width:4%"></div></div>`;
          wordHtml = isGapJob
            ? `pair-gap search (per-word cap ${meta.default_cap})${invLine}`
            : `started at ${meta.default_start_len} letters (up to ${meta.default_cap} allowed)${invLine}`;
        } else {
          const step = t.step || 0;
          const maxS = t.max_steps || 60;
          const pct = Math.min(100, Math.max(4, Math.round((step / Math.max(1, maxS)) * 100)));
          progHtml = `<div>step ${step} of ${maxS}</div><div class="pbar-bg"><div class="pbar-fill" style="width:${pct}%"></div></div>`;
          const sLen = t.start_len ?? meta.default_start_len;
          const mLen = t.min_len ?? sLen;
          const cLen = t.cur_len ?? mLen;
          const capL = t.max_len ?? meta.default_cap;
          wordHtml = isGapJob
            ? `started at pair gap ${sLen}; smallest sampled leader gap <strong>${mLen}</strong>; pair gap now ${cLen} (per-word cap ${capL})${invLine}`
            : `started at ${sLen} letters; shortest reached <strong>${mLen}</strong>; best now ${cLen}${retainedLengths(t)} (up to ${capL} allowed)${invLine}`;
        }
      } else if (status === 'NO_HIT') {
        const pct = t ? Math.min(100, Math.round(((t.step||0) / Math.max(1, t.max_steps||60)) * 100)) : 100;
        stateHtml = `<span class="st-noproof">finished, no proof</span>`;
        progHtml = t ? `<div>step ${t.step} of ${t.max_steps}</div><div class="pbar-bg"><div class="pbar-fill" style="width:${pct}%"></div></div>` : `<div>completed</div>`;
        wordHtml = t
          ? (isGapJob
              ? `started at pair gap ${t.start_len ?? meta.default_start_len}; smallest sampled leader gap ${t.min_len} (${(t.visited||0).toLocaleString()} visited)${invLine}`
              : `started at ${t.start_len ?? meta.default_start_len} letters; shortest reached ${t.min_len}${retainedPeak(t)} (${(t.visited||0).toLocaleString()} visited)${invLine}`)
          : `completed current search configuration without proof${invLine}`;
      } else if (status === 'FAILED' || status === 'UNVERIFIED') {
        // Failed/rejected verification or raw solver SOLVED without claim-matched verified_cert -> retryable warning!
        stateHtml = `<span style="color:var(--amber);font-weight:600">unverified / retryable</span>`;
        progHtml = t ? `<div>step ${t.step} of ${t.max_steps}</div>` : `<div>failed / rejected</div>`;
        wordHtml = `not verified for current manifest claim (kept retryable in launch queue)${invLine}`;
      } else {
        wordHtml = isGapJob
          ? `endpoints ${mj.lhs_len || meta.default_start_len}=${mj.rhs_len || meta.default_start_len} letters (per-word cap ${meta.default_cap})${invLine}`
          : `starts at ${meta.default_start_len} letters (words up to ${meta.default_cap} allowed)${invLine}`;
      }

      if (occupied) {
        if (!row && !vc) stateHtml = '';
        stateHtml += '<div class="warn-note">another writer active</div>';
      } else if (!row && !vc && incomplete.length) {
        stateHtml = '<span class="st-queued">status incomplete</span>';
      }
      allRows.push(`<tr>
        <td><div>${esc(meta.title)}</div><div class="sub-note"><code>${esc(jid)}</code> &middot; mode <code>${esc(mj.mode)}</code></div></td>
        <td>${stateHtml}</td>
        <td class="prog-wrap">${progHtml}</td>
        <td>${wordHtml}</td>
      </tr>`);
    }
    document.getElementById('all-searches-tbody').innerHTML = allRows.join('');

    // Section B: Algebraic finiteness routes
    document.getElementById('routes-tbody').innerHTML = `
      <tr>
        <td><strong>Route 1 &middot; Spectral / SOS Pincer</strong><div class="sub-note"><code>finiteness/sos_pincer.py</code></div></td>
        <td>&rho; = ${sos.current_certified_rho.toFixed(6)} (exact ${sos.baseline_lambda_exact}, &Vert;E&Vert;<sub>1</sub> = 0)</td>
        <td>&rho; &le; ${sos.target_threshold_twelve.toFixed(6)} (TWELVE.md)</td>
        <td>Remaining gap <strong>${sos.remaining_gap.toFixed(6)} (5.1%)</strong> on V (&vert;V<sub>R</sub>&vert; = 125); supp(L) = ${sos.support_L} words &rarr; ${sos.distinct_V_R_images_in_supp_L} V<sub>R</sub> states.</td>
      </tr>
      <tr>
        <td><strong>Route 2 &middot; Forced Todd–Coxeter Net</strong><div class="sub-note"><code>finiteness/target_net.py</code></div></td>
        <td>${st.math.tnet.s1_count} certified Heisenberg pair (25 cosets)</td>
        <td>Finite index [&langle;q, q<sup>a</sup>&rangle; : &langle;q&rangle;] &le; 25</td>
        <td>Two 52-letter R(2,5)-trivial laws [[q<sup>a</sup>,q],q] = [[q<sup>a</sup>,q],q<sup>a</sup>] = 1 close &langle;q,q<sup>a</sup>&rangle; at order &le; 125 &rArr; B(2,5) finite by Single.adjacent + Engel.step.</td>
      </tr>
      <tr>
        <td><strong>Route 3 &middot; 34-Gen HWW Polycyclic DAG</strong><div class="sub-note"><code>finiteness/hww_dag.py</code></div></td>
        <td>32 singleton defs + ${dag.num_pc_actor_memberships} PC actor rows</td>
        <td>33 memberships [g<sub>j</sub>, a/b] &isin; &langle;g<sub>&gt;j</sub>&rangle;<sub>B</sub></td>
        <td>All 33 Lift/PC.md actor rows verified in R(2,5) (shortest (${dag.shortest_8_pc_actor_rows[0].j},${dag.shortest_8_pc_actor_rows[0].i}) = ${dag.shortest_8_pc_actor_rows[0].ab_freely_reduced_len} letters; Reversal(g&#8323;,g&#8324;) = ${dag.reversal_g3_g4_len} letters).</td>
      </tr>
      <tr>
        <td><strong>Mined Quotient Invariants</strong><div class="sub-note"><code>engine/central33.hpp</code> &amp; <code>gems.py</code></div></td>
        <td>Central33 (5<sup>67</sup>) + BF37 GL<sub>6</sub>(&Zopf;[&zeta;<sub>5</sub>])</td>
        <td>O(33) beam defect + O(&vert;w&vert;) G<sub>4</sub> filter</td>
        <td>Guides beam search across [N<sub>4</sub>, N<sub>4</sub>] Fox-blind plateaus and auto-detects all 7 W(B<sub>2</sub>) zero-drop mirror symmetries.</td>
      </tr>
    `;

    // Section C: Processes & cost-efficiency audit
    const procRows = [];
    for (const h of fl.hosts) {
      if (!h.reachable) continue;
      const procs = h.processes || [];
      if (procs.length === 0 && (h.hourly_usd || 0) > 0) {
        procRows.push(`<tr>
          <td><strong>${esc(h.host)}</strong></td>
          <td><span class="st-queued">idle</span></td>
          <td>—</td><td>0.0%</td><td>0.0%</td><td>—</td><td>—</td>
          <td><div class="warn-note">COST ALERT: ${esc(h.host)} ($${h.hourly_usd.toFixed(2)}/hr) currently has 0 active solver processes!</div></td>
        </tr>`);
      }
      for (const p of procs) {
        const ownerHtml = p.ours ? `<span class="st-done">burnside-compute</span>` : `<span style="color:var(--amber)">external</span>`;
        const warn = p.diagnosis ? `<div class="warn-note">${esc(p.diagnosis)}</div>` : '';
        procRows.push(`<tr>
          <td><strong>${esc(h.host)}</strong></td>
          <td>${ownerHtml}</td>
          <td>${Number(p.pid)}</td>
          <td><strong>${Number(p.cpu_pct).toFixed(1)}%</strong></td>
          <td>${Number(p.mem_pct).toFixed(1)}%</td>
          <td><code>${esc(p.affinity||'all')}</code></td>
          <td>${esc(p.elapsed)}</td>
          <td><code>${esc(p.cmd)}</code>${warn}</td>
        </tr>`);
      }
    }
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


class DashboardStateCache:
    def __init__(self, hosts: list):
        self.hosts = fleet.dedupe_hosts(hosts)
        self._lock = threading.Lock()
        hww = target_net.HWWCollector()
        mf = target_net.build_manifest(hww, tc_scan=True)
        self.manifest_jobs = mf["split_finiteness_jobs"] + mf["j2_jobs"]
        self.scheduled_specs = fleet.build_scheduled_job_specs(manifest=mf, hww=hww)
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
                "catalog": JOB_CATALOG,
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

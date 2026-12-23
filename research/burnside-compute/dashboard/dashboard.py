#!/usr/bin/env python3
"""Live Multi-Droplet (`big` + `mega` + `yo` + `local`) Web & Terminal Dashboard for B(2,5).

Deposited by gemini-a631, task #810. Zero external Python package dependencies.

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

HTML_PAGE = r"""<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="utf-8">
<title>B(2,5) Burnside-Compute Fleet & Finiteness Dashboard</title>
<style>
  :root {
    --bg: #0b0f17; --panel: #131a26; --border: #233047; --text: #e6edf7;
    --muted: #8b9bb4; --green: #10b981; --amber: #f59e0b; --red: #ef4444;
    --blue: #3b82f6; --purple: #8b5cf6;
  }
  * { box-sizing: border-box; }
  body { margin: 0; padding: 20px 28px; background: var(--bg); color: var(--text);
         font-family: -apple-system, BlinkMacSystemFont, "Inter", "Segoe UI", Roboto, sans-serif; }
  header { display: flex; justify-content: space-between; align-items: center;
           border-bottom: 1px solid var(--border); padding-bottom: 14px; margin-bottom: 18px; }
  h1 { font-size: 20px; margin: 0; letter-spacing: -0.01em; }
  .sub { color: var(--muted); font-size: 13px; margin-top: 4px; }
  .badge { display: inline-block; padding: 3px 9px; border-radius: 999px; font-size: 11px; font-weight: 600; }
  .b-green { background: rgba(16,185,129,0.16); color: #34d399; border: 1px solid rgba(16,185,129,0.35); }
  .b-amber { background: rgba(245,158,11,0.16); color: #fbbf24; border: 1px solid rgba(245,158,11,0.35); }
  .b-red   { background: rgba(239,68,68,0.16); color: #f87171; border: 1px solid rgba(239,68,68,0.35); }
  .b-blue  { background: rgba(59,130,246,0.16); color: #60a5fa; border: 1px solid rgba(59,130,246,0.35); }
  .grid { display: grid; grid-template-columns: repeat(auto-fit, minmax(330px, 1fr)); gap: 16px; margin-bottom: 18px; }
  .card { background: var(--panel); border: 1px solid var(--border); border-radius: 10px; padding: 16px; }
  .card h2 { font-size: 14px; margin: 0 0 10px 0; color: #cbd5e1; text-transform: uppercase; letter-spacing: 0.04em; }
  .bar-bg { width: 100%; height: 9px; background: #1e293b; border-radius: 999px; overflow: hidden; margin: 6px 0 10px; }
  .bar-fill { height: 100%; border-radius: 999px; transition: width 0.35s ease; }
  .stat-row { display: flex; justify-content: space-between; font-size: 13px; margin: 4px 0; }
  table { width: 100%; border-collapse: collapse; font-size: 12.5px; }
  th, td { text-align: left; padding: 8px 10px; border-bottom: 1px solid #1e293b; vertical-align: top; }
  th { color: var(--muted); font-weight: 600; font-size: 11.5px; text-transform: uppercase; }
  code { font-family: "JetBrains Mono", "SFMono-Regular", Menlo, monospace; font-size: 11.5px;
         background: #0f1520; padding: 2px 5px; border-radius: 4px; color: #93c5fd; }
  .warn-box { margin-top: 6px; padding: 6px 9px; border-radius: 6px; background: rgba(245,158,11,0.11);
              border-left: 3px solid var(--amber); color: #fcd34d; font-size: 11.5px; }
  .cert-banner { display: none; padding: 14px 18px; border-radius: 10px; margin-bottom: 18px;
                 background: rgba(16,185,129,0.15); border: 1px solid var(--green); color: #a7f3d0; }
</style>
</head>
<body>
<header>
  <div>
    <h1>B(2,5) Finiteness &amp; Fifth-Power Compute Dashboard</h1>
    <div class="sub">Parallel Engine <code>research/burnside-compute</code> (gemini-a631) &middot; Live SSH Telemetry across <code>big</code> &amp; <code>mega</code></div>
  </div>
  <div id="hdr-meta" class="sub">Polling cluster...</div>
</header>

<div id="cert-banner" class="cert-banner"></div>

<div class="grid" id="hosts-grid"></div>

<div class="grid">
  <div class="card">
    <h2>Route 1 &middot; Spectral / SOS Finiteness Pincer on V (&vert;V<sub>R</sub>&vert; = 125)</h2>
    <div id="sos-box" class="sub">Loading SOS diagnostic...</div>
  </div>
  <div class="card">
    <h2>Routes 2–4 &middot; Target Net, 34-Gen HWW DAG &amp; Split Equations</h2>
    <div id="routes-box" class="sub">Loading finiteness summary...</div>
  </div>
</div>

<div class="card" style="margin-bottom: 18px;">
  <h2>Active burnside-compute Solver Telemetry (bbeam / c5bfs / finiteness)</h2>
  <table>
    <thead>
      <tr><th>Host</th><th>Job</th><th>Engine / Mode</th><th>Status</th><th>Progress</th><th>Best Metric</th><th>Visited</th></tr>
    </thead>
    <tbody id="tel-tbody"><tr><td colspan="7" class="sub">No telemetry records yet</td></tr></tbody>
  </table>
</div>

<div class="card">
  <h2>Live Droplet Compute Processes &amp; Cost/Efficiency Audit</h2>
  <table>
    <thead>
      <tr><th>Host</th><th>Owner</th><th>PID</th><th>CPU%</th><th>RAM%</th><th>Elapsed</th><th>Cores</th><th>Command &amp; Audit Diagnosis</th></tr>
    </thead>
    <tbody id="proc-tbody"></tbody>
  </table>
</div>

<script>
async function refresh() {
  try {
    const r = await fetch('/api/state');
    const st = await r.json();
    document.getElementById('hdr-meta').innerHTML =
      `<span class="badge b-blue">Updated ${st.fleet.timestamp}</span>`;

    // Verified certificate banner
    const certs = [];
    for (const h of st.fleet.hosts) {
      for (const c of (h.verified_certs || [])) certs.push(`[${h.host}] ${c.file}: ${c.summary}`);
    }
    const cb = document.getElementById('cert-banner');
    if (certs.length) {
      cb.style.display = 'block';
      cb.innerHTML = `<strong>VERIFIED CERTIFICATE FOUND!</strong><br>` + certs.join('<br>');
    } else {
      cb.style.display = 'none';
    }

    // Host cards
    const hg = document.getElementById('hosts-grid');
    hg.innerHTML = st.fleet.hosts.map(h => {
      if (!h.reachable) {
        return `<div class="card"><h2>${h.host.toUpperCase()}</h2><span class="badge b-red">UNREACHABLE</span><div class="sub" style="margin-top:8px">${h.error||''}</div></div>`;
      }
      const loadPct = Math.min(100, Math.round((h.load1 / Math.max(1, h.nproc)) * 100));
      const memUsed = Math.max(0, (h.mem_total_gb - h.mem_avail_gb)).toFixed(1);
      const memPct = h.mem_total_gb > 0 ? Math.min(100, Math.round((memUsed / h.mem_total_gb) * 100)) : 0;
      const col = loadPct > 85 ? 'var(--amber)' : 'var(--green)';
      const stageBadge = h.bins_ready
        ? `<span class="badge b-green">bbeam + c5bfs Ready</span>`
        : `<span class="badge b-amber">Not Staged</span>`;
      return `<div class="card">
        <div style="display:flex;justify-content:space-between;align-items:center;margin-bottom:8px;">
          <h2 style="margin:0">${h.host.toUpperCase()} (${h.nproc} vCPU)</h2>${stageBadge}
        </div>
        <div class="stat-row"><span>CPU Load (1m / 5m): <strong>${h.load1.toFixed(2)}</strong> / ${h.load5.toFixed(2)}</span><span>~${h.free_cores_est} cores idle</span></div>
        <div class="bar-bg"><div class="bar-fill" style="width:${loadPct}%;background:${col}"></div></div>
        <div class="stat-row"><span>RAM Used: <strong>${memUsed} GB</strong> / ${h.mem_total_gb} GB</span><span>${h.mem_avail_gb} GB free</span></div>
        <div class="bar-bg"><div class="bar-fill" style="width:${memPct}%;background:var(--blue)"></div></div>
        <div class="sub">Active compute procs: ${(h.processes||[]).length} &middot; CI Runner: ${h.ci_runner_active ? 'ACTIVE' : 'idle'}</div>
      </div>`;
    }).join('');

    // Route 1 SOS box
    const sos = st.math.sos;
    const progressPct = Math.max(8, Math.min(100, Math.round((5.061238 / sos.current_certified_rho) * 95)));
    document.getElementById('sos-box').innerHTML = `
      <div class="stat-row"><span>Certified Upper Shift &rho; = &lambda; + &Vert;E&Vert;<sub>1</sub>:</span><strong>${sos.current_certified_rho.toFixed(6)} (${sos.baseline_lambda_exact})</strong></div>
      <div class="stat-row"><span>TWELVE.md Finiteness Threshold:</span><strong style="color:var(--green)">&le; ${sos.target_threshold_twelve.toFixed(6)}</strong></div>
      <div class="stat-row"><span>Remaining Gap to Prove Finite B(2,5):</span><strong style="color:var(--amber)">${sos.remaining_gap.toFixed(6)} (5.1%)</strong></div>
      <div class="bar-bg"><div class="bar-fill" style="width:${progressPct}%;background:var(--purple)"></div></div>
      <div class="sub">supp(L) = ${sos.support_L} F<sub>2</sub> words &rarr; ${sos.distinct_V_R_images_in_supp_L} V<sub>R</sub> states (${sos.c5_d5_direct_identifications} c<sup>5</sup>/d<sup>5</sup> merges, ${sos.ambient_heisenberg_pairs} ambient Heisenberg merges)</div>
    `;

    // Routes 2-4 box
    const dag = st.math.dag;
    const tnet = st.math.tnet;
    document.getElementById('routes-box').innerHTML = `
      <div class="stat-row"><span>Route 2 &middot; Certified &langle;[b,a],[b,a]<sup>a</sup>&rangle; Todd-Coxeter Targets:</span><strong>${tnet.s1_count} relators (&vert;S<sub>1</sub>&vert;<sub>R</sub> = 15,625)</strong></div>
      <div class="stat-row"><span>Route 3 &middot; HWW 34-Gen PC Actor Memberships:</span><strong>${dag.num_pc_actor_memberships} rows (min len ${dag.shortest_8_pc_actor_rows[0].ab_freely_reduced_len})</strong></div>
      <div class="stat-row"><span>Route 4 &middot; Bidirectional Split Finiteness Equations:</span><strong>${tnet.split_count} ready (E<sub>+</sub> 21&times;21, U<sub>34</sub>=V<sub>29</sub>, S<sub>1</sub> 30&times;30, [[E<sub>+</sub>,b],E<sub>+</sub>])</strong></div>
      <div class="stat-row"><span>J<sub>2</sub> Bidirectional G<sub>5</sub> Light Collision Jobs:</span><strong>${tnet.j2_count} (covers all 25 &gamma;<sub>3</sub> S169 phases)</strong></div>
    `;

    // Telemetry table
    const trows = [];
    for (const h of st.fleet.hosts) {
      for (const t of (h.telemetry || [])) {
        const badge = t.status === 'SOLVED' || t.status === 'PROVED_FINITE' ? 'b-green'
                    : (t.status === 'RUNNING' ? 'b-blue' : 'b-amber');
        const prog = t.step !== undefined ? `Step ${t.step} / ${t.max_steps||'-'}`
                   : (t.front_len !== undefined ? `Len ${t.front_len} / cap ${t.cap}` : '-');
        const metric = t.min_len !== undefined ? `min_len=${t.min_len} (Fox=${t.min_fox??'-'})`
                     : (t.rho !== undefined ? `rho=${t.rho.toFixed(4)} (gap=${t.gap})` : `actors=${t.actor_rows||'-'}`);
        trows.push(`<tr>
          <td><strong>${h.host}</strong></td>
          <td><code>${t.job||'-'}</code></td>
          <td>${t.engine||t.mode||'-'}</td>
          <td><span class="badge ${badge}">${t.status||'-'}</span></td>
          <td>${prog}</td>
          <td>${metric}</td>
          <td>${(t.visited||t.states||0).toLocaleString()}</td>
        </tr>`);
      }
    }
    document.getElementById('tel-tbody').innerHTML = trows.length
      ? trows.join('')
      : `<tr><td colspan="7" class="sub">No active burnside-compute telemetry records yet (stage &amp; launch via <code>fleet/fleet.py</code>).</td></tr>`;

    // Processes table
    const prows = [];
    for (const h of st.fleet.hosts) {
      for (const p of (h.processes || [])) {
        const ob = p.ours ? `<span class="badge b-green">burnside-compute</span>` : `<span class="badge b-amber">legacy / external</span>`;
        const warn = p.diagnosis ? `<div class="warn-box">${p.diagnosis}</div>` : '';
        prows.push(`<tr>
          <td><strong>${h.host}</strong></td>
          <td>${ob}</td>
          <td>${p.pid}</td>
          <td><strong>${p.cpu_pct.toFixed(1)}%</strong></td>
          <td>${p.mem_pct.toFixed(1)}%</td>
          <td>${p.elapsed}</td>
          <td><code>${p.affinity||'all'}</code></td>
          <td><code>${p.cmd}</code>${warn}</td>
        </tr>`);
      }
    }
    document.getElementById('proc-tbody').innerHTML = prows.length
      ? prows.join('')
      : `<tr><td colspan="8" class="sub">No compute processes running on polled hosts.</td></tr>`;
  } catch (e) {
    console.error(e);
  }
}
refresh();
setInterval(refresh, 4500);
</script>
</body>
</html>
"""


class DashboardStateCache:
    def __init__(self, hosts: list):
        self.hosts = hosts
        self._lock = threading.Lock()
        hww = target_net.HWWCollector()
        mf = target_net.build_manifest(hww, tc_scan=True)
        self.math_summary = {
            "sos": sos_pincer.run_cutting_plane_diagnostic(),
            "dag": hww_dag.run_dag_analysis(),
            "tnet": {
                "split_count": len(mf["split_finiteness_jobs"]),
                "j2_count": len(mf["j2_jobs"]),
                "s1_count": len(mf["s1_todd_coxeter_certified_targets"]),
            },
        }
        self._cached_fleet = fleet.probe_fleet(self.hosts)
        self._last_poll = time.time()

    def get_state(self, max_age: float = 3.0) -> dict:
        with self._lock:
            if time.time() - self._last_poll > max_age:
                self._cached_fleet = fleet.probe_fleet(self.hosts)
                self._last_poll = time.time()
            return {"fleet": self._cached_fleet, "math": self.math_summary}


def render_terminal_snapshot(st: dict) -> str:
    lines = []
    fl = st["fleet"]
    sos = st["math"]["sos"]
    dag = st["math"]["dag"]
    tn = st["math"]["tnet"]
    lines.append("=" * 98)
    lines.append(f" B(2,5) BURNSIDE-COMPUTE LIVE DASHBOARD  |  Updated: {fl['timestamp']}")
    lines.append("=" * 98)
    lines.append(f" [Route 1 SOS Pincer]  rho = {sos['current_certified_rho']:.6f} ({sos['baseline_lambda_exact']})  "
                 f"target <= {sos['target_threshold_twelve']:.6f}  |  GAP = {sos['remaining_gap']:.6f}")
    lines.append(f" [Routes 2-4 Summary]  Todd-Coxeter <p,p^a> targets: {tn['s1_count']}  |  "
                 f"HWW PC actor rows: {dag['num_pc_actor_memberships']}  |  "
                 f"Split Bidir-Eq jobs: {tn['split_count']}  |  J2 Bidir-G5 jobs: {tn['j2_count']}")
    lines.append("-" * 98)
    for h in fl["hosts"]:
        if not h.get("reachable"):
            lines.append(f" HOST {h['host'].upper():6s} : UNREACHABLE ({h.get('error','')})")
            continue
        lines.append(
            f" HOST {h['host'].upper():6s} : {h['nproc']:2d} vCPU | load {h['load1']:5.2f} (~{h['free_cores_est']:2d} idle) | "
            f"RAM {h['mem_avail_gb']:5.1f}/{h['mem_total_gb']:5.1f}G free | bins_ready={h['bins_ready']}"
        )
        for c in h.get("verified_certs", []):
            lines.append(f"    *** VERIFIED CERTIFICATE: {c['file']} -> {c['summary']} ***")
        for t in h.get("telemetry", []):
            lines.append(
                f"    [JOB {t.get('job','?'):28s}] status={t.get('status','?'):16s} "
                f"step={str(t.get('step','-')):>3s}/{str(t.get('max_steps','-')):<3s} "
                f"metric={t.get('min_len', t.get('rho', t.get('actor_rows','-')))} "
                f"visited={t.get('visited', t.get('states', 0))}"
            )
        for p in h.get("processes", []):
            tag = "OURS  " if p["ours"] else "LEGACY"
            lines.append(
                f"    [{tag} PID {p['pid']:7d}] {p['cpu_pct']:6.1f}% CPU {p['mem_pct']:4.1f}% RAM "
                f"({p['elapsed']:>8s}) cores={p.get('affinity') or 'all'} :: {p['cmd'][:88]}"
            )
            if p.get("diagnosis"):
                lines.append(f"       ! {p['diagnosis']}")
    lines.append("=" * 98)
    return "\n".join(lines)


def main():
    ap = argparse.ArgumentParser(description="Live Web & CLI dashboard for burnside-compute")
    ap.add_argument("--hosts", default="big,mega", help="Comma-separated SSH hosts (e.g. big,mega,yo,local)")
    ap.add_argument("--bind", default="127.0.0.1", help="HTTP bind address")
    ap.add_argument("--port", type=int, default=8787, help="HTTP port")
    ap.add_argument("--once", action="store_true", help="Print terminal dashboard snapshot once and exit")
    ap.add_argument("--tui", action="store_true", help="Run refreshing terminal dashboard loop")
    args = ap.parse_args()

    hosts = [h.strip() for h in args.hosts.split(",") if h.strip()]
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

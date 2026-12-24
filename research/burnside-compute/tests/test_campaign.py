"""[claude-7c94] Campaign controls of the fleet: rungs, extra jobs, slots, share, stop by name.
Never contacts a host or signals a process."""
import pathlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import types
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "fleet"))
import fleet

CLAIM = dict(mode="collapse", target="aaaaa", max_root_len=0)
BASE = dict(id="light", mode="collapse", claim=CLAIM, search_sig=dict(beam=10))
R2 = dict(id="light__r2", mode="collapse", claim=CLAIM, search_sig=dict(beam=40), after="light")
R3 = dict(id="light__r3", mode="collapse", claim=CLAIM, search_sig=dict(beam=160), after="light__r2")
OTHER = dict(id="other", mode="collapse", claim=dict(CLAIM, target="bbbbb"), search_sig=dict(beam=10))


def host(name="h1", nproc=48, free=48, mem_gb=96, **kw):
    h = dict(host=name, reachable=True, nproc=nproc, free_cores_est=free, bins_ready=True,
             mem_total_kib=mem_gb << 20, mem_avail_kib=mem_gb << 20, disk_avail_kib=50 << 20,
             processes=[], job_metas={}, verified_certs=[], proof_scan_complete=True)
    h.update(kw)
    return h


def no_hit(sp):
    return dict(job=sp["id"], run_id="r-" + sp["id"], state="FINISHED_NO_HIT", live=False,
                claim=sp["claim"], search_sig=sp["search_sig"])


class Rungs(unittest.TestCase):
    def test_expand_accumulates_and_chains(self):
        base = [dict(id="j", mode="collapse", word="aaaaa", beam=100, steps=60, max_len=70)]
        camp = dict(rungs=[dict(name="r2", beam_mul=4, steps_add=20, max_len_add=12),
                           dict(name="r3", beam_mul=4)],
                    extra_jobs=[dict(id="x", mode="collapse", word="bbbbb")])
        out = fleet.expand_campaign(base, camp)
        self.assertEqual([e["id"] for e in out], ["x", "j__r2", "j__r3", "x__r2", "x__r3"])
        r2, r3 = out[1], out[2]
        self.assertEqual((r2["beam"], r2["steps"], r2["max_len"], r2["after"]), (400, 80, 82, "j"))
        self.assertEqual((r3["beam"], r3["steps"], r3["max_len"], r3["after"]), (1600, 80, 82, "j__r2"))
        self.assertEqual(r3["word"], "aaaaa")  # the claim is the base job's
        self.assertEqual(fleet.expand_campaign(base, {}), [])
        only = fleet.expand_campaign(base, dict(camp, rung_jobs=["x"]))
        self.assertEqual([e["id"] for e in only], ["x", "x__r2", "x__r3"])

    def test_expand_refuses_malformed(self):
        base = [dict(id="j", mode="collapse", word="aaaaa")]
        for bad in (dict(rungs=[dict(name="r2", beam_mul=0)]), dict(rungs=[dict(name="2")]),
                    dict(rungs=[dict(name="r2", beam=5)]), dict(rungs=[dict(name="r2", beam_mul=1.5)]),
                    dict(jobs=[]), dict(rungs={})):
            with self.assertRaises(ValueError):
                fleet.expand_campaign(base, bad)

    def test_committed_campaign_passes_the_preflight(self):
        specs = fleet.build_scheduled_job_specs()
        ids = [sp["id"] for sp in specs]
        self.assertEqual(len(ids), len(set(ids)))
        by = {sp["id"]: sp for sp in specs}
        pilots = ["fin_SOS_L52", "fin_SOS_W60", "fin_SOS_LW62"]
        self.assertEqual(ids[:3], pilots)
        linear = specs[3]
        self.assertEqual(linear["id"], "fin_SOS_XY78")
        self.assertEqual(linear["verifier_argv"], ["--lhs", linear["claim"]["lhs"],
                                                   "--rhs", linear["claim"]["rhs"]])
        for flag in ("forward_mirror", "pair_guide"):
            self.assertTrue(linear["search_sig"][flag])
            self.assertIn("--" + flag.replace("_", "-"), linear["solver_argv_base"])
        self.assertFalse(any(j.startswith("fin_SOS_") and "__" in j for j in ids))
        st = {"hosts": [host()]}
        self.assertEqual(fleet.select_jobs_for_launch(specs, st, 3), specs[:3])
        st["hosts"][0]["job_metas"][pilots[0]] = no_hit(specs[0])
        self.assertEqual(fleet.select_jobs_for_launch(specs, st, 1, held={pilots[1]}), [specs[2]])
        for spec in specs[:3]:
            claim = spec["claim"]
            self.assertEqual(spec["verifier_argv"], ["--target", claim["target"]])
            self.assertEqual(spec["search_sig"]["max_trie_p"], 6)
            self.assertFalse(spec["search_sig"]["light_only"])
            self.assertEqual(spec["cores"], 4)
        rungs = [sp for sp in specs if "after" in sp]
        self.assertTrue(rungs)
        for sp in rungs:
            before = by[sp["after"]]
            self.assertEqual(sp["claim"], before["claim"])
            self.assertGreaterEqual(sp["search_sig"]["beam"], before["search_sig"]["beam"])
            self.assertNotEqual(sp["search_sig"], before["search_sig"])
        extra = {j["id"] for j in fleet.load_campaign()["extra_jobs"]}
        self.assertEqual(fleet.build_scheduled_job_specs(campaign={}),
                         [sp for sp in specs if "after" not in sp and sp["id"] not in extra])

    def test_priority_does_not_promote_rungs_or_change_search_identity(self):
        j = dict(id="x", mode="collapse", word="aaaaa")
        mf = dict(split_finiteness_jobs=[j], j2_jobs=[])
        def preflight(flag):
            return fleet.build_scheduled_job_specs(mf, campaign=dict(
                extra_jobs=[dict(j, id="first", priority=flag)], rungs=[{"name": "r2"}]))
        regular, priority = preflight(False), preflight(True)
        self.assertEqual(priority, [regular[1], regular[0], *regular[2:]])
        with self.assertRaisesRegex(ValueError, "priority"):
            preflight("false")
        for flag in ("forward_mirror", "pair_guide"):
            for value in (True, "false"):
                with self.assertRaisesRegex(ValueError, flag):
                    fleet.build_scheduled_job_specs(dict(
                        split_finiteness_jobs=[dict(j, **{flag: value})], j2_jobs=[]))

    def test_rung_waits_for_a_finished_search_with_no_hit(self):
        specs = [BASE, R2, R3, OTHER]
        h = host()
        st = {"hosts": [h]}
        self.assertEqual(fleet.select_jobs_for_launch(specs, st, 9), [BASE, OTHER])
        h["job_metas"]["light"] = dict(no_hit(BASE), state="RUNNING", live=True)
        self.assertEqual(fleet.select_jobs_for_launch(specs, st, 9), [OTHER])
        h["job_metas"]["light"] = dict(no_hit(BASE), state="FAILED_SOLVER")
        self.assertEqual(fleet.select_jobs_for_launch(specs, st, 9), [OTHER, BASE])
        h["job_metas"]["light"] = no_hit(BASE)
        self.assertEqual(fleet.select_jobs_for_launch(specs, st, 9), [R2, OTHER])
        h["job_metas"]["light__r2"] = no_hit(R2)
        self.assertEqual(fleet.select_jobs_for_launch(specs, st, 9), [R3, OTHER])
        # A no-hit record of another search signature (an older engine) does not count.
        h["job_metas"]["light"] = dict(no_hit(BASE), search_sig=dict(beam=9))
        # The base search runs again first; no rung of its chain goes with it.
        self.assertEqual(fleet.select_jobs_for_launch(specs, st, 9), [BASE, OTHER])

    def test_rung_never_runs_beside_the_search_before_it(self):
        specs = [BASE, R2, OTHER]
        a, b = host("a"), host("b")
        st = {"hosts": [a, b]}
        a["job_metas"]["light"] = no_hit(BASE)
        self.assertEqual(fleet.select_jobs_for_launch(specs, st, 9), [R2, OTHER])
        # A retry of the base search is live or starting on another host.
        for state in ("RUNNING", "STARTING"):
            b["job_metas"]["light"] = dict(no_hit(BASE), state=state, live=True)
            self.assertEqual(fleet.select_jobs_for_launch(specs, st, 9), [OTHER])
        del b["job_metas"]["light"]
        # A dispatch of the base search is not resolved yet.
        self.assertEqual(fleet.select_jobs_for_launch(specs, st, 9, pending={"light"}), [OTHER])
        self.assertEqual(fleet.select_jobs_for_launch(specs, st, 9, pending={"light__r2"}), [OTHER])
        # --rerun-finished relaunches the base search: its rung is not in the same batch.
        self.assertEqual(fleet.select_jobs_for_launch(specs, st, 9, rerun_finished=True), [BASE, OTHER])
        self.assertEqual(fleet.select_jobs_for_launch(specs, st, 9, rerun_finished=True, only={"light__r2"}), [R2])

    def test_rung_waits_for_the_whole_chain(self):
        specs = [BASE, R2, R3, OTHER]
        a, b = host("a"), host("b")
        st = {"hosts": [a, b]}
        a["job_metas"]["light"] = no_hit(BASE)
        a["job_metas"]["light__r2"] = no_hit(R2)
        self.assertEqual(fleet.select_jobs_for_launch(specs, st, 9), [R3, OTHER])
        # Two recorded misses: --rerun-finished relaunches the base search alone.
        self.assertEqual(fleet.select_jobs_for_launch(specs, st, 9, rerun_finished=True), [BASE, OTHER])
        self.assertEqual(fleet.select_jobs_for_launch(specs, st, 9, pending={"light"}), [OTHER])
        b["job_metas"]["light"] = dict(no_hit(BASE), state="RUNNING", live=True)
        self.assertEqual(fleet.select_jobs_for_launch(specs, st, 9), [OTHER])

    def test_one_search_of_a_chain_at_a_time(self):
        specs = [BASE, R2, R3, OTHER]
        for busy in ("light__r2", "light__r3"):
            a, b = host("a"), host("b")
            st = {"hosts": [a, b]}
            a["job_metas"]["light"] = no_hit(BASE)
            self.assertEqual(fleet.select_jobs_for_launch(specs, st, 9, rerun_finished=True, pending={busy}),
                             [OTHER])
            spec = R2 if busy == "light__r2" else R3
            b["job_metas"][busy] = dict(no_hit(spec), state="RUNNING", live=True)
            self.assertEqual(fleet.select_jobs_for_launch(specs, st, 9, rerun_finished=True), [OTHER])

    def test_proved_claim_needs_no_rung(self):
        h = host()
        h["job_metas"]["light"] = no_hit(BASE)
        h["job_metas"]["light__r2"] = dict(no_hit(R2), state="VERIFIED")
        h["verified_certs"] = [dict(job="light__r2", claim=CLAIM, run_id="r-light__r2", proof_meta_bound=True)]
        self.assertEqual(fleet.select_jobs_for_launch([BASE, R2, R3, OTHER], {"hosts": [h]}, 9), [OTHER])

    def test_held_and_only(self):
        st = {"hosts": [host()]}
        specs = [BASE, OTHER]
        self.assertEqual(fleet.select_jobs_for_launch(specs, st, 9, held=["light"]), [OTHER])
        self.assertEqual(fleet.select_jobs_for_launch(specs, st, 9, held=["light"], only={"light"}), [BASE])
        self.assertEqual(fleet.select_jobs_for_launch(specs, st, 9, only={"other"}), [OTHER])


class Journals(unittest.TestCase):
    def test_fresh_resume_and_debris(self):
        with tempfile.TemporaryDirectory() as tmp:
            base = Path(tmp)
            d, argv, resumed = fleet.journal_args(base, "j", dict(beam=4), 8, "abc")
            self.assertEqual((argv, resumed), (["--checkpoint", str(d)], False))
            self.assertFalse(d.exists())  # the engine creates it
            d.mkdir()
            (d / ".part-1-0-CURRENT").write_text("debris of a killed first commit")
            self.assertEqual(fleet.journal_args(base, "j", dict(beam=4), 8, "abc")[1:], (["--checkpoint", str(d)], False))
            self.assertFalse(d.exists())
            d.mkdir()
            (d / "CURRENT").write_text("marker")
            self.assertEqual(fleet.journal_args(base, "j", dict(beam=4), 8, "abc"), (d, ["--resume", str(d)], True))
            # Other settings, slot size or executable: another journal, never a resume of this one.
            for sig, threads, sha in ((dict(beam=5), 8, "abc"), (dict(beam=4), 7, "abc"), (dict(beam=4), 8, "abd")):
                d2, argv2, resumed2 = fleet.journal_args(base, "j", sig, threads, sha)
                self.assertNotEqual(d2, d)
                self.assertFalse(resumed2)

    def test_every_beam_job_asks_for_a_journal(self):
        self.assertTrue(all(sp.get("journal") for sp in fleet.build_scheduled_job_specs(campaign={})))


class Memory(unittest.TestCase):
    def test_estimate_covers_what_was_measured(self):
        # Killed by the OOM killer at 8G: beam 320000, 16.4 million words at step 34 of 80.
        self.assertGreaterEqual(fleet.estimate_mem_gb(320000, 80), 20)
        # Measured: 2.9G at step 31 of 80 with beam 240000; 6.0G at step 8 of 100 with beam 960000.
        self.assertGreaterEqual(fleet.estimate_mem_gb(240000, 31), 4)
        self.assertGreaterEqual(fleet.estimate_mem_gb(960000, 8), 7)
        self.assertEqual(fleet.estimate_mem_gb(16, 4), fleet.MIN_SLOT_MEM_GB)
        # Measured peaks: 37.8G at step 42 of 100 with beam 960000 (and rising); 5.1G at step
        # 57 of 80 with beam 240000.
        self.assertGreaterEqual(fleet.estimate_mem_gb(960000, 42), 38 * 1.25)
        self.assertGreaterEqual(fleet.estimate_mem_gb(240000, 57), 5.2 * 1.3)

    def test_failed_search_returns_to_the_host_of_its_journal(self):
        slots = lambda: [("big", [dict(cores=7, core_range="0-6", mem_gb=3, host_mem_gb=80)]),
                         ("mega", [dict(cores=7, core_range="0-6", mem_gb=3, host_mem_gb=200)])]
        job = dict(id="x", mem_gb_need=10)
        self.assertEqual(fleet.assign_slots([job], slots())[0][0][0], "big")
        self.assertEqual(fleet.assign_slots([job], slots(), prefer={"x": "mega"})[0][0][0], "mega")
        # Not at the price of waiting: if it does not fit there it runs elsewhere, from step 0.
        self.assertEqual(fleet.assign_slots([dict(id="x", mem_gb_need=90)], slots(), prefer={"x": "big"})[0][0][0],
                         "mega")

    def test_small_searches_share_a_slot_and_leftover_cores_are_offered(self):
        # 27 cores of budget at 7 a slot: three whole slots and one of 6.
        ok, _, slots = fleet.compute_host_slot_budget(host(nproc=32, free=31, mem_gb=252), max_share=0.9, slot_cores=7)
        self.assertEqual(sorted(sl["cores"] for sl in slots), [6, 7, 7, 7])
        self.assertEqual(len(set().union(*[fleet.parse_core_list(sl["core_range"], 32) for sl in slots])), 27)
        small = [dict(id=f"s{i}", cores=4, mem_gb_need=5) for i in range(3)]
        whole = [dict(id=f"w{i}", mem_gb_need=5) for i in range(4)]
        got, waiting = fleet.assign_slots(small + whole, [("h", slots)])
        used = [fleet.parse_core_list(sl["core_range"], 32) for _, _, sl, _ in got]
        self.assertEqual(sum(len(u) for u in used), len(set().union(*used)))  # no core twice
        by = {sp["id"]: sl["cores"] for _, _, sl, sp in got}
        # s0 takes 4 of the 6-core slot (2 left over), s1 takes 4 of a 7 (3 left), s2 waits for 4:
        # the 2 and the 3 are too small, and so does a whole search once two 7s are gone.
        self.assertEqual([by.get(f"s{i}") for i in range(3)], [4, 4, 4])
        self.assertEqual(sorted(v for k, v in by.items() if k.startswith("w")), [7])
        self.assertEqual([sp["id"] for sp in waiting], ["w1", "w2", "w3"])
        # A whole search never takes a leftover piece.
        got, waiting = fleet.assign_slots([dict(id="w", mem_gb_need=5)],
                                          [("h", [dict(cores=6, core_range="0-5", mem_gb=3, host_mem_gb=50),
                                                  dict(cores=7, core_range="6-12", mem_gb=3, host_mem_gb=50)])])
        self.assertEqual(got[0][2]["core_range"], "6-12")

    def test_explicit_cores_never_vary_with_the_leftover(self):
        # A 5-core leftover and a request for 4: exactly 4, whatever the slot (a journal
        # resumes only under the same thread count); the single core left is not re-offered.
        for cores in (5, 6, 7, 4):
            slot = [("h", [dict(cores=cores, core_range=f"0-{cores - 1}", mem_gb=3, host_mem_gb=50)])]
            got, _ = fleet.assign_slots([dict(id="s", cores=4, mem_gb_need=5), dict(id="t", cores=2, mem_gb_need=5)],
                                        slot)
            self.assertEqual(got[0][2]["cores"], 4, cores)
            self.assertEqual(len(got), 2 if cores - 4 >= 2 else 1, cores)

    def test_explicit_cores_in_the_default_slots(self):
        # Without --slot-cores the budget is cut into two slots whose width follows the free
        # cores (12, 11, 12 here): a search that asks for 4 gets 4 every time.
        for free in (48, 45, 48):
            ok, _, slots = fleet.compute_host_slot_budget(host(free=free))
            self.assertTrue(ok)
            got, _ = fleet.assign_slots([dict(id="s", cores=4, mem_gb_need=5)], [("h", slots)])
            sl = got[0][2]
            self.assertEqual((sl["cores"], len(fleet.parse_core_list(sl["core_range"], 48))), (4, 4), free)
            self.assertEqual(sl["mem_gb"], slots[0]["mem_gb"])

    def test_removed_rung_still_excludes_its_chain(self):
        specs = [BASE, OTHER]  # the campaign no longer lists light__r2
        a, b = host("a"), host("b")
        st = {"hosts": [a, b]}
        a["job_metas"]["light__r2"] = dict(no_hit(R2), state="RUNNING", live=True)
        self.assertEqual(fleet.select_jobs_for_launch(specs, st, 9), [OTHER])
        a["job_metas"]["light__r2"] = no_hit(R2)
        self.assertEqual(fleet.select_jobs_for_launch(specs, st, 9), [BASE, OTHER])
        self.assertEqual(fleet.select_jobs_for_launch(specs, st, 9, pending={"light__r2"}), [OTHER])

    def test_verifier_crash_record_keeps_the_journal(self):
        src = open(fleet.__file__).read()
        crash = src.split('"error": f"verifier gave no verdict', 1)[1].split("return 2", 1)[0]
        self.assertIn("**verified_bin_meta", crash)

    def test_heavy_searches_go_where_the_memory_is(self):
        slots = lambda: [("big", [dict(cores=7, core_range=f"{7*i}-{7*i+6}", mem_gb=3, host_mem_gb=85) for i in range(6)]),
                         ("mega", [dict(cores=7, core_range=f"{7*i}-{7*i+6}", mem_gb=3, host_mem_gb=226) for i in range(4)])]
        heavy = [dict(id=f"r{i}", mem_gb_need=26) for i in range(4)]
        light = [dict(id=f"l{i}", mem_gb_need=5) for i in range(6)]
        got, waiting = fleet.assign_slots(heavy + light, slots())
        self.assertEqual(waiting, [])
        self.assertEqual({sp["id"]: h for h, _, _, sp in got},
                         dict({f"r{i}": "mega" for i in range(4)}, **{f"l{i}": "big" for i in range(6)}))

    def test_leftover_alone_and_whole_search_in_a_piece(self):
        # 5 cores of budget, slots of 7: the 5 are offered, not refused.
        metas = {f"j{i}": dict(job=f"j{i}", state="RUNNING", live=True, run_id="r",
                               core_range=f"{4 + 6 * i}-{9 + 6 * i}", mem_gb=20) for i in range(4)}
        procs = [dict(ours=True, affinity=f"{4 + 6 * i}-{9 + 6 * i}", cpu_pct=600.0, mem_pct=2.0) for i in range(4)]
        h = host(nproc=32, free=8, mem_gb=252, processes=procs, job_metas=metas)
        ok, why, slots = fleet.compute_host_slot_budget(h, max_share=0.9, slot_cores=7)
        self.assertTrue(ok, why)
        self.assertEqual([sl["cores"] for sl in slots], [4])
        # A search without `cores` waits for a whole slot (its journal is tied to the thread
        # count); one that declares its cores takes the piece.
        self.assertEqual(fleet.assign_slots([dict(id="w", mem_gb_need=5)], [("h", slots)])[0], [])
        self.assertEqual(fleet.assign_slots([dict(id="c", cores=4, mem_gb_need=5)], [("h", slots)])[0][0][2]["cores"], 4)

    def test_probe_does_not_count_itself_as_load(self):
        # The probe's own newborn python, sh and ps read as about 100% each; other sessions count in full.
        src = open(fleet.__file__, encoding="utf-8").read()
        a = src.index("total_cpu_pct = 0.0\ntry:\n    own_sid")
        snippet = src[a:src.index("\ntelemetry = []", a)]
        rows = "  77  100.0\n  77   98.0\n  12  700.0\n   5    0.5\nbad line here\n"
        env = dict(os=types.SimpleNamespace(getsid=lambda _p: 77), sh=lambda _c: rows)
        exec(snippet, env)
        self.assertAlmostEqual(env["total_cpu_pct"], 700.5)

    def test_foreign_load_always_counts(self):
        # A named process of someone else always counts, however small (review of #900):
        # 8 cores, 7 free, an idle reservation of ours on 0-2, a foreign process using one core.
        h = host(nproc=8, free=7, mem_gb=32, total_cpu_pct=100.0,
                 job_metas={"j": dict(job="j", state="RUNNING", live=True, run_id="r", core_range="0-2", mem_gb=4)},
                 processes=[dict(ours=True, affinity="0-2", cpu_pct=0.0, mem_pct=1.0),
                            dict(ours=False, affinity="7", cpu_pct=100.0, mem_pct=1.0)])
        self.assertEqual(fleet.compute_host_unsplit_capacity(h, max_share=0.9)[2]["budget_cores"], 3)

    def test_cache_key_covers_every_input(self):
        import tempfile, shutil
        files = {str(f) for f in fleet._spec_input_files()}
        root = pathlib.Path(fleet.__file__).resolve().parent.parent
        for need in (root / "engine" / "hww34.hpp", root / "engine" / "central33.hpp",
                     root / "finiteness" / "target_net.py", root / "fleet" / "campaign.json"):
            self.assertIn(str(need), files)
        for c in fleet.target_net.HWW_JSON_CANDIDATES:
            self.assertIn(str(pathlib.Path(c).resolve()), files)   # present or not
        # The key changes with the content of an input, with its absence, and is stable otherwise.
        with tempfile.TemporaryDirectory() as d:
            a, b = pathlib.Path(d) / "a.json", pathlib.Path(d) / "b.hpp"
            a.write_text("{}"); b.write_text("2 1: 3")
            old = fleet._spec_input_files
            try:
                fleet._spec_input_files = lambda: [a, b]
                k0 = fleet._spec_inputs_digest()
                self.assertEqual(k0, fleet._spec_inputs_digest())
                b.write_text("2 1: 4"); k1 = fleet._spec_inputs_digest()
                a.write_text("{"); k2 = fleet._spec_inputs_digest()
                a.unlink(); k3 = fleet._spec_inputs_digest()
                self.assertEqual(len({k0, k1, k2, k3}), 4)
            finally:
                fleet._spec_input_files = old

    def test_linear_equality_searches_reserve_half(self):
        self.assertLess(fleet.estimate_mem_gb(240000, 80, "bidir-eq"), 0.7 * fleet.estimate_mem_gb(240000, 80, "collapse"))
        self.assertGreaterEqual(fleet.estimate_mem_gb(240000, 80, "bidir-eq"), 12 * 1.3)  # projected peaks up to 12G
        # A base search keeps the full estimate (measured 2.8 GB in its cgroup).
        self.assertEqual(fleet.estimate_mem_gb(50000, 60, "bidir-eq"), fleet.estimate_mem_gb(50000, 60, "collapse"))
        self.assertGreaterEqual(fleet.estimate_mem_gb(50000, 60, "bidir-eq"), 2.82 * 1.5)

    def test_slot_width_per_host(self):
        self.assertEqual(fleet.parse_slot_cores("7"), 7)
        self.assertEqual(fleet.parse_slot_cores("big=8,mega=6,*=7"), {"big": 8, "mega": 6, "*": 7})
        for bad in ("big", "big=8,big=7", "big=x", "8,mega=6", ""):
            with self.assertRaises(Exception):
                fleet.parse_slot_cores(bad)
        # 43 budget cores in slots of 8: five searches and a piece of 3; in slots of 7: six and one core.
        self.assertEqual([sl["cores"] for sl in fleet.compute_host_slot_budget(host(), max_share=0.9, slot_cores=8)[2]],
                         [8, 8, 8, 8, 8, 3])

    def test_a_rung_above_its_memory_cap_is_tracked_but_not_launched(self):
        base = dict(id="b", engine="bbeam", mode="collapse", beam=60000, steps=60, max_len=84)
        rungs = [dict(name="r2", beam_mul=4, steps_add=20, max_len_add=12),
                 dict(name="r3", beam_mul=4, steps_add=20, max_len_add=12, max_mem_gb=34),
                 dict(name="r4", beam_mul=1, steps_add=0, max_len_add=0)]
        got = {e["id"]: e.get("no_launch") for e in fleet.expand_campaign([base], dict(rungs=rungs))}
        self.assertEqual(list(got), ["b__r2", "b__r3", "b__r4"])     # all stay in the manifest
        self.assertIsNone(got["b__r2"])
        self.assertIn("above the cap of 34G", got["b__r3"])
        self.assertTrue(got["b__r4"])                                  # and so does every later rung
        light = dict(base, id="l", beam=2000)
        self.assertEqual([e.get("no_launch") for e in fleet.expand_campaign([light], dict(rungs=rungs[:2]))], [None, None])
        with self.assertRaises(ValueError):
            fleet.expand_campaign([base], dict(rungs=[dict(rungs[1], max_mem_gb=1)]))
        # The queue never starts it, a live run of it is still evaluated, and --jobs can name it.
        specs = [dict(id="b", claim="c"), dict(id="b__r2", claim="c", after="b", no_launch="needs 124G")]
        done = dict(hosts=[dict(host="h", reachable=True, proof_scan_complete=True, job_metas={
            "b": dict(job="b", state="FINISHED_NO_HIT", claim="c")})])
        pick = lambda **kw: [sp["id"] for sp in fleet.select_jobs_for_launch(specs, done, 5, **kw)]
        self.assertEqual(pick(), [])
        self.assertEqual(pick(only={"b__r2"}), ["b__r2"])

    def test_no_rung_jobs(self):
        got = fleet.expand_campaign([dict(id="a"), dict(id="hww_1")],
                                    dict(rungs=[dict(name="r2", beam_mul=2)], no_rung_jobs=["hww_*"]))
        self.assertEqual([j["id"] for j in got], ["a__r2"])
        with self.assertRaises(ValueError):
            fleet.expand_campaign([], dict(no_rung_jobs="hww"))
        specs = {sp["id"]: sp for sp in fleet.build_scheduled_job_specs()}
        self.assertLess(specs["j2_mirror_theta_collapse"]["mem_gb_need"],
                        specs["j2_mirror_theta_collapse__r2"]["mem_gb_need"])
        self.assertNotIn("mem_gb_need", specs["j2_mirror_theta_collapse"]["search_sig"])

    def test_assign_by_memory(self):
        def slots(n, mem):
            return [dict(cores=7, core_range=f"{7 * i}-{7 * i + 6}", mem_gb=3, host_mem_gb=mem) for i in range(n)]
        small, large, huge = (dict(id=n, mem_gb_need=g) for n, g in (("small", 5), ("large", 60), ("huge", 500)))
        got, waiting = fleet.assign_slots([large, small, huge, dict(small, id="s2"), dict(large, id="l2")],
                                          [("big", slots(3, 80)), ("mega", slots(2, 200))])
        self.assertEqual([(h, sp["id"], sl["mem_gb"]) for h, _, sl, sp in got],
                         [("mega", "large", 60), ("big", "small", 5), ("big", "s2", 5), ("mega", "l2", 60)])
        self.assertEqual([sp["id"] for sp in waiting], ["huge"])
        self.assertEqual(len({(h, sl["core_range"]) for h, _, sl, _ in got}), 4)
        # Without --slot-cores the two equal slots keep their own memory.
        # Slots of fixed size (no --slot-cores): a job is placed only where its need fits.
        fixed = [("h", [dict(cores=12, core_range="0-11", mem_gb=24)])]
        got, waiting = fleet.assign_slots([huge], fixed)
        self.assertEqual((got, waiting), ([], [huge]))
        got, waiting = fleet.assign_slots([dict(id="s", mem_gb_need=24)], fixed)
        self.assertEqual((got[0][2]["mem_gb"], waiting), (24, []))


class Capacity(unittest.TestCase):
    def test_default_share_is_one_half_and_two_slots(self):
        ok, _, slots = fleet.compute_host_slot_budget(host())
        self.assertTrue(ok)
        self.assertEqual([s["cores"] for s in slots], [12, 12])

    def test_owner_share_and_slot_cores(self):
        ok, _, slots = fleet.compute_host_slot_budget(host(), max_share=0.9, slot_cores=8)
        self.assertTrue(ok)
        self.assertEqual([s["cores"] for s in slots], [8] * 5 + [3])  # 43 cores: the last 3 as a small slot
        cores = [c for s in slots for c in fleet.parse_core_list(s["core_range"], 48)]
        self.assertEqual((len(cores), len(set(cores))), (43, 43))
        self.assertLessEqual(sum(s["mem_gb"] for s in slots), int(96 * 0.9))
        self.assertEqual({s["host_mem_gb"] for s in slots}, {int(96 * 0.9)})
        # A second round on the cores still idle finds memory left for them.
        busy = host(free=48 - 32, mem_gb=96)
        busy["job_metas"] = {f"j{i}": dict(job=f"j{i}", run_id="r", state="RUNNING", live=True, cores=8,
                                           core_range=f"{16 + 8 * i}-{23 + 8 * i}", mem_gb=16) for i in range(4)}
        busy["processes"] = [dict(ours=True, affinity=f"{16 + 8 * i}-{23 + 8 * i}", cpu_pct=800.0, mem_pct=1.0,
                                  cmd=f"bbeam --name j{i} ") for i in range(4)]
        ok2, why, more = fleet.compute_host_slot_budget(busy, max_share=0.9, slot_cores=8)
        self.assertTrue(ok2, why)
        self.assertEqual([(s["cores"], s["host_mem_gb"]) for s in more], [(8, int(96 * 0.9) - 64), (3, int(96 * 0.9) - 64)])
        # Below one whole slot the budget is still offered, as one smaller slot.
        self.assertEqual([sl["cores"] for sl in fleet.compute_host_slot_budget(host(nproc=8, free=8), slot_cores=8)[2]], [4])
        self.assertFalse(fleet.compute_host_slot_budget(host(nproc=2, free=2), slot_cores=8)[0])
        with self.assertRaises(ValueError):
            fleet.compute_host_slot_budget(host(), slot_cores=1)
        with self.assertRaises(ValueError):
            fleet.compute_host_slot_budget(host(), max_share=0.91)

    def test_kib_and_gib_probes_share_one_floor(self):
        # 20 of 96 GiB free: under 25%, above 10%.
        gib = host(mem_gb=96)
        del gib["mem_total_kib"], gib["mem_avail_kib"]
        gib.update(mem_total_gb=96.0, mem_avail_gb=20.0)
        kib = host(mem_gb=96, mem_avail_kib=20 << 20)
        for h in (gib, kib):
            self.assertFalse(fleet.compute_host_unsplit_capacity(h)[0])
            self.assertTrue(fleet.compute_host_unsplit_capacity(h, max_share=0.9)[0])
            h2 = dict(h, **({"mem_avail_kib": 9 << 20} if "mem_avail_kib" in h else {"mem_avail_gb": 9.0}))
            self.assertFalse(fleet.compute_host_unsplit_capacity(h2, max_share=0.9)[0])

    def test_owner_share_credits_reservations_in_full(self):
        # mega at 08:20 UTC: three 7-core searches reserved, 19.6 cores measured, 11 "free".
        metas = {f"j{i}": dict(job=f"j{i}", state="RUNNING", live=True, run_id="r",
                               core_range=f"{7 * i}-{7 * i + 6}", mem_gb=20) for i in range(3)}
        procs = [dict(ours=True, affinity=f"{7 * i}-{7 * i + 6}", cpu_pct=654.0, mem_pct=2.0) for i in range(3)]
        h = host(nproc=32, free=11, mem_gb=252, processes=procs, job_metas=metas)
        ok, why, slots = fleet.compute_host_slot_budget(h, max_share=0.9, slot_cores=7)
        self.assertTrue(ok, why)
        self.assertEqual(len(slots), 1)
        # The shared default still credits only the measured load.
        self.assertEqual(fleet.compute_host_unsplit_capacity(h, max_share=0.5)[0], False)

    def test_owner_credit_never_hides_foreign_load(self):
        # 48 cores, 24 used by an unrelated process. Reservations of ours that sit idle are
        # counted free by the probe; admitting again and again must stop at 0.9 x 24 = 21 cores.
        foreign = dict(ours=False, cpu_pct=2400.0, affinity="0-47", mem_pct=1.0)
        metas, procs, reserved = {}, [foreign], 0
        for i in range(4):
            h = host(free=24, processes=list(procs), job_metas=dict(metas), total_cpu_pct=2400.0)
            ok, _, slots = fleet.compute_host_slot_budget(h, max_share=0.9, slot_cores=12)
            if not ok or slots[0]["cores"] < 12:
                break
            rng = slots[0]["core_range"]
            metas[f"j{i}"] = dict(job=f"j{i}", state="RUNNING", live=True, run_id="r", core_range=rng, mem_gb=4)
            procs.append(dict(ours=True, affinity=rng, cpu_pct=0.0, mem_pct=0.5))
            reserved += 12
        self.assertLessEqual(reserved, 21)
        self.assertEqual(reserved, 12)

    def test_free_floor(self):
        self.assertEqual(fleet.free_floor(0.5), 0.25)
        self.assertEqual(fleet.free_floor(0.25), 0.25)
        self.assertAlmostEqual(fleet.free_floor(0.9), 0.1)
        busy = host(free=10)  # 10 of 48 free: under the 25% floor, above the 10% one
        self.assertFalse(fleet.compute_host_slot_budget(busy)[0])
        self.assertTrue(fleet.compute_host_slot_budget(busy, max_share=0.9, slot_cores=8)[0])
        self.assertFalse(fleet.compute_host_slot_budget(host(free=4), max_share=0.9, slot_cores=2)[0])

    def test_ci_runner_restores_the_shared_limits(self):
        # 10 of 48 cores free with a runner online: under the 25% floor of a shared host.
        self.assertFalse(fleet.compute_host_slot_budget(
            host(free=10, ci_runner_active=True), max_share=0.9, slot_cores=2)[0])
        ok, _, cap = fleet.compute_host_unsplit_capacity(host(ci_runner_active=True), max_share=0.9)
        self.assertTrue(ok)
        self.assertLessEqual(cap["mem_cap_gb"], 48)
        self.assertEqual(cap["budget_cores"], 8)

    def test_ci_runner_limit_does_not_depend_on_the_share(self):
        ok, _, slots = fleet.compute_host_slot_budget(host(ci_runner_active=True), max_share=0.9, slot_cores=4)
        self.assertTrue(ok)
        self.assertEqual(sum(s["cores"] for s in slots), 8)
        for s in slots:
            self.assertTrue(min(fleet.parse_core_list(s["core_range"], 48)) >= 24)

    def test_cli_needs_owner_approval_above_one_half(self):
        for argv, refused in ((["launch", "--max-share", "0.9"], True),
                              (["stage", "--max-share", "0.6"], True),
                              (["launch", "--max-share", "0.95", "--owner-approved-share"], True)):
            with patch.object(sys, "argv", ["fleet.py", *argv]), \
                    patch.object(fleet, "launch_safe_shards") as go, patch.object(fleet, "stage_hosts") as st:
                with self.assertRaises(SystemExit) as e:
                    fleet.main()
                self.assertIn("--max-share", str(e.exception.code))
                go.assert_not_called()
                st.assert_not_called()
        with patch.object(sys, "argv", ["fleet.py", "launch", "--max-share", "0.9", "--owner-approved-share",
                                         "--slot-cores", "8", "--jobs", "a,b"]), \
                patch.object(fleet, "launch_safe_shards", return_value=True) as go, \
                patch.object(fleet, "probe_fleet", return_value=dict(timestamp="t", hosts=[])), \
                patch.object(fleet.time, "sleep"):
            fleet.main()
        go.assert_called_once_with(["big"], max_share=0.9, rerun_finished=False, slot_cores=8, only={"a", "b"})
        for empty in ("", ",", "a,", " "):
            for action in ("stop", "launch"):
                with patch.object(sys, "argv", ["fleet.py", action, "--jobs", empty]), \
                        patch.object(fleet, "stop_our_jobs") as stop, patch.object(fleet, "launch_safe_shards") as go:
                    with self.assertRaises(SystemExit) as e:
                        fleet.main()
                    self.assertIn("--jobs", str(e.exception.code))
                    stop.assert_not_called()
                    go.assert_not_called()
        with patch.object(sys, "argv", ["fleet.py", "stop"]), patch.object(fleet, "stop_our_jobs", return_value=True) as stop:
            fleet.main()
        stop.assert_called_once_with(["big"], only=None)


class StopByName(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        home = patch.dict(os.environ, HOME=tmp.name)
        home.start()
        self.addCleanup(home.stop)
        self.base = Path(tmp.name) / fleet.REMOTE_DIR
        self.jobs = self.base / "jobs"
        self.jobs.mkdir(parents=True)

    def meta(self, jid, **kw):
        m = {**dict(job=jid, run_id="run-" + jid, state="RUNNING", pid=11, pgid=11), **kw}
        (self.jobs / f"{jid}.meta.json").write_text(json.dumps(m))
        return m

    def state(self, jid):
        return json.loads((self.jobs / f"{jid}.meta.json").read_text())["state"]

    def test_only_the_named_job_is_signalled(self):
        self.meta("light")
        self.meta("other")
        self.meta("queued", state="STARTING", unit="")
        killed = []
        with patch.object(fleet, "verify_meta_ownership", return_value=("VERIFIED_OURS", 11)):
            msgs = fleet.stop_host_jobs_local(
                self.base, killpg_fn=lambda pg, sig: killed.append(pg), stop_unit_fn=lambda u: None,
                dispatches={}, observed={"light": "run-light"}, only=["light"])
        self.assertEqual(killed, [11])
        self.assertFalse(fleet.stop_failed(msgs), msgs)
        self.assertEqual([self.state(j) for j in ("light", "other", "queued")], ["STOPPED", "RUNNING", "STARTING"])
        self.assertFalse(any("other" in m or "queued" in m for m in msgs), msgs)

    def test_host_without_the_named_job_answers_and_is_not_a_failure(self):
        self.meta("other")
        msgs = fleet.stop_host_jobs_local(self.base, dispatches={}, observed={}, only=["light"])
        self.assertEqual(msgs, ["none of the named jobs is on this host"])
        self.assertFalse(fleet.stop_failed(msgs))
        self.assertEqual(self.state("other"), "RUNNING")

    def test_named_stop_reads_no_other_record(self):
        self.meta("light", state="FINISHED_NO_HIT")
        (self.jobs / "other.meta.json").write_text("{ not json")
        msgs = fleet.stop_host_jobs_local(self.base, dispatches={}, observed={}, only=["light"])
        self.assertFalse(fleet.stop_failed(msgs), msgs)
        self.assertTrue(fleet.stop_failed(fleet.stop_host_jobs_local(self.base, dispatches={}, observed={})))

    def test_named_stop_fences_only_the_named_dispatch(self):
        msgs = fleet.stop_host_jobs_local(
            self.base, dispatches={"light": "run-light", "other": "run-other"}, observed={}, only=["light"])
        self.assertEqual(msgs, ["light: fenced dispatch run-light"])

    def test_named_job_that_changed_runs_is_left_alone(self):
        self.meta("light")
        killed = []
        with patch.object(fleet, "verify_meta_ownership", return_value=("VERIFIED_OURS", 11)):
            msgs = fleet.stop_host_jobs_local(
                self.base, killpg_fn=lambda pg, sig: killed.append(pg),
                dispatches={}, observed={"light": "an-older-run"}, only=["light"])
        self.assertEqual(killed, [])
        self.assertTrue(fleet.stop_failed(msgs))

    def launch_failed(self, rc=0, mem_avail_gb=96, **kw):
        h = host("h1", mem_gb=96, mem_avail_kib=mem_avail_gb << 20)
        h["job_metas"]["light"] = dict(job="light", run_id="r0", state="FAILED_SOLVER", live=False,
                                       claim=CLAIM, search_sig=BASE["search_sig"])
        journal = fleet._controller_paths()[1]
        if journal.exists():
            journal.unlink()  # the previous attempt was seen to fail
        sent = []
        with patch.object(fleet, "probe_fleet", return_value={"hosts": [h]}), \
                patch.object(fleet, "build_scheduled_job_specs", return_value=[dict(BASE, mem_gb_need=12)]), \
                patch.object(fleet, "run_ssh", side_effect=lambda hh, c, timeout=25: sent.append(c) or (rc, "", "")):
            fleet.launch_safe_shards(["h1"], max_share=0.9, slot_cores=8, **kw)
        return len(sent)

    def tries(self):
        p = fleet._held_path().with_name("tries.json")
        return json.loads(p.read_text()) if p.exists() else {}

    def test_search_that_keeps_failing_is_held(self):
        for _ in range(fleet.MAX_FAILED_TRIES):
            self.assertEqual(self.launch_failed(), 1)
        self.assertEqual(fleet.read_held(), [])
        self.assertEqual(self.launch_failed(), 0)
        self.assertEqual(fleet.read_held(), ["light"])
        self.assertEqual(self.launch_failed(only={"light"}), 1)  # the operator names it again
        self.assertEqual(fleet.read_held(), [])
        self.assertEqual(self.tries(), {"light": 1})

    def test_refusal_before_any_spawn_uses_no_retry(self):
        for _ in range(fleet.MAX_FAILED_TRIES + 2):
            self.assertEqual(self.launch_failed(rc=44), 1)
        self.assertEqual(self.tries(), {})
        self.assertEqual(fleet.read_held(), [])

    def test_worker_that_fails_at_once_uses_a_retry(self):
        # 46: the worker was spawned and its record already says it failed.
        for _ in range(fleet.MAX_FAILED_TRIES):
            self.assertEqual(self.launch_failed(rc=46), 1)
        self.assertEqual(self.launch_failed(rc=46), 0)
        self.assertEqual(fleet.read_held(), ["light"])

    def test_unknown_startup_keeps_its_dispatch(self):
        # 5 (reservation state unknown after the acknowledgement timeout) is not a known
        # failure: the dispatch stays recorded until it is reconciled, so no second host gets the job.
        with patch.object(fleet, "reconcile_launch_outcome", return_value="UNKNOWN"):
            self.launch_failed(rc=5)
        self.assertIn("light", json.loads(fleet._controller_paths()[1].read_text()))
        self.assertIn('"sys.exit(40 + rc if rc in (1, 3, 4, 6) else rc)', open(fleet.__file__).read())

    def test_release_resets_the_budget_even_when_the_job_must_wait(self):
        for _ in range(fleet.MAX_FAILED_TRIES + 1):
            self.launch_failed()
        self.assertEqual(fleet.read_held(), ["light"])
        # Named again while only 10G can be allocated for a 12G search: it waits, released.
        self.assertEqual(self.launch_failed(mem_avail_gb=11, only={"light"}), 0)
        self.assertEqual(fleet.read_held(), [])
        self.assertEqual(self.tries(), {})
        self.assertEqual(self.launch_failed(), 1)  # capacity is back: launched, not held again
        self.assertEqual(fleet.read_held(), [])

    def test_stop_by_name_holds_the_job_until_it_is_named_again(self):
        self.meta("light", state="FINISHED_NO_HIT")

        def local(h, cmd):
            p = subprocess.run(["bash", "-c", cmd], cwd=self.base, capture_output=True, text=True, timeout=10)
            return p.returncode, p.stdout, p.stderr

        with patch.object(fleet, "run_ssh", side_effect=local):
            self.assertTrue(fleet.stop_our_jobs(["h1"], only={"light"}))
        self.assertEqual(fleet.read_held(), ["light"])
        state = {"hosts": [host("h1")]}
        sent = []
        with patch.object(fleet, "probe_fleet", return_value=state), \
                patch.object(fleet, "build_scheduled_job_specs", return_value=[BASE, OTHER]), \
                patch.object(fleet, "run_ssh", side_effect=lambda h, c, timeout=25: sent.append(c) or (0, "", "")):
            self.assertTrue(fleet.launch_safe_shards(["h1"]))
            journal = json.loads(fleet._controller_paths()[1].read_text())
            self.assertEqual(sorted(journal), ["other"])
            self.assertEqual(fleet.read_held(), ["light"])
            state["hosts"][0]["job_metas"]["other"] = dict(
                job="other", run_id=journal["other"]["run_id"], state="RUNNING", live=True,
                claim=OTHER["claim"], search_sig=OTHER["search_sig"], cores=2, core_range="46-47", mem_gb=3)
            with self.assertRaises(SystemExit):
                fleet.launch_safe_shards(["h1"], only={"nope"})
            self.assertTrue(fleet.launch_safe_shards(["h1"], only={"light"}))
        self.assertEqual(fleet.read_held(), [])
        self.assertEqual(sorted(json.loads(fleet._controller_paths()[1].read_text())), ["light", "other"])
        self.assertEqual(len(sent), 2)


if __name__ == "__main__":
    unittest.main()

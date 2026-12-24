#!/usr/bin/env python3
"""
Frontier 11 Deep [mega] Bracket & Pure-Depth-4 Probe:
  Probes six additional 100% unconditional points at [mega] resolution
  (ds=0.0010, ngrid=176, max_ref=6, env_mode=1, 305-triple bank, U1+U2+U3):
    - Pure Depth-4 milestones: (2, 51) [7/170] and (1, 26) [21/520]
    - Deeper sub-2/53 bracket: (7, 186) [49/1240], (5, 133) [3/76],
      (3, 80) [63/1600], and (1, 27) [7/180]
  Runs independent exact Python fractions.Fraction (10^10 outward-expanded)
  dual+primal audits on every positive run, plus an automatic env_mode=11
  (GM26_q on T3/T4/T5) tie-breaker if the closest-to-zero negative sub-2/53
  point lands in [-0.0030, 0.0].

Author: Amir Hossein Vahedi (Independent Researcher)
ORCID:  0009-0006-4036-7052

Does NOT modify any earlier frontier or paper scripts/JSONs.
Dependencies: Python 3 stdlib + g++ (-O3 -std=c++17) only. ZERO Monte Carlo.
"""

import concurrent.futures
import json
import subprocess
import sys
import tempfile
import time
from fractions import Fraction
from pathlib import Path

sys.dont_write_bytecode = True

BASE = Path(__file__).resolve().parent
TABLES = BASE / "tables"
TABLES.mkdir(parents=True, exist_ok=True)

F10_DIR = BASE.parent / "frontier10_unconditional_sub_1_20"
F9_DIR = BASE.parent / "frontier9_goldbach_hww4_depth5"
F8_DIR = BASE.parent / "frontier8_goldbach_trilinear_buchstab"
F7_DIR = BASE.parent / "frontier7_beyond_fixed_q_typeII"
for d in (BASE, F10_DIR, F9_DIR, F8_DIR, F7_DIR):
    if str(d) not in sys.path:
        sys.path.insert(0, str(d))

import verify_frontier10 as vf10
import explore_frontier11 as ef11
import certify_frontier11 as cf11
import certify_frontier11_mega as cf11m


DEEP_MEGA_POINTS = [
    (2, 51),   # H(21/40) = 7/170   (~0.041176) — pure-D4 record check
    (1, 26),   # H(21/40) = 21/520  (~0.040385) — pure-D4 borderline & [mega] anchor
    (7, 186),  # H(21/40) = 49/1240 (~0.039516) — intermediate sub-2/53 step
    (5, 133),  # H(21/40) = 3/76    (~0.039474) — predicted [mega] crossover
    (3, 80),   # H(21/40) = 63/1600 (=0.039375) — deeper sub-0.0394 probe
    (1, 27),   # H(21/40) = 7/180   (~0.038889) — unit-numerator negative bracket
]


def main():
    t0 = time.time()
    print("=== FRONTIER 11 DEEP [mega] BRACKET & PURE-D4 PROBE ===", flush=True)

    bank_305, bank_stats = cf11m.load_bank_305()
    print(f"  Loaded 305-triple bank: {bank_stats}", flush=True)

    env_chk = cf11.check_mode11_envelope_soundness()
    assert env_chk["all_passed"] is True, f"mode11 envelope soundness failed: {env_chk}"
    print(f"  [PASS] mode==11 exact Fraction envelope soundness: {env_chk}", flush=True)

    trap = ef11.find_state1_trap_witness()
    print(
        f"  [PASS] Exact Python Fraction State-1 trap witness: phi={trap['phi']} "
        f"Ls={trap['Ls_float']} naive_2st={trap['naive_2state_worst_float']:+.5f} "
        f"full_3st={trap['full_3state_worst_float']:+.5f} state={trap['failing_state1']}",
        flush=True,
    )

    out_p = TABLES / "frontier11_deep_mega.json"
    summary = {
        "output_relpath": "tables/frontier11_deep_mega.json",
        "bank_stats": bank_stats,
        "mode11_envelope_soundness": env_chk,
        "gm26_state1_trap_witness": trap,
        "checks": None,
        "oracle_nodoublecount_check": None,
        "bank_rank": None,
        "deep_mega_points": [f"{pn}/{pd}" for pn, pd in DEEP_MEGA_POINTS],
        "deep_mega_results": [],
        "mode11_tiebreaker": None,
        "exact_fraction_audits": {},
        "total_boxes_audited": 0,
        "headline_deep_unconditional": None,
        "headline_deep_unconditional_d4": None,
    }

    def save_ckpt():
        summary["total_runtime_s"] = round(time.time() - t0, 2)
        out_p.write_text(json.dumps(summary, indent=2) + "\n")

    with tempfile.TemporaryDirectory() as td:
        td_p = Path(td)
        cpp_p = td_p / "f11_deep_mega.cpp"
        bin_p = td_p / "f11_deep_mega"
        bank_raw_txt = td_p / "bank305.txt"
        bank_ranked_txt = td_p / "bank305_ranked.txt"
        ef11.write_bank_txt(bank_305, bank_raw_txt)

        cpp_p.write_text(cf11m.build_f11_mega_cpp_source(bank_305))
        subprocess.run(["g++", "-O3", "-std=c++17", "-o", str(bin_p), str(cpp_p)], check=True)
        print("  Compiled f11_deep_mega C++17 kernel cleanly.", flush=True)

        # Mandatory preflight sanity & all-true no-double-counting oracle
        checks = vf10.run_omega_and_sanity(bin_p)
        trap_phi = Fraction(trap["phi"])
        trap_Ls = [str(float(Fraction(x))) for x in trap["Ls"]]
        trap_ms = [str(x) for row in trap["mons"] for x in row]
        sc_gm = subprocess.check_output(
            [str(bin_p), "gm26_sanity", str(float(trap_phi))] + trap_Ls + trap_ms,
            text=True,
        ).strip()
        ok2, ok3, _, _ = sc_gm.split()
        assert int(ok2) == 1 and int(ok3) == 0, f"C++ gm26_sanity FAILED: {sc_gm}"
        checks["sanity_checks"]["gm26_state1_trap_rejected"] = True

        orc_out = subprocess.check_output([str(bin_p), "oracle_nodoublecount_check"], text=True).strip()
        orc = json.loads(orc_out)
        assert orc["all_passed"] is True, f"oracle_nodoublecount_check FAILED: {orc}"
        checks["sanity_checks"]["oracle_nodoublecount_passed"] = True
        summary["checks"] = checks
        summary["oracle_nodoublecount_check"] = orc
        print(
            f"  [PASS] All sanity + all-true oracle checks PASSED "
            f"(u2_rev5={orc['u2_check']['u2_rev5']:.6f} <= {orc['u2_check']['l4_exact_min']:.6f})",
            flush=True,
        )

        rk_out = subprocess.check_output(
            [str(bin_p), "gm26_rank_bank", "1", "1", "26", "0.006", str(bank_raw_txt), str(bank_ranked_txt)],
            text=True,
        ).strip()
        rk = json.loads(rk_out)
        summary["bank_rank"] = rk
        print(f"  Ranked 305-triple bank: {rk}", flush=True)
        save_ckpt()

        def run_cert_m(label, env_mode, pn, pd, ds, ngrid, max_ref, dump_name):
            dp = td_p / dump_name
            cmd = [
                str(bin_p), "gm26_cert_m", str(env_mode), "1", str(bank_ranked_txt),
                str(pn), str(pd), str(ds), str(ngrid), str(max_ref), str(dp),
            ]
            tc = time.time()
            out = subprocess.check_output(cmd, text=True).strip()
            j = json.loads(out)
            j["label"] = label
            j["env_mode"] = env_mode
            j["gm_mode"] = 1
            j["phi"] = f"{pn}/{pd}"
            j["phi_float"] = pn / pd
            j["grid"] = {"ds": ds, "ngrid": ngrid, "max_ref": max_ref}
            j["runtime_s"] = round(time.time() - tc, 2)
            j["H_exp_21_40"] = cf11.goldbach_21_40(pn, pd)
            j["H_exp_13_25"] = cf11.goldbach_13_25(pn, pd)
            print(
                f"  {label:28s} ({j['runtime_s']:6.1f}s) | d4={j['c_det_d4']:+.4f} 4p={j['c_det_4p']:+.4f} "
                f"| forb={j['d4_forbidden_loss']:.4f} 4p_sav={j['loss_4p_saved']:.4f} (tree={j['loss_rev3_only']:.4f}) "
                f"hard_t3={j['hard_t3_area_pct']:5.2f}% mm={j['n_mm_cert']:5d} "
                f"| H(21/40)={j['H_exp_21_40']['frac']} ({j['H_exp_21_40']['float']:.6f})",
                flush=True,
            )
            return j, dp

        print(
            f"\n--- DEEP [mega] PARALLEL SWEEP (6 workers, ds=0.0010, ngrid=176, max_ref=6): {DEEP_MEGA_POINTS} ---",
            flush=True,
        )
        jobs = [
            (f"mega @ {pn}/{pd}", 1, pn, pd, 0.0010, 176, 6, f"dmg_{pn}_{pd}.txt")
            for pn, pd in DEEP_MEGA_POINTS
        ]
        res_map = {}
        with concurrent.futures.ThreadPoolExecutor(max_workers=6) as ex:
            fmap = {ex.submit(run_cert_m, *args): i for i, args in enumerate(jobs)}
            for fut in concurrent.futures.as_completed(fmap):
                i = fmap[fut]
                res_map[i] = fut.result()

        rows, dumps = [], {}
        for i, (pn, pd) in enumerate(DEEP_MEGA_POINTS):
            j, dp = res_map[i]
            rows.append(j)
            dumps[f"MEGA_{pn}/{pd}"] = (dp, Fraction(pn, pd))
        rows.sort(key=lambda r: -r["phi_float"])
        summary["deep_mega_results"] = rows
        save_ckpt()

        print("\n--- EXACT PYTHON FRACTION DUAL+PRIMAL AUDITS (ALL POSITIVE RUNS) ---", flush=True)
        for r in rows:
            if r["c_det_4p"] > 0:
                key = f"MEGA_{r['phi']}"
                dp, phi_f = dumps[key]
                au = cf11.reaudit_f11_m11_dump(dp, phi_f, env_mode=1)
                summary["exact_fraction_audits"][key] = au
                summary["total_boxes_audited"] += au["total_boxes_audited"]
                mm = au["tightest_mm_t3_gm26_exact_audit"]
                print(
                    f"  AUDIT {key:16s} | boxes={au['total_boxes_audited']:3d} {au['counts']} "
                    f"| 3D-LP={len(au['t3_pure_direct_3d_lp_checks'])} PASS "
                    f"| MM-GM26 worst={mm['slack_float']:+.3e} st={mm['worst_state']} "
                    f"vk={mm['worst_vk_float']:+.3f} pd={mm['primal_dual_exact_match']}"
                    if mm else f"  AUDIT {key:16s} | boxes={au['total_boxes_audited']:3d} PASS",
                    flush=True,
                )
        save_ckpt()

        # Automatic env_mode=11 tie-breaker on the largest-phi negative sub-2/53 point if in [-0.0030, 0.0]
        phi_2_53 = 2.0 / 53.0
        sub_neg = [r for r in rows if r["phi_float"] < phi_2_53 - 1e-12 and r["c_det_4p"] <= 0.0]
        if sub_neg:
            closest_neg = max(sub_neg, key=lambda r: r["phi_float"])
            if -0.0030 <= closest_neg["c_det_4p"] <= 0.0:
                fr = Fraction(closest_neg["phi"])
                print(
                    f"\n--- TIE-BREAKER: env_mode=11 on closest-to-zero negative {closest_neg['phi']} "
                    f"(4p={closest_neg['c_det_4p']:+.4f}) ---",
                    flush=True,
                )
                j11, dp11 = run_cert_m(
                    f"mega m11 @ {closest_neg['phi']}", 11, fr.numerator, fr.denominator,
                    0.0010, 176, 6, f"dmg11_{fr.numerator}_{fr.denominator}.txt",
                )
                summary["mode11_tiebreaker"] = j11
                save_ckpt()
                if j11["c_det_4p"] > 0:
                    key = f"MEGA_M11_{closest_neg['phi']}"
                    au = cf11.reaudit_f11_m11_dump(dp11, fr, env_mode=11)
                    summary["exact_fraction_audits"][key] = au
                    summary["total_boxes_audited"] += au["total_boxes_audited"]
                    mm = au["tightest_mm_t3_gm26_exact_audit"]
                    print(
                        f"  AUDIT {key:16s} | boxes={au['total_boxes_audited']:3d} PASS (env_mode=11) "
                        f"| MM-GM26 worst={mm['slack_float']:+.3e} pd={mm['primal_dual_exact_match']}"
                        if mm else f"  AUDIT {key:16s} | boxes={au['total_boxes_audited']:3d} PASS (env_mode=11)",
                        flush=True,
                    )
                    save_ckpt()

        all_rows = rows + ([summary["mode11_tiebreaker"]] if summary["mode11_tiebreaker"] else [])
        pos_rows = [r for r in all_rows if r["c_det_4p"] > 0]
        best_pos = min(pos_rows, key=lambda r: r["phi_float"], default=None)
        d4_pos = [r for r in all_rows if r["c_det_d4"] > 0]
        best_d4 = min(d4_pos, key=lambda r: r["phi_float"], default=None)

        summary["headline_deep_unconditional"] = {
            "phi": best_pos["phi"],
            "env_mode": best_pos["env_mode"],
            "grid": best_pos["grid"],
            "c_det_d4": best_pos["c_det_d4"],
            "c_det_4p": best_pos["c_det_4p"],
            "H_exp_21_40": best_pos["H_exp_21_40"],
            "H_exp_13_25": best_pos["H_exp_13_25"],
        } if best_pos else None
        summary["headline_deep_unconditional_d4"] = {
            "phi": best_d4["phi"],
            "env_mode": best_d4["env_mode"],
            "grid": best_d4["grid"],
            "c_det_d4": best_d4["c_det_d4"],
            "c_det_4p": best_d4["c_det_4p"],
            "H_exp_21_40": best_d4["H_exp_21_40"],
            "H_exp_13_25": best_d4["H_exp_13_25"],
        } if best_d4 else None
        save_ckpt()

        print(f"\n=== DONE in {summary['total_runtime_s']}s | audited={summary['total_boxes_audited']} boxes ===", flush=True)
        if best_pos:
            print(
                f"  DEEP HEADLINE (4p): phi={best_pos['phi']} (mode={best_pos['env_mode']}) "
                f"d4={best_pos['c_det_d4']:+.4f} 4p={best_pos['c_det_4p']:+.4f} "
                f"-> H > X^{best_pos['H_exp_21_40']['frac']} ({best_pos['H_exp_21_40']['float']:.6f})",
                flush=True,
            )
        if best_d4:
            print(
                f"  DEEP HEADLINE (D4): phi={best_d4['phi']} (mode={best_d4['env_mode']}) "
                f"d4={best_d4['c_det_d4']:+.4f} -> H > X^{best_d4['H_exp_21_40']['frac']} ({best_d4['H_exp_21_40']['float']:.6f})",
                flush=True,
            )
        print("  Saved: tables/frontier11_deep_mega.json", flush=True)


if __name__ == "__main__":
    main()

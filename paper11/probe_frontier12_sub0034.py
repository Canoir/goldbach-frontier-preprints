#!/usr/bin/env python3
"""
Frontier 12 Targeted Sub-0.034000 Probe (phi = 17/525 -> H = 17/500 = 0.034000 exact):
  Compiles the identical 16-thread OpenMP C++17 kernel from certify_frontier12_deep.py
  with the verified 305-triple MM-T3-GM26 bank and 67-tuple (399 S_3-expanded)
  MM-T4-GM26 deep bank, runs the mandatory all-true no-double-counting oracle,
  certifies [mega] (ds=0.0010, N=176, ref=6) at phi = 17/525 (exact H(21/40) = 17/500
  = 0.034000), and runs an independent exact Python Fraction outward-expanded (10^10)
  81-state dual == 5D primal audit if positive.

Author: Amir Hossein Vahedi (Independent Researcher)
ORCID:  0009-0006-4036-7052

Does NOT modify any earlier frontier, paper, or baseline table files.
Dependencies: Python 3 stdlib + g++ (-O3 -fopenmp -std=c++17) only. ZERO Monte Carlo.
"""

import json
import os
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

F11_DIR = BASE.parent / "frontier11_gm2026_sub_004"
F10_DIR = BASE.parent / "frontier10_unconditional_sub_1_20"
F9_DIR = BASE.parent / "frontier9_goldbach_hww4_depth5"
F8_DIR = BASE.parent / "frontier8_goldbach_trilinear_buchstab"
F7_DIR = BASE.parent / "frontier7_beyond_fixed_q_typeII"
for d in (BASE, F11_DIR, F10_DIR, F9_DIR, F8_DIR, F7_DIR):
    if str(d) not in sys.path:
        sys.path.insert(0, str(d))

import explore_frontier11 as ef11
import certify_frontier11 as cf11
import certify_frontier11_mega as cf11m
import explore_frontier12 as ef12
import certify_frontier12_deep as cf12d


def main():
    t0 = time.time()
    n_threads = os.cpu_count() or 16
    fphi = Fraction(17, 525)
    print(f"=== FRONTIER 12 TARGETED PROBE: mega @ {fphi} ({n_threads}T OpenMP) ===", flush=True)

    bank_305, bank_stats = cf11m.load_bank_305()
    deep_bank_json = TABLES / "mined_mm4_gm26_deep_bank.json"
    deep_data = json.loads(deep_bank_json.read_text())
    deep_tuples = deep_data["tuples"]
    assert len(deep_tuples) == 67, f"Expected 67 deep tuples, got {len(deep_tuples)}"

    out_p = TABLES / "frontier12_sub0034_probe.json"
    summary = {
        "output_relpath": "tables/frontier12_sub0034_probe.json",
        "bank_relpath": "tables/mined_mm4_gm26_deep_bank.json",
        "omp_threads": n_threads,
        "bank_305_stats": bank_stats,
        "mm4_deep_tuples": len(deep_tuples),
        "oracle_check": None,
        "mega_probe": None,
        "exact_fraction_audit": None,
        "total_runtime_s": 0.0,
    }

    with tempfile.TemporaryDirectory() as td:
        td_p = Path(td)
        cpp_p = td_p / "f12_deep.cpp"
        bin_p = td_p / "f12_deep"
        bank_raw = td_p / "bank305.txt"
        bank_rk = td_p / "bank305_rk.txt"
        deep_bank_txt = td_p / "mm4_deep_bank.txt"
        dump_p = td_p / "mega_17_525.txt"

        ef11.write_bank_txt(bank_305, bank_raw)
        with deep_bank_txt.open("w") as fp:
            for t4 in deep_tuples:
                flat = [x for row in t4 for x in row]
                fp.write(" ".join(str(x) for x in flat) + "\n")

        cpp_p.write_text(cf12d.build_f12_deep_cpp_source(bank_305))
        subprocess.run(
            ["g++", "-O3", "-fopenmp", "-std=c++17", "-o", str(bin_p), str(cpp_p)],
            check=True,
        )
        print("  Compiled f12_deep C++17+OpenMP kernel cleanly.", flush=True)

        orc = json.loads(subprocess.check_output([str(bin_p), "oracle_nodoublecount_check"], text=True).strip())
        assert orc["all_passed"] is True, f"Oracle failed: {orc}"
        summary["oracle_check"] = {"all_passed": True}
        print("  Oracle check: ALL PASSED.", flush=True)

        subprocess.check_output(
            [str(bin_p), "gm26_rank_bank", "1", "1", "26", "0.006", str(bank_raw), str(bank_rk)],
            text=True,
        )

        env = os.environ.copy()
        env["OMP_NUM_THREADS"] = str(n_threads)
        cmd = [
            str(bin_p), "f12_cert", "1", str(bank_rk), str(deep_bank_txt),
            str(fphi.numerator), str(fphi.denominator),
            "0.0010", "176", "6", str(dump_p),
        ]
        tc = time.time()
        proc = subprocess.run(cmd, capture_output=True, text=True, check=True, env=env)
        j = json.loads(proc.stdout.strip())
        mm4_hits = 0
        mm4_exp = 0
        for ln in proc.stderr.splitlines():
            if ln.startswith("F12_MM4_HITS="):
                for tok in ln.split():
                    if tok.startswith("F12_MM4_HITS="):
                        mm4_hits = int(tok.split("=")[1])
                    elif tok.startswith("F12_MM4_EXP="):
                        mm4_exp = int(tok.split("=")[1])
        j["label"] = f"mega @ {fphi}"
        j["phi"] = str(fphi)
        j["phi_float"] = float(fphi)
        j["threads"] = n_threads
        j["mm4_hits"] = mm4_hits
        j["mm4_expanded_entries"] = mm4_exp
        j["grid"] = {"ds": 0.001, "ngrid": 176, "max_ref": 6}
        j["runtime_s"] = round(time.time() - tc, 2)
        j["H_exp_21_40"] = cf11.goldbach_21_40(fphi.numerator, fphi.denominator)
        summary["mega_probe"] = j

        print(
            f"  {j['label']:28s} ({j['runtime_s']:6.1f}s, {j['threads']:2d}T) | "
            f"d4={j['c_det_d4']:+.5f} 4p={j['c_det_4p']:+.5f} | "
            f"forb={j['d4_forbidden_loss']:.4f} mm4={mm4_hits:7d} | "
            f"H(21/40)={j['H_exp_21_40']['frac']} ({j['H_exp_21_40']['float']:.6f})",
            flush=True,
        )

        if j["c_det_4p"] > 0 or j["c_det_d4"] > 0:
            au = ef12.reaudit_f12_dump(dump_p, fphi, env_mode=1)
            assert au["all_passed"] is True, f"Audit failed: {au}"
            assert au["tightest_mm_t4_gm26_exact_audit"]["primal_dual_exact_match"] is True
            summary["exact_fraction_audit"] = au
            print(
                f"  AUDIT MEGA_{fphi} | total={au['total_boxes_audited']} "
                f"mm4={au['counts']['MM_T4_GM26']} PASS! "
                f"tightest_mm4={au['tightest_mm_t4_gm26_exact_audit']['slack_frac']}",
                flush=True,
            )

    summary["total_runtime_s"] = round(time.time() - t0, 2)
    out_p.write_text(json.dumps(summary, indent=2) + "\n")
    print(f"=== DONE in {summary['total_runtime_s']}s | Saved: tables/frontier12_sub0034_probe.json ===", flush=True)


if __name__ == "__main__":
    main()

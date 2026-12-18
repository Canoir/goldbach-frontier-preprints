#!/usr/bin/env python3
"""
Independent Verification Script for Paper 2:
  "Variational Linear-Sieve Weights for Chen's (1 + alpha) Problem Under
   Elliott-Halberstam, Ford-Maynard Polytope Thresholds for Binary Goldbach,
   and Non-Archimedean Obstructions to theta = 5/8"

Reads the JSON outputs produced by ford_maynard_polytope.py and
chen_variational_sieve.py, cross-checks all exact rational identities,
certified L > 0 witnesses, deterministic outer-interval lower bounds, and
numerical thresholds reported in the manuscript, and writes
tables/paper2_summary.json.
"""

import json
import math
from fractions import Fraction
from pathlib import Path

BASE = Path(__file__).resolve().parent
TABLES = BASE / "tables"


def main():
    fm = json.loads((TABLES / "ford_maynard_polytope.json").read_text())
    ch = json.loads((TABLES / "chen_variational_sieve.json").read_text())

    # 1. Ford-Maynard benchmarks and Table 2 (asymptotic polytope landmarks)
    assert abs(fm["benchmarks"]["FM_Thm2_6"] - 0.9214824) < 1e-6
    assert abs(fm["benchmarks"]["FM_Thm2_7a"] - 0.3621718) < 1e-6

    t11 = {r["gamma"]: r for r in fm["table_1_1"]}
    assert len(t11) == 10
    assert t11["1/2"]["nu"] == "1/6"
    assert t11["153/256"]["nu"] == "53/384"
    assert t11["153/256"]["theta"] == "25/128"
    assert t11["153/256"]["phi"] == "1/3"
    assert t11["153/256"]["strict_interior_h_unboosted"] == []
    assert t11["66/107"]["nu"] == "2/15"
    assert 2 in t11["66/107"]["strict_interior_h_unboosted"]
    assert t11["5/8"]["nu"] == "2/15"
    assert 2 in t11["5/8"]["strict_interior_h_unboosted"]
    assert t11["2/3"]["nu"] == "2/15"
    assert 2 in t11["2/3"]["strict_interior_h_unboosted"]
    assert t11["3/4"]["nu"] == "1/10"
    assert t11["9/10"]["nu"] == "1/22"

    # 2. Ford-Maynard anchored-at-1/2 existence table + 100% deterministic certification
    t12 = fm["table_1_2"]
    assert len(t12) == 8
    r0440 = [r for r in t12 if abs(r["theta"] - 0.440) < 1e-9][0]
    r0400 = [r for r in t12 if abs(r["theta"] - 0.400) < 1e-9][0]
    r0375 = [r for r in t12 if abs(r["theta"] - 0.375) < 1e-9][0]
    assert abs(r0375["C_minus_lb"] - 0.928819) < 1e-5
    assert abs(r0400["C_minus_lb"] - 0.813988) < 1e-5
    assert 0.0176 < r0440["C_minus_lb"] < 0.0179
    det_0440 = r0440["deterministic_certification"]
    assert det_0440 is not None and det_0440["C_minus_det_lb"] > 0.00348, (
        f"Deterministic certification at theta=0.440 below 0.00348: {det_0440}"
    )

    # 3. Halberstam-Richert Chen (1+2) sanity check
    hr = ch["halberstam_richert_check"]
    assert abs(hr["T1"] - 5.60472) < 2e-4
    assert abs(hr["T2"] - 4.27797) < 2e-4
    assert abs(hr["I3a"] - 0.49100) < 2e-4
    assert abs(hr["two_L"] - 0.68952) < 2e-4

    # 4. Theorem 3.1: Switching-free linear-EH Proposition (1 + 1.2676) / (1 + 1.2675)
    t31 = ch["theorem_3_1_linear_eh"]
    assert abs(t31["alpha_root_eps_1e4"] - 1.26751) < 2e-4
    assert abs(t31["alpha_root_lim"] - 1.26745) < 2e-4
    assert abs(t31["certified_u"] - 0.2111) < 1e-12
    assert t31["certified_L"] > 0.00030

    # 5. All 15 certified L > 0 witnesses in Table 1
    wits = ch["table_1_certified_witnesses"]
    assert len(wits) == 15
    for w in wits:
        assert w["L_cert"] > 0.0, f"Witness failed L > 0: {w}"
    by_label = {w["label"]: w for w in wits}
    assert abs(by_label["BV (1/2) Mode A/B"]["alpha_root_at_by"] - 1.9082) < 0.002
    assert abs(by_label["EH (1-1e-4) Mode B"]["alpha_root_at_by"] - 1.2270) < 0.001
    assert by_label["EH (1-1e-4) Mode B"]["L_cert"] > 0.0005

    # 6. Pure-switching Table 1 row at beta = 0.25
    ps = {r["landmark"]: r for r in ch["table_1_pure_switching"]}
    assert abs(ps["153/256"]["alpha_min"] - 1.8332) < 5e-4
    assert abs(ps["5/8"]["alpha_min"] - 1.7724) < 5e-4
    assert abs(ps["EH (1-1e-4)"]["alpha_min"] - 1.3863) < 5e-4

    # 7. 4D even-order overshoot on a_n^+
    ov = ch["parity_overshoot_4d"]
    assert abs(ov["quad"]["alpha_root"] - 1.2771) < 5e-4
    assert abs(ov["deg3"]["alpha_root"] - 1.2854) < 5e-4
    assert t31["alpha_root_lim"] < ov["quad"]["alpha_root"] < ov["deg3"]["alpha_root"]

    # 8. Exact non-Archimedean Pascadi obstruction (Theorems 4.1-4.2)
    pa = ch["pascadi_obstruction"]
    assert Fraction(pa["theta_KS"]) == Fraction(7, 32)
    assert Fraction(pa["arch_22"]) == Fraction(66, 107)
    assert Fraction(pa["nonarch_22"]) == Fraction(153, 256)
    assert Fraction(pa["diff_22"]) == Fraction(525, 27392)
    assert Fraction(pa["alpha_0"]) == Fraction(32, 107)
    assert Fraction(pa["t_thresh_23"]) == Fraction(25, 224)
    assert Fraction(pa["mu_1"]) == Fraction(25, 128)
    assert abs(pa["thm22_pct_reduction"] - 5.55) < 0.01

    summary = {
        "status": "ALL_CHECKS_PASSED",
        "ford_maynard_benchmarks": fm["benchmarks"],
        "ford_maynard_0440_refined": r0440["C_minus_lb"],
        "ford_maynard_0440_deterministic_lb": det_0440["C_minus_det_lb"],
        "halberstam_richert_2L": hr["two_L"],
        "linear_eh_switching_free_alpha_min_eps": t31["alpha_root_eps_1e4"],
        "linear_eh_switching_free_alpha_min_lim": t31["alpha_root_lim"],
        "linear_eh_matched_switching_alpha_min": by_label["EH (1-1e-4) Mode B"]["alpha_root_at_by"],
        "certified_witness_count": len(wits),
        "pascadi_exact_identities": pa,
    }
    (TABLES / "paper2_summary.json").write_text(json.dumps(summary, indent=2) + "\n")
    print("[PASS] verify_paper2.py: all Paper 2 assertions verified cleanly.")
    print(f"       Det LB at theta=0.440: C^- >= {det_0440['C_minus_det_lb']:+.6f} (refined: {r0440['C_minus_lb']:+.5f})")
    print(f"       Pure linear-EH Prop (1+alpha): {t31['alpha_root_lim']:.5f} (cert L={t31['certified_L']:+.6f})")
    print(f"       Matched EH switching:          {by_label['EH (1-1e-4) Mode B']['alpha_root_at_by']:.5f}")
    print(f"       Summary written to {TABLES / 'paper2_summary.json'}")


if __name__ == "__main__":
    main()

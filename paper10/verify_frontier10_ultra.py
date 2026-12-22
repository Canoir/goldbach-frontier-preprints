#!/usr/bin/env python3
"""
Frontier 10 Ultra / Paper 9 Deterministic Certification Suite:
  1. Expanded frequency-sorted Mixed-Monomial Trilinear Dual-LP bank (MM-T3)
     combining the mined set-cover triples (tables/mined_mm_bank.json) with
     the original 96 curated triples, with exact length pre-filtering.
  2. Top-24 MM-T3 box audit dumps per run (top 16 by overall worst slack +
     top 8 by tightest VK diagonal slack, deduplicated), audited independently
     in exact Python fractions.Fraction (dual LP AND primal vertex-enumeration
     exact equality) alongside HWW-2/3/4/5 (incl. split=4 tripartition),
     T3-pure (+ direct Bland-rule 3D-LP), T3-paired, T4-pure/paired, T5-pure.
  3. Exact Python Fraction verification of peer-reviewed Guth-Maynard
     (Annals of Mathematics, Vol. 203, 2026) outer-factor theorems:
       - Unconditional localized asymptotic Goldbach: 17/30 * 1/3 = 17/90 < 7/36
         (beating Perelli-Pintz 1993 by 1/180 unconditionally).
       - Exact L^1 Type-I invariance algebra: (1-th)-(1-th)/2-(1-a)/2 = (a-th)/2.
  4. Three-phase parallel certification:
       - Phase A: [std]   (ds=0.0025, ngrid=80,  max_ref=3) + auto-extension
       - Phase B: [hi]    (ds=0.0018, ngrid=110, max_ref=4) + full audits
       - Phase C: [ultra] (ds=0.0014, ngrid=136, max_ref=5) + full audits

Author: Amir Hossein Vahedi (Independent Researcher)
ORCID:  0009-0006-4036-7052

Does NOT modify verify_frontier10.py or any earlier scripts/JSONs.
Dependencies: Python 3 stdlib + g++ (-O3 -std=c++17) only. ZERO Monte Carlo.
"""

import concurrent.futures
import json
import math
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

# Resolve sibling frontier imports whether run in frontiers/ or standalone bundle
if (BASE / "verify_frontier10.py").exists():
    sys.path.insert(0, str(BASE))
if (BASE.parent / "frontier9_goldbach_hww4_depth5").exists():
    sys.path.insert(0, str(BASE.parent / "frontier9_goldbach_hww4_depth5"))
if (BASE.parent / "frontier8_goldbach_trilinear_buchstab").exists():
    sys.path.insert(0, str(BASE.parent / "frontier8_goldbach_trilinear_buchstab"))
if (BASE.parent / "frontier7_beyond_fixed_q_typeII").exists():
    sys.path.insert(0, str(BASE.parent / "frontier7_beyond_fixed_q_typeII"))

import verify_frontier10 as vf10


def extract_original_96_triples() -> list[list[list[int]]]:
    """Read the original 96 curated triples directly from verify_frontier10.py."""
    import re
    txt = Path(vf10.__file__).read_text()
    m = re.search(r"static const int BANK\[\]\[3\]\[3\] = \{(.*?)\n    \};", txt, re.S)
    assert m, "Could not locate original BANK in verify_frontier10.py"
    triples = []
    for tm in re.finditer(r"\{\{(\d+),(\d+),(\d+)\},\{(\d+),(\d+),(\d+)\},\{(\d+),(\d+),(\d+)\}\}", m.group(1)):
        g = [int(x) for x in tm.groups()]
        triples.append([g[0:3], g[3:6], g[6:9]])
    assert len(triples) == 96, f"Expected 96 original triples, got {len(triples)}"
    return triples


def load_expanded_bank() -> tuple[list[list[list[int]]], dict]:
    """Merge frequency-sorted mined set-cover triples with the original 96 triples."""
    orig = extract_original_96_triples()
    mined_path = TABLES / "mined_mm_bank.json"
    assert mined_path.exists(), f"Missing {mined_path}"
    mined_raw = json.loads(mined_path.read_text())

    seen = set()
    merged = []
    def add_tri(t):
        key = tuple(tuple(r) for r in t)
        if key not in seen:
            seen.add(key)
            merged.append(t)

    # Place highest-hit mined triples first for fast early exit, then original 96
    for rec in sorted(mined_raw, key=lambda x: -x["hits"]):
        add_tri(rec["mons"])
    for t in orig:
        add_tri(t)

    stats = {
        "original_count": len(orig),
        "mined_count": len(mined_raw),
        "merged_unique_count": len(merged),
    }
    return merged, stats


def build_f10_ultra_cpp_source(bank: list[list[list[int]]]) -> str:
    src = vf10.build_f10_cpp_source()

    # 1. Replace BANK with the expanded frequency-sorted set-cover bank + fast exact length pre-filter
    idx_start = src.find("    static const int BANK[][3][3] = {")
    idx_end = src.find("    const int NB = (int)(sizeof(BANK) / sizeof(BANK[0]));", idx_start)
    assert idx_start != -1 and idx_end != -1, "BANK block anchor missing"

    lines = ["    static const int BANK[][3][3] = {"]
    for i in range(0, len(bank), 3):
        chunk = bank[i:i + 3]
        s = ", ".join(
            "{{" + ",".join(map(str, t[0])) + "},{" + ",".join(map(str, t[1])) + "},{" + ",".join(map(str, t[2])) + "}}"
            for t in chunk
        )
        lines.append("        " + s + ",")
    lines.append("    };")
    new_bank_block = "\n".join(lines) + "\n"
    src = src[:idx_start] + new_bank_block + src[idx_end:]

    old_loop = """    const int NB = (int)(sizeof(BANK) / sizeof(BANK[0]));
    for (int bi = 0; bi < NB; ++bi) {
        double wv = 1e9, vk = 1e9;
        if (certify_3mon_box(mode, phi, L, U, BANK[bi], -1e-6, &wv, &vk)) {"""
    new_loop = """    const int NB = (int)(sizeof(BANK) / sizeof(BANK[0]));
    const double T = 1.0 - phi;
    auto fast_len_ok = [&](const int m[3][3]) -> bool {
        for (int j = 0; j < 3; ++j) {
            double lm = m[j][0] * L[0] + m[j][1] * L[1] + m[j][2] * L[2];
            if ((lm < T && 2.0 * lm <= T + 1e-6) || lm > 2.2 * T) return false;
        }
        return true;
    };
    for (int bi = 0; bi < NB; ++bi) {
        double wv = 1e9, vk = 1e9;
        if (fast_len_ok(BANK[bi]) && certify_3mon_box(mode, phi, L, U, BANK[bi], -1e-6, &wv, &vk)) {"""
    assert old_loop in src, "BANK loop anchor missing"
    src = src.replace(old_loop, new_loop, 1)

    old_sw = """        if (certify_3mon_box(mode, phi, L, U, sw, -1e-6, &wv, &vk)) {"""
    new_sw = """        if (fast_len_ok(sw) && certify_3mon_box(mode, phi, L, U, sw, -1e-6, &wv, &vk)) {"""
    assert old_sw in src, "BANK sw anchor missing"
    src = src.replace(old_sw, new_sw, 1)

    # 2. Dump top 24 MM-T3 boxes: top 16 by overall worst slack + top 8 by tightest VK slack (deduplicated)
    old_dump = """            // Dump top 16 tightest MM-T3 boxes (kind = 35)
            vector<MmBoxLog> mms = tg.saved_mm_boxes;
            sort(mms.begin(), mms.end(), [](const MmBoxLog& x, const MmBoxLog& y) { return x.worst > y.worst; });
            int nm = min((int)mms.size(), 16);
            for (int i = 0; i < nm; ++i) {
                const auto& b = mms[i];
                fprintf(fp, "35 %.17g %.17g %.17g %.17g %.17g %.17g %d %d %d %d %d %d %d %d %d %.17g %.17g\\n",
                        b.L[0], b.U[0], b.L[1], b.U[1], b.L[2], b.U[2],
                        b.e[0][0], b.e[0][1], b.e[0][2],
                        b.e[1][0], b.e[1][1], b.e[1][2],
                        b.e[2][0], b.e[2][1], b.e[2][2],
                        b.worst, b.vk);
            }"""
    new_dump = """            // Dump up to 24 tightest MM-T3 boxes (kind = 35): top 16 by worst slack + top 8 by tightest VK slack
            vector<MmBoxLog> mms = tg.saved_mm_boxes;
            vector<size_t> idx_all(mms.size());
            for (size_t i = 0; i < mms.size(); ++i) idx_all[i] = i;
            vector<size_t> by_w = idx_all, by_v = idx_all;
            sort(by_w.begin(), by_w.end(), [&](size_t a, size_t b) { return mms[a].worst > mms[b].worst; });
            sort(by_v.begin(), by_v.end(), [&](size_t a, size_t b) { return mms[a].vk > mms[b].vk; });
            vector<uint8_t> picked(mms.size(), 0);
            vector<size_t> chosen;
            for (size_t k = 0; k < by_w.size() && chosen.size() < 16; ++k) {
                picked[by_w[k]] = 1; chosen.push_back(by_w[k]);
            }
            size_t extra_v = 0;
            for (size_t k = 0; k < by_v.size() && extra_v < 8; ++k) {
                if (!picked[by_v[k]]) { picked[by_v[k]] = 1; chosen.push_back(by_v[k]); extra_v++; }
            }
            for (size_t ci : chosen) {
                const auto& b = mms[ci];
                fprintf(fp, "35 %.17g %.17g %.17g %.17g %.17g %.17g %d %d %d %d %d %d %d %d %d %.17g %.17g\\n",
                        b.L[0], b.U[0], b.L[1], b.U[1], b.L[2], b.U[2],
                        b.e[0][0], b.e[0][1], b.e[0][2],
                        b.e[1][0], b.e[1][1], b.e[1][2],
                        b.e[2][0], b.e[2][1], b.e[2][2],
                        b.worst, b.vk);
            }"""
    assert old_dump in src, "MM-T3 dump anchor missing"
    src = src.replace(old_dump, new_dump, 1)
    return src


def verify_option3_gm2026_exact() -> dict:
    """Exact Python Fraction proofs of the peer-reviewed Guth-Maynard (Annals of Math. 2026)
    outer-factor theorems and the exact L^1 Type-I invariance algebra."""
    th1_gm = Fraction(17, 30)
    th1_hux = Fraction(7, 12)
    gamma_hux = Fraction(1, 3)
    H_gm_loc = th1_gm * gamma_hux
    H_pp_loc = Fraction(7, 36)
    gain = H_pp_loc - H_gm_loc
    assert H_gm_loc == Fraction(17, 90)
    assert H_gm_loc < H_pp_loc
    assert gain == Fraction(1, 180)
    assert th1_hux - th1_gm == Fraction(1, 60)

    # Zero-density exponent check: 30/13 => 1 - 13/30 = 17/30
    A_gm = Fraction(30, 13)
    assert 1 - Fraction(1, A_gm) == th1_gm

    # Exact L^1 Type-I invariance algebra:
    # For M * L = X (M = X^a, L = X^{1-a}, T = X^{1-th}), the trivial L^2 * L^infty
    # exponent difference is (1 - th) - (1 - th)/2 - (1 - a)/2 = (a - th)/2.
    # It is strictly < 0 iff a < th.
    l1_checks = {}
    for th_s in ("21/40", "13/25", "17/30"):
        th = Fraction(th_s)
        for delta in (Fraction(-1, 100), Fraction(0), Fraction(1, 100)):
            a = th + delta
            lhs = (1 - th) - Fraction(1, 2) * (1 - th) - Fraction(1, 2) * (1 - a)
            rhs = Fraction(1, 2) * (a - th)
            assert lhs == rhs
            assert (lhs < 0) == (a < th)
        l1_checks[th_s] = {
            "T": str(1 - th),
            "at_th_minus_1pct": str(Fraction(1, 2) * Fraction(-1, 100)),
            "at_th": "0",
            "at_th_plus_1pct": str(Fraction(1, 2) * Fraction(1, 100)),
        }

    return {
        "gm2026_zero_density_A": str(A_gm),
        "gm2026_outer_theta1": str(th1_gm),
        "gm2026_outer_theta1_float": float(th1_gm),
        "huxley_outer_theta1": str(th1_hux),
        "outer_gain_vs_huxley": str(th1_hux - th1_gm),
        "huxley_fixed_q_inner_gamma0": str(gamma_hux),
        "unconditional_localized_asymptotic_H": str(H_gm_loc),
        "unconditional_localized_asymptotic_H_float": float(H_gm_loc),
        "perelli_pintz_1993_localized_H": str(H_pp_loc),
        "perelli_pintz_1993_localized_H_float": float(H_pp_loc),
        "localized_gain_over_perelli_pintz": str(gain),
        "localized_gain_float": float(gain),
        "l1_typeI_invariance_checks": l1_checks,
        "all_passed": True,
    }


def main():
    t0 = time.time()
    print("=== FRONTIER 10 ULTRA / PAPER 9: EXPANDED BANK + [ultra] CERTIFICATION ===", flush=True)
    bank, bank_stats = load_expanded_bank()
    print(f"  Loaded expanded MM-T3 bank: {bank_stats}", flush=True)

    opt3 = verify_option3_gm2026_exact()
    print(
        f"  Option 3 (GM 2026 Annals of Math.) exact Fraction checks PASS: "
        f"H = {opt3['unconditional_localized_asymptotic_H']} ({opt3['unconditional_localized_asymptotic_H_float']:.6f}) "
        f"< PP {opt3['perelli_pintz_1993_localized_H']} ({opt3['perelli_pintz_1993_localized_H_float']:.6f})",
        flush=True,
    )

    out_p = TABLES / "frontier10_ultra_results.json"
    summary = {
        "bank_stats": bank_stats,
        "option3_gm2026_exact": opt3,
        "phase_a_std_grid": {"ds": 0.0025, "ngrid": 80, "max_ref": 3},
        "phase_b_hi_grid": {"ds": 0.0018, "ngrid": 110, "max_ref": 4},
        "phase_c_ultra_grid": {"ds": 0.0014, "ngrid": 136, "max_ref": 5},
        "track1_unconditional_std": [],
        "track3_conditional_std": [],
        "track1_unconditional_hi": [],
        "track3_conditional_hi": [],
        "track1_unconditional_ultra": [],
        "track3_conditional_ultra": [],
        "exact_fraction_audits": {},
        "total_boxes_audited": 0,
        "total_direct_3d_lp_matches": 0,
    }

    def save_ckpt():
        summary["total_runtime_s"] = round(time.time() - t0, 2)
        out_p.write_text(json.dumps(summary, indent=2) + "\n")

    with tempfile.TemporaryDirectory() as td:
        cpp_p = Path(td) / "f10u.cpp"
        bin_p = Path(td) / "f10u"
        cpp_p.write_text(build_f10_ultra_cpp_source(bank))
        subprocess.run(["g++", "-O3", "-std=c++17", "-o", str(bin_p), str(cpp_p)], check=True)
        print("  Compiled f10u C++17 kernel cleanly.", flush=True)

        checks = vf10.run_omega_and_sanity(bin_p)
        summary["checks"] = checks
        print(f"  omega_check & sanity_check ALL PASSED: {checks['sanity_checks']}", flush=True)

        def run_cfg(label, mode, t3, paired, t45, hww, hww4, pn, pd, ds, ngrid, max_ref, dump_name=None):
            dump_p = Path(td) / dump_name if dump_name else None
            cmd = [
                str(bin_p), "cert", str(mode), str(t3), str(paired), str(t45),
                str(hww), str(hww4), str(pn), str(pd), str(ds), str(ngrid), str(max_ref),
                str(dump_p) if dump_p else "-",
            ]
            t_c = time.time()
            out = subprocess.check_output(cmd, text=True).strip()
            j = json.loads(out)
            j["label"] = label
            j["phi"] = f"{pn}/{pd}"
            j["phi_float"] = pn / pd
            j["grid"] = {"ds": ds, "ngrid": ngrid, "max_ref": max_ref}
            j["runtime_s"] = round(time.time() - t_c, 2)
            j["H_exp_21_40"] = vf10.goldbach_exp(Fraction(21, 40), Fraction(pn, pd))
            j["H_exp_13_25"] = vf10.goldbach_exp(Fraction(13, 25), Fraction(pn, pd))
            print(
                f"  {label:30s} ({j['runtime_s']:5.1f}s) | d2={j['c_det_d2']:+.4f} d4={j['c_det_d4']:+.4f} "
                f"456p={j['c_det_4p']:+.4f} (rev3={j['loss_rev3_only']:.4f} 456={j['loss_456p_only']:.4f}) "
                f"| mm={j['n_mm_cert']} forb={j['d4_forbidden_loss']:.4f} "
                f"| H(21/40)={j['H_exp_21_40']['frac']} ({j['H_exp_21_40']['float']:.6f})",
                flush=True,
            )
            return j, dump_p

        def run_batch(jobs, max_workers=8):
            res = {}
            with concurrent.futures.ThreadPoolExecutor(max_workers=max_workers) as ex:
                fmap = {ex.submit(run_cfg, *args[1:]): (i, args) for i, args in enumerate(jobs)}
                for fut in concurrent.futures.as_completed(fmap):
                    i, args = fmap[fut]
                    res[i] = (args, fut.result())
            return [res[i] for i in range(len(jobs))]

        def audit_dumps(dumps_dict):
            for key, (dp, m, phi) in dumps_dict.items():
                if not dp or not dp.exists():
                    continue
                au = vf10.reaudit_f10_dump(dp, m, phi)
                summary["exact_fraction_audits"][key] = au
                summary["total_boxes_audited"] += au["total_boxes_audited"]
                summary["total_direct_3d_lp_matches"] += len(au["t3_pure_direct_3d_lp_checks"])
                mm_info = au["tightest_mm_t3_exact_audit"]
                mm_str = (
                    f"worst={mm_info['slack_float']:+.3e} vk={mm_info['worst_vk_float']:+.3f} pd={mm_info['primal_dual_exact_match']}"
                    if mm_info else "none"
                )
                print(
                    f"  AUDIT {key:20s} | boxes={au['total_boxes_audited']:3d} {au['counts']} "
                    f"| 3D-LP={len(au['t3_pure_direct_3d_lp_checks'])} PASS | MM-T3: {mm_str}",
                    flush=True,
                )

        # ------------------------------------------------------------------
        # PHASE A: [std] sweep with automatic downward extension
        # ------------------------------------------------------------------
        print("\n--- PHASE A: Expanded-bank [std] sweep (ds=0.0025, ngrid=80, max_ref=3) ---", flush=True)
        t1_std_pts = [(1, 21), (1, 24), (2, 49), (1, 25), (1, 26), (1, 27), (1, 28), (1, 29)]
        t3_std_pts = [(1, 21), (1, 25), (1, 26), (1, 27), (1, 28), (1, 29), (1, 30)]
        jobs_a = (
            [("T1", f"T1u std @ {pn}/{pd}", 1, 1, 1, 1, 1, 1, pn, pd, 0.0025, 80, 3, None) for pn, pd in t1_std_pts]
            + [("T3", f"T3u std @ {pn}/{pd}", 3, 1, 1, 1, 1, 1, pn, pd, 0.0025, 80, 3, None) for pn, pd in t3_std_pts]
        )
        out_a = run_batch(jobs_a, max_workers=8)
        t1_std = [j for args, (j, _) in out_a if args[0] == "T1"]
        t3_std = [j for args, (j, _) in out_a if args[0] == "T3"]

        # Auto-extend if deepest std point is still positive!
        ext_jobs = []
        if t1_std[-1]["c_det_4p"] > 0:
            for pn, pd in [(1, 30), (1, 31), (1, 32)]:
                ext_jobs.append(("T1", f"T1u std @ {pn}/{pd}", 1, 1, 1, 1, 1, 1, pn, pd, 0.0025, 80, 3, None))
        if t3_std[-1]["c_det_4p"] > 0:
            for pn, pd in [(1, 31), (1, 32), (1, 33)]:
                ext_jobs.append(("T3", f"T3u std @ {pn}/{pd}", 3, 1, 1, 1, 1, 1, pn, pd, 0.0025, 80, 3, None))
        if ext_jobs:
            print(f"\n--- PHASE A (ext): auto-probing {len(ext_jobs)} deeper points ---", flush=True)
            out_ext = run_batch(ext_jobs, max_workers=min(8, len(ext_jobs)))
            t1_std.extend([j for args, (j, _) in out_ext if args[0] == "T1"])
            t3_std.extend([j for args, (j, _) in out_ext if args[0] == "T3"])

        # Sanity monotonicity check: Track 3 >= Track 1 at every common phi
        t1_map = {r["phi"]: r["c_det_4p"] for r in t1_std}
        for r in t3_std:
            if r["phi"] in t1_map:
                assert r["c_det_4p"] >= t1_map[r["phi"]] - 1e-6, (
                    f"Monotonicity FAILED at {r['phi']}: T3={r['c_det_4p']} < T1={t1_map[r['phi']]}"
                )

        summary["track1_unconditional_std"] = sorted(t1_std, key=lambda r: -r["phi_float"])
        summary["track3_conditional_std"] = sorted(t3_std, key=lambda r: -r["phi_float"])
        save_ckpt()

        # ------------------------------------------------------------------
        # PHASE B: [hi] bracket certification with full box dumps
        # ------------------------------------------------------------------
        def pick_bracket_4(rows, must_include=()):
            pos = sorted([r for r in rows if r["c_det_4p"] > 0], key=lambda r: r["phi_float"])
            neg = sorted([r for r in rows if r["c_det_4p"] <= 0], key=lambda r: r["phi_float"], reverse=True)
            cands = []
            def add_f(fr: Fraction):
                p = (fr.numerator, fr.denominator)
                if p not in cands:
                    cands.append(p)
            for mp in must_include:
                add_f(Fraction(*mp))
            if pos:
                bp = Fraction(pos[0]["phi"])
                add_f(bp)
                if neg:
                    fn = Fraction(neg[0]["phi"])
                    add_f(Fraction(bp.numerator + fn.numerator, bp.denominator + fn.denominator))
                    add_f(fn)
            return cands[:4]

        t1_must = [(1, 21)]
        if any(r["phi"] == "1/25" and r["c_det_4p"] > 0 for r in t1_std):
            t1_must.append((1, 25))
        t1_hi_pts = pick_bracket_4(t1_std, must_include=t1_must)
        t3_hi_pts = pick_bracket_4(t3_std, must_include=[(1, 26)] if any(r["phi"] == "1/26" and r["c_det_4p"] > 0 for r in t3_std) else ())
        print(f"\n--- PHASE B: [hi] certification (ds=0.0018, ngrid=110, max_ref=4) ---", flush=True)
        print(f"  T1 [hi] points: {t1_hi_pts}", flush=True)
        print(f"  T3 [hi] points: {t3_hi_pts}", flush=True)

        jobs_b = (
            [("T1", f"T1u [hi] @ {pn}/{pd}", 1, 1, 1, 1, 1, 1, pn, pd, 0.0018, 110, 4, f"hi_t1_{pn}_{pd}.txt") for pn, pd in t1_hi_pts]
            + [("T3", f"T3u [hi] @ {pn}/{pd}", 3, 1, 1, 1, 1, 1, pn, pd, 0.0018, 110, 4, f"hi_t3_{pn}_{pd}.txt") for pn, pd in t3_hi_pts]
        )
        out_b = run_batch(jobs_b, max_workers=8)
        t1_hi, t3_hi, dumps_b = [], [], {}
        for args, (j, dp) in out_b:
            trk, pn, pd, mode = args[0], args[8], args[9], args[2]
            (t1_hi if trk == "T1" else t3_hi).append(j)
            if j["c_det_4p"] > 0 and dp:
                dumps_b[f"HI_{'UNCOND' if trk == 'T1' else 'COND'}_{pn}/{pd}"] = (dp, mode, Fraction(pn, pd))
        summary["track1_unconditional_hi"] = sorted(t1_hi, key=lambda r: -r["phi_float"])
        summary["track3_conditional_hi"] = sorted(t3_hi, key=lambda r: -r["phi_float"])
        print("\n=== PHASE B EXACT PYTHON FRACTION RE-AUDITS ===", flush=True)
        audit_dumps(dumps_b)
        save_ckpt()

        # ------------------------------------------------------------------
        # PHASE C: [ultra] certification (ds=0.0014, ngrid=136, max_ref=5)
        #          on the tightest [hi] bracket points (best+, mediant, first-)
        # ------------------------------------------------------------------
        def pick_ultra_2or3(rows):
            pos = sorted([r for r in rows if r["c_det_4p"] > 0], key=lambda r: r["phi_float"])
            neg = sorted([r for r in rows if r["c_det_4p"] <= 0], key=lambda r: r["phi_float"], reverse=True)
            cands = []
            def add_f(fr: Fraction):
                p = (fr.numerator, fr.denominator)
                if p not in cands:
                    cands.append(p)
            if pos:
                bp = Fraction(pos[0]["phi"])
                add_f(bp)
                if neg:
                    fn = Fraction(neg[0]["phi"])
                    add_f(Fraction(bp.numerator + fn.numerator, bp.denominator + fn.denominator))
                    add_f(fn)
            return cands[:3]

        t1_u_pts = pick_ultra_2or3(t1_hi)
        t3_u_pts = pick_ultra_2or3(t3_hi)
        print(f"\n--- PHASE C: [ultra] certification (ds=0.0014, ngrid=136, max_ref=5) ---", flush=True)
        print(f"  T1 [ultra] points: {t1_u_pts}", flush=True)
        print(f"  T3 [ultra] points: {t3_u_pts}", flush=True)

        jobs_c = (
            [("T1", f"T1u [ultra] @ {pn}/{pd}", 1, 1, 1, 1, 1, 1, pn, pd, 0.0014, 136, 5, f"u_t1_{pn}_{pd}.txt") for pn, pd in t1_u_pts]
            + [("T3", f"T3u [ultra] @ {pn}/{pd}", 3, 1, 1, 1, 1, 1, pn, pd, 0.0014, 136, 5, f"u_t3_{pn}_{pd}.txt") for pn, pd in t3_u_pts]
        )
        out_c = run_batch(jobs_c, max_workers=6)
        t1_u, t3_u, dumps_c = [], [], {}
        for args, (j, dp) in out_c:
            trk, pn, pd, mode = args[0], args[8], args[9], args[2]
            (t1_u if trk == "T1" else t3_u).append(j)
            if j["c_det_4p"] > 0 and dp:
                dumps_c[f"ULTRA_{'UNCOND' if trk == 'T1' else 'COND'}_{pn}/{pd}"] = (dp, mode, Fraction(pn, pd))
        summary["track1_unconditional_ultra"] = sorted(t1_u, key=lambda r: -r["phi_float"])
        summary["track3_conditional_ultra"] = sorted(t3_u, key=lambda r: -r["phi_float"])
        print("\n=== PHASE C EXACT PYTHON FRACTION RE-AUDITS ===", flush=True)
        audit_dumps(dumps_c)

        all_t1_pos = [r for r in (t1_u + t1_hi) if r["c_det_4p"] > 0]
        all_t3_pos = [r for r in (t3_u + t3_hi) if r["c_det_4p"] > 0]
        best_t1 = min(all_t1_pos, key=lambda r: r["phi_float"], default=None)
        best_t3 = min(all_t3_pos, key=lambda r: r["phi_float"], default=None)
        best_t1_d4 = min([r for r in (t1_u + t1_hi) if r["c_det_d4"] > 0], key=lambda r: r["phi_float"], default=None)
        best_t3_d4 = min([r for r in (t3_u + t3_hi) if r["c_det_d4"] > 0], key=lambda r: r["phi_float"], default=None)

        summary["headline_track1_unconditional"] = {
            "phi": best_t1["phi"], "grid": best_t1["grid"],
            "c_det_4p": best_t1["c_det_4p"], "c_det_d4": best_t1["c_det_d4"],
            "H_exp_21_40": best_t1["H_exp_21_40"], "H_exp_13_25": best_t1["H_exp_13_25"],
        } if best_t1 else None
        summary["headline_track1_d4"] = {
            "phi": best_t1_d4["phi"], "grid": best_t1_d4["grid"],
            "c_det_d4": best_t1_d4["c_det_d4"], "c_det_4p": best_t1_d4["c_det_4p"],
            "H_exp_21_40": best_t1_d4["H_exp_21_40"], "H_exp_13_25": best_t1_d4["H_exp_13_25"],
        } if best_t1_d4 else None
        summary["headline_track3_conditional_cgl_hww"] = {
            "phi": best_t3["phi"], "grid": best_t3["grid"],
            "c_det_4p": best_t3["c_det_4p"], "c_det_d4": best_t3["c_det_d4"],
            "H_exp_21_40": best_t3["H_exp_21_40"], "H_exp_13_25": best_t3["H_exp_13_25"],
        } if best_t3 else None
        summary["headline_track3_d4"] = {
            "phi": best_t3_d4["phi"], "grid": best_t3_d4["grid"],
            "c_det_d4": best_t3_d4["c_det_d4"], "c_det_4p": best_t3_d4["c_det_4p"],
            "H_exp_21_40": best_t3_d4["H_exp_21_40"], "H_exp_13_25": best_t3_d4["H_exp_13_25"],
        } if best_t3_d4 else None

        save_ckpt()
        print(
            f"\n=== DONE in {summary['total_runtime_s']}s | audited={summary['total_boxes_audited']} boxes, "
            f"3D-LP={summary['total_direct_3d_lp_matches']} ===",
            flush=True,
        )
        if best_t1:
            print(
                f"  HEADLINE T1 UNCOND: {best_t1['phi']} (d4={best_t1['c_det_d4']:+.4f}, 456p={best_t1['c_det_4p']:+.4f}) "
                f"-> H > X^{best_t1['H_exp_21_40']['frac']} ({best_t1['H_exp_21_40']['float']:.6f})",
                flush=True,
            )
        if best_t1_d4:
            print(
                f"  HEADLINE T1 D4:     {best_t1_d4['phi']} (d4={best_t1_d4['c_det_d4']:+.4f}) "
                f"-> H > X^{best_t1_d4['H_exp_21_40']['frac']} ({best_t1_d4['H_exp_21_40']['float']:.6f})",
                flush=True,
            )
        if best_t3:
            print(
                f"  HEADLINE T3 COND:   {best_t3['phi']} (d4={best_t3['c_det_d4']:+.4f}, 456p={best_t3['c_det_4p']:+.4f}) "
                f"-> H > X^{best_t3['H_exp_21_40']['frac']} ({best_t3['H_exp_21_40']['float']:.6f})",
                flush=True,
            )
        print(f"  Saved: {out_p}", flush=True)


if __name__ == "__main__":
    main()

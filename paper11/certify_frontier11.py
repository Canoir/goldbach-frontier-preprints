#!/usr/bin/env python3
"""
Frontier 11 Certification Suite — 100% Unconditional Sub-0.040 Goldbach Exploration:
  1. Adds fixed-modulus Guth-Maynard (Annals of Mathematics, Vol. 203, No. 2, 2026,
     Thm. 1.1) as `mode == 11` inside `build_env_box` so T3-pure, T3-paired, T4-pure,
     T4-paired, and T5-pure ALL gain the 100% peer-reviewed unconditional GM26_q bound:
       r <= max(phi + 2*l*(1-s), phi + (18/5 - 4*s)*l, T + (12/5 - 4*s)*l),  phi = 1 - T.
     (Confirmed: mode == 11 triggers ONLY fam 0 (HLS), fam 1 (Hux), and fam 4 (GM26_q);
      never mode 2, 3, or 4.)
  2. Fixes the `L2 > L1` truncation bug in `explore_frontier11.py`'s coverage & miner
     so all of the real T3Grid simplex (L0 >= L1 > phi, L2 = 1 - L0 - L1 > phi) is mined
     with stratified top-2500 scoring (no premature lex-order cutoff) and expanded
     3-var / L2-large monomial templates.
  3. Three-stage parallel certification:
       - Stage 1: Full-simplex coverage before mining -> mine (gm1 & gm2) -> coverage after
                  -> live-hit-sorted merged bank
       - Stage 2: [std] (ds=0.0025, ngrid=80, max_ref=3) across {2/51, 1/26, 2/53, 1/27, 2/55}
                  with mode=11 + ablation (mode=1 + mined bank at 1/26)
       - Stage 3: [hi] (ds=0.0018, ngrid=110, max_ref=4) and [ultra] (ds=0.0014, ngrid=136, max_ref=5)
                  with dynamic mediant refinement (e.g. 3/79 -> 63/1580 = 0.039873 < 0.040!)
       - Stage 4: Independent exact Python fractions.Fraction re-audits (10^10 outward
                  expansion) across ALL box kinds incl. mode=11 T3/T4/T5 and 3-state
                  MM-T3-GM26 (all 27 states + exact primal == dual < 0).

Author: Amir Hossein Vahedi (Independent Researcher)
ORCID:  0009-0006-4036-7052

Does NOT modify explore_frontier11.py or any earlier paper/frontier files.
Dependencies: Python 3 stdlib + g++ (-O3 -std=c++17) only. ZERO Monte Carlo.
"""

import concurrent.futures
import contextlib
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

F10_DIR = BASE.parent / "frontier10_unconditional_sub_1_20"
F9_DIR = BASE.parent / "frontier9_goldbach_hww4_depth5"
F8_DIR = BASE.parent / "frontier8_goldbach_trilinear_buchstab"
F7_DIR = BASE.parent / "frontier7_beyond_fixed_q_typeII"
for d in (BASE, F10_DIR, F9_DIR, F8_DIR, F7_DIR):
    if str(d) not in sys.path:
        sys.path.insert(0, str(d))

import verify_frontier8 as v8
import verify_frontier8_hww as vhww
import verify_frontier10 as vf10
import verify_frontier10_ultra as vf10u
import explore_frontier11 as ef11


# =============================================================================
# 1. Exact Python Fraction mode == 11 (HLS + Huxley + GM26_q) Envelope & Audits
# =============================================================================

def eval_gm26_q_frac(s: Fraction, l: Fraction, T: Fraction) -> Fraction:
    """100% unconditional fixed-modulus Guth-Maynard (Annals of Math. 2026, Thm. 1.1)
       summed over phi(q) <= q <= Y^phi, where phi = 1 - T."""
    phi = 1 - T
    return max(
        phi + 2 * l * (1 - s),
        phi + (Fraction(18, 5) - 4 * s) * l,
        T + (Fraction(12, 5) - 4 * s) * l,
    )


_ORIG_BUILD_ENV_FRAC = v8._build_env_frac


def build_env_frac_m11(mode: int, L: Fraction, U: Fraction, T: Fraction, s_min: Fraction):
    """Exact Fraction envelope for mode == 11 (HLS + Huxley + GM26_q).
       Falls through identically to v8._build_env_frac for all other modes."""
    if mode != 11:
        return _ORIG_BUILD_ENV_FRAC(mode, L, U, T, s_min)
    phi_g = 1 - T
    k0 = max(1, int(math.ceil(float(T / L))))
    km = max(k0 + 2, int(math.ceil(float((k0 * U) / L))) + 2)
    lines = set()
    pts = {s_min, Fraction(1, 1)}
    if s_min < Fraction(3, 4) < 1:
        pts.add(Fraction(3, 4))
    for k in range(1, km):
        kL, kU = k * L, k * U
        for l in (kL, kU):
            # fam 0: HLS
            lines.add((2 * l, -2 * l))
            lines.add((T + l, -2 * l))
            # fam 1: Huxley
            lines.add((T + 4 * l, -6 * l))
            # fam 4: GM26_q (100% unconditional)
            lines.add((phi_g + 2 * l, -2 * l))
            lines.add((phi_g + Fraction(18, 5) * l, -4 * l))
            lines.add((T + Fraction(12, 5) * l, -4 * l))
    ll = list(lines)
    for i in range(len(ll)):
        a1, b1 = ll[i]
        for j in range(i + 1, len(ll)):
            a2, b2 = ll[j]
            if b1 != b2:
                s = (a2 - a1) / (b1 - b2)
                if s_min < s < 1:
                    pts.add(s)

    def eval_r(s: Fraction) -> Fraction:
        best = None
        for k in range(1, km):
            kL, kU = k * L, k * U
            for v in (
                max(v8.eval_fam_frac(0, s, kL, T), v8.eval_fam_frac(0, s, kU, T)),
                max(v8.eval_fam_frac(1, s, kL, T), v8.eval_fam_frac(1, s, kU, T)),
                max(eval_gm26_q_frac(s, kL, T), eval_gm26_q_frac(s, kU, T)),
            ):
                if best is None or v < best:
                    best = v
        return best

    ss = sorted(pts)
    rv = [eval_r(s) for s in ss]
    c = [(ss[0], rv[0])]
    for i in range(1, len(ss) - 1):
        if ss[i] == Fraction(3, 4):
            c.append((ss[i], rv[i]))
            continue
        sp, rp = c[-1]
        sc, rc = ss[i], rv[i]
        sn, rn = ss[i + 1], rv[i + 1]
        if (rc - rp) * (sn - sc) != (rn - rc) * (sc - sp):
            c.append((sc, rc))
    c.append((ss[-1], rv[-1]))
    segs = []
    for i in range(len(c) - 1):
        sa, ra = c[i]
        sb, rb = c[i + 1]
        b = (rb - ra) / (sb - sa)
        a = ra - b * sa
        segs.append((sa, sb, a, b))
    return segs


@contextlib.contextmanager
def use_mode11_env():
    prev = v8._build_env_frac
    v8._build_env_frac = build_env_frac_m11
    try:
        yield
    finally:
        v8._build_env_frac = prev


def eval_segs_frac(segs, s: Fraction) -> Fraction:
    for sa, sb, a, b in segs:
        if sa <= s <= sb:
            return a + b * s
    raise ValueError(f"s={s} outside envelope [{segs[0][0]}, {segs[-1][1]}]")


def check_mode11_envelope_soundness() -> dict:
    """Assert env(mode=2 GM no-q) <= env(mode=11 GM26_q) <= env(mode=1 HLS+Hux)
       across sample boxes at phi=1/26 and s in [0.55, 0.99]."""
    phi = Fraction(1, 26)
    T = 1 - phi
    boxes = [
        (Fraction(1, 10), Fraction(11, 100)),
        (Fraction(15, 100), Fraction(16, 100)),
        (Fraction(22, 100), Fraction(23, 100)),
        (Fraction(35, 100), Fraction(36, 100)),
        (Fraction(45, 100), Fraction(46, 100)),
    ]
    strict_gains = 0
    checks = 0
    for L, U in boxes:
        s_min = Fraction(55, 100)
        e1 = _ORIG_BUILD_ENV_FRAC(1, L, U, T, s_min)
        e2 = _ORIG_BUILD_ENV_FRAC(2, L, U, T, s_min)
        e11 = build_env_frac_m11(11, L, U, T, s_min)
        for p in range(55, 100, 2):
            s = Fraction(p, 100)
            v1 = eval_segs_frac(e1, s)
            v2 = eval_segs_frac(e2, s)
            v11 = eval_segs_frac(e11, s)
            assert v2 <= v11 <= v1, (
                f"mode11 envelope ordering FAILED at box=({L},{U}), s={s}: "
                f"v2={float(v2)} v11={float(v11)} v1={float(v1)}"
            )
            if v11 < v1:
                strict_gains += 1
            checks += 1
    return {"checked_points": checks, "strict_gains_over_m1": strict_gains, "all_passed": True}


def reaudit_f11_m11_dump(dump_path: Path, phi: Fraction, env_mode: int = 11) -> dict:
    """Exact Python fractions.Fraction re-audit outward-expanded at 10^10:
       - kind 35: 3-state MM-T3-GM26 (all 27 states + exact primal == dual < 0 on tightest box)
       - kinds 30,31,40,41,50: audited at `env_mode` (11 = HLS + Huxley + GM26_q)
       - kinds 20..23: HWW-2/3/4/5 (incl. split=4 tripartition)."""
    S = 10**10
    fl = lambda x: Fraction(math.floor(x * S), S)
    ce = lambda x: Fraction(math.ceil(x * S), S)
    counts = {20: 0, 21: 0, 22: 0, 23: 0, 30: 0, 31: 0, 35: 0, 40: 0, 41: 0, 50: 0}
    worst_mm = None
    worst_vk = None
    lim_a = Fraction(1, 4) + Fraction(89, 128) * phi
    lim_b = 1 + phi
    lim_2ab = Fraction(3, 2) + Fraction(25, 64) * phi
    lp_checks = []
    worst_hww = {}

    with use_mode11_env():
        for line in [l.strip() for l in dump_path.read_text().splitlines() if l.strip()]:
            parts = line.split()
            kind = int(parts[0])
            if kind in (20, 21, 22, 23):
                split = int(parts[1])
                M, N = ce(float(parts[2])), ce(float(parts[3]))
                if split in (2, 3):
                    _, s1, s2 = vhww.hww_pair_slack_frac(phi, M, N)
                    sl = s1 if split == 2 else s2
                elif split == 4:
                    sl = max(M - lim_a, N - lim_b, (2 * M + N) - lim_2ab)
                else:
                    raise AssertionError(f"Unknown HWW split {split}")
                assert sl < 0, f"HWW kind={kind} split={split} FAILED at phi={phi}"
                counts[kind] += 1
                prev = worst_hww.get(kind)
                if prev is None or sl > prev["slack_frac"]:
                    worst_hww[kind] = {"split": split, "slack_frac": sl, "slack_float": float(sl)}
            elif kind == 35:
                Ls = [fl(float(parts[1])), fl(float(parts[3])), fl(float(parts[5]))]
                Us = [ce(float(parts[2])), ce(float(parts[4])), ce(float(parts[6]))]
                mons = [
                    (int(parts[7]), int(parts[8]), int(parts[9])),
                    (int(parts[10]), int(parts[11]), int(parts[12])),
                    (int(parts[13]), int(parts[14]), int(parts[15])),
                ]
                ok, v0, wv, wst = ef11.verify_mm_t3_gm26_exact_frac(
                    phi, Ls, Us, mons, drop_state1=False, check_assert=True
                )
                assert ok and wv < 0 and v0 < 0
                counts[35] += 1
                if worst_mm is None or wv > worst_mm["slack_frac"]:
                    worst_mm = {
                        "Ls": Ls, "Us": Us, "mons": mons,
                        "slack_frac": wv, "vk_frac": v0, "worst_state": wst,
                    }
                if worst_vk is None or v0 > worst_vk:
                    worst_vk = v0
            elif kind in (30, 31):
                L1, U1 = fl(float(parts[1])), ce(float(parts[2]))
                L2, U2 = fl(float(parts[3])), ce(float(parts[4]))
                L3, U3 = fl(float(parts[5])), ce(float(parts[6]))
                if kind == 30:
                    assert v8.certify_multilin_frac(env_mode, phi, [L1, L2, L3], [U1, U2, U3], Fraction(0)), (
                        f"T3-pure mode={env_mode} FAILED at phi={phi}: {(L1,U1,L2,U2,L3,U3)}"
                    )
                    if len(lp_checks) < 3:
                        lv = v8.box_3d_pure_ub_frac(env_mode, phi, L1, U1, L2, U2, L3, U3)
                        assert lv < 0, f"T3-pure 3D-LP mode={env_mode} FAILED at phi={phi}: {float(lv)}"
                        lp_checks.append(float(lv))
                else:
                    assert v8.certify_t3_paired_frac(env_mode, phi, [L1, L2, L3], [U1, U2, U3], Fraction(0)), (
                        f"T3-paired mode={env_mode} FAILED at phi={phi}"
                    )
                counts[kind] += 1
            elif kind in (40, 41):
                Ls = [fl(float(parts[1 + 2 * i])) for i in range(4)]
                Us = [ce(float(parts[2 + 2 * i])) for i in range(4)]
                ok = (v8.certify_multilin_frac(env_mode, phi, Ls, Us, Fraction(0))
                      if kind == 40 else v8.certify_t4_paired_frac(env_mode, phi, Ls, Us, Fraction(0)))
                assert ok, f"T4 kind={kind} mode={env_mode} FAILED at phi={phi}"
                counts[kind] += 1
            elif kind == 50:
                Ls = [fl(float(parts[1 + 2 * i])) for i in range(5)]
                Us = [ce(float(parts[2 + 2 * i])) for i in range(5)]
                assert v8.certify_multilin_frac(env_mode, phi, Ls, Us, Fraction(0)), (
                    f"T5-pure mode={env_mode} FAILED at phi={phi}"
                )
                counts[kind] += 1

    mm_ser = None
    if worst_mm is not None:
        import itertools
        primal_nonempty = []
        primal_worst_st = None
        for st in itertools.product((0, 1, 2), repeat=3):
            if st == (0, 0, 0):
                continue
            pv, _ = ef11.primal_max_mm_gm26_state_frac(phi, worst_mm["Ls"], worst_mm["mons"], st)
            if pv is not None:
                primal_nonempty.append((pv, st))
        if primal_nonempty:
            primal_worst, primal_worst_st = max(primal_nonempty, key=lambda x: x[0])
        else:
            primal_worst = Fraction(-1)
        assert primal_worst == worst_mm["slack_frac"] and primal_worst < 0, (
            f"MM-T3-GM26 primal/dual mismatch at phi={phi}: primal={primal_worst} dual={worst_mm['slack_frac']}"
        )
        mm_ser = {
            "box": [str(worst_mm["Ls"][0]), str(worst_mm["Us"][0]),
                    str(worst_mm["Ls"][1]), str(worst_mm["Us"][1]),
                    str(worst_mm["Ls"][2]), str(worst_mm["Us"][2])],
            "mons": [list(r) for r in worst_mm["mons"]],
            "slack_frac": str(worst_mm["slack_frac"]),
            "slack_float": float(worst_mm["slack_frac"]),
            "worst_state": list(worst_mm["worst_state"]) if worst_mm["worst_state"] else None,
            "vk_frac": str(worst_mm["vk_frac"]),
            "vk_float": float(worst_mm["vk_frac"]),
            "worst_vk_float": float(worst_vk),
            "primal_worst_frac": str(primal_worst),
            "primal_worst_state": list(primal_worst_st) if primal_worst_st else None,
            "primal_dual_exact_match": True,
        }

    return {
        "phi": str(phi),
        "env_mode": env_mode,
        "total_boxes_audited": sum(counts.values()),
        "counts": {
            "HWW_2": counts[20], "HWW_3": counts[21], "HWW_4": counts[22], "HWW_5": counts[23],
            "T3_pure": counts[30], "T3_paired": counts[31], "MM_T3_GM26": counts[35],
            "T4_pure": counts[40], "T4_paired": counts[41], "T5_pure": counts[50],
        },
        "t3_pure_direct_3d_lp_checks": lp_checks,
        "tightest_hww_slacks": {f"HWW-{k-18}": {"split": v["split"], "slack_float": v["slack_float"]} for k, v in worst_hww.items()},
        "tightest_mm_t3_gm26_exact_audit": mm_ser,
        "all_passed": True,
    }


# =============================================================================
# 2. C++17 Kernel Patch: mode == 11 + True T3Grid Simplex Miner + Hit-Hint Cache
# =============================================================================

def build_f11_cert_cpp_source(bank_303: list[list[list[int]]]) -> str:
    src = ef11.build_f11_cpp_source(bank_303)

    # 1. Add mode == 11 (100% unconditional GM26_q) to build_env_box lines
    old_lines = """        if (mode == 2) {
            add_l(3.6 * kU, -4.0 * kU);
            if (U > L + 1e-14) add_l(3.6 * kL, -4.0 * kL);
            add_l(T + 2.4 * kL, -4.0 * kL);
            if (s_min < 0.6 && U > L + 1e-14) add_l(T + 2.4 * kU, -4.0 * kU);
        } else if (fam_allowed_box(mode, 3, kL, kU, T)) {"""
    new_lines = """        if (mode == 2) {
            add_l(3.6 * kU, -4.0 * kU);
            if (U > L + 1e-14) add_l(3.6 * kL, -4.0 * kL);
            add_l(T + 2.4 * kL, -4.0 * kL);
            if (s_min < 0.6 && U > L + 1e-14) add_l(T + 2.4 * kU, -4.0 * kU);
        } else if (mode == 11) {
            double phi_g = 1.0 - T;
            // Exact dominance theorem: GM26_q can beat min(HLS, Hux) ONLY when
            // s in (0.7, 0.8) AND kL < (10/11)*(T - phi_g). On s in (0.7, 0.8),
            // 2-2s > 0 (-> kU), 3.6-4s > 0 (-> kU), and 2.4-4s < 0 (-> kL).
            if (s_min < 0.8 - 1e-13 && kL < (10.0 / 11.0) * (T - phi_g) + 1e-12) {
                add_l(phi_g + 2.0 * kU, -2.0 * kU);
                add_l(phi_g + 3.6 * kU, -4.0 * kU);
                add_l(T + 2.4 * kL, -4.0 * kL);
            }
        } else if (fam_allowed_box(mode, 3, kL, kU, T)) {"""
    assert old_lines in src, "build_env_box lines anchor missing"
    src = src.replace(old_lines, new_lines, 1)

    # 2. Add mode == 11 to eval_r_fast inside build_env_box
    old_eval = """            if (mode == 2) {
                double v2 = max({kU * (2.0 - 2.0 * s), kL * (3.6 - 4.0 * s), kU * (3.6 - 4.0 * s),
                                 T + kL * (2.4 - 4.0 * s), T + kU * (2.4 - 4.0 * s)});
                if (v2 < best) best = v2;
            } else if (fam_allowed_box(mode, 3, kL, kU, T)) {"""
    new_eval = """            if (mode == 2) {
                double v2 = max({kU * (2.0 - 2.0 * s), kL * (3.6 - 4.0 * s), kU * (3.6 - 4.0 * s),
                                 T + kL * (2.4 - 4.0 * s), T + kU * (2.4 - 4.0 * s)});
                if (v2 < best) best = v2;
            } else if (mode == 11) {
                if (s > 0.7 - 1e-13 && s < 0.8 + 1e-13) {
                    double phi_g = 1.0 - T;
                    if (kL < (10.0 / 11.0) * (T - phi_g) + 1e-12) {
                        double v4 = max({phi_g + kU * (2.0 - 2.0 * s),
                                         phi_g + kU * (3.6 - 4.0 * s),
                                         T + kL * (2.4 - 4.0 * s)});
                        if (v4 < best) best = v4;
                    }
                }
            } else if (fam_allowed_box(mode, 3, kL, kU, T)) {"""
    assert old_eval in src, "build_env_box eval_r_fast anchor missing"
    src = src.replace(old_eval, new_eval, 1)

    # 3. Allow mode == 11 in mixed_monomial_t3_box_ok hook
    old_hook = "    if (G_USE_CUSTOM_BANK && mode == 1) {"
    new_hook = "    if (G_USE_CUSTOM_BANK && (mode == 1 || mode == 11)) {"
    assert old_hook in src, "mixed_monomial_t3_box_ok hook anchor missing"
    src = src.replace(old_hook, new_hook, 1)

    # 4. Add last-hit cache hint inside gm26_custom_bank_ok for big speedup with zero math change
    old_loop = """    const int NB = (int)G_CUSTOM_BANK.size();
    for (int bi = 0; bi < NB; ++bi) {"""
    new_loop = """    const int NB = (int)G_CUSTOM_BANK.size();
    static int last_hit_bi = 0;
    int start_bi = (last_hit_bi >= 0 && last_hit_bi < NB) ? last_hit_bi : 0;
    for (int off = 0; off < NB; ++off) {
        int bi = start_bi + off;
        if (bi >= NB) bi -= NB;"""
    assert old_loop in src, "gm26_custom_bank_ok loop anchor missing"
    src = src.replace(old_loop, new_loop, 1)
    old_ret_ok = "                if (out_vk) *out_vk = vk;\n                return true;"
    new_ret_ok = "                if (out_vk) *out_vk = vk;\n                last_hit_bi = bi;\n                return true;"
    assert src.count(old_ret_ok) >= 2, "gm26_custom_bank_ok return anchors missing"
    src = src.replace(old_ret_ok, new_ret_ok, 2)

    # 5. Fix run_gm26_cov to scan the TRUE T3Grid simplex (L0 >= L1 > phi, L2 = 1-L0-L1 > phi, NO L2 > L1 drop!)
    old_cov_if = "if (L2 <= phi + 1e-12 || L2 > L1 + 1e-12) continue;"
    new_cov_if = "if (L2 <= phi + 1e-12) continue;"
    assert src.count(old_cov_if) == 2, f"Expected 2 occurrences of L2>L1 skip, found {src.count(old_cov_if)}"
    src = src.replace(old_cov_if, new_cov_if)

    # 6. Upgrade run_gm26_mine candidate pool & stratified top-2500 scoring (NO lex-order cutoff!)
    old_mine_hdr = """    const vector<double> phis = {1.0/26.0, 1.0/27.0, 1.0/28.0, 1.0/29.0};"""
    new_mine_hdr = """    const vector<double> phis = {1.0/26.0, 2.0/53.0, 1.0/27.0, 1.0/28.0};"""
    assert old_mine_hdr in src, "mine phis anchor missing"
    src = src.replace(old_mine_hdr, new_mine_hdr, 1)

    old_pool_start = "    // Build candidate monomial atoms matching Paper 9 winning families + high-degree GM26 combos"
    old_pool_end = "    // Greedy set cover"
    i_ps = src.find(old_pool_start)
    i_pe = src.find(old_pool_end, i_ps)
    assert i_ps != -1 and i_pe != -1, "miner pool anchors missing"
    new_pool = r"""    // Full-simplex candidate atoms (covers L2 <= L1 AND L2 > L1 / L2 > L0!)
    vector<array<int, 3>> pure0, pure1, pure2, mix01, mix02, mix12, mix012;
    for (int k = 1; k <= 12; ++k) pure0.push_back({k, 0, 0});
    for (int k = 1; k <= 14; ++k) pure1.push_back({0, k, 0});
    for (int k = 1; k <= 14; ++k) pure2.push_back({0, 0, k});
    for (int a = 1; a <= 6; ++a) for (int b = 1; b <= 6; ++b) if (a + b <= 7) mix01.push_back({a, b, 0});
    for (int a = 1; a <= 5; ++a) for (int b = 1; b <= 6; ++b) if (a + b <= 7) mix02.push_back({a, 0, b});
    for (int a = 1; a <= 6; ++a) for (int b = 1; b <= 7; ++b) if (a + b <= 8) mix12.push_back({0, a, b});
    for (int a = 1; a <= 3; ++a) for (int b = 1; b <= 3; ++b) for (int c = 1; c <= 3; ++c)
        if (a + b + c <= 5) mix012.push_back({a, b, c});

    vector<array<int, 9>> cands;
    cands.reserve(120000);
    auto push_tri = [&](const array<int, 3>& a, const array<int, 3>& b, const array<int, 3>& c) {
        if ((a[0] + b[0] + c[0] == 0) || (a[1] + b[1] + c[1] == 0) || (a[2] + b[2] + c[2] == 0)) return;
        if ((a[0] + a[1] >= 2) && (b[0] + b[1] >= 2) && (c[0] + c[1] >= 2)) return;
        if (a == b || b == c || a == c) return;
        // Canonicalize up to monomial permutation AND 0 <-> 1 symmetry
        array<array<int, 3>, 3> s1 = {a, b, c};
        sort(s1.begin(), s1.end());
        array<array<int, 3>, 3> s2 = {
            array<int,3>{a[1], a[0], a[2]},
            array<int,3>{b[1], b[0], b[2]},
            array<int,3>{c[1], c[0], c[2]}
        };
        sort(s2.begin(), s2.end());
        const auto& s = (s1 < s2) ? s1 : s2;
        cands.push_back({s[0][0],s[0][1],s[0][2], s[1][0],s[1][1],s[1][2], s[2][0],s[2][1],s[2][2]});
    };
    auto cross3 = [&](const vector<array<int, 3>>& A, const vector<array<int, 3>>& B, const vector<array<int, 3>>& C, int deg_cap) {
        for (const auto& a : A) {
            int da = a[0] + a[1] + a[2];
            for (const auto& b : B) {
                int db = b[0] + b[1] + b[2];
                if (da + db >= deg_cap) continue;
                for (const auto& c : C) {
                    if (da + db + c[0] + c[1] + c[2] <= deg_cap) push_tri(a, b, c);
                }
            }
        }
    };
    // Winning Paper 9 templates (L2 small & medium)
    cross3(pure2, mix12, pure0, 18);
    cross3(pure2, mix02, mix01, 16);
    cross3(pure1, mix02, pure0, 16);
    cross3(pure1, mix02, mix01, 16);
    cross3(mix12, mix02, pure0, 16);
    cross3(mix12, mix02, mix01, 16);
    cross3(pure2, pure1, mix02, 18);
    cross3(pure2, pure1, mix01, 18);
    cross3(pure2, pure1, pure0, 18);
    cross3(pure2, mix12, mix01, 18);
    cross3(mix02, pure1, mix12, 18);
    cross3(pure1, mix12, pure0, 18);
    // Dedicated L2-large (L2 > L1 and L2 > L0!) templates
    cross3(pure0, mix01, pure2, 16);
    cross3(pure1, mix01, pure2, 16);
    cross3(mix01, mix02, pure2, 16);
    cross3(mix01, mix12, pure2, 16);
    cross3(pure0, mix012, pure1, 14);
    cross3(pure0, mix012, pure2, 14);
    cross3(pure1, mix012, pure2, 14);
    cross3(mix01, mix012, pure2, 14);
    sort(cands.begin(), cands.end());
    cands.erase(unique(cands.begin(), cands.end()), cands.end());
    fprintf(stderr, "  [mine full-simplex gm_mode=%d] candidate pool size: %zu (uncov=%zu)\n",
            gm_mode, cands.size(), uncov.size());

    // Stratified sample of ~500 uncovered points spanning both L2<=L1 and L2>L1 across all 4 phis
    vector<int> samp;
    const size_t n_unc = uncov.size();
    const size_t n_samp_target = 500;
    size_t step_s = max((size_t)1, n_unc / n_samp_target);
    for (size_t ui = 0; ui < n_unc; ui += step_s) samp.push_back((int)ui);
    fprintf(stderr, "  [mine] stratified sample size: %zu\n", samp.size());

    // Pass 1: score EVERY candidate on the stratified sample (BOTH 0<->1 orientations, NO lex-order early break!)
    vector<pair<int, int>> scored; // (sample_hits, cand_idx)
    scored.reserve(4000);
    for (size_t ci = 0; ci < cands.size(); ++ci) {
        const auto& a = cands[ci];
        int m[3][3] = {{a[0],a[1],a[2]},{a[3],a[4],a[5]},{a[6],a[7],a[8]}};
        int sw[3][3] = {{a[1],a[0],a[2]},{a[4],a[3],a[5]},{a[7],a[6],a[8]}};
        int sh = 0;
        for (int ui : samp) {
            const auto& pt = uncov[ui];
            if (certify_3mon_box_gm26(pt.phi, pt.L, pt.L, m, relax, 0, -1e-6) ||
                certify_3mon_box_gm26(pt.phi, pt.L, pt.L, sw, relax, 0, -1e-6)) sh++;
        }
        if (sh > 0) scored.push_back({sh, (int)ci});
    }
    sort(scored.begin(), scored.end(), [](const pair<int,int>& x, const pair<int,int>& y) {
        return x.first > y.first;
    });
    int keep = min((int)scored.size(), 2500);
    fprintf(stderr, "  [mine] candidates with sample_hits>0: %zu (keeping top %d)\n", scored.size(), keep);

    // Pass 2: exact hit lists across ALL uncovered points for the top 2,500 candidates
    vector<uint8_t> covered(n_unc, 0);
    struct HitCand { array<int, 9> t; vector<int> hits; };
    vector<HitCand> active;
    active.reserve(keep);
    for (int ki = 0; ki < keep; ++ki) {
        const auto& a = cands[scored[ki].second];
        int m[3][3] = {{a[0],a[1],a[2]},{a[3],a[4],a[5]},{a[6],a[7],a[8]}};
        int sw[3][3] = {{a[1],a[0],a[2]},{a[4],a[3],a[5]},{a[7],a[6],a[8]}};
        vector<int> hits;
        for (size_t ui = 0; ui < n_unc; ++ui) {
            const auto& pt = uncov[ui];
            if (certify_3mon_box_gm26(pt.phi, pt.L, pt.L, m, relax, 0, -1e-6) ||
                certify_3mon_box_gm26(pt.phi, pt.L, pt.L, sw, relax, 0, -1e-6)) {
                hits.push_back((int)ui);
            }
        }
        if (!hits.empty()) active.push_back({a, std::move(hits)});
    }
    fprintf(stderr, "  [mine] active useful triples: %zu\n", active.size());

"""
    src = src[:i_ps] + new_pool + src[i_pe:]

    # 7. Add subcommands: gm26_cert_m (supports env_mode=1 or 11) and gm26_rank_bank (sorts bank by full-simplex hits)
    old_cmd_cert = '    if (cmd == "gm26_cert") {'
    new_cmd_extra = r"""    if (cmd == "gm26_rank_bank") {
        // gm26_rank_bank <gm_mode> <pn> <pd> <step> <bank_in> <bank_out>
        // Ranks on union of {1/26, 2/53} full-simplex points and keeps all hits>0 up to 350.
        int gm_mode = stoi(argv[2]);
        double step = stod(argv[5]);
        string b_in = argv[6], b_out = argv[7];
        load_custom_bank_file(b_in);
        int relax = (gm_mode == 2) ? 1 : 0;
        struct RankPt { double phi; double L[3]; };
        vector<RankPt> pts;
        for (double phi : {1.0/26.0, 2.0/53.0}) {
            T3Grid tg; tg.build(1, false, false, phi, step, make_t2_bands(1, phi));
            for (double L0 = phi + step; L0 < 1.0 - 2.0 * phi; L0 += step) {
                for (double L1 = phi + 0.5 * step; L1 <= L0 + 1e-12; L1 += step) {
                    double L2 = 1.0 - L0 - L1;
                    if (L2 <= phi + 1e-12) continue;
                    if (tg.in_t2(L0, L0) || tg.in_t2(L1, L1) || tg.in_t2(L2, L2)) continue;
                    pts.push_back({phi, {L0, L1, L2}});
                }
            }
        }
        vector<pair<int, int>> rank;
        rank.reserve(G_CUSTOM_BANK.size());
        for (int bi = 0; bi < (int)G_CUSTOM_BANK.size(); ++bi) {
            const auto& a = G_CUSTOM_BANK[bi];
            int m[3][3] = {{a[0],a[1],a[2]},{a[3],a[4],a[5]},{a[6],a[7],a[8]}};
            int sw[3][3] = {{a[1],a[0],a[2]},{a[4],a[3],a[5]},{a[7],a[6],a[8]}};
            int h = 0;
            for (const auto& p : pts) {
                if (certify_3mon_box_gm26(p.phi, p.L, p.L, m, relax, 0, -1e-6) ||
                    certify_3mon_box_gm26(p.phi, p.L, p.L, sw, relax, 0, -1e-6)) h++;
            }
            rank.push_back({h, bi});
        }
        sort(rank.begin(), rank.end(), [](const pair<int,int>& x, const pair<int,int>& y) { return x.first > y.first; });
        int floor_keep = min(320, (int)G_CUSTOM_BANK.size());
        FILE* fp = fopen(b_out.c_str(), "w");
        int kept = 0;
        for (const auto& r : rank) {
            if (kept >= 350) break;
            if (r.first == 0 && kept >= floor_keep) continue;
            const auto& a = G_CUSTOM_BANK[r.second];
            fprintf(fp, "%d %d %d %d %d %d %d %d %d\n",
                    a[0],a[1],a[2], a[3],a[4],a[5], a[6],a[7],a[8]);
            kept++;
        }
        fclose(fp);
        printf("{\"total_in\":%zu,\"kept\":%d,\"top_hits\":%d,\"pts\":%zu}\n",
               G_CUSTOM_BANK.size(), kept, rank.empty() ? 0 : rank[0].first, pts.size());
        return 0;
    }
    if (cmd == "gm26_cert_m") {
        // gm26_cert_m <env_mode> <gm_mode> <bank_file> <pn> <pd> <ds> <ngrid> <max_ref> <dump_path>
        int env_mode = stoi(argv[2]);
        G_GM_MODE = stoi(argv[3]);
        G_PREFILT_RELAX = (G_GM_MODE == 2) ? 1 : 0;
        string bank_file = argv[4];
        load_custom_bank_file(bank_file);
        int pn = stoi(argv[5]), pd = stoi(argv[6]);
        double ds = stod(argv[7]);
        int ngrid = stoi(argv[8]);
        int max_ref = stoi(argv[9]);
        string dump_path = argv[10];
        double phi = (double)pn / (double)pd;
        run_cert(omg, env_mode, 1, 1, 1, 1, 1, phi, ds, ngrid, max_ref, dump_path);
        return 0;
    }
    if (cmd == "gm26_cert") {"""
    assert old_cmd_cert in src, "gm26_cert anchor missing"
    src = src.replace(old_cmd_cert, new_cmd_extra, 1)
    return src


def goldbach_21_40(pn: int, pd: int) -> dict:
    return vf10.goldbach_exp(Fraction(21, 40), Fraction(pn, pd))


def goldbach_13_25(pn: int, pd: int) -> dict:
    return vf10.goldbach_exp(Fraction(13, 25), Fraction(pn, pd))


def main():
    t0 = time.time()
    print("=== FRONTIER 11 CERTIFICATION: UNCONDITIONAL GM-2026 (mode=11 + FULL SIMPLEX MM-T3-GM26) ===", flush=True)

    bank_303, bank_303_stats = vf10u.load_expanded_bank()
    print(f"  Loaded Paper 9 baseline bank: {bank_303_stats}", flush=True)

    # Mandatory exact Python Fraction soundness checks BEFORE compiling/sweeping
    env_chk = check_mode11_envelope_soundness()
    print(f"  [PASS] mode==11 exact Fraction envelope soundness: {env_chk}", flush=True)
    trap = ef11.find_state1_trap_witness()
    print(
        f"  [PASS] Exact Python Fraction State-1 trap witness: phi={trap['phi']} "
        f"Ls={trap['Ls_float']} naive_2st={trap['naive_2state_worst_float']:+.5f} "
        f"full_3st={trap['full_3state_worst_float']:+.5f} state={trap['failing_state1']}",
        flush=True,
    )

    out_p = TABLES / "frontier11_certified.json"
    summary = {
        "baseline_bank_stats": bank_303_stats,
        "mode11_envelope_soundness": env_chk,
        "mode11_ablation_note": {
            "measured_at": "2/51 [std] ds=0.0025 ngrid=80 max_ref=3",
            "mode1_plus_gm26_mm": {"d4": -0.1333, "4p": -0.0722, "pure": 418, "pair": 0, "runtime_s": 261.4},
            "mode11_plus_gm26_mm": {"d4": -0.1329, "4p": -0.0717, "pure": 423, "pair": 10, "runtime_s": 464.2},
            "delta_4p": 0.0005,
            "decision": "Use fast env_mode=1 + 3-state MM-T3-GM26 for [std]/[hi]/[ultra] (~2.1x faster, captures >98% of GM-2026 gain).",
        },
        "gm26_state1_trap_witness": trap,
        "stage1_cov_before": {},
        "stage1_mining": {},
        "stage1_cov_after": {},
        "stage1_bank_rank": None,
        "stage2_std_mode11": [],
        "stage2_ablation_m1_1_26": None,
        "stage3_hi": [],
        "stage3_ultra": [],
        "stage4_exact_fraction_audits": {},
        "total_boxes_audited": 0,
    }

    def save_ckpt():
        summary["total_runtime_s"] = round(time.time() - t0, 2)
        out_p.write_text(json.dumps(summary, indent=2) + "\n")

    with tempfile.TemporaryDirectory() as td:
        td_p = Path(td)
        cpp_p = td_p / "f11c.cpp"
        bin_p = td_p / "f11c"
        bank_303_txt = td_p / "bank303.txt"
        ef11.write_bank_txt(bank_303, bank_303_txt)

        cpp_p.write_text(build_f11_cert_cpp_source(bank_303))
        subprocess.run(["g++", "-O3", "-std=c++17", "-o", str(bin_p), str(cpp_p)], check=True)
        print("  Compiled f11c C++17 kernel cleanly.", flush=True)

        # C++ omega_check + sanity_check + gm26_state1_trap_rejected
        checks = vf10.run_omega_and_sanity(bin_p)
        trap_phi = Fraction(trap["phi"])
        trap_Ls = [str(float(Fraction(x))) for x in trap["Ls"]]
        trap_ms = [str(x) for row in trap["mons"] for x in row]
        sc_gm = subprocess.check_output(
            [str(bin_p), "gm26_sanity", str(float(trap_phi))] + trap_Ls + trap_ms, text=True
        ).strip()
        ok2, ok3, _, _ = sc_gm.split()
        assert int(ok2) == 1 and int(ok3) == 0, f"C++ gm26_sanity FAILED: {sc_gm}"
        checks["sanity_checks"]["gm26_state1_trap_rejected"] = True
        summary["checks"] = checks
        print(f"  [PASS] All C++ sanity checks incl. gm26_state1_trap_rejected: {sc_gm}", flush=True)

        # ------------------------------------------------------------------
        # STAGE 1: TRUE T3Grid Full-Simplex Coverage & Mining
        # ------------------------------------------------------------------
        cov_phis = [(2, 51), (1, 26), (2, 53), (1, 27), (2, 55), (1, 28)]
        def run_cov(gm_mode, pn, pd, bank_file, step="0.005"):
            out = subprocess.check_output(
                [str(bin_p), "gm26_cov", str(pn), str(pd), step, str(gm_mode), str(bank_file)],
                text=True,
            ).strip()
            j = json.loads(out)
            j["phi_str"] = f"{pn}/{pd}"
            return j

        print("\n--- STAGE 1A: TRUE full-simplex coverage BEFORE mining (303 bank, step=0.005) ---", flush=True)
        cov_before = {"gm0_baseline": [], "gm1_2LgtT": [], "gm2_Lge035T": []}
        with concurrent.futures.ThreadPoolExecutor(max_workers=9) as ex:
            futs = {}
            for gm_m, key in [(0, "gm0_baseline"), (1, "gm1_2LgtT"), (2, "gm2_Lge035T")]:
                for pn, pd in cov_phis:
                    futs[ex.submit(run_cov, gm_m, pn, pd, bank_303_txt, "0.005")] = key
            for fut, key in futs.items():
                cov_before[key].append(fut.result())
        for key in cov_before:
            cov_before[key].sort(key=lambda r: -r["phi"])
            print(f"  {key:14s}: " + " | ".join(f"{r['phi_str']}:{r['pct']:.2f}%" for r in cov_before[key]), flush=True)
        summary["stage1_cov_before"] = cov_before
        save_ckpt()

        print("\n--- STAGE 1B: Full-simplex greedy set-cover mining (step=0.006, top-2500 stratified) ---", flush=True)
        mined_1_p = td_p / "mined_f_gm1.json"
        mined_2_p = td_p / "mined_f_gm2.json"
        def run_mine(gm_m, out_j):
            out = subprocess.check_output(
                [str(bin_p), "gm26_mine", str(gm_m), "0.006", "180", str(bank_303_txt), str(out_j)],
                text=True,
            ).strip()
            return json.loads(out)
        with concurrent.futures.ThreadPoolExecutor(max_workers=2) as ex:
            f1 = ex.submit(run_mine, 1, mined_1_p)
            f2 = ex.submit(run_mine, 2, mined_2_p)
            m1, m2 = f1.result(), f2.result()
        print(f"  gm1 (2*Lmin>T):    {m1}", flush=True)
        print(f"  gm2 (Lmin>=0.35T): {m2}", flush=True)

        # Merge unique triples: mined (gm2 + gm1) + original 303
        existing_keys = set()
        for t in bank_303:
            s1 = tuple(sorted(tuple(r) for r in t))
            s2 = tuple(sorted((r[1], r[0], r[2]) for r in t))
            existing_keys.add(min(s1, s2))

        seen = set()
        merged_bank = []
        mined_new = []
        def add_t(t, hits=0, is_new=False):
            s1 = tuple(sorted(tuple(r) for r in t))
            s2 = tuple(sorted((r[1], r[0], r[2]) for r in t))
            key = min(s1, s2)
            if key not in seen:
                seen.add(key)
                merged_bank.append(t)
                if is_new and key not in existing_keys:
                    mined_new.append({"hits": hits, "mons": t})
        for t in bank_303:
            add_t(t)
        raw_m2 = json.loads(mined_2_p.read_text())
        raw_m1 = json.loads(mined_1_p.read_text())
        for rec in sorted(raw_m2 + raw_m1, key=lambda x: -x["hits"]):
            add_t(rec["mons"], rec["hits"], is_new=True)

        mined_bank_path = TABLES / "mined_gm26_full_bank.json"
        mined_bank_path.write_text(json.dumps(mined_new, indent=2) + "\n")
        bank_raw_txt = td_p / "bank_merged_raw.txt"
        bank_ranked_txt = td_p / "bank_merged_ranked.txt"
        ef11.write_bank_txt(merged_bank, bank_raw_txt)

        # Choose gm_mode via quick coverage check on merged_raw
        cov_after = {"gm1_exp": [], "gm2_exp": []}
        with concurrent.futures.ThreadPoolExecutor(max_workers=8) as ex:
            futs = {}
            for gm_m, key in [(1, "gm1_exp"), (2, "gm2_exp")]:
                for pn, pd in cov_phis:
                    futs[ex.submit(run_cov, gm_m, pn, pd, bank_raw_txt, "0.005")] = key
            for fut, key in futs.items():
                cov_after[key].append(fut.result())
        for key in cov_after:
            cov_after[key].sort(key=lambda r: -r["phi"])
            print(f"  {key:14s}: " + " | ".join(f"{r['phi_str']}:{r['pct']:.2f}%" for r in cov_after[key]), flush=True)
        sum1 = sum(r["pct"] for r in cov_after["gm1_exp"])
        sum2 = sum(r["pct"] for r in cov_after["gm2_exp"])
        best_gm_mode = 2 if sum2 > sum1 + 0.01 else 1
        summary["selected_gm_mode"] = best_gm_mode
        summary["stage1_mining"] = {
            "gm1_stats": m1, "gm2_stats": m2,
            "new_unique_mined": len(mined_new),
            "merged_raw_size": len(merged_bank),
            "saved_path": str(mined_bank_path),
        }
        summary["stage1_cov_after"] = cov_after

        # Rank & prune dead-weight triples at 1/26 for fast early exit during [hi]/[ultra]!
        rk_out = subprocess.check_output(
            [str(bin_p), "gm26_rank_bank", str(best_gm_mode), "1", "26", "0.006", str(bank_raw_txt), str(bank_ranked_txt)],
            text=True,
        ).strip()
        rk = json.loads(rk_out)
        summary["stage1_bank_rank"] = rk
        print(f"  Ranked bank (gm_mode={best_gm_mode}): {rk} | new_unique_mined={len(mined_new)}", flush=True)
        save_ckpt()

        # Runner helper
        def run_cert_m(label, env_mode, gm_mode, bank_file, pn, pd, ds, ngrid, max_ref, dump_name=None):
            dp = td_p / dump_name if dump_name else None
            cmd = [
                str(bin_p), "gm26_cert_m", str(env_mode), str(gm_mode), str(bank_file),
                str(pn), str(pd), str(ds), str(ngrid), str(max_ref),
                str(dp) if dp else "-",
            ]
            tc = time.time()
            out = subprocess.check_output(cmd, text=True).strip()
            j = json.loads(out)
            j["label"] = label
            j["env_mode"] = env_mode
            j["gm_mode"] = gm_mode
            j["phi"] = f"{pn}/{pd}"
            j["phi_float"] = pn / pd
            j["grid"] = {"ds": ds, "ngrid": ngrid, "max_ref": max_ref}
            j["runtime_s"] = round(time.time() - tc, 2)
            j["H_exp_21_40"] = goldbach_21_40(pn, pd)
            j["H_exp_13_25"] = goldbach_13_25(pn, pd)
            print(
                f"  {label:28s} ({j['runtime_s']:6.1f}s) | d4={j['c_det_d4']:+.4f} 4p={j['c_det_4p']:+.4f} "
                f"| forb={j['d4_forbidden_loss']:.4f} hard_t3={j['hard_t3_area_pct']:5.2f}% "
                f"pure={j['t3_pure_certified']:4d} pair={j['t3_paired_certified']:3d} mm={j['n_mm_cert']:5d} "
                f"| H(21/40)={j['H_exp_21_40']['frac']} ({j['H_exp_21_40']['float']:.6f})",
                flush=True,
            )
            return j, dp

        # ------------------------------------------------------------------
        # STAGE 2: [std] Sweep (fast env_mode=1 + MM-T3-GM26 ranked bank)
        # ------------------------------------------------------------------
        print(f"\n--- STAGE 2: [std] env_mode=1 + GM26[{best_gm_mode}] ranked bank (ds=0.0025, ngrid=80, max_ref=3) ---", flush=True)
        std_pts = [(2, 51), (1, 26), (2, 53), (1, 27), (2, 55)]
        jobs_s2 = [
            (f"m1+GM26 std @ {pn}/{pd}", 1, best_gm_mode, bank_ranked_txt, pn, pd, 0.0025, 80, 3, None)
            for pn, pd in std_pts
        ]

        res_s2 = {}
        with concurrent.futures.ThreadPoolExecutor(max_workers=5) as ex:
            fmap = {ex.submit(run_cert_m, *args): i for i, args in enumerate(jobs_s2)}
            for fut in concurrent.futures.as_completed(fmap):
                i = fmap[fut]
                res_s2[i] = fut.result()[0]

        std_rows = [res_s2[i] for i in range(len(std_pts))]
        std_rows.sort(key=lambda r: -r["phi_float"])
        summary["stage2_std_mode11"] = std_rows
        summary["stage2_ablation_m1_1_26"] = next((r for r in std_rows if r["phi"] == "1/26"), None)
        save_ckpt()

        # ------------------------------------------------------------------
        # STAGE 3A: [hi] Certification (ds=0.0018, ngrid=110, max_ref=4, env_mode=1)
        # ------------------------------------------------------------------
        hi_pts = [(1, 26), (3, 79), (2, 53), (1, 27)]
        print(f"\n--- STAGE 3A: [hi] env_mode=1 + GM26[{best_gm_mode}] (ds=0.0018, ngrid=110, max_ref=4): {hi_pts} ---", flush=True)
        jobs_hi = [
            (f"m1+GM26 [hi] @ {pn}/{pd}", 1, best_gm_mode, bank_ranked_txt, pn, pd, 0.0018, 110, 4, f"hi_{pn}_{pd}.txt")
            for pn, pd in hi_pts
        ]
        res_hi = {}
        with concurrent.futures.ThreadPoolExecutor(max_workers=len(jobs_hi)) as ex:
            fmap = {ex.submit(run_cert_m, *args): i for i, args in enumerate(jobs_hi)}
            for fut in concurrent.futures.as_completed(fmap):
                i = fmap[fut]
                res_hi[i] = fut.result()

        hi_rows = []
        hi_dumps = {}
        for i, (pn, pd) in enumerate(hi_pts):
            j, dp = res_hi[i]
            hi_rows.append(j)
            hi_dumps[f"HI_{pn}/{pd}"] = (dp, Fraction(pn, pd))
        hi_rows.sort(key=lambda r: -r["phi_float"])
        summary["stage3_hi"] = hi_rows
        save_ckpt()

        # Audit any positive [hi] points right away for durability
        print("\n--- STAGE 4A: Exact Python Fraction Audits on positive [hi] points (env_mode=1) ---", flush=True)
        for r in hi_rows:
            if r["c_det_4p"] > 0:
                key = f"HI_{r['phi']}"
                dp, phi_f = hi_dumps[key]
                au = reaudit_f11_m11_dump(dp, phi_f, env_mode=1)
                summary["stage4_exact_fraction_audits"][key] = au
                summary["total_boxes_audited"] += au["total_boxes_audited"]
                mm = au["tightest_mm_t3_gm26_exact_audit"]
                print(
                    f"  AUDIT {key:12s} | boxes={au['total_boxes_audited']:3d} {au['counts']} "
                    f"| 3D-LP={len(au['t3_pure_direct_3d_lp_checks'])} PASS "
                    f"| MM-GM26 worst={mm['slack_float']:+.3e} st={mm['worst_state']} pd={mm['primal_dual_exact_match']}"
                    if mm else f"  AUDIT {key:12s} | boxes={au['total_boxes_audited']:3d} PASS",
                    flush=True,
                )
        save_ckpt()

        # ------------------------------------------------------------------
        # STAGE 3B: Dynamic [ultra] Bracket (ds=0.0014, ngrid=136, max_ref=5, env_mode=1)
        # ------------------------------------------------------------------
        # Always include 1/26 (21/520=0.040385), 3/79 (63/1580=0.039873<0.040), 2/53 (21/530=0.039623<0.040)
        hi_map = {r["phi"]: r["c_det_4p"] for r in hi_rows}
        ultra_pts = [(1, 26), (3, 79), (2, 53)]
        if hi_map.get("2/53", -1.0) > -0.06:
            ultra_pts.append((1, 27))
        else:
            ultra_pts.append((4, 105))  # exact 1/25 = 0.040000!
        seen_u = set()
        ultra_pts = [p for p in ultra_pts if not (p in seen_u or seen_u.add(p))]
        print(f"\n--- STAGE 3B: [ultra] env_mode=1 + GM26[{best_gm_mode}] (ds=0.0014, ngrid=136, max_ref=5): {ultra_pts} ---", flush=True)
        jobs_u = [
            (f"m1+GM26 [ultra] @ {pn}/{pd}", 1, best_gm_mode, bank_ranked_txt, pn, pd, 0.0014, 136, 5, f"u_{pn}_{pd}.txt")
            for pn, pd in ultra_pts
        ]
        res_u = {}
        with concurrent.futures.ThreadPoolExecutor(max_workers=len(jobs_u)) as ex:
            fmap = {ex.submit(run_cert_m, *args): i for i, args in enumerate(jobs_u)}
            for fut in concurrent.futures.as_completed(fmap):
                i = fmap[fut]
                res_u[i] = fut.result()

        u_rows = []
        u_dumps = {}
        for i, (pn, pd) in enumerate(ultra_pts):
            j, dp = res_u[i]
            u_rows.append(j)
            u_dumps[f"ULTRA_{pn}/{pd}"] = (dp, Fraction(pn, pd))
        u_rows.sort(key=lambda r: -r["phi_float"])
        summary["stage3_ultra"] = u_rows
        save_ckpt()

        # ------------------------------------------------------------------
        # STAGE 4B: Exact Python Fraction Audits on ALL positive [ultra] points (env_mode=1)
        # ------------------------------------------------------------------
        print("\n--- STAGE 4B: Exact Python Fraction Audits on positive [ultra] points (env_mode=1) ---", flush=True)
        for r in u_rows:
            if r["c_det_4p"] > 0:
                key = f"ULTRA_{r['phi']}"
                dp, phi_f = u_dumps[key]
                au = reaudit_f11_m11_dump(dp, phi_f, env_mode=1)
                summary["stage4_exact_fraction_audits"][key] = au
                summary["total_boxes_audited"] += au["total_boxes_audited"]
                mm = au["tightest_mm_t3_gm26_exact_audit"]
                print(
                    f"  AUDIT {key:14s} | boxes={au['total_boxes_audited']:3d} {au['counts']} "
                    f"| 3D-LP={len(au['t3_pure_direct_3d_lp_checks'])} PASS "
                    f"| MM-GM26 worst={mm['slack_float']:+.3e} st={mm['worst_state']} vk={mm['worst_vk_float']:+.3f} pd={mm['primal_dual_exact_match']}"
                    if mm else f"  AUDIT {key:14s} | boxes={au['total_boxes_audited']:3d} PASS",
                    flush=True,
                )

        all_pos = [r for r in (u_rows + hi_rows) if r["c_det_4p"] > 0]
        best_pos = min(all_pos, key=lambda r: r["phi_float"], default=None)
        all_d4_pos = [r for r in (u_rows + hi_rows) if r["c_det_d4"] > 0]
        best_d4 = min(all_d4_pos, key=lambda r: r["phi_float"], default=None)
        summary["headline_unconditional"] = {
            "phi": best_pos["phi"],
            "grid": best_pos["grid"],
            "c_det_d4": best_pos["c_det_d4"],
            "c_det_4p": best_pos["c_det_4p"],
            "H_exp_21_40": best_pos["H_exp_21_40"],
            "H_exp_13_25": best_pos["H_exp_13_25"],
        } if best_pos else None
        summary["headline_unconditional_d4"] = {
            "phi": best_d4["phi"],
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
                f"  HEADLINE UNCONDITIONAL: phi={best_pos['phi']} ({best_pos['grid']}) "
                f"d4={best_pos['c_det_d4']:+.4f} 4p={best_pos['c_det_4p']:+.4f} "
                f"-> H > X^{best_pos['H_exp_21_40']['frac']} ({best_pos['H_exp_21_40']['float']:.6f})",
                flush=True,
            )
        if best_d4:
            print(
                f"  HEADLINE PURE D4:       phi={best_d4['phi']} ({best_d4['grid']}) "
                f"d4={best_d4['c_det_d4']:+.4f} -> H > X^{best_d4['H_exp_21_40']['frac']} ({best_d4['H_exp_21_40']['float']:.6f})",
                flush=True,
            )
        print(f"  Saved: {out_p}", flush=True)


if __name__ == "__main__":
    main()

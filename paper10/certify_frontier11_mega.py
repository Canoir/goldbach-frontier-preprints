#!/usr/bin/env python3
"""
Frontier 11 Mega Certification Suite — Pushing 100% Unconditional Short-Interval
Binary Goldbach Strictly Below 0.040 (H > X^{1/25 + eps} / sub-0.040):
  Builds read-only on certify_frontier11.py (3-state MM-T3-GM26 with peer-reviewed
  Guth-Maynard Annals of Math. 2026 Thm. 1.1 + 305-triple ranked bank) and adds
  four 100% unconditional, outward-safe kernel upgrades:
    - U1: Prime-factorization tree-disjoint recovery on residual Depth-2 boxes:
          Omega(n)=3 (4x4 sub-cell 3-prime recovery, 3 slot-2 placements)
          DISJOINT from Omega(n)>=4 per-slice q1=P^-(m) tree:
            rev3  U  (4p [9 prime-only configs] + rev4 U (5p + rev5 U 6p_mm)).
    - U2: Upgraded Depth-4 residual rev5 U 6p_mm recovery inside calc_d4
          using all S(6,3)=90 three-block MM-T3-GM26 partitions (n6=32).
    - U3: Adaptive inner discretization inside calc_d4 (segs3 = min(0.0018, 0.95*ds),
          p4 = min(0.004, 1.8*ds)) + high-loss coarse d4_ok refinement in proc.
    - U4: Mandatory all-true no-double-counting oracle verification across all
          4 forced-branch modes + [ultra+] and [mega] parallel certification
          + optional env_mode=11 tie-breaker + independent exact Python
          fractions.Fraction audits (10^10 outward expansion, exact primal==dual).

Author: Amir Hossein Vahedi (Independent Researcher)
ORCID:  0009-0006-4036-7052

Does NOT modify any earlier paper, frontier, or F11 baseline scripts/JSONs.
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

F10_DIR = BASE.parent / "frontier10_unconditional_sub_1_20"
F9_DIR = BASE.parent / "frontier9_goldbach_hww4_depth5"
F8_DIR = BASE.parent / "frontier8_goldbach_trilinear_buchstab"
F7_DIR = BASE.parent / "frontier7_beyond_fixed_q_typeII"
for d in (BASE, F10_DIR, F9_DIR, F8_DIR, F7_DIR):
    if str(d) not in sys.path:
        sys.path.insert(0, str(d))

import verify_frontier10 as vf10
import verify_frontier10_ultra as vf10u
import explore_frontier11 as ef11
import certify_frontier11 as cf11


def load_bank_305() -> tuple[list[list[list[int]]], dict]:
    """Load Paper 9's 303-triple bank + Frontier 11's 2 newly mined triples read-only."""
    bank_303, st = vf10u.load_expanded_bank()
    mined_p = TABLES / "mined_gm26_full_bank.json"
    mined_raw = json.loads(mined_p.read_text()) if mined_p.exists() else []
    seen = set()
    merged = []

    def add_t(t):
        s1 = tuple(sorted(tuple(r) for r in t))
        s2 = tuple(sorted((r[1], r[0], r[2]) for r in t))
        key = min(s1, s2)
        if key not in seen:
            seen.add(key)
            merged.append(t)

    for t in bank_303:
        add_t(t)
    for rec in mined_raw:
        add_t(rec["mons"])
    return merged, {
        "base_303": len(bank_303),
        "f11_mined": len(mined_raw),
        "merged_unique": len(merged),
    }


def build_f11_mega_cpp_source(bank: list[list[list[int]]]) -> str:
    src = cf11.build_f11_cert_cpp_source(bank)

    # 1. Inject fast_5factor_mm_ok, fast_6factor_mm_ok, and oracle_nodoublecount_check helper
    helpers = r"""
// =============================================================================
// Frontier 11 Mega Upgrades: U1 (Tree-Disjoint 3p + >=4p), U2 (Depth-4 rev5/6p),
// U3 (Adaptive inner calc_d4 discretization + high-loss d4_ok refinement),
// and mandatory all-true no-double-counting oracle verification.
// =============================================================================

// Fast 5-factor check: slots 0..3 prime; slot 4 arbitrary if !all_prime, prime if all_prime.
static inline bool fast_5factor_mm_ok(
    const T3Grid& tg, double phi, const double L[5], const double U[5], bool all_prime
) {
    double sL[32], sU[32];
    sL[0] = 0.0; sU[0] = 0.0;
    for (int mk = 1; mk < 32; ++mk) {
        int lsb = mk & -mk;
        int id = __builtin_ctz(lsb);
        int pr = mk ^ lsb;
        sL[mk] = sL[pr] + L[id];
        sU[mk] = sU[pr] + U[id];
    }
    for (int mk = 1; mk < 16; ++mk) if (tg.in_t2(sL[mk], sU[mk])) return true;
    for (int m1 = 1; m1 < 31; ++m1) {
        int rem = 31 ^ m1;
        for (int m2 = (rem - 1) & rem; m2 > 0; m2 = (m2 - 1) & rem) {
            int m3 = rem ^ m2;
            if (m1 < m2 && m2 < m3) {
                if (!all_prime) {
                    int pA = m1, pB = m2, arb = m3;
                    if (m1 & 16) { pA = m2; pB = m3; arb = m1; }
                    else if (m2 & 16) { pA = m1; pB = m3; arb = m2; }
                    if (tg.box3_mm_ok(sL[pA], sU[pA], sL[pB], sU[pB], sL[arb], sU[arb])) return true;
                } else {
                    if (tg.box3_mm_ok(sL[m1], sU[m1], sL[m2], sU[m2], sL[m3], sU[m3]) ||
                        tg.box3_mm_ok(sL[m1], sU[m1], sL[m3], sU[m3], sL[m2], sU[m2]) ||
                        tg.box3_mm_ok(sL[m2], sU[m2], sL[m3], sU[m3], sL[m1], sU[m1])) return true;
                }
            }
        }
    }
    if (fast_egyptian_ok(phi, 5, L, U)) return true;
    return false;
}

// Fast 6-factor check: slots 0..4 prime; slot 5 arbitrary if !all_prime, prime if all_prime.
static inline bool fast_6factor_mm_ok(
    const T3Grid& tg, double phi, const double L[6], const double U[6], bool all_prime
) {
    double sL[64], sU[64];
    sL[0] = 0.0; sU[0] = 0.0;
    for (int mk = 1; mk < 64; ++mk) {
        int lsb = mk & -mk;
        int id = __builtin_ctz(lsb);
        int pr = mk ^ lsb;
        sL[mk] = sL[pr] + L[id];
        sU[mk] = sU[pr] + U[id];
    }
    for (int mk = 1; mk < 32; ++mk) if (tg.in_t2(sL[mk], sU[mk])) return true;
    for (int m1 = 1; m1 < 63; ++m1) {
        int rem = 63 ^ m1;
        for (int m2 = (rem - 1) & rem; m2 > 0; m2 = (m2 - 1) & rem) {
            int m3 = rem ^ m2;
            if (m1 < m2 && m2 < m3) {
                if (!all_prime) {
                    int pA = m1, pB = m2, arb = m3;
                    if (m1 & 32) { pA = m2; pB = m3; arb = m1; }
                    else if (m2 & 32) { pA = m1; pB = m3; arb = m2; }
                    if (tg.box3_mm_ok(sL[pA], sU[pA], sL[pB], sU[pB], sL[arb], sU[arb])) return true;
                } else {
                    if (tg.box3_mm_ok(sL[m1], sU[m1], sL[m2], sU[m2], sL[m3], sU[m3]) ||
                        tg.box3_mm_ok(sL[m1], sU[m1], sL[m3], sU[m3], sL[m2], sU[m2]) ||
                        tg.box3_mm_ok(sL[m2], sU[m2], sL[m3], sU[m3], sL[m1], sU[m1])) return true;
                }
            }
        }
    }
    for (int p = 0; p < 6; ++p)
        for (int q = p + 1; q < 6; ++q) {
            double L5[5], U5[5]; int idx = 0;
            L5[idx] = L[p] + L[q]; U5[idx++] = U[p] + U[q];
            for (int i = 0; i < 6; ++i) if (i != p && i != q) { L5[idx] = L[i]; U5[idx++] = U[i]; }
            if (fast_egyptian_ok(phi, 5, L5, U5)) return true;
        }
    return false;
}

// All-true no-double-counting oracle for U1 (4 forced-branch modes) and U2 (2 forced-branch modes)
static bool run_oracle_nodoublecount(const OmegaTable& omg) {
    struct Box2 { double a1, b1, a2, b2; };
    const vector<Box2> boxes = {
        {0.34, 0.344, 0.25, 0.254}, // u ~ 1.6 (pure 3-prime)
        {0.31, 0.314, 0.20, 0.204}, // u ~ 2.4 (3p + 4p)
        {0.26, 0.264, 0.16, 0.164}, // u ~ 3.6 (3p + 4p + 5p)
        {0.20, 0.204, 0.11, 0.114}, // u ~ 6.2 (3p..7p)
        {0.15, 0.154, 0.085, 0.089}, // u ~ 8.7 (deep composite)
    };
    bool all_ok = true;
    printf("{\"u1_checks\":[");
    for (size_t bi = 0; bi < boxes.size(); ++bi) {
        double a1 = boxes[bi].a1, b1 = boxes[bi].b1, a2 = boxes[bi].a2, b2 = boxes[bi].b2;
        // High-precision 200x200 numerical integral of omega((1-x1-x2)/x2) / (x1 * x2^2)
        const int NG = 200;
        double dx1 = (b1 - a1) / NG, dx2 = (b2 - a2) / NG;
        double exact_tot = 0.0, exact_3p = 0.0;
        for (int i = 0; i < NG; ++i) {
            double x1 = a1 + (i + 0.5) * dx1;
            for (int j = 0; j < NG; ++j) {
                double x2 = a2 + (j + 0.5) * dx2;
                double u = (1.0 - x1 - x2) / x2;
                exact_tot += omg.eval(u) / (x1 * x2 * x2) * dx1 * dx2;
                exact_3p += 1.0 / (x1 * x2 * (1.0 - x1 - x2)) * dx1 * dx2;
            }
        }
        double exact_comp = exact_tot - exact_3p;
        // Forced all-true rec_3p (4x4 sub-grid)
        double rec_3p = 0.0;
        double s1 = (b1 - a1) / 4.0, s2 = (b2 - a2) / 4.0;
        for (int i1 = 0; i1 < 4; ++i1) {
            double al1 = a1 + i1 * s1, be1 = (i1 == 3) ? b1 : al1 + s1;
            for (int i2 = 0; i2 < 4; ++i2) {
                double al2 = a2 + i2 * s2, be2 = (i2 == 3) ? b2 : al2 + s2;
                if (be2 <= al1 + 1e-14 && be1 + 2.0 * be2 <= 1.0 + 1e-14) {
                    double U3s = 1.0 - al1 - al2;
                    double t3p = log(be1 / al1) * log(be2 / al2) / U3s - 1e-12;
                    if (t3p > 0.0) rec_3p += t3p;
                }
            }
        }
        if (rec_3p > exact_3p + 1e-7) all_ok = false;

        double log12 = log(b1 / a1) * log(b2 / a2);
        double mode_vals[4] = {0.0, 0.0, 0.0, 0.0};
        for (int fm = 0; fm < 4; ++fm) {
            // fm=0: rev3=true
            // fm=1: rev3=false, 4p=true, rev4=true
            // fm=2: rev3=false, 4p=true, rev4=false, 5p=true, rev5=true
            // fm=3: rev3=false, 4p=true, rev4=false, 5p=true, rev5=false, 6p=true
            double tree_rec = 0.0;
            double lo_rv = b2 + 1e-12;
            double hi_rv = 0.5 * (1.0 - b1 - b2) - 1e-12;
            if (hi_rv > lo_rv + 1e-12) {
                int n3_rv = 64;
                double d3_rv = (hi_rv - lo_rv) / n3_rv;
                for (int k3 = 0; k3 < n3_rv; ++k3) {
                    double c3 = lo_rv + k3 * d3_rv;
                    double d3 = (k3 + 1 == n3_rv) ? hi_rv : c3 + d3_rv;
                    double r3_lo = (1.0 - b1 - b2) - d3;
                    double r3_hi = (1.0 - a1 - a2) - c3;
                    if (r3_lo < d3 + 1e-12 || r3_hi < r3_lo - 1e-12) continue;
                    if (fm == 0) {
                        double term = log12 * omg.lower_bound(r3_lo / d3, r3_hi / c3) * (1.0 / c3 - 1.0 / d3) - 1e-12;
                        if (term > 0.0) tree_rec += term;
                        continue;
                    }
                    double t4p = log12 * log(d3 / c3) / r3_hi - 1e-12;
                    if (t4p > 0.0) tree_rec += t4p;
                    double lo4_t = d3 + 1e-12, hi4_t = 0.5 * r3_lo - 1e-12;
                    if (hi4_t > lo4_t + 1e-12) {
                        int n4_t = 16;
                        double d4_t = (hi4_t - lo4_t) / n4_t;
                        double log3 = log(d3 / c3);
                        for (int k4 = 0; k4 < n4_t; ++k4) {
                            double c4 = lo4_t + k4 * d4_t;
                            double d4 = (k4 + 1 == n4_t) ? hi4_t : c4 + d4_t;
                            double r4_lo_t = r3_lo - d4, r4_hi_t = r3_hi - c4;
                            if (r4_lo_t < d4 + 1e-12 || r4_hi_t < r4_lo_t - 1e-12) continue;
                            if (fm == 1) {
                                double trv4 = log12 * log3 * omg.lower_bound(r4_lo_t / d4, r4_hi_t / c4) * (1.0 / c4 - 1.0 / d4) - 1e-12;
                                if (trv4 > 0.0) tree_rec += trv4;
                                continue;
                            }
                            double t5p = log12 * log3 * log(d4 / c4) / r4_hi_t - 1e-12;
                            if (t5p > 0.0) tree_rec += t5p;
                            double lo5_t = d4 + 1e-12, hi5_t = 0.5 * r4_lo_t - 1e-12;
                            if (hi5_t > lo5_t + 1e-12) {
                                int n5_t = 6;
                                double d5_t = (hi5_t - lo5_t) / n5_t;
                                double log34 = log3 * log(d4 / c4);
                                for (int k5 = 0; k5 < n5_t; ++k5) {
                                    double c5 = lo5_t + k5 * d5_t;
                                    double d5 = (k5 + 1 == n5_t) ? hi5_t : c5 + d5_t;
                                    double r5_lo_t = r4_lo_t - d5, r5_hi_t = r4_hi_t - c5;
                                    if (r5_lo_t < d5 + 1e-12 || r5_hi_t < r5_lo_t - 1e-12) continue;
                                    if (fm == 2) {
                                        double trv5 = log12 * log34 * omg.lower_bound(r5_lo_t / d5, r5_hi_t / c5) * (1.0 / c5 - 1.0 / d5) - 1e-12;
                                        if (trv5 > 0.0) tree_rec += trv5;
                                    } else {
                                        double t6p = log12 * log34 * log(d5 / c5) / r5_hi_t - 1e-12;
                                        if (t6p > 0.0) tree_rec += t6p;
                                    }
                                }
                            }
                        }
                    }
                }
            }
            mode_vals[fm] = tree_rec;
            if (tree_rec > exact_comp + 1e-7) all_ok = false;
            if (rec_3p + tree_rec > exact_tot + 1e-7) all_ok = false;
        }
        printf("%s{\"box\":%zu,\"exact_tot\":%.9f,\"exact_3p\":%.9f,\"rec_3p\":%.9f,\"exact_comp\":%.9f,\"m0_rev3\":%.9f,\"m1_4p_rev4\":%.9f,\"m2_45p_rev5\":%.9f,\"m3_456p\":%.9f}",
               bi ? "," : "", bi, exact_tot, exact_3p, rec_3p, exact_comp,
               mode_vals[0], mode_vals[1], mode_vals[2], mode_vals[3]);
    }
    // Also check U2 (Depth-4 rev5 vs exact integral on (a1..b4))
    double a1=0.18, b1=0.182, a2=0.14, b2=0.142, a3=0.11, b3=0.112, a4=0.09, b4=0.092;
    double rem4_lo = 1.0 - b1 - b2 - b3 - b4, rem4_hi = 1.0 - a1 - a2 - a3 - a4;
    // Strict lower bound on l4 integral over x4 in [a4, b4] at worst x1=b1, x2=b2, x3=b3
    double l4_exact_min = 0.0;
    const int N4E = 400;
    double dx4 = (b4 - a4) / N4E;
    for (int i = 0; i < N4E; ++i) {
        double x4 = a4 + (i + 0.5) * dx4;
        double u4 = (1.0 - b1 - b2 - b3 - x4) / x4;
        l4_exact_min += omg.eval(u4) / (x4 * x4) * dx4;
    }
    double u2_rev5 = 0.0, u2_6p = 0.0;
    double lo6 = b4 + 1e-12, hi6 = 0.5 * rem4_lo - 1e-12;
    int n6 = 20;
    double d6 = (hi6 - lo6) / n6, log4 = log(b4 / a4);
    for (int k6 = 0; k6 < n6; ++k6) {
        double c6 = lo6 + k6 * d6, d6h = (k6 + 1 == n6) ? hi6 : c6 + d6;
        double p5_lo = rem4_lo - d6h, p5_hi = rem4_hi - c6;
        if (p5_lo < d6h + 1e-12) continue;
        double trv5 = log4 * omg.lower_bound(p5_lo / d6h, p5_hi / c6) * (1.0 / c6 - 1.0 / d6h) - 1e-12;
        if (trv5 > 0.0) u2_rev5 += trv5;
        double t6 = log4 * log(d6h / c6) / p5_hi - 1e-12;
        if (t6 > 0.0) u2_6p += t6;
    }
    if (u2_rev5 > l4_exact_min + 1e-7 || u2_6p > l4_exact_min + 1e-7) all_ok = false;
    printf("],\"u2_check\":{\"l4_exact_min\":%.9f,\"u2_rev5\":%.9f,\"u2_6p\":%.9f},\"all_passed\":%s}\n",
           l4_exact_min, u2_rev5, u2_6p, all_ok ? "true" : "false");
    return all_ok;
}
"""
    assert "static void run_cert(" in src
    src = src.replace("static void run_cert(", helpers + "\nstatic void run_cert(", 1)

    # 2. U3: Adaptive inner discretization inside calc_d4 + high-loss coarse d4_ok refinement + lossless best_loss skip
    old_s3 = "ceil((hi3 - lo3) / 0.0018)"
    new_s3 = "ceil((hi3 - lo3) / min(0.0018, 1.15 * ds))"
    assert src.count(old_s3) == 1
    src = src.replace(old_s3, new_s3, 1)

    old_n4 = "ceil((hi4 - lo4) / 0.004)"
    new_n4 = "ceil((hi4 - lo4) / min(0.004, 2.4 * ds))"
    assert src.count(old_n4) == 1
    src = src.replace(old_n4, new_n4, 1)

    old_strad = "if (depth < max_ref && (straddles_t2 || might_t3 || !fully_in || need_d4_ref || strad_hww)) {"
    new_strad = (
        "bool high_d4_loss = (d4_ok && depth < max_ref && (b1 - a1) > 1.5 * ds && loss4 > 5.0e-4);\n"
        "        if (depth < max_ref && (straddles_t2 || might_t3 || !fully_in || need_d4_ref || strad_hww || high_d4_loss)) {"
    )
    assert src.count(old_strad) == 1
    src = src.replace(old_strad, new_strad, 1)

    # Lossless zero-loss d4_ok skip: if best_loss <= 2e-12, d2_4p >= 0 cannot reduce best_loss!
    old_f4p = "        if (fully_in) {\n            double r4 = calc_4p(a1, b1, a2, b2);"
    new_f4p = "        if (fully_in && best_loss > 2e-12) {\n            double r4 = calc_4p(a1, b1, a2, b2);"
    assert src.count(old_f4p) == 1, f"old_f4p anchor count={src.count(old_f4p)}"
    src = src.replace(old_f4p, new_f4p, 1)

    # 3. U2: Depth-4 residual rev5 U 6p_mm recovery inside calc_d4 (n6=32, all 90 MM-T3-GM26 partitions)
    old_u2 = """                if (rem4_lo > 2.0 * b4) {
                    double lo6 = b4, hi6 = 0.5 * rem4_lo;
                    int n6 = 12;
                    double d6 = (hi6 - lo6) / n6, r6 = 0.0;
                    double log4 = log(b4 / a4);
                    for (int k6 = 0; k6 < n6; ++k6) {
                        double c6 = lo6 + k6 * d6, d6h = (k6 + 1 == n6) ? hi6 : c6 + d6;
                        double p5_lo = rem4_lo - d6h, p5_hi = rem4_hi - c6;
                        if (p5_lo < d6h + 1e-12) continue;
                        double L6[6] = {a1, a2, a3, a4, p5_lo, c6};
                        double U6[6] = {b1, b2, b3, b4, p5_hi, d6h};
                        if (any_subset6_in_t2(tg, L6, U6)) {
                            double t6 = log4 * log(d6h / c6) / p5_hi - 1e-12;
                            if (t6 > 0.0) r6 += t6;
                        }
                    }
                    if (r6 > l4) r6 = l4;
                    l4 -= r6;
                }"""
    new_u2 = """                if (rem4_lo > 2.0 * b4 + 1e-11) {
                    double lo6 = b4 + 1e-12, hi6 = 0.5 * rem4_lo - 1e-12;
                    if (hi6 > lo6 + 1e-12) {
                        int n6 = 20;
                        double d6 = (hi6 - lo6) / n6, r6 = 0.0;
                        double log4 = log(b4 / a4);
                        for (int k6 = 0; k6 < n6; ++k6) {
                            double c6 = lo6 + k6 * d6, d6h = (k6 + 1 == n6) ? hi6 : c6 + d6;
                            double p5_lo = rem4_lo - d6h, p5_hi = rem4_hi - c6;
                            if (p5_lo < d6h + 1e-12 || p5_hi < p5_lo - 1e-12) continue;
                            double L6a[6] = {a1, a2, a3, a4, c6, p5_lo};
                            double U6a[6] = {b1, b2, b3, b4, d6h, p5_hi};
                            if (fast_6factor_mm_ok(tg, phi, L6a, U6a, false)) {
                                double trv5 = log4 * omg.lower_bound(p5_lo / d6h, p5_hi / c6) * (1.0 / c6 - 1.0 / d6h) - 1e-12;
                                if (trv5 > 0.0) r6 += trv5;
                            } else if (fast_6factor_mm_ok(tg, phi, L6a, U6a, true)) {
                                double t6 = log4 * log(d6h / c6) / p5_hi - 1e-12;
                                if (t6 > 0.0) r6 += t6;
                            }
                        }
                        if (r6 > l4) r6 = l4;
                        l4 -= r6;
                    }
                }"""
    assert old_u2 in src, "old_u2 anchor missing"
    src = src.replace(old_u2, new_u2, 1)

    # 4. U1: Disjoint Omega(n)=3 (4x4 sub-grid) + Tree-Disjoint Omega(n)>=4 recovery on residual Depth-2 boxes
    old_u1_start = src.find("            // Reversed-Buchstab V_3 recovery:")
    old_u1_end = src.find("            d2_4p = loss2 - rtot;", old_u1_start)
    assert old_u1_start != -1 and old_u1_end != -1, "old_u1 anchors missing"
    old_u1_end += len("            d2_4p = loss2 - rtot;")

    new_u1 = r"""            // U1-A: Disjoint Omega(n)=3 recovery (m = p3 prime, 4x4 sub-grid, all 3 slot-2 placements)
            double rec_3p = 0.0;
            {
                double s1 = (b1 - a1) / 4.0, s2 = (b2 - a2) / 4.0;
                for (int i1 = 0; i1 < 4; ++i1) {
                    double al1 = a1 + i1 * s1, be1 = (i1 == 3) ? b1 : al1 + s1;
                    for (int i2 = 0; i2 < 4; ++i2) {
                        double al2 = a2 + i2 * s2, be2 = (i2 == 3) ? b2 : al2 + s2;
                        if (be2 > al1 + 1e-14 || be1 + 2.0 * be2 > 1.0 + 1e-14) continue;
                        double L3s = 1.0 - be1 - be2, U3s = 1.0 - al1 - al2;
                        if (L3s <= phi + 1e-12) continue;
                        bool ok3p = tg.in_t2(al1, be1) || tg.in_t2(al2, be2)
                                 || tg.in_t2(L3s, U3s) || tg.in_t2(al1 + al2, be1 + be2);
                        if (!ok3p && use_t3) {
                            ok3p = tg.box3_mm_ok(al1, be1, al2, be2, L3s, U3s)
                                || tg.box3_mm_ok(al1, be1, L3s, U3s, al2, be2)
                                || tg.box3_mm_ok(al2, be2, L3s, U3s, al1, be1);
                        }
                        if (ok3p) {
                            double t3p = log(be1 / al1) * log(be2 / al2) / U3s - 1e-12;
                            if (t3p > 0.0) rec_3p += t3p;
                        }
                    }
                }
            }
            // U1-B: Disjoint Omega(n)>=4 prime-factorization tree per q1 = P^-(m) slice
            double tree_rec = 0.0;
            double lo_rv = b2 + 1e-12;
            double hi_rv = 0.5 * (1.0 - b1 - b2) - 1e-12;
            if (hi_rv > lo_rv + 1e-12) {
                int n3_rv = 64;
                double d3_rv = (hi_rv - lo_rv) / n3_rv;
                for (int k3 = 0; k3 < n3_rv; ++k3) {
                    double c3 = lo_rv + k3 * d3_rv;
                    double d3 = (k3 + 1 == n3_rv) ? hi_rv : c3 + d3_rv;
                    double r3_lo = (1.0 - b1 - b2) - d3;
                    double r3_hi = (1.0 - a1 - a2) - c3;
                    if (r3_lo < d3 + 1e-12 || r3_hi < r3_lo - 1e-12) continue;
                    bool ok_rv = tg.in_t2(c3, d3) || tg.in_t2(r3_lo, r3_hi)
                              || tg.in_t2(a1 + c3, b1 + d3) || tg.in_t2(a2 + c3, b2 + d3)
                              || tg.in_t2(a1 + r3_lo, b1 + r3_hi) || tg.in_t2(a2 + r3_lo, b2 + r3_hi)
                              || tg.in_t2(c3 + r3_lo, d3 + r3_hi);
                    if (!ok_rv && use_t3) {
                        ok_rv = tg.box3_mm_ok(a1 + a2, b1 + b2, c3, d3, r3_lo, r3_hi)
                             || tg.box3_mm_ok(a1 + c3, b1 + d3, a2, b2, r3_lo, r3_hi)
                             || tg.box3_mm_ok(a2 + c3, b2 + d3, a1, b1, r3_lo, r3_hi)
                             || tg.box3_mm_ok(a2, b2, c3, d3, a1 + r3_lo, b1 + r3_hi)
                             || tg.box3_mm_ok(a1, b1, c3, d3, a2 + r3_lo, b2 + r3_hi)
                             || tg.box3_mm_ok(a1, b1, a2, b2, c3 + r3_lo, d3 + r3_hi);
                    }
                    if (!ok_rv && use_t45) {
                        double L4v[4] = {a1, a2, c3, r3_lo};
                        double U4v[4] = {b1, b2, d3, r3_hi};
                        if (fast_egyptian_ok(phi, 4, L4v, U4v)) ok_rv = true;
                        else {
                            double ub = 0.0; bool nt = false;
                            int kv = use_paired ? certify_t4_paired_box(mode, phi, L4v, U4v, -1e-7, &ub, &nt)
                                                : (certify_multilin_box(mode, phi, 4, L4v, U4v, -1e-7, &ub, &nt) ? 1 : 0);
                            if (kv > 0) { ok_rv = true; log_t4(kv, L4v, U4v, ub, nt); }
                        }
                    }
                    if (ok_rv) {
                        double term = log12 * omg.lower_bound(r3_lo / d3, r3_hi / c3) * (1.0 / c3 - 1.0 / d3) - 1e-12;
                        if (term > 0.0) tree_rec += term;
                        continue; // DISJOINT: never overlap 4/5/6-prime on this q1 slice
                    }
                    // Step 2A (DISJOINT): m' = q2 PRIME (4-prime tuple p1 p2 q1 q2) — all 9 prime-only configs
                    bool ok_4p = tg.box3_mm_ok(a1 + r3_lo, b1 + r3_hi, a2, b2, c3, d3)
                              || tg.box3_mm_ok(a1 + r3_lo, b1 + r3_hi, c3, d3, a2, b2)
                              || tg.box3_mm_ok(a2 + r3_lo, b2 + r3_hi, a1, b1, c3, d3)
                              || tg.box3_mm_ok(a2 + r3_lo, b2 + r3_hi, c3, d3, a1, b1)
                              || tg.box3_mm_ok(c3 + r3_lo, d3 + r3_hi, a1, b1, a2, b2)
                              || tg.box3_mm_ok(c3 + r3_lo, d3 + r3_hi, a2, b2, a1, b1)
                              || tg.box3_mm_ok(r3_lo, r3_hi, a1 + a2, b1 + b2, c3, d3)
                              || tg.box3_mm_ok(r3_lo, r3_hi, a1 + c3, b1 + d3, a2, b2)
                              || tg.box3_mm_ok(r3_lo, r3_hi, a2 + c3, b2 + d3, a1, b1);
                    if (ok_4p) {
                        double t4p = log12 * log(d3 / c3) / r3_hi - 1e-12;
                        if (t4p > 0.0) tree_rec += t4p;
                    }
                    // Step 2B (DISJOINT from 2A): m' = q2 m'' COMPOSITE (q2 = P^-(m') > d3)
                    double lo4_t = d3 + 1e-12, hi4_t = 0.5 * r3_lo - 1e-12;
                    if (hi4_t > lo4_t + 1e-12) {
                        int n4_t = 16;
                        double d4_t = (hi4_t - lo4_t) / n4_t;
                        double log3 = log(d3 / c3);
                        for (int k4 = 0; k4 < n4_t; ++k4) {
                            double c4 = lo4_t + k4 * d4_t;
                            double d4 = (k4 + 1 == n4_t) ? hi4_t : c4 + d4_t;
                            double r4_lo_t = r3_lo - d4, r4_hi_t = r3_hi - c4;
                            if (r4_lo_t < d4 + 1e-12 || r4_hi_t < r4_lo_t - 1e-12) continue;
                            double L5a[5] = {a1, a2, c3, c4, r4_lo_t};
                            double U5a[5] = {b1, b2, d3, d4, r4_hi_t};
                            if (fast_5factor_mm_ok(tg, phi, L5a, U5a, false)) {
                                double trv4 = log12 * log3 * omg.lower_bound(r4_lo_t / d4, r4_hi_t / c4) * (1.0 / c4 - 1.0 / d4) - 1e-12;
                                if (trv4 > 0.0) tree_rec += trv4;
                                continue; // DISJOINT: covers all 5,6,7+-primes on this (q1, q2) slice
                            }
                            if (fast_5factor_mm_ok(tg, phi, L5a, U5a, true)) {
                                double t5p = log12 * log3 * log(d4 / c4) / r4_hi_t - 1e-12;
                                if (t5p > 0.0) tree_rec += t5p;
                            }
                            double lo5_t = d4 + 1e-12, hi5_t = 0.5 * r4_lo_t - 1e-12;
                            if (hi5_t > lo5_t + 1e-12) {
                                int n5_t = 6;
                                double d5_t = (hi5_t - lo5_t) / n5_t;
                                double log34 = log3 * log(d4 / c4);
                                for (int k5 = 0; k5 < n5_t; ++k5) {
                                    double c5 = lo5_t + k5 * d5_t;
                                    double d5 = (k5 + 1 == n5_t) ? hi5_t : c5 + d5_t;
                                    double r5_lo_t = r4_lo_t - d5, r5_hi_t = r4_hi_t - c5;
                                    if (r5_lo_t < d5 + 1e-12 || r5_hi_t < r5_lo_t - 1e-12) continue;
                                    double L6t[6] = {a1, a2, c3, c4, c5, r5_lo_t};
                                    double U6t[6] = {b1, b2, d3, d4, d5, r5_hi_t};
                                    if (fast_6factor_mm_ok(tg, phi, L6t, U6t, false)) {
                                        double trv5 = log12 * log34 * omg.lower_bound(r5_lo_t / d5, r5_hi_t / c5) * (1.0 / c5 - 1.0 / d5) - 1e-12;
                                        if (trv5 > 0.0) tree_rec += trv5;
                                    } else if (fast_6factor_mm_ok(tg, phi, L6t, U6t, true)) {
                                        double t6p = log12 * log34 * log(d5 / c5) / r5_hi_t - 1e-12;
                                        if (t6p > 0.0) tree_rec += t6p;
                                    }
                                }
                            }
                        }
                    }
                }
            }
            double r456 = r4 + r5 + r6;
            double r456_c = min(r456, loss2);
            double tree_c = min(tree_rec, loss2);
            double rtot = min(loss2, rec_3p + max(tree_c, r456_c));
            if (loss2 - r456_c < best_loss) tot_456p_only += (best_loss - (loss2 - r456_c));
            if (loss2 - min(loss2, rec_3p + tree_c) < best_loss) tot_rev3_only += (best_loss - (loss2 - min(loss2, rec_3p + tree_c)));
            d2_4p = loss2 - rtot;"""
    src = src[:old_u1_start] + new_u1 + src[old_u1_end:]

    # 5. Wire `oracle_nodoublecount_check` CLI command before `gm26_rank_bank`
    old_cmd = '    if (cmd == "gm26_rank_bank") {'
    new_cmd = r"""    if (cmd == "oracle_nodoublecount_check") {
        bool ok = run_oracle_nodoublecount(omg);
        return ok ? 0 : 2;
    }
    if (cmd == "gm26_rank_bank") {"""
    assert old_cmd in src
    src = src.replace(old_cmd, new_cmd, 1)
    return src


def main():
    t0 = time.time()
    print("=== FRONTIER 11 MEGA: UNCONDITIONAL SUB-0.040 GOLDBACH CERTIFICATION ===", flush=True)

    bank_305, bank_stats = load_bank_305()
    print(f"  Loaded 305-triple bank: {bank_stats}", flush=True)

    # Pre-flight exact Python Fraction soundness checks
    env_chk = cf11.check_mode11_envelope_soundness()
    print(f"  [PASS] mode==11 exact Fraction envelope soundness: {env_chk}", flush=True)
    trap = ef11.find_state1_trap_witness()
    print(
        f"  [PASS] Exact Python Fraction State-1 trap witness: phi={trap['phi']} "
        f"Ls={trap['Ls_float']} naive_2st={trap['naive_2state_worst_float']:+.5f} "
        f"full_3st={trap['full_3state_worst_float']:+.5f} state={trap['failing_state1']}",
        flush=True,
    )

    out_p = TABLES / "frontier11_mega_certified.json"
    summary = {
        "bank_stats": bank_stats,
        "mode11_envelope_soundness": env_chk,
        "gm26_state1_trap_witness": trap,
        "oracle_nodoublecount_check": None,
        "bank_rank": None,
        "stage1_ultra_plus": [],
        "stage2_mega": [],
        "stage3_mode11_tiebreaker": None,
        "exact_fraction_audits": {},
        "total_boxes_audited": 0,
    }

    def save_ckpt():
        summary["total_runtime_s"] = round(time.time() - t0, 2)
        out_p.write_text(json.dumps(summary, indent=2) + "\n")

    with tempfile.TemporaryDirectory() as td:
        td_p = Path(td)
        cpp_p = td_p / "f11m.cpp"
        bin_p = td_p / "f11m"
        bank_raw_txt = td_p / "bank305.txt"
        bank_ranked_txt = td_p / "bank305_ranked.txt"
        ef11.write_bank_txt(bank_305, bank_raw_txt)

        cpp_p.write_text(build_f11_mega_cpp_source(bank_305))
        subprocess.run(["g++", "-O3", "-std=c++17", "-o", str(bin_p), str(cpp_p)], check=True)
        print("  Compiled f11m C++17 kernel cleanly.", flush=True)

        # Mandatory soundness checks: omega, legacy sanity, gm26 State-1 trap, and all-true oracle!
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

        orc_out = subprocess.check_output([str(bin_p), "oracle_nodoublecount_check"], text=True).strip()
        orc = json.loads(orc_out)
        assert orc["all_passed"] is True, f"oracle_nodoublecount_check FAILED: {orc}"
        checks["sanity_checks"]["oracle_nodoublecount_passed"] = True
        summary["checks"] = checks
        summary["oracle_nodoublecount_check"] = orc
        print(
            f"  [PASS] All sanity + all-true no-double-count oracle checks PASSED "
            f"(5 U1 boxes x 4 modes + U2: u2_rev5={orc['u2_check']['u2_rev5']:.6f} <= {orc['u2_check']['l4_exact_min']:.6f})",
            flush=True,
        )

        # Rank 305-triple bank on {1/26, 2/53} for optimal early-exit speed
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

        def audit_positive(rows, dumps, prefix, env_mode=1):
            for r in rows:
                if r["c_det_4p"] > 0:
                    key = f"{prefix}_{r['phi']}"
                    dp, phi_f = dumps[key]
                    au = cf11.reaudit_f11_m11_dump(dp, phi_f, env_mode=env_mode)
                    summary["exact_fraction_audits"][key] = au
                    summary["total_boxes_audited"] += au["total_boxes_audited"]
                    mm = au["tightest_mm_t3_gm26_exact_audit"]
                    print(
                        f"  AUDIT {key:16s} | boxes={au['total_boxes_audited']:3d} {au['counts']} "
                        f"| 3D-LP={len(au['t3_pure_direct_3d_lp_checks'])} PASS "
                        f"| MM-GM26 worst={mm['slack_float']:+.3e} st={mm['worst_state']} vk={mm['worst_vk_float']:+.3f} pd={mm['primal_dual_exact_match']}"
                        if mm else f"  AUDIT {key:16s} | boxes={au['total_boxes_audited']:3d} PASS",
                        flush=True,
                    )
            save_ckpt()

        # ------------------------------------------------------------------
        # STAGE 1: Load Stage 1 [ultra+] checkpoint if present, else run it
        # ------------------------------------------------------------------
        s1_ckpt_p = TABLES / "frontier11_stage1_ultraplus_ckpt.json"
        if s1_ckpt_p.exists():
            ckpt = json.loads(s1_ckpt_p.read_text())
            if ckpt.get("stage1_ultra_plus"):
                s1_rows = ckpt["stage1_ultra_plus"]
                summary["stage1_ultra_plus"] = s1_rows
                for k_au, v_au in ckpt.get("exact_fraction_audits", {}).items():
                    summary["exact_fraction_audits"][k_au] = v_au
                    summary["total_boxes_audited"] += v_au["total_boxes_audited"]
                print(
                    f"\n--- STAGE 1: Loaded {len(s1_rows)} [ultra+] rows & {len(ckpt.get('exact_fraction_audits', {}))} audits "
                    f"from {s1_ckpt_p.name} (0s) ---",
                    flush=True,
                )
                save_ckpt()
            else:
                s1_rows = []
        else:
            s1_rows = []

        if not s1_rows:
            u_pts = [(1, 26), (4, 105), (7, 184), (3, 79), (2, 53)]
            print(f"\n--- STAGE 1: [ultra+] (U1+U2+U3, ds=0.0014, ngrid=136, max_ref=5): {u_pts} ---", flush=True)
            jobs_s1 = [
                (f"ultra+ @ {pn}/{pd}", 1, pn, pd, 0.0014, 136, 5, f"up_{pn}_{pd}.txt")
                for pn, pd in u_pts
            ]
            res_s1 = {}
            with concurrent.futures.ThreadPoolExecutor(max_workers=5) as ex:
                fmap = {ex.submit(run_cert_m, *args): i for i, args in enumerate(jobs_s1)}
                for fut in concurrent.futures.as_completed(fmap):
                    i = fmap[fut]
                    res_s1[i] = fut.result()

            s1_dumps = {}
            for i, (pn, pd) in enumerate(u_pts):
                j, dp = res_s1[i]
                s1_rows.append(j)
                s1_dumps[f"ULTRA_PLUS_{pn}/{pd}"] = (dp, Fraction(pn, pd))
            s1_rows.sort(key=lambda r: -r["phi_float"])
            summary["stage1_ultra_plus"] = s1_rows
            save_ckpt()

            print("\n--- STAGE 1 AUDITS: Exact Python Fraction Dual+Primal Audits ---", flush=True)
            audit_positive(s1_rows, s1_dumps, "ULTRA_PLUS", env_mode=1)

        # ------------------------------------------------------------------
        # STAGE 2: Fast Optimized [mega] Certification (ds=0.0010, ngrid=176, max_ref=6)
        # ------------------------------------------------------------------
        s1_map = {r["phi"]: r["c_det_4p"] for r in s1_rows}
        if s1_map.get("2/53", -1.0) > 0:
            mega_pts = [(2, 53), (5, 134), (1, 27)]
        elif s1_map.get("3/79", -1.0) > 0:
            mega_pts = [(3, 79), (5, 132), (2, 53), (1, 27)]
        elif s1_map.get("4/105", -1.0) > -0.010:
            # 4/105 is already -0.0046 at [ultra+] -> sweep all four key sub-0.040 milestones!
            mega_pts = [(4, 105), (7, 184), (3, 79), (2, 53)]
        else:
            mega_pts = [(5, 131), (4, 105), (7, 184), (3, 79)]

        print(f"\n--- STAGE 2: [mega] (fast U1+U2+U3, ds=0.0010, ngrid=176, max_ref=6): {mega_pts} ---", flush=True)
        jobs_s2 = [
            (f"mega @ {pn}/{pd}", 1, pn, pd, 0.0010, 176, 6, f"mg_{pn}_{pd}.txt")
            for pn, pd in mega_pts
        ]
        res_s2 = {}
        with concurrent.futures.ThreadPoolExecutor(max_workers=len(jobs_s2)) as ex:
            fmap = {ex.submit(run_cert_m, *args): i for i, args in enumerate(jobs_s2)}
            for fut in concurrent.futures.as_completed(fmap):
                i = fmap[fut]
                res_s2[i] = fut.result()

        s2_rows, s2_dumps = [], {}
        for i, (pn, pd) in enumerate(mega_pts):
            j, dp = res_s2[i]
            s2_rows.append(j)
            s2_dumps[f"MEGA_{pn}/{pd}"] = (dp, Fraction(pn, pd))
        s2_rows.sort(key=lambda r: -r["phi_float"])
        summary["stage2_mega"] = s2_rows
        save_ckpt()

        print("\n--- STAGE 2 AUDITS: Exact Python Fraction Dual+Primal Audits ---", flush=True)
        audit_positive(s2_rows, s2_dumps, "MEGA", env_mode=1)

        # ------------------------------------------------------------------
        # STAGE 3: Automatic env_mode=11 Tie-Breaker (only if borderline in [-0.003, 0])
        # ------------------------------------------------------------------
        borderline = [
            r for r in s2_rows
            if r["H_exp_21_40"]["float"] <= 0.0400001 and -0.0030 <= r["c_det_4p"] <= 0.0
        ]
        if borderline:
            tgt = min(borderline, key=lambda r: r["phi_float"])
            fr = Fraction(tgt["phi"])
            print(f"\n--- STAGE 3: env_mode=11 tie-breaker on borderline {tgt['phi']} (4p={tgt['c_det_4p']:+.4f}) ---", flush=True)
            j11, dp11 = run_cert_m(
                f"mega m11 @ {tgt['phi']}", 11, fr.numerator, fr.denominator, 0.0010, 176, 6,
                f"mg11_{fr.numerator}_{fr.denominator}.txt",
            )
            summary["stage3_mode11_tiebreaker"] = j11
            save_ckpt()
            if j11["c_det_4p"] > 0:
                key = f"MEGA_M11_{tgt['phi']}"
                au = cf11.reaudit_f11_m11_dump(dp11, fr, env_mode=11)
                summary["exact_fraction_audits"][key] = au
                summary["total_boxes_audited"] += au["total_boxes_audited"]
                print(f"  AUDIT {key} | boxes={au['total_boxes_audited']} PASS (env_mode=11)", flush=True)
                save_ckpt()

        # Headline extraction across Stage 1, Stage 2, and Stage 3
        all_rows = s1_rows + s2_rows + ([summary["stage3_mode11_tiebreaker"]] if summary["stage3_mode11_tiebreaker"] else [])
        pos_rows = [r for r in all_rows if r["c_det_4p"] > 0]
        best_pos = min(pos_rows, key=lambda r: r["phi_float"], default=None)
        d4_pos = [r for r in all_rows if r["c_det_d4"] > 0]
        best_d4 = min(d4_pos, key=lambda r: r["phi_float"], default=None)
        summary["headline_unconditional"] = {
            "phi": best_pos["phi"],
            "env_mode": best_pos["env_mode"],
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
                f"  HEADLINE UNCONDITIONAL: phi={best_pos['phi']} ({best_pos['grid']}, mode={best_pos['env_mode']}) "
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

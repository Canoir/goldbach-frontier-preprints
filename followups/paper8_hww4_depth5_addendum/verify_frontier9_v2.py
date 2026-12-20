#!/usr/bin/env python3
"""
Frontier 9 v2 Deterministic Certification Suite:
  1. Exhaustive 6-factor subset-merge certification (all 15 pair-merges into 5,
     all 90 3-block partitions (4,1,1)/(3,2,1)/(2,2,2), (2,2,1,1)/(3,1,1,1) 4-block merges,
     recursive Depth-5 bisection depth <= 3).
  2. Exact partial HWW-4 + HWW-5 Depth-6 Buchstab upper-bound fallback
     (eliminating the all-or-nothing Depth-5 cliff; strict b4 < r4_lo and b5 < r5_lo
      m=1 exclusions; zero double counting; exact Python Fraction audit of HWW-5).
  3. Finer [ultra] discretization (ds=0.0014, ngrid=136, max_ref=5, segs3=0.0018, n4=60).

Author: Amir Hossein Vahedi (Independent Researcher)
ORCID:  0009-0006-4036-7052

Leaves verify_frontier8.py, verify_frontier8_hww.py, and verify_frontier9.py untouched.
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
F8_DIR = BASE.parent / "frontier8_goldbach_trilinear_buchstab"
F7_DIR = BASE.parent / "frontier7_beyond_fixed_q_typeII"
sys.path.insert(0, str(BASE))
sys.path.insert(0, str(F8_DIR))
sys.path.insert(0, str(F7_DIR))
import verify_frontier8 as v8
import verify_frontier8_hww as vhww
import verify_frontier9 as vf9


def build_f9_v2_cpp_source() -> str:
    src = vf9.build_f9_cpp_source()

    v2_helpers = r"""
// -----------------------------------------------------------------------------
// Frontier 9 v2: HWW-5 predicate (all 30 ordered nonempty bipartitions of 5 factors)
// and exhaustive 6-factor subset-merge certification (all 15 pairs, all 90 3-block
// partitions, and 4-block merges).
// -----------------------------------------------------------------------------
static inline bool hww_5_ok(
    double phi, double b1, double b2, double b3, double b4, double b5,
    double* out_slack = nullptr, int* out_split = nullptr,
    double* out_M = nullptr, double* out_N = nullptr
) {
    const double eta = 1e-6;
    double u[5] = {b1, b2, b3, b4, b5};
    int best_k = 0;
    double best_s = 1e9, best_M = 0.0, best_N = 0.0;
    for (int mask = 1; mask <= 30; ++mask) {
        double M = 0.0, N = 0.0;
        for (int i = 0; i < 5; ++i) {
            if (mask & (1 << i)) M += u[i];
            else N += u[i];
        }
        double si = 1e9;
        int ki = hww_pair_check(phi, M, N, eta, &si);
        if (ki > 0 && (best_k == 0 || si < best_s)) {
            best_k = ki; best_s = si; best_M = M; best_N = N;
        }
    }
    if (best_k == 0) return false;
    if (out_slack) *out_slack = best_s;
    if (out_split) *out_split = best_k;
    if (out_M) *out_M = best_M;
    if (out_N) *out_N = best_N;
    return true;
}

static inline int certify_6factor_box_v2(
    const T3Grid& tg, int mode, double phi, bool use_paired,
    const double L[6], const double U[6], double* out_ub = nullptr
) {
    // 1. All 62 nonempty proper subsets in Type-II
    if (any_subset6_in_t2_full(tg, L, U)) return 1;
    // 2. Unconditional Egyptian-fraction HLS on 6 factors
    if (fast_egyptian_ok(phi, 6, L, U)) return 2;

    // 3. ALL 90 3-block partitions covering {0..5} (ultra-fast table lookup):
    //    For every pair of disjoint nonempty masks (m1, m2) with m3 = 63 ^ m1 ^ m2 nonempty
    //    and canonical ordering m1 < m2 < m3 (exact 90 partitions: 15 (4,1,1) + 60 (3,2,1) + 15 (2,2,2))
    double sL[64], sU[64];
    sL[0] = 0.0; sU[0] = 0.0;
    for (int m = 1; m < 64; ++m) {
        int lsb = m & -m;
        int idx = __builtin_ctz(lsb);
        int prev = m ^ lsb;
        sL[m] = sL[prev] + L[idx];
        sU[m] = sU[prev] + U[idx];
    }
    for (int m1 = 1; m1 < 63; ++m1) {
        int rem = 63 ^ m1;
        for (int m2 = (rem - 1) & rem; m2 > 0; m2 = (m2 - 1) & rem) {
            int m3 = rem ^ m2;
            if (m1 < m2 && m2 < m3) {
                if (tg.box3_ok(sL[m1], sU[m1], sL[m2], sU[m2], sL[m3], sU[m3])) return 3;
            }
        }
    }

    // 4. ALL 15 pair-merges into fast_egyptian_ok(5)
    for (int p = 0; p < 6; ++p) {
        for (int q = p + 1; q < 6; ++q) {
            double L5[5], U5[5];
            int idx = 0;
            L5[idx] = L[p] + L[q]; U5[idx++] = U[p] + U[q];
            for (int i = 0; i < 6; ++i) if (i != p && i != q) { L5[idx] = L[i]; U5[idx++] = U[i]; }
            if (fast_egyptian_ok(phi, 5, L5, U5)) return 4;
        }
    }

    // 5. All (2,2,1,1) = 45 and (3,1,1,1) = 20 4-block merges into fast_egyptian_ok(4)
    int order[6] = {0, 1, 2, 3, 4, 5};
    sort(order, order + 6, [&](int a, int b) { return U[a] < U[b]; });
    // (3,1,1,1): 20 triples
    for (int i = 0; i < 6; ++i)
        for (int j = i + 1; j < 6; ++j)
            for (int k = j + 1; k < 6; ++k) {
                int m = (1 << i) | (1 << j) | (1 << k);
                double L4[4], U4[4];
                int idx = 0;
                L4[idx] = sL[m]; U4[idx++] = sU[m];
                for (int r = 0; r < 6; ++r) if (!(m & (1 << r))) { L4[idx] = L[r]; U4[idx++] = U[r]; }
                if (fast_egyptian_ok(phi, 4, L4, U4)) return 5;
            }
    // (2,2,1,1): 45 pairs of disjoint pairs
    for (int a = 0; a < 6; ++a)
        for (int b = a + 1; b < 6; ++b)
            for (int c = a + 1; c < 6; ++c) {
                if (c == b) continue;
                for (int d = c + 1; d < 6; ++d) {
                    if (d == b) continue;
                    int m = (1 << a) | (1 << b) | (1 << c) | (1 << d);
                    double L4[4], U4[4];
                    int idx = 0;
                    L4[idx] = L[a] + L[b]; U4[idx++] = U[a] + U[b];
                    L4[idx] = L[c] + L[d]; U4[idx++] = U[c] + U[d];
                    for (int r = 0; r < 6; ++r) if (!(m & (1 << r))) { L4[idx] = L[r]; U4[idx++] = U[r]; }
                    if (fast_egyptian_ok(phi, 4, L4, U4)) return 6;
                }
            }

    // 6. Top 8 smallest pair-merges into T5-pure multilinear LP
    int n_try = 0;
    for (int i = 0; i < 6 && n_try < 8; ++i) {
        for (int j = i + 1; j < 6 && n_try < 8; ++j) {
            int p = order[i], q = order[j];
            double L5[5], U5[5];
            int idx = 0;
            L5[idx] = L[p] + L[q]; U5[idx++] = U[p] + U[q];
            for (int r = 0; r < 6; ++r) if (r != p && r != q) { L5[idx] = L[r]; U5[idx++] = U[r]; }
            double ub5 = 0.0; bool nt5 = false;
            if (certify_multilin_box(mode, phi, 5, L5, U5, -1e-7, &ub5, &nt5)) {
                if (out_ub) *out_ub = ub5;
                return 7;
            }
            n_try++;
        }
    }

    // 7. Top 6 4-block merges into T4-paired multilinear LP
    if (use_paired) {
        int s0 = order[0], s1 = order[1], s2 = order[2], s3 = order[3], s4 = order[4], s5 = order[5];
        double candL[6][4] = {
            {L[s0]+L[s1], L[s2]+L[s3], L[s4], L[s5]},
            {L[s0]+L[s2], L[s1]+L[s3], L[s4], L[s5]},
            {L[s0]+L[s3], L[s1]+L[s2], L[s4], L[s5]},
            {L[s0]+L[s1]+L[s2], L[s3], L[s4], L[s5]},
            {L[s0]+L[s1]+L[s3], L[s2], L[s4], L[s5]},
            {L[s0]+L[s2]+L[s3], L[s1], L[s4], L[s5]},
        };
        double candU[6][4] = {
            {U[s0]+U[s1], U[s2]+U[s3], U[s4], U[s5]},
            {U[s0]+U[s2], U[s1]+U[s3], U[s4], U[s5]},
            {U[s0]+U[s3], U[s1]+U[s2], U[s4], U[s5]},
            {U[s0]+U[s1]+U[s2], U[s3], U[s4], U[s5]},
            {U[s0]+U[s1]+U[s3], U[s2], U[s4], U[s5]},
            {U[s0]+U[s2]+U[s3], U[s1], U[s4], U[s5]},
        };
        for (int t = 0; t < 6; ++t) {
            double ub4 = 0.0; bool nt4 = false;
            int k4 = certify_t4_paired_box(mode, phi, candL[t], candU[t], -1e-7, &ub4, &nt4);
            if (k4 > 0) { if (out_ub) *out_ub = ub4; return 8; }
        }
    }
    return 0;
}

static bool depth5_subinterval_ok_v2(
    const T3Grid& tg, int mode, double phi, bool use_paired,
    double a1, double b1, double a2, double b2,
    double a3, double b3, double a4, double b4,
    double r4_lo, double r4_hi, double a5, double b5, int depth
) {
    if (r4_hi - a5 < a5 - 1e-12) return true; // strictly empty (p6 < p5)
    double r5_lo = max(a5, r4_lo - b5);
    double r5_hi = r4_hi - a5;
    if (r5_hi < r5_lo - 1e-12) return true;
    double L6[6] = {a1, a2, a3, a4, a5, r5_lo};
    double U6[6] = {b1, b2, b3, b4, b5, r5_hi};
    if (certify_6factor_box_v2(tg, mode, phi, use_paired, L6, U6) > 0) return true;
    if (depth < 3 && (b5 - a5) > 5e-5) {
        double mid = 0.5 * (a5 + b5);
        return depth5_subinterval_ok_v2(tg, mode, phi, use_paired, a1, b1, a2, b2, a3, b3, a4, b4, r4_lo, r4_hi, a5, mid, depth + 1)
            && depth5_subinterval_ok_v2(tg, mode, phi, use_paired, a1, b1, a2, b2, a3, b3, a4, b4, r4_lo, r4_hi, mid, b5, depth + 1);
    }
    return false;
}
"""

    src = src.replace("struct HwwLog {", v2_helpers + "\nstruct HwwLog {", 1)

    # Finer segs3 step (0.0018) and calc_4p n4 (60)
    assert "ceil((hi3 - lo3) / 0.0025)" in src
    src = src.replace("ceil((hi3 - lo3) / 0.0025)", "ceil((hi3 - lo3) / 0.0018)", 1)
    assert "int n4 = 48;" in src
    src = src.replace("int n4 = 48;", "int n4 = 60;", 1)

    # Track n_hww4_partial & n_hww5_sub
    old_cnt = "    size_t n_t4p_rec = 0;"
    new_cnt = "    size_t n_t4p_rec = 0;\n    size_t n_hww4_partial = 0;\n    size_t n_hww5_sub = 0;"
    assert old_cnt in src
    src = src.replace(old_cnt, new_cnt, 1)

    # Replace the Depth-4 HWW-4 fallback with v2 exhaustive + partial HWW-5 Depth-6 fallback
    old_block = """                if (use_hww && use_hww4 && b4 < rem4_lo - 1e-12) {
                    double hsl4 = 0.0, hM4 = 0.0, hN4 = 0.0; int hsp4 = 0;
                    if (hww_4_ok(phi, b1, b2, b3, b4, &hsl4, &hsp4, &hM4, &hN4)) {
                        double hi5 = min(b4, 0.5 * rem4_hi);
                        if (hi5 <= phi + 1e-12) {
                            n_hww4_empty++;
                            if (hsp4 >= 2) log_hww(22, hsp4, hM4, hN4, hsl4);
                            continue;
                        }
                        int n5sub = 24;
                        double d5sub = (hi5 - phi) / n5sub;
                        bool all5_ok = true;
                        for (int k5 = 0; k5 < n5sub && all5_ok; ++k5) {
                            double a5 = phi + k5 * d5sub;
                            double b5 = (k5 + 1 == n5sub) ? hi5 : a5 + d5sub;
                            all5_ok = depth5_subinterval_ok(
                                tg, mode, phi, use_paired,
                                a1, b1, a2, b2, a3, b3, a4, b4,
                                rem4_lo, rem4_hi, a5, b5, 0
                            );
                        }
                        if (all5_ok) {
                            n_hww4_cert++;
                            if (hsp4 >= 2) log_hww(22, hsp4, hM4, hN4, hsl4);
                            continue;
                        } else {
                            n_hww4_fail++;
                        }
                    }
                }
                double wub = omg.upper_bound(max(1.0, r4_lo / b4), r4_hi / a4);
                double l4 = wub * (1.0 / a4 - 1.0 / b4);"""

    new_block = """                double wub = omg.upper_bound(max(1.0, r4_lo / b4), r4_hi / a4);
                double l4 = wub * (1.0 / a4 - 1.0 / b4);
                double partial_hww4_loss = 0.0;
                bool use_partial_hww4 = false;
                if (use_hww && use_hww4 && b4 < rem4_lo - 1e-12) {
                    double hsl4 = 0.0, hM4 = 0.0, hN4 = 0.0; int hsp4 = 0;
                    if (hww_4_ok(phi, b1, b2, b3, b4, &hsl4, &hsp4, &hM4, &hN4)) {
                        double hi5 = min(b4, 0.5 * rem4_hi);
                        if (hi5 <= phi + 1e-12) {
                            n_hww4_empty++;
                            if (hsp4 >= 2) log_hww(22, hsp4, hM4, hN4, hsl4);
                            continue;
                        }
                        int n5sub = 28;
                        double d5sub = (hi5 - phi) / n5sub;
                        bool all5_ok = true;
                        bool partial_ok = true;
                        double log4_p = log(b4 / a4);
                        for (int k5 = 0; k5 < n5sub; ++k5) {
                            double a5 = phi + k5 * d5sub;
                            double b5 = (k5 + 1 == n5sub) ? hi5 : a5 + d5sub;
                            bool ok5 = depth5_subinterval_ok_v2(
                                tg, mode, phi, use_paired,
                                a1, b1, a2, b2, a3, b3, a4, b4,
                                rem4_lo, rem4_hi, a5, b5, 0
                            );
                            if (ok5) continue;
                            all5_ok = false;
                            double r5_lo_raw = rem4_lo - b5;
                            double r5_hi_raw = rem4_hi - a5;
                            double hsl5 = 0.0, hM5 = 0.0, hN5 = 0.0; int hsp5 = 0;
                            if (b5 < r5_lo_raw - 1e-12 &&
                                hww_5_ok(phi, b1, b2, b3, b4, b5, &hsl5, &hsp5, &hM5, &hN5)) {
                                double h6 = min(b5, 0.5 * r5_hi_raw);
                                if (h6 > phi + 1e-12) {
                                    double ua6 = max(1.0, (r5_lo_raw - h6) / h6);
                                    double ub6 = (r5_hi_raw - phi) / phi;
                                    double pen = log4_p * log(b5 / a5)
                                               * omg.upper_bound(ua6, ub6)
                                               * (1.0 / phi - 1.0 / h6);
                                    partial_hww4_loss += pen;
                                }
                                n_hww5_sub++;
                                if (hsp5 >= 2) log_hww(23, hsp5, hM5, hN5, hsl5);
                            } else {
                                partial_ok = false;
                                break;
                            }
                        }
                        if (all5_ok) {
                            n_hww4_cert++;
                            if (hsp4 >= 2) log_hww(22, hsp4, hM4, hN4, hsl4);
                            continue;
                        } else if (partial_ok) {
                            use_partial_hww4 = true;
                            if (hsp4 >= 2) log_hww(22, hsp4, hM4, hN4, hsl4);
                        } else {
                            n_hww4_fail++;
                        }
                    }
                }"""
    assert old_block in src, "old_block missing"
    src = src.replace(old_block, new_block, 1)

    # Apply partial HWW-4+HWW-5 loss strictly without double-counting r6!
    old_sub4 = "                    if (r6 > l4) r6 = l4;\n                    l4 -= r6;\n                }\n                sub4 += l4;"
    new_sub4 = """                    if (r6 > l4) r6 = l4;
                    l4 -= r6;
                }
                if (use_partial_hww4 && partial_hww4_loss < l4) {
                    l4 = partial_hww4_loss;
                    n_hww4_partial++;
                }
                sub4 += l4;"""
    assert old_sub4 in src, "old_sub4 missing"
    src = src.replace(old_sub4, new_sub4, 1)

    # Emit new counters in JSON
    old_json = """\\"n_t4p_rec\\":%zu}\\n","""
    new_json = """\\"n_t4p_rec\\":%zu,\\"n_hww4_partial\\":%zu,\\"n_hww5_sub\\":%zu}\\n","""
    assert old_json in src
    src = src.replace(old_json, new_json, 1)
    old_jargs = "n_hww4_cert, n_hww4_empty, n_hww4_fail, n_t4p_rec);"
    new_jargs = "n_hww4_cert, n_hww4_empty, n_hww4_fail, n_t4p_rec, n_hww4_partial, n_hww5_sub);"
    assert old_jargs in src
    src = src.replace(old_jargs, new_jargs, 1)

    # Dump HWW-5 (kind 23) alongside HWW-2/3/4
    old_hdump = """            vector<HwwLog> h2, h3, h4;
            for (const auto& h : saved_hww_boxes) {
                if (h.kind == 20) h2.push_back(h);
                else if (h.kind == 21) h3.push_back(h);
                else h4.push_back(h);
            }"""
    new_hdump = """            vector<HwwLog> h2, h3, h4, h5;
            for (const auto& h : saved_hww_boxes) {
                if (h.kind == 20) h2.push_back(h);
                else if (h.kind == 21) h3.push_back(h);
                else if (h.kind == 22) h4.push_back(h);
                else h5.push_back(h);
            }"""
    assert old_hdump in src
    src = src.replace(old_hdump, new_hdump, 1)
    old_wh = "            write_hww(h4, 8);"
    new_wh = "            sort(h5.begin(), h5.end(), by_slack);\n            write_hww(h4, 8);\n            write_hww(h5, 8);"
    assert old_wh in src
    src = src.replace(old_wh, new_wh, 1)
    return src


def reaudit_f9_v2_dump(dump_path: Path, mode: int, phi: Fraction) -> dict:
    """Exact Python fractions.Fraction re-audit outward-expanded at 10^10,
    covering HWW-2 (20), HWW-3 (21), HWW-4 (22), HWW-5 (23), T3, T4, and T5."""
    S = 10**10
    fl = lambda x: Fraction(math.floor(x * S), S)
    ce = lambda x: Fraction(math.ceil(x * S), S)

    counts = {20: 0, 21: 0, 22: 0, 23: 0, 30: 0, 31: 0, 40: 0, 41: 0, 50: 0}
    lp_checks = []
    worst_hww = {}
    for line in [l.strip() for l in dump_path.read_text().splitlines() if l.strip()]:
        parts = line.split()
        kind = int(parts[0])
        if kind in (20, 21, 22, 23):
            split = int(parts[1])
            M, N = ce(float(parts[2])), ce(float(parts[3]))
            _, s1, s2 = vhww.hww_pair_slack_frac(phi, M, N)
            sl = s1 if split == 2 else s2
            assert sl < 0, f"HWW-{kind} split {split} FAILED at phi={phi}: M={M}, N={N}, sl={float(sl)}"
            counts[kind] += 1
            prev = worst_hww.get(kind)
            if prev is None or sl > prev["slack_frac"]:
                worst_hww[kind] = {"split": split, "M": str(M), "N": str(N), "slack_frac": sl, "slack_float": float(sl)}
        elif kind in (30, 31):
            L1, U1 = fl(float(parts[1])), ce(float(parts[2]))
            L2, U2 = fl(float(parts[3])), ce(float(parts[4]))
            L3, U3 = fl(float(parts[5])), ce(float(parts[6]))
            cpp_ub = float(parts[9])
            if kind == 30:
                assert v8.certify_multilin_frac(mode, phi, [L1, L2, L3], [U1, U2, U3], Fraction(0))
                if len(lp_checks) < 3:
                    lp_val = v8.box_3d_pure_ub_frac(mode, phi, L1, U1, L2, U2, L3, U3)
                    assert lp_val < 0
                    lp_checks.append({
                        "box": [str(L1), str(U1), str(L2), str(U2), str(L3), str(U3)],
                        "cpp_ub": cpp_ub, "exact_lp_frac": str(lp_val), "exact_lp_float": float(lp_val),
                    })
            else:
                assert v8.certify_t3_paired_frac(mode, phi, [L1, L2, L3], [U1, U2, U3], Fraction(0))
            counts[kind] += 1
        elif kind in (40, 41):
            Ls = [fl(float(parts[1 + 2 * i])) for i in range(4)]
            Us = [ce(float(parts[2 + 2 * i])) for i in range(4)]
            ok = (v8.certify_multilin_frac(mode, phi, Ls, Us, Fraction(0))
                  if kind == 40 else v8.certify_t4_paired_frac(mode, phi, Ls, Us, Fraction(0)))
            assert ok
            counts[kind] += 1
        elif kind == 50:
            Ls = [fl(float(parts[1 + 2 * i])) for i in range(5)]
            Us = [ce(float(parts[2 + 2 * i])) for i in range(5)]
            assert v8.certify_multilin_frac(mode, phi, Ls, Us, Fraction(0))
            counts[kind] += 1

    worst_ser = {
        f"HWW-{k-18}": {
            "split": v["split"], "M": v["M"], "N": v["N"],
            "slack_frac": str(v["slack_frac"]), "slack_float": v["slack_float"],
        } for k, v in worst_hww.items()
    }
    return {
        "phi": str(phi), "mode": mode,
        "total_boxes_audited": sum(counts.values()),
        "counts": {
            "HWW_2": counts[20], "HWW_3": counts[21], "HWW_4": counts[22], "HWW_5": counts[23],
            "T3_pure": counts[30], "T3_paired": counts[31],
            "T4_pure": counts[40], "T4_paired": counts[41], "T5_pure": counts[50],
        },
        "t3_pure_direct_3d_lp_checks": lp_checks,
        "tightest_hww_exact_audits": worst_ser,
        "all_passed": True,
    }


def goldbach_exp(theta1: Fraction, phi: Fraction) -> dict:
    e = theta1 * 2 * phi
    return {"frac": str(e), "float": float(e)}


def main():
    t0 = time.time()
    print("=== FRONTIER 9 v2: EXHAUSTIVE 6-FACTOR + PARTIAL HWW-5 [ultra] ===", flush=True)
    with tempfile.TemporaryDirectory() as td:
        cpp_p = Path(td) / "f9v2.cpp"
        bin_p = Path(td) / "f9v2"
        cpp_p.write_text(build_f9_v2_cpp_source())
        subprocess.run(["g++", "-O3", "-std=c++17", "-o", str(bin_p), str(cpp_p)], check=True)
        print("  Compiled f9v2 C++17 kernel cleanly.", flush=True)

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
            j["runtime_s"] = round(time.time() - t_c, 2)
            j["H_exp_21_40"] = goldbach_exp(Fraction(21, 40), Fraction(pn, pd))
            j["H_exp_13_25"] = goldbach_exp(Fraction(13, 25), Fraction(pn, pd))
            print(
                f"  {label:28s} ({j['runtime_s']:5.1f}s) | d2={j['c_det_d2']:+.4f} d4={j['c_det_d4']:+.4f} "
                f"456p={j['c_det_4p']:+.4f} | hww4={j['n_hww4_cert']}/{j['n_hww4_partial']}/{j['n_hww4_fail']} "
                f"hww5={j['n_hww5_sub']} | H(21/40)={j['H_exp_21_40']['frac']} ({j['H_exp_21_40']['float']:.6f})",
                flush=True,
            )
            return j, dump_p

        jobs = [
            ("T1", "T1 v2 @ 4/77 [ultra]", 1, 1, 1, 1, 1, 1, 4, 77, 0.0014, 136, 5, "t1_4_77.txt"),
            ("T1", "T1 v2 @ 3/58 [ultra]", 1, 1, 1, 1, 1, 1, 3, 58, 0.0014, 136, 5, "t1_3_58.txt"),
            ("T1", "T1 v2 @ 5/97 [ultra]", 1, 1, 1, 1, 1, 1, 5, 97, 0.0014, 136, 5, "t1_5_97.txt"),
            ("T1", "T1 v2 @ 2/39 [ultra]", 1, 1, 1, 1, 1, 1, 2, 39, 0.0014, 136, 5, "t1_2_39.txt"),
            ("T3", "T3 v2 @ 1/21 [ultra]", 3, 1, 1, 1, 1, 1, 1, 21, 0.0014, 136, 5, "t3_1_21.txt"),
            ("T3", "T3 v2 @ 3/64 [ultra]", 3, 1, 1, 1, 1, 1, 3, 64, 0.0014, 136, 5, "t3_3_64.txt"),
            ("T3", "T3 v2 @ 2/43 [ultra]", 3, 1, 1, 1, 1, 1, 2, 43, 0.0014, 136, 5, "t3_2_43.txt"),
            ("T3", "T3 v2 @ 3/65 [ultra]", 3, 1, 1, 1, 1, 1, 3, 65, 0.0014, 136, 5, "t3_3_65.txt"),
        ]

        results_by_idx = {}
        with concurrent.futures.ThreadPoolExecutor(max_workers=8) as ex:
            fut_map = {ex.submit(run_cfg, *args[1:]): (idx, args) for idx, args in enumerate(jobs)}
            for fut in concurrent.futures.as_completed(fut_map):
                idx, args = fut_map[fut]
                results_by_idx[idx] = (args, fut.result())

        dumps, track1, track3 = {}, [], []
        for idx in range(len(jobs)):
            args, (j, dp) = results_by_idx[idx]
            trk, pn, pd, mode = args[0], args[8], args[9], args[2]
            (track1 if trk == "T1" else track3).append(j)
            if j["c_det_4p"] > 0 and dp:
                key = f"{'UNCOND' if trk == 'T1' else 'COND'}_{pn}/{pd}"
                dumps[key] = (dp, mode, Fraction(pn, pd))

        print("\n=== EXACT PYTHON FRACTION RE-AUDITS (outward-expanded at 10^10) ===", flush=True)
        audits = {}
        total_boxes, total_lp = 0, 0
        for key, (dp, m, phi) in dumps.items():
            if not dp.exists():
                continue
            au = reaudit_f9_v2_dump(dp, m, phi)
            audits[key] = au
            total_boxes += au["total_boxes_audited"]
            total_lp += len(au["t3_pure_direct_3d_lp_checks"])
            print(
                f"  {key:14s} | audited={au['total_boxes_audited']:2d} {au['counts']} "
                f"| 3D-LP={len(au['t3_pure_direct_3d_lp_checks'])} PASS | HWW={list(au['tightest_hww_exact_audits'].keys())}",
                flush=True,
            )

        best_t1 = min([r for r in track1 if r["c_det_4p"] > 0], key=lambda r: r["phi_float"], default=None)
        best_t3 = min([r for r in track3 if r["c_det_4p"] > 0], key=lambda r: r["phi_float"], default=None)
        summary = {
            "total_runtime_s": round(time.time() - t0, 2),
            "grid": {"ds": 0.0014, "ngrid": 136, "max_ref": 5, "segs3_step": 0.0018, "calc_4p_n4": 60},
            "track1_unconditional": track1,
            "track3_conditional_cgl_hww": track3,
            "exact_fraction_audits": audits,
            "total_boxes_audited": total_boxes,
            "total_direct_3d_lp_matches": total_lp,
            "headline_track1_unconditional": {
                "phi": best_t1["phi"], "c_det_4p": best_t1["c_det_4p"], "c_det_d4": best_t1["c_det_d4"],
                "H_exp_21_40": best_t1["H_exp_21_40"], "H_exp_13_25": best_t1["H_exp_13_25"],
            } if best_t1 else None,
            "headline_track3_conditional_cgl_hww": {
                "phi": best_t3["phi"], "c_det_4p": best_t3["c_det_4p"], "c_det_d4": best_t3["c_det_d4"],
                "H_exp_21_40": best_t3["H_exp_21_40"], "H_exp_13_25": best_t3["H_exp_13_25"],
            } if best_t3 else None,
        }
        out_p = TABLES / "frontier9_v2_results.json"
        out_p.write_text(json.dumps(summary, indent=2) + "\n")
        print(f"\n=== DONE in {summary['total_runtime_s']}s | audited={total_boxes} boxes, 3D-LP={total_lp} ===", flush=True)
        if best_t1:
            print(f"  HEADLINE T1 UNCOND: {best_t1['phi']} (c_4p={best_t1['c_det_4p']:+.4f}) -> H > X^{best_t1['H_exp_21_40']['frac']} ({best_t1['H_exp_21_40']['float']:.6f})", flush=True)
        if best_t3:
            print(f"  HEADLINE T3 COND:   {best_t3['phi']} (c_4p={best_t3['c_det_4p']:+.4f}) -> H > X^{best_t3['H_exp_21_40']['frac']} ({best_t3['H_exp_21_40']['float']:.6f})", flush=True)
        print(f"  Saved: {out_p}", flush=True)


if __name__ == "__main__":
    main()

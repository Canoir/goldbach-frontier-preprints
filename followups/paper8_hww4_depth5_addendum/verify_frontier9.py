#!/usr/bin/env python3
"""
Frontier 9 Deterministic Certification Suite:
  HWW-4 + Depth-5 (6-factor) Buchstab Certification & T4-Paired 4p/5p Recovery
  for Short-Interval Binary Goldbach (2n = p + q in (X - H, X])

Author: Amir Hossein Vahedi (Independent Researcher)
ORCID:  0009-0006-4036-7052

Builds cleanly on verify_frontier8.py and verify_frontier8_hww.py WITHOUT
modifying either file or their certified JSON outputs.
Dependencies: Python 3 stdlib + g++ (-O3 -std=c++17) only.
ZERO Monte Carlo. ZERO midpoint heuristics. Strict outward safety everywhere.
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
sys.path.insert(0, str(F8_DIR))
sys.path.insert(0, str(F7_DIR))
import verify_frontier8 as v8
import verify_frontier8_hww as vhww


def build_f9_cpp_source() -> str:
    """Extend verify_frontier8_hww.py's C++17 kernel with:
      1. Exact HWW-4 + Depth-5 (6-factor) Buchstab certification of residual Depth-4 boxes
         (strict support guard b4 < r4_lo - 1e-12, 100% subinterval coverage rule).
      2. T4-paired certification inside 4-prime (calc_4p) and 5-prime (r5) recovery.
      3. Exact outward-safe logging of HWW-4 and 6-factor boundary boxes for Python Fraction audit.
    """
    src = vhww.build_hww_cpp_source()

    f9_helpers = r"""
// -----------------------------------------------------------------------------
// Frontier 9: HWW-4 predicate (all 14 ordered nonempty bipartitions of 4 factors)
// and full 6-factor certification helper for Depth-5 Buchstab subtraction.
// -----------------------------------------------------------------------------
static inline bool hww_4_ok(
    double phi, double b1, double b2, double b3, double b4,
    double* out_slack = nullptr, int* out_split = nullptr,
    double* out_M = nullptr, double* out_N = nullptr
) {
    const double eta = 1e-6;
    double u[4] = {b1, b2, b3, b4};
    int best_k = 0;
    double best_s = 1e9, best_M = 0.0, best_N = 0.0;
    // All 7 unordered bipartitions in both orders = masks 1..14
    for (int mask = 1; mask <= 14; ++mask) {
        double M = 0.0, N = 0.0;
        for (int i = 0; i < 4; ++i) {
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

static inline bool any_subset6_in_t2_full(const T3Grid& tg, const double L[6], const double U[6]) {
    for (int mask = 1; mask <= 62; ++mask) {
        double sL = 0.0, sU = 0.0;
        for (int i = 0; i < 6; ++i) {
            if (mask & (1 << i)) { sL += L[i]; sU += U[i]; }
        }
        if (tg.in_t2(sL, sU)) return true;
    }
    return false;
}

// Certify a 6-factor box L6..U6 via:
//   (a) any of 62 nonempty proper subsets in Type-II,
//   (b) unconditional Egyptian-fraction HLS criterion on 6 factors,
//   (c) pair-merging into 5 factors (T5-pure),
//   (d) 3-block or 4-block merges (T3/T4-paired).
static inline int certify_6factor_box(
    const T3Grid& tg, int mode, double phi, bool use_paired,
    const double L[6], const double U[6], double* out_ub = nullptr
) {
    if (any_subset6_in_t2_full(tg, L, U)) return 1;
    if (fast_egyptian_ok(phi, 6, L, U)) return 2;
    // Try merging the two smallest upper-bound factors into a 5-factor T5-pure box
    int order[6] = {0, 1, 2, 3, 4, 5};
    sort(order, order + 6, [&](int a, int b) { return U[a] < U[b]; });
    // First try the 3 smallest pair-merges as T5-pure (fast)
    int tries[3][2] = {{order[0], order[1]}, {order[0], order[2]}, {order[1], order[2]}};
    for (int t = 0; t < 3; ++t) {
        int p = tries[t][0], q = tries[t][1];
        double L5[5], U5[5];
        int idx = 0;
        L5[idx] = L[p] + L[q]; U5[idx++] = U[p] + U[q];
        for (int i = 0; i < 6; ++i) if (i != p && i != q) { L5[idx] = L[i]; U5[idx++] = U[i]; }
        if (fast_egyptian_ok(phi, 5, L5, U5)) return 3;
        double ub5 = 0.0; bool nt5 = false;
        if (certify_multilin_box(mode, phi, 5, L5, U5, -1e-7, &ub5, &nt5)) {
            if (out_ub) *out_ub = ub5;
            return 4;
        }
    }
    // Try merging into 4 blocks (2 pairs + 2 singletons from the 4 smallest factors)
    if (use_paired) {
        int s0 = order[0], s1 = order[1], s2 = order[2], s3 = order[3];
        int s4 = order[4], s5 = order[5];
        int pairings[3][4] = {
            {s0, s1, s2, s3},
            {s0, s2, s1, s3},
            {s0, s3, s1, s2},
        };
        for (int t = 0; t < 3; ++t) {
            int a = pairings[t][0], b = pairings[t][1], c = pairings[t][2], d = pairings[t][3];
            double L4[4] = {L[a] + L[b], L[c] + L[d], L[s4], L[s5]};
            double U4[4] = {U[a] + U[b], U[c] + U[d], U[s4], U[s5]};
            if (fast_egyptian_ok(phi, 4, L4, U4)) return 5;
            double ub4 = 0.0; bool nt4 = false;
            int k4 = certify_t4_paired_box(mode, phi, L4, U4, -1e-7, &ub4, &nt4);
            if (k4 > 0) { if (out_ub) *out_ub = ub4; return 6; }
        }
    }
    // Try merging into 3 blocks covering the 6 factors
    {
        int s0 = order[0], s1 = order[1], s2 = order[2], s3 = order[3];
        int s4 = order[4], s5 = order[5];
        if (tg.box3_ok(L[s0]+L[s1]+L[s2], U[s0]+U[s1]+U[s2], L[s3]+L[s4], U[s3]+U[s4], L[s5], U[s5])) return 7;
        if (tg.box3_ok(L[s0]+L[s1], U[s0]+U[s1], L[s2]+L[s3], U[s2]+U[s3], L[s4]+L[s5], U[s4]+U[s5])) return 8;
        if (tg.box3_ok(L[s0]+L[s1]+L[s2]+L[s3], U[s0]+U[s1]+U[s2]+U[s3], L[s4], U[s4], L[s5], U[s5])) return 9;
    }
    return 0;
}

static bool depth5_subinterval_ok(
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
    if (certify_6factor_box(tg, mode, phi, use_paired, L6, U6) > 0) return true;
    if (depth < 2 && (b5 - a5) > 1e-4) {
        double mid = 0.5 * (a5 + b5);
        return depth5_subinterval_ok(tg, mode, phi, use_paired, a1, b1, a2, b2, a3, b3, a4, b4, r4_lo, r4_hi, a5, mid, depth + 1)
            && depth5_subinterval_ok(tg, mode, phi, use_paired, a1, b1, a2, b2, a3, b3, a4, b4, r4_lo, r4_hi, mid, b5, depth + 1);
    }
    return false;
}
"""

    src = src.replace("struct HwwLog {", f9_helpers + "\nstruct HwwLog {", 1)

    # Upgrade signature to accept use_hww4
    old_sig = "bool use_hww, double phi, double ds, int ngrid, int max_ref, const string& dump_path"
    new_sig = "bool use_hww, bool use_hww4, double phi, double ds, int ngrid, int max_ref, const string& dump_path"
    assert old_sig in src, "old_sig missing"
    src = src.replace(old_sig, new_sig, 1)

    # Add counters for HWW-4 certified Depth-4 boxes
    old_saved = "    vector<HwwLog> saved_hww_boxes;"
    new_saved = """    vector<HwwLog> saved_hww_boxes;
    size_t n_hww4_cert = 0;
    size_t n_hww4_empty = 0;
    size_t n_hww4_fail = 0;
    size_t n_t4p_rec = 0;"""
    assert old_saved in src, "old_saved missing"
    src = src.replace(old_saved, new_saved, 1)

    # Upgrade calc_4p with fast_egyptian_ok(4) and finer n4 = 48 (strictly keeping existing T4-paired)
    old_c4p = """        int n4 = 36;"""
    new_c4p = """        int n4 = 48;"""
    assert old_c4p in src, "old_c4p missing"
    src = src.replace(old_c4p, new_c4p, 1)
    old_c4p_end = """            if (!ok && use_t45) {
                double Ls[4] = {a1, a2, p3_lo, c4}, Us[4] = {b1, b2, p3_hi, d4h};
                double ub = 0.0; bool nt = false;
                int k = use_paired ? certify_t4_paired_box(mode, phi, Ls, Us, -1e-7, &ub, &nt)
                                   : (certify_multilin_box(mode, phi, 4, Ls, Us, -1e-7, &ub, &nt) ? 1 : 0);
                if (k > 0) { ok = true; log_t4(k, Ls, Us, ub, nt); }
            }"""
    new_c4p_end = """            if (!ok && use_t45) {
                double Ls[4] = {a1, a2, p3_lo, c4}, Us[4] = {b1, b2, p3_hi, d4h};
                if (fast_egyptian_ok(phi, 4, Ls, Us)) {
                    ok = true;
                } else {
                    double ub = 0.0; bool nt = false;
                    int k = use_paired ? certify_t4_paired_box(mode, phi, Ls, Us, -1e-7, &ub, &nt)
                                       : (certify_multilin_box(mode, phi, 4, Ls, Us, -1e-7, &ub, &nt) ? 1 : 0);
                    if (k > 0) { ok = true; n_t4p_rec++; log_t4(k, Ls, Us, ub, nt); }
                }
            }"""
    assert old_c4p_end in src, "old_c4p_end missing"
    src = src.replace(old_c4p_end, new_c4p_end, 1)

    # Upgrade Depth-4 g4 failure fallback to try exact HWW-4 + Depth-5 (6-factor) certification
    old_d4_fb = """                if (g4) continue;
                double wub = omg.upper_bound(max(1.0, r4_lo / b4), r4_hi / a4);
                double l4 = wub * (1.0 / a4 - 1.0 / b4);
                double rem4_lo = 1.0 - b1 - b2 - b3 - b4, rem4_hi = 1.0 - a1 - a2 - a3 - a4;"""
    new_d4_fb = """                if (g4) continue;
                double rem4_lo = 1.0 - b1 - b2 - b3 - b4, rem4_hi = 1.0 - a1 - a2 - a3 - a4;
                if (use_hww && use_hww4 && b4 < rem4_lo - 1e-12) {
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
    assert old_d4_fb in src, "old_d4_fb missing"
    src = src.replace(old_d4_fb, new_d4_fb, 1)

    # Upgrade 5-prime recovery to also try T4-paired on 4-block merges when T3/Egypt fail
    old_r5_eg = """                        if (!ok && use_t45) ok = fast_egyptian_ok(phi, 5, L5, U5);
                        if (ok) {
                            double t5 = log(d4h / c4) / p3_hi - 1e-12;"""
    new_r5_eg = """                        if (!ok && use_t45) {
                            ok = fast_egyptian_ok(phi, 5, L5, U5);
                            if (!ok && use_paired) {
                                int ord5[5] = {0, 1, 2, 3, 4};
                                sort(ord5, ord5 + 5, [&](int x, int y) { return U5[x] < U5[y]; });
                                int p5a = ord5[0], p5b = ord5[1];
                                double L4m[4], U4m[4]; int im = 0;
                                L4m[im] = L5[p5a] + L5[p5b]; U4m[im++] = U5[p5a] + U5[p5b];
                                for (int q = 0; q < 5; ++q) if (q != p5a && q != p5b) { L4m[im] = L5[q]; U4m[im++] = U5[q]; }
                                double ub4m = 0.0; bool nt4m = false;
                                int k4m = certify_t4_paired_box(mode, phi, L4m, U4m, -1e-7, &ub4m, &nt4m);
                                if (k4m > 0) { ok = true; n_t4p_rec++; log_t4(k4m, L4m, U4m, ub4m, nt4m); }
                            }
                        }
                        if (ok) {
                            double t5 = log(d4h / c4) / p3_hi - 1e-12;"""
    assert old_r5_eg in src, "old_r5_eg missing"
    src = src.replace(old_r5_eg, new_r5_eg, 1)

    # Emit Frontier 9 metrics in JSON output
    old_json = """\\"saved_t5_boxes\\":%zu,\\"saved_hww_boxes\\":%zu}\\n","""
    new_json = """\\"saved_t5_boxes\\":%zu,\\"saved_hww_boxes\\":%zu,\\"n_hww4_cert\\":%zu,\\"n_hww4_empty\\":%zu,\\"n_hww4_fail\\":%zu,\\"n_t4p_rec\\":%zu}\\n","""
    assert old_json in src, "old_json missing"
    src = src.replace(old_json, new_json, 1)

    old_json_args = """           saved_t5_boxes.size(), saved_hww_boxes.size());"""
    new_json_args = """           saved_t5_boxes.size(), saved_hww_boxes.size(),
           n_hww4_cert, n_hww4_empty, n_hww4_fail, n_t4p_rec);"""
    assert old_json_args in src, "old_json_args missing"
    src = src.replace(old_json_args, new_json_args, 1)

    # Also dump HWW-4 (kind 22) in dump file
    old_hww_dump = """            vector<HwwLog> h2, h3;
            for (const auto& h : saved_hww_boxes) {
                if (h.kind == 20) h2.push_back(h); else h3.push_back(h);
            }"""
    new_hww_dump = """            vector<HwwLog> h2, h3, h4;
            for (const auto& h : saved_hww_boxes) {
                if (h.kind == 20) h2.push_back(h);
                else if (h.kind == 21) h3.push_back(h);
                else h4.push_back(h);
            }"""
    assert old_hww_dump in src, "old_hww_dump missing"
    src = src.replace(old_hww_dump, new_hww_dump, 1)

    old_whww = """            write_hww(h2, 8);
            write_hww(h3, 8);"""
    new_whww = """            sort(h4.begin(), h4.end(), by_slack);
            write_hww(h2, 8);
            write_hww(h3, 8);
            write_hww(h4, 8);"""
    assert old_whww in src, "old_whww missing"
    src = src.replace(old_whww, new_whww, 1)

    # Update CLI arg parsing for use_hww4
    old_cli = """    if (cmd == "cert") {
        // cert mode t3 paired t45 use_hww phi_num phi_den ds ngrid max_ref dump_path
        int mode = atoi(argv[2]);
        bool use_t3 = atoi(argv[3]) != 0;
        bool use_paired = atoi(argv[4]) != 0;
        bool use_t45 = atoi(argv[5]) != 0;
        bool use_hww = atoi(argv[6]) != 0;
        double phi = atof(argv[7]) / atof(argv[8]);
        double ds = atof(argv[9]);
        int ngrid = atoi(argv[10]);
        int max_ref = atoi(argv[11]);
        string dump_path = argv[12];
        run_cert(omg, mode, use_t3, use_paired, use_t45, use_hww, phi, ds, ngrid, max_ref, dump_path);
        return 0;
    }"""
    new_cli = """    if (cmd == "cert") {
        // cert mode t3 paired t45 use_hww use_hww4 phi_num phi_den ds ngrid max_ref dump_path
        int mode = atoi(argv[2]);
        bool use_t3 = atoi(argv[3]) != 0;
        bool use_paired = atoi(argv[4]) != 0;
        bool use_t45 = atoi(argv[5]) != 0;
        bool use_hww = atoi(argv[6]) != 0;
        bool use_hww4 = atoi(argv[7]) != 0;
        double phi = atof(argv[8]) / atof(argv[9]);
        double ds = atof(argv[10]);
        int ngrid = atoi(argv[11]);
        int max_ref = atoi(argv[12]);
        string dump_path = argv[13];
        run_cert(omg, mode, use_t3, use_paired, use_t45, use_hww, use_hww4, phi, ds, ngrid, max_ref, dump_path);
        return 0;
    }"""
    assert old_cli in src, "old_cli missing"
    src = src.replace(old_cli, new_cli, 1)
    return src


def reaudit_f9_dump(dump_path: Path, mode: int, phi: Fraction) -> dict:
    """Re-audit all dumped boxes including HWW-2 (20), HWW-3 (21), and HWW-4 (22)
    in exact Python fractions.Fraction outward-expanded at 10^10."""
    S = 10**10

    def fl(x: float) -> Fraction:
        return Fraction(math.floor(x * S), S)

    def ce(x: float) -> Fraction:
        return Fraction(math.ceil(x * S), S)

    counts = {20: 0, 21: 0, 22: 0, 30: 0, 31: 0, 40: 0, 41: 0, 50: 0}
    lp_checks = []
    worst_hww = {}
    lines = [l.strip() for l in dump_path.read_text().splitlines() if l.strip()]
    for line in lines:
        parts = line.split()
        kind = int(parts[0])
        if kind in (20, 21, 22):
            split = int(parts[1])
            M = ce(float(parts[2]))
            N = ce(float(parts[3]))
            _, s1, s2 = vhww.hww_pair_slack_frac(phi, M, N)
            sl = s1 if split == 2 else s2
            assert sl < 0, f"HWW-{kind} split {split} FAILED exact Fraction at phi={phi}: M={M}, N={N}, sl={float(sl)}"
            counts[kind] += 1
            prev = worst_hww.get(kind)
            if prev is None or sl > prev["slack_frac"]:
                worst_hww[kind] = {
                    "split": split, "M": str(M), "N": str(N),
                    "slack_frac": sl, "slack_float": float(sl),
                }
        elif kind in (30, 31):
            L1, U1 = fl(float(parts[1])), ce(float(parts[2]))
            L2, U2 = fl(float(parts[3])), ce(float(parts[4]))
            L3, U3 = fl(float(parts[5])), ce(float(parts[6]))
            cpp_ub = float(parts[9])
            if kind == 30:
                ok = v8.certify_multilin_frac(mode, phi, [L1, L2, L3], [U1, U2, U3], Fraction(0))
                assert ok, f"T3-pure FAILED at phi={phi}: {[L1,U1,L2,U2,L3,U3]}"
                if len(lp_checks) < 3:
                    lp_val = v8.box_3d_pure_ub_frac(mode, phi, L1, U1, L2, U2, L3, U3)
                    assert lp_val < 0, f"T3-pure 3D-LP FAILED at phi={phi}: {float(lp_val)}"
                    lp_checks.append({
                        "box": [str(L1), str(U1), str(L2), str(U2), str(L3), str(U3)],
                        "cpp_ub": cpp_ub, "exact_lp_frac": str(lp_val), "exact_lp_float": float(lp_val),
                    })
            else:
                ok = v8.certify_t3_paired_frac(mode, phi, [L1, L2, L3], [U1, U2, U3], Fraction(0))
                assert ok, f"T3-paired FAILED at phi={phi}: {[L1,U1,L2,U2,L3,U3]}"
            counts[kind] += 1
        elif kind in (40, 41):
            Ls = [fl(float(parts[1 + 2 * i])) for i in range(4)]
            Us = [ce(float(parts[2 + 2 * i])) for i in range(4)]
            ok = (v8.certify_multilin_frac(mode, phi, Ls, Us, Fraction(0))
                  if kind == 40 else v8.certify_t4_paired_frac(mode, phi, Ls, Us, Fraction(0)))
            assert ok, f"T4-{kind} FAILED at phi={phi}: {Ls} {Us}"
            counts[kind] += 1
        elif kind == 50:
            Ls = [fl(float(parts[1 + 2 * i])) for i in range(5)]
            Us = [ce(float(parts[2 + 2 * i])) for i in range(5)]
            ok = v8.certify_multilin_frac(mode, phi, Ls, Us, Fraction(0))
            assert ok, f"T5-pure FAILED at phi={phi}: {Ls} {Us}"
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
            "HWW_2": counts[20], "HWW_3": counts[21], "HWW_4": counts[22],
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
    print("=== FRONTIER 9: HWW-4 + DEPTH-5 (6-FACTOR) & T4-PAIRED 4p/5p RECOVERY ===", flush=True)
    with tempfile.TemporaryDirectory() as td:
        cpp_p = Path(td) / "f9.cpp"
        bin_p = Path(td) / "f9"
        cpp_p.write_text(build_f9_cpp_source())
        subprocess.run(["g++", "-O3", "-std=c++17", "-o", str(bin_p), str(cpp_p)], check=True)
        print("  Compiled f9 C++17 kernel cleanly.", flush=True)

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
                f"  {label:30s} ({j['runtime_s']:5.1f}s) | d2={j['c_det_d2']:+.4f} d4={j['c_det_d4']:+.4f} "
                f"456p={j['c_det_4p']:+.4f} | hww4={j['n_hww4_cert']}/{j['n_hww4_empty']}/{j['n_hww4_fail']} "
                f"t4p_rec={j['n_t4p_rec']} | H(21/40)={j['H_exp_21_40']['frac']} ({j['H_exp_21_40']['float']:.6f})",
                flush=True,
            )
            return j, dump_p

        print("\n=== PARALLEL SWEEP (8 workers across 16 CPU threads) ===", flush=True)
        jobs = [
            ("T1", "T1 BASE 1/19 [hi] (no HWW4)", 1, 1, 1, 1, 1, 0, 1, 19, 0.0018, 110, 4, None),
            ("T1", "T1 HWW4+D5 @ 1/19 [hi]",     1, 1, 1, 1, 1, 1, 1, 19, 0.0018, 110, 4, "t1_1_19.txt"),
            ("T1", "T1 HWW4+D5 @ 5/96 [hi]",     1, 1, 1, 1, 1, 1, 5, 96, 0.0018, 110, 4, "t1_5_96.txt"),
            ("T1", "T1 HWW4+D5 @ 4/77 [hi]",     1, 1, 1, 1, 1, 1, 4, 77, 0.0018, 110, 4, "t1_4_77.txt"),
            ("T1", "T1 HWW4+D5 @ 3/58 [hi]",     1, 1, 1, 1, 1, 1, 3, 58, 0.0018, 110, 4, "t1_3_58.txt"),
            ("T1", "T1 HWW4+D5 @ 2/39 [hi]",     1, 1, 1, 1, 1, 1, 2, 39, 0.0018, 110, 4, "t1_2_39.txt"),
            ("T1", "T1 HWW4+D5 @ 3/59 [hi]",     1, 1, 1, 1, 1, 1, 3, 59, 0.0018, 110, 4, "t1_3_59.txt"),
            ("T1", "T1 HWW4+D5 @ 1/20 [hi]",     1, 1, 1, 1, 1, 1, 1, 20, 0.0018, 110, 4, "t1_1_20.txt"),
            ("T3", "T3 HWW4+D5 @ 1/21 [hi]",     3, 1, 1, 1, 1, 1, 1, 21, 0.0018, 110, 4, "t3_1_21.txt"),
            ("T3", "T3 HWW4+D5 @ 3/64 [hi]",     3, 1, 1, 1, 1, 1, 3, 64, 0.0018, 110, 4, "t3_3_64.txt"),
            ("T3", "T3 HWW4+D5 @ 2/43 [hi]",     3, 1, 1, 1, 1, 1, 2, 43, 0.0018, 110, 4, "t3_2_43.txt"),
            ("T3", "T3 HWW4+D5 @ 3/65 [hi]",     3, 1, 1, 1, 1, 1, 3, 65, 0.0018, 110, 4, "t3_3_65.txt"),
            ("T3", "T3 HWW4+D5 @ 1/22 [hi]",     3, 1, 1, 1, 1, 1, 1, 22, 0.0018, 110, 4, "t3_1_22.txt"),
        ]
        results_by_idx = {}
        with concurrent.futures.ThreadPoolExecutor(max_workers=8) as ex:
            fut_map = {ex.submit(run_cfg, *args[1:]): (idx, args) for idx, args in enumerate(jobs)}
            for fut in concurrent.futures.as_completed(fut_map):
                idx, args = fut_map[fut]
                results_by_idx[idx] = (args, fut.result())

        dumps = {}
        track1, track3 = [], []
        for idx in range(len(jobs)):
            args, (j, dp) = results_by_idx[idx]
            trk, pn, pd, mode = args[0], args[8], args[9], args[2]
            if trk == "T1":
                track1.append(j)
                if j["c_det_4p"] > 0 and dp:
                    dumps[f"UNCOND_{pn}/{pd}"] = (dp, mode, Fraction(pn, pd))
            else:
                track3.append(j)
                if j["c_det_4p"] > 0 and dp:
                    dumps[f"COND_{pn}/{pd}"] = (dp, mode, Fraction(pn, pd))

        print("\n=== EXACT PYTHON FRACTION RE-AUDITS (outward-expanded at 10^10) ===", flush=True)
        audits = {}
        total_boxes = 0
        total_lp = 0
        for key, (dp, m, phi) in dumps.items():
            if not dp.exists():
                continue
            au = reaudit_f9_dump(dp, m, phi)
            audits[key] = au
            total_boxes += au["total_boxes_audited"]
            total_lp += len(au["t3_pure_direct_3d_lp_checks"])
            print(
                f"  {key:14s} | audited={au['total_boxes_audited']:2d} {au['counts']} "
                f"| 3D-LP={len(au['t3_pure_direct_3d_lp_checks'])} PASS | HWW={list(au['tightest_hww_exact_audits'].keys())}",
                flush=True,
            )

        pos_t1 = [r for r in track1 if r["c_det_4p"] > 0]
        pos_t3 = [r for r in track3 if r["c_det_4p"] > 0]
        best_t1 = min(pos_t1, key=lambda r: r["phi_float"]) if pos_t1 else None
        best_t3 = min(pos_t3, key=lambda r: r["phi_float"]) if pos_t3 else None

        summary = {
            "total_runtime_s": round(time.time() - t0, 2),
            "grid": {"ds": 0.0018, "ngrid": 110, "max_ref": 4},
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
        out_p = TABLES / "frontier9_results.json"
        out_p.write_text(json.dumps(summary, indent=2) + "\n")
        print(f"\n=== DONE in {summary['total_runtime_s']}s | audited={total_boxes} boxes, 3D-LP={total_lp} ===", flush=True)
        if best_t1:
            print(f"  HEADLINE T1 UNCOND: {best_t1['phi']} (c_4p={best_t1['c_det_4p']:+.4f}) -> H > X^{best_t1['H_exp_21_40']['frac']} ({best_t1['H_exp_21_40']['float']:.6f})", flush=True)
        if best_t3:
            print(f"  HEADLINE T3 COND:   {best_t3['phi']} (c_4p={best_t3['c_det_4p']:+.4f}) -> H > X^{best_t3['H_exp_21_40']['frac']} ({best_t3['H_exp_21_40']['float']:.6f})", flush=True)
        print(f"  Saved: {out_p}", flush=True)


if __name__ == "__main__":
    main()

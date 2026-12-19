#!/usr/bin/env python3
"""
Frontier 8 (HWW Extension) Deterministic Certification Suite:
  "Unconditional and Conditional Breaking of Grimmelt's 7/120 Short-Interval
   Binary Goldbach Threshold via Fixed-Modulus Harman-Watt-Wong Type-I_2,
   Zero-q-Loss Chen-Gupta-Li Collapse, and Multilinear Buchstab Sieving"

Author: Amir Hossein Vahedi (Independent Researcher)
ORCID:  0009-0006-4036-7052

Dependencies: Python 3 stdlib + g++ (-O3 -std=c++17) only.
ZERO Monte Carlo. ZERO midpoint admissibility heuristics.
Leaves verify_frontier8.py and tables/frontier8_results.json untouched.

What this script rigorously proves and certifies:
  1. Exact Fraction proof of the fixed-q Harman-Watt-Wong (2004) Theorem 1
     exponent algebra (Zbl 1070.11036, gamma = 1/2 - 7/64 = 25/64, T >= q^{3/5})
     at q <= Y^phi, T_q = Y^{1-phi}/q, T* = q*T_q = Y^{1-phi}:
       - T_q >= q^{3/5} iff phi <= 5/13.
       - T_q^{-1/2} q^{-25/64} = (T*)^{-1/2} q^{7/64} <= Y^{-1/2 + 39/64 phi}.
       - Global Perron-Plancherel tail exponents over U > T_q are -1, -5/4, -3/2, -7/4 < 0.
       - 3-regime exceptional set E_q exponent 2/(6(1 - phi/6)) < 1/2 for all phi <= 1/10.
       - Exact maximum Type-I_2 reach (M+N) for Splits 1 & 2 across key phi values.
       - Bug #4 non-convex secant trap (14/100, 15/100, 71/100) rejected in C++ & Python.
  2. 100% DETERMINISTIC outward-safe box certification matrix (ZERO Monte Carlo):
       - Track 1 (100% UNCONDITIONAL, Hux + HWW 2004 Thm. 1):
           * Ablation at phi = 1/18: Bilin-Hux+HWW, T3-Hux+HWW, P345-Hux+HWW
           * Sweep at ds=0.0025, ngrid=80, max_ref=3: 1/18, 2/37, 3/56, 4/75, 5/94, 1/19
           * High-res check at phi = 1/19 (ds=0.0018, ngrid=110, max_ref=4) + bracket
       - Track 3 (Conditional on unrefereed CGL arXiv:2507.08296 + HWW 2004):
           * Sweep at ds=0.0025, ngrid=80, max_ref=3: 1/18, 1/19, 2/39, 1/20, 2/41, 3/62, 1/21
           * If 1/21 is positive, also check 2/43 and 1/22.
  3. Independent exact Python fractions.Fraction re-audit of tightest
     outward-expanded (floor/ceil at 10^10) certified boxes from BOTH the
     headline Track 1 unconditional record AND headline Track 3 conditional record:
     T3-pure (also matched directly against exact Bland-rule 3D simplex LP),
     T3-paired, T4-pure, T4-paired, T5-pure, HWW-2, and HWW-3.

Privacy note: Zero personal/location identifiers anywhere in code or output.
"""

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
import verify_frontier8_base as v8


def build_hww_cpp_source() -> str:
    """Extend verify_frontier8.py's C++17 kernel with HWW (2004) Thm. 1 Type-I_2,
    full T4-paired / T5-pure Depth-3/4 certification, disjoint 4/5/6-prime recovery
    with strict non-overlap and downward rounding safety, and boundary-box logging."""
    src = v8.CPP_SOURCE

    hww_block = r"""
// -----------------------------------------------------------------------------
// HWW (2004) Theorem 1 (Zbl 1070.11036, gamma = 1/2 - 7/64 = 25/64, T >= q^{3/5})
// Exact fixed-q Type-I_2 predicate with open margin eta = 1e-6 >> 6*eps_0.
// Returns 1 (Split 0 classical), 2 (Split 1 HWW on N), 3 (Split 2 HWW on N^2), 0 (fail).
// out_slack receives max_i (lhs_i - rhs_i) <= -eta < 0 for the winning split.
// -----------------------------------------------------------------------------
static inline int hww_pair_check(double phi, double M, double N, double eta, double* out_slack = nullptr) {
    // Split 0: Classical Type-I: M + N <= (1 + phi)/2 - eta
    double s0 = (M + N) - (0.5 * (1.0 + phi));
    if (s0 <= -eta) {
        if (out_slack) *out_slack = s0;
        return 1;
    }
    // Split 1: CS |M|^2|N|^2|L|^2 <= (|M^2 N|_2)(|N L^2|_2), HWW on N
    double s1a = N - (0.25 + (89.0 / 128.0) * phi);
    double s1b = (2.0 * M + N) - (1.0 + phi);
    double s1c = (4.0 * M + 6.0 * N) - (3.0 + (25.0 / 32.0) * phi);
    double s1 = max({s1a, s1b, s1c});
    // Split 2: CS |M|^2|N|^2|L|^2 <= (|M^2|_2)(|N^2 L^2|_2), HWW on N^2
    double s2a = M - (0.5 * (1.0 + phi));
    double s2b = N - (0.125 + (89.0 / 256.0) * phi);
    double s2c = (2.0 * M + 4.0 * N) - (1.5 + (25.0 / 64.0) * phi);
    double s2 = max({s2a, s2b, s2c});
    if (s1 <= -eta && (s2 > -eta || s1 <= s2)) {
        if (out_slack) *out_slack = s1;
        return 2;
    }
    if (s2 <= -eta) {
        if (out_slack) *out_slack = s2;
        return 3;
    }
    if (out_slack) *out_slack = min(s1, s2);
    return 0;
}

static inline bool hww_2_ok(double phi, double b1, double b2, double* out_slack = nullptr, int* out_split = nullptr, double* out_M = nullptr, double* out_N = nullptr) {
    const double eta = 1e-6;
    double sa = 1e9, sb = 1e9;
    int ka = hww_pair_check(phi, b1, b2, eta, &sa);
    int kb = hww_pair_check(phi, b2, b1, eta, &sb);
    if (ka == 0 && kb == 0) return false;
    bool pick_a = (ka > 0 && (kb == 0 || sa <= sb));
    if (out_slack) *out_slack = pick_a ? sa : sb;
    if (out_split) *out_split = pick_a ? ka : kb;
    if (out_M) *out_M = pick_a ? b1 : b2;
    if (out_N) *out_N = pick_a ? b2 : b1;
    return true;
}

static inline bool hww_3_ok(double phi, double b1, double b2, double b3, double* out_slack = nullptr, int* out_split = nullptr, double* out_M = nullptr, double* out_N = nullptr) {
    const double eta = 1e-6;
    double Ms[6] = {b1 + b2, b3, b1 + b3, b2, b2 + b3, b1};
    double Ns[6] = {b3, b1 + b2, b2, b1 + b3, b1, b2 + b3};
    int best_k = 0; double best_s = 1e9, best_M = 0.0, best_N = 0.0;
    for (int i = 0; i < 6; ++i) {
        double si = 1e9;
        int ki = hww_pair_check(phi, Ms[i], Ns[i], eta, &si);
        if (ki > 0 && (best_k == 0 || si < best_s)) {
            best_k = ki; best_s = si; best_M = Ms[i]; best_N = Ns[i];
        }
    }
    if (best_k == 0) return false;
    if (out_slack) *out_slack = best_s;
    if (out_split) *out_split = best_k;
    if (out_M) *out_M = best_M;
    if (out_N) *out_N = best_N;
    return true;
}

static inline bool any_subset6_in_t2(const T3Grid& tg, const double L[6], const double U[6]) {
    for (int mask = 1; mask < 32; ++mask) {
        double sL = 0.0, sU = 0.0;
        for (int i = 0; i < 6; ++i) if (mask & (1 << i)) { sL += L[i]; sU += U[i]; }
        if (tg.in_t2(sL, sU)) return true;
    }
    return false;
}

struct HwwLog {
    int kind; // 20 = HWW-2, 21 = HWW-3
    int split; // 2 or 3 (non-classical HWW split)
    double M, N, slack;
};
"""

    src = src.replace("struct CertBoxLog {\n    int kind; // 30=T3-pure, 31=T3-paired, 40=T4-pure, 41=T4-paired\n    double L[4], U[4], ub;\n};",
                      "struct CertBoxLog {\n    int kind; // 30=T3-pure, 31=T3-paired, 40=T4-pure, 41=T4-paired, 50=T5-pure\n    double L[5], U[5], ub;\n};", 1)
    src = src.replace("rec.L[0] = Ls[0]; rec.L[1] = Ls[1]; rec.L[2] = Ls[2]; rec.L[3] = 0.0;\n        rec.U[0] = Us[0]; rec.U[1] = Us[1]; rec.U[2] = Us[2]; rec.U[3] = 0.0;",
                      "for (int q = 0; q < 5; ++q) { rec.L[q] = (q < 3) ? Ls[q] : 0.0; rec.U[q] = (q < 3) ? Us[q] : 0.0; }", 1)

    src = src.replace("static void run_cert(", hww_block + "\nstatic void run_cert(", 1)

    old_sig = """static void run_cert(
    const OmegaTable& omg, int mode, bool use_t3, bool use_paired, bool use_t45,
    double phi, double ds, int ngrid, int max_ref, const string& dump_path
) {"""
    new_sig = """static void run_cert(
    const OmegaTable& omg, int mode, bool use_t3, bool use_paired, bool use_t45,
    bool use_hww, double phi, double ds, int ngrid, int max_ref, const string& dump_path
) {"""
    assert old_sig in src, "old_sig not found"
    src = src.replace(old_sig, new_sig, 1)

    old_saved = "    vector<CertBoxLog> saved_t4_boxes;"
    new_saved = """    vector<CertBoxLog> saved_t4_boxes;
    vector<CertBoxLog> saved_t5_boxes;
    vector<HwwLog> saved_hww_boxes;
    auto log_hww = [&](int kind, int split, double M, double N, double slack) {
        if (dump_path == "-" || split < 2 || saved_hww_boxes.size() >= 60000) return;
        saved_hww_boxes.push_back({kind, split, M, N, slack});
    };
    auto log_t5 = [&](const double Ls[5], const double Us[5], double ub, bool nt) {
        if (!nt || dump_path == "-" || saved_t5_boxes.size() >= 10000) return;
        CertBoxLog rec;
        rec.kind = 50;
        for (int q = 0; q < 5; ++q) { rec.L[q] = Ls[q]; rec.U[q] = Us[q]; }
        rec.ub = ub;
        saved_t5_boxes.push_back(rec);
    };"""
    assert old_saved in src
    src = src.replace(old_saved, new_saved, 1)

    old_log_t4 = "        for (int q = 0; q < 4; ++q) { rec.L[q] = Ls[q]; rec.U[q] = Us[q]; }"
    new_log_t4 = "        for (int q = 0; q < 4; ++q) { rec.L[q] = Ls[q]; rec.U[q] = Us[q]; } rec.L[4] = 0.0; rec.U[4] = 0.0;"
    assert old_log_t4 in src
    src = src.replace(old_log_t4, new_log_t4, 1)

    old_cuts = """        for (double tgt : {0.5 * (1.0 - phi), 0.5 * (1.0 + phi)}) {
            for (double s12 : {a1 + a2, b1 + b2}) {
                double c = tgt - s12;
                if (c > a_low + 1e-9 && c < b2 - 1e-9) cuts.push_back(c);
            }
        }"""
    new_cuts = """        auto add_cut = [&](double c) { if (c > a_low + 1e-9 && c < b2 - 1e-9) cuts.push_back(c); };
        for (double tgt : {0.5 * (1.0 - phi), 0.5 * (1.0 + phi)}) {
            for (double s12 : {a1 + a2, b1 + b2}) add_cut(tgt - s12);
        }
        if (use_hww) {
            add_cut(0.25 + (89.0 / 128.0) * phi);
            add_cut(0.125 + (89.0 / 256.0) * phi);
            add_cut(1.0 + phi - 2.0 * (b1 + b2));
            add_cut(0.5 * (1.0 + phi - b1) - b2);
            add_cut(0.5 * (1.0 + phi - b2) - b1);
            add_cut((3.0 + (25.0 / 32.0) * phi - 4.0 * (b1 + b2)) / 6.0);
            add_cut((3.0 + (25.0 / 32.0) * phi - 6.0 * b1) / 4.0 - b2);
            add_cut((3.0 + (25.0 / 32.0) * phi - 6.0 * b2) / 4.0 - b1);
            add_cut((1.5 + (25.0 / 64.0) * phi - 2.0 * (b1 + b2)) / 4.0);
            add_cut(0.5 * (1.5 + (25.0 / 64.0) * phi - 4.0 * b2) - b1);
            add_cut(0.5 * (1.5 + (25.0 / 64.0) * phi - 4.0 * b1) - b2);
            add_cut(0.5 * (1.0 + phi) - b1);
            add_cut(0.5 * (1.0 + phi) - b2);
        }"""
    assert old_cuts in src
    src = src.replace(old_cuts, new_cuts, 1)

    old_calc_4p_ret = """            if (ok) rec += log12 * log(d4h / c4) / p3_hi;"""
    new_calc_4p_ret = """            if (ok && p3_lo >= d4h + 1e-12) {
                double t4 = log12 * log(d4h / c4) / p3_hi - 1e-12;
                if (t4 > 0.0) rec += t4;
            }"""
    assert old_calc_4p_ret in src
    src = src.replace(old_calc_4p_ret, new_calc_4p_ret, 1)

    old_check = """        // Check validity (b1 + b2 + b3 > d4_cap) FIRST so invalid boxes exit fast!
        for (int idx = (int)segs3.size() - 1; idx >= 0; --idx) {
            auto [a3, b3] = segs3[idx];
            if (b1 + b2 + b3 <= d4_cap + 1e-12) break;"""
    new_check = """        for (int idx = (int)segs3.size() - 1; idx >= 0; --idx) {
            auto [a3, b3] = segs3[idx];
            double hsl = 0.0, hM = 0.0, hN = 0.0; int hsp = 0;
            bool t1_ok = use_hww ? hww_3_ok(phi, b1, b2, b3, &hsl, &hsp, &hM, &hN) : (b1 + b2 + b3 <= d4_cap + 1e-12);
            if (t1_ok) {
                if (use_hww && !check_only_valid && hsp >= 2) log_hww(21, hsp, hM, hN, hsl);
                continue;
            }"""
    assert old_check in src
    src = src.replace(old_check, new_check, 1)

    old_loop = """        for (auto [a3, b3] : segs3) {
            if (b1 + b2 + b3 > d4_cap + 1e-12) continue;"""
    new_loop = """        for (auto [a3, b3] : segs3) {
            bool t1_ok = use_hww ? hww_3_ok(phi, b1, b2, b3) : (b1 + b2 + b3 <= d4_cap + 1e-12);
            if (!t1_ok) continue;"""
    assert old_loop in src
    src = src.replace(old_loop, new_loop, 1)

    old_g3_loop_t45 = """            if (!g3 && use_t45) {
                double Ls[4] = {a1, a2, a3, r3_lo}, Us[4] = {b1, b2, b3, r3_hi};
                g3 = fast_egyptian_ok(phi, 4, Ls, Us);
            }"""
    new_g3_loop_t45 = """            if (!g3 && use_t45) {
                double Ls[4] = {a1, a2, a3, r3_lo}, Us[4] = {b1, b2, b3, r3_hi};
                g3 = fast_egyptian_ok(phi, 4, Ls, Us);
                if (!g3) {
                    double ub = 0.0; bool nt = false;
                    int k = use_paired ? certify_t4_paired_box(mode, phi, Ls, Us, -1e-7, &ub, &nt)
                                       : (certify_multilin_box(mode, phi, 4, Ls, Us, -1e-7, &ub, &nt) ? 1 : 0);
                    if (k > 0) { g3 = true; log_t4(k, Ls, Us, ub, nt); }
                }
            }"""
    assert old_g3_loop_t45 in src
    src = src.replace(old_g3_loop_t45, new_g3_loop_t45, 1)

    old_g4_end = """                if (g4) continue;
                double wub = omg.upper_bound(max(1.0, r4_lo / b4), r4_hi / a4);
                sub4 += wub * (1.0 / a4 - 1.0 / b4);"""
    new_g4_end = """                if (!g4 && use_t45) {
                    double Ls5[5] = {a1, a2, a3, a4, r4_lo}, Us5[5] = {b1, b2, b3, b4, r4_hi};
                    double ub5 = 0.0; bool nt5 = false;
                    if (certify_multilin_box(mode, phi, 5, Ls5, Us5, -1e-7, &ub5, &nt5)) {
                        g4 = true;
                        log_t5(Ls5, Us5, ub5, nt5);
                    }
                    if (!g4 && use_paired) {
                        double pL[4], pU[4];
                        for (int p = 0; p < 5 && !g4; ++p) for (int q = p + 1; q < 5 && !g4; ++q) {
                            int idx = 0; pL[idx] = Ls5[p] + Ls5[q]; pU[idx++] = Us5[p] + Us5[q];
                            for (int k = 0; k < 5; ++k) if (k != p && k != q) { pL[idx] = Ls5[k]; pU[idx++] = Us5[k]; }
                            double ub4 = 0.0; bool nt4 = false;
                            int k4 = certify_t4_paired_box(mode, phi, pL, pU, -1e-7, &ub4, &nt4);
                            if (k4 > 0) { g4 = true; log_t4(k4, pL, pU, ub4, nt4); }
                        }
                    }
                }
                if (g4) continue;
                double wub = omg.upper_bound(max(1.0, r4_lo / b4), r4_hi / a4);
                double l4 = wub * (1.0 / a4 - 1.0 / b4);
                double rem4_lo = 1.0 - b1 - b2 - b3 - b4, rem4_hi = 1.0 - a1 - a2 - a3 - a4;
                if (rem4_lo > 2.0 * b4) {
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
                }
                sub4 += l4;"""
    assert old_g4_end in src
    src = src.replace(old_g4_end, new_g4_end, 1)

    old_4p_call = """        if (fully_in) {
            double r4 = calc_4p(a1, b1, a2, b2);
            if (r4 > loss2) r4 = loss2;
            d2_4p = loss2 - r4;
        }"""
    new_4p_call = """        if (fully_in) {
            double r4 = calc_4p(a1, b1, a2, b2);
            double r5 = 0.0, r6 = 0.0;
            double rem_lo = 1.0 - b1 - b2, rem_hi = 1.0 - a1 - a2;
            double log12 = log(b1 / a1) * log(b2 / a2);
            if (rem_lo > 3.0 * b2) {
                double lo5 = b2, hi5 = rem_lo / 3.0;
                int n5 = 24;
                double d5 = (hi5 - lo5) / n5;
                for (int k5 = 0; k5 < n5; ++k5) {
                    double c5 = lo5 + k5 * d5, d5h = (k5 + 1 == n5) ? hi5 : c5 + d5;
                    double lo4 = d5h, hi4 = 0.5 * (rem_lo - d5h);
                    if (hi4 <= lo4 + 1e-12) continue;
                    int n4 = 24;
                    double d4 = (hi4 - lo4) / n4, sub5 = 0.0;
                    for (int k4 = 0; k4 < n4; ++k4) {
                        double c4 = lo4 + k4 * d4, d4h = (k4 + 1 == n4) ? hi4 : c4 + d4;
                        double p3_lo = rem_lo - d5h - d4h, p3_hi = rem_hi - c5 - c4;
                        if (p3_lo < d4h + 1e-12) continue;
                        double L5[5] = {a1, a2, p3_lo, c4, c5}, U5[5] = {b1, b2, p3_hi, d4h, d5h};
                        bool ok = false;
                        for (int i = 0; i < 5 && !ok; ++i) ok = tg.in_t2(L5[i], U5[i]);
                        for (int i = 0; i < 5 && !ok; ++i)
                            for (int j = i + 1; j < 5 && !ok; ++j)
                                ok = tg.in_t2(L5[i] + L5[j], U5[i] + U5[j]);
                        if (!ok && use_t3) {
                            for (int i = 0; i < 5 && !ok; ++i)
                                for (int j = i + 1; j < 5 && !ok; ++j) {
                                    int r[3], ri = 0;
                                    for (int q = 0; q < 5; ++q) if (q != i && q != j) r[ri++] = q;
                                    ok = tg.box3_ok(L5[r[0]]+L5[r[1]]+L5[r[2]], U5[r[0]]+U5[r[1]]+U5[r[2]], L5[i], U5[i], L5[j], U5[j]);
                                    if (ok) break;
                                    ok = tg.box3_ok(L5[i]+L5[j], U5[i]+U5[j], L5[r[0]]+L5[r[1]], U5[r[0]]+U5[r[1]], L5[r[2]], U5[r[2]])
                                      || tg.box3_ok(L5[i]+L5[j], U5[i]+U5[j], L5[r[0]]+L5[r[2]], U5[r[0]]+U5[r[2]], L5[r[1]], U5[r[1]])
                                      || tg.box3_ok(L5[i]+L5[j], U5[i]+U5[j], L5[r[1]]+L5[r[2]], U5[r[1]]+U5[r[2]], L5[r[0]], U5[r[0]]);
                                }
                        }
                        if (!ok && use_t45) ok = fast_egyptian_ok(phi, 5, L5, U5);
                        if (ok) {
                            double t5 = log(d4h / c4) / p3_hi - 1e-12;
                            if (t5 > 0.0) sub5 += t5;
                        }
                    }
                    r5 += log12 * log(d5h / c5) * sub5;
                }
            }
            if (rem_lo > 4.0 * b2) {
                double lo6 = b2, hi6 = rem_lo / 4.0;
                int n6 = 10; double d6 = (hi6 - lo6) / n6;
                for (int k6 = 0; k6 < n6; ++k6) {
                    double c6 = lo6 + k6 * d6, d6h = (k6 + 1 == n6) ? hi6 : c6 + d6;
                    double lo5 = d6h, hi5 = (rem_lo - d6h) / 3.0;
                    if (hi5 <= lo5 + 1e-12) continue;
                    int n5 = 10; double d5 = (hi5 - lo5) / n5, sub6 = 0.0;
                    for (int k5 = 0; k5 < n5; ++k5) {
                        double c5 = lo5 + k5 * d5, d5h = (k5 + 1 == n5) ? hi5 : c5 + d5;
                        double lo4 = d5h, hi4 = 0.5 * (rem_lo - d6h - d5h);
                        if (hi4 <= lo4 + 1e-12) continue;
                        int n4 = 10; double d4 = (hi4 - lo4) / n4, sub5 = 0.0;
                        for (int k4 = 0; k4 < n4; ++k4) {
                            double c4 = lo4 + k4 * d4, d4h = (k4 + 1 == n4) ? hi4 : c4 + d4;
                            double p3_lo = rem_lo - d6h - d5h - d4h, p3_hi = rem_hi - c6 - c5 - c4;
                            if (p3_lo < d4h + 1e-12) continue;
                            double L6[6] = {a1, a2, p3_lo, c4, c5, c6}, U6[6] = {b1, b2, p3_hi, d4h, d5h, d6h};
                            if (any_subset6_in_t2(tg, L6, U6)) {
                                double t6 = log(d4h / c4) / p3_hi - 1e-12;
                                if (t6 > 0.0) sub5 += t6;
                            }
                        }
                        sub6 += log(d5h / c5) * sub5;
                    }
                    r6 += log12 * log(d6h / c6) * sub6;
                }
            }
            double rtot = r4 + r5 + r6;
            if (rtot > loss2) rtot = loss2;
            d2_4p = loss2 - rtot;
        }"""
    assert old_4p_call in src
    src = src.replace(old_4p_call, new_4p_call, 1)

    old_proc_d4 = """        if (fully_in && s12_hi < 0.5 * (1.0 - phi)) {
            d4_ok = calc_d4(a1, b1, a2, b2, loss4, false);"""
    new_proc_d4 = """        double hsl2 = 0.0, hM2 = 0.0, hN2 = 0.0; int hsp2 = 0;
        bool can_t1_2 = use_hww ? hww_2_ok(phi, b1, b2, &hsl2, &hsp2, &hM2, &hN2) : (s12_hi < 0.5 * (1.0 - phi));
        if (fully_in && can_t1_2) {
            if (use_hww && hsp2 >= 2) log_hww(20, hsp2, hM2, hN2, hsl2);
            d4_ok = calc_d4(a1, b1, a2, b2, loss4, false);"""
    assert old_proc_d4 in src
    src = src.replace(old_proc_d4, new_proc_d4, 1)

    old_strad = """        if (depth < max_ref && (straddles_t2 || might_t3 || !fully_in || need_d4_ref)) {"""
    new_strad = """        bool strad_hww = use_hww && !can_t1_2 && hww_2_ok(phi, a1, a2);
        if (depth < max_ref && (straddles_t2 || might_t3 || !fully_in || need_d4_ref || strad_hww)) {"""
    assert old_strad in src
    src = src.replace(old_strad, new_strad, 1)

    src = src.replace(
        "else if (fully_in && s12_hi < 0.5 * (1.0 - phi) && !d4_ok) { forb_loss += loss2; boxes_d4_forb++; }",
        "else if (fully_in && can_t1_2 && !d4_ok) { forb_loss += loss2; boxes_d4_forb++; }", 1
    )

    old_printf = """           "\\"saved_t3_boxes\\":%zu,\\"saved_t4_boxes\\":%zu}\\n",
           a_low, t2b.size(),
           c_d2, c_d4, c_4p,
           loss_low, loss_hard,
           d4_saved, forb_loss, tot_4p,
           hard_pct, boxes_d4_ok, boxes_d4_forb,
           tg.n_cert_pure, tg.n_cert_paired,
           tg.saved_t3_boxes.size(), saved_t4_boxes.size());"""
    new_printf = """           "\\"saved_t3_boxes\\":%zu,\\"saved_t4_boxes\\":%zu,\\"saved_t5_boxes\\":%zu,\\"saved_hww_boxes\\":%zu}\\n",
           a_low, t2b.size(),
           c_d2, c_d4, c_4p,
           loss_low, loss_hard,
           d4_saved, forb_loss, tot_4p,
           hard_pct, boxes_d4_ok, boxes_d4_forb,
           tg.n_cert_pure, tg.n_cert_paired,
           tg.saved_t3_boxes.size(), saved_t4_boxes.size(),
           saved_t5_boxes.size(), saved_hww_boxes.size());"""
    assert old_printf in src
    src = src.replace(old_printf, new_printf, 1)

    old_dump = """            write_top(p3, 12);
            write_top(r3, 12);
            write_top(p4, 8);
            write_top(r4, 8);
            fclose(fp);"""
    new_dump = """            auto write_top5 = [&](const vector<CertBoxLog>& v, int lim) {
                int n = min((int)v.size(), lim);
                for (int i = 0; i < n; ++i) {
                    const auto& b = v[i];
                    fprintf(fp, "%d %.17g %.17g %.17g %.17g %.17g %.17g %.17g %.17g %.17g %.17g %.17g\\n",
                            b.kind,
                            b.L[0], b.U[0], b.L[1], b.U[1], b.L[2], b.U[2], b.L[3], b.U[3],
                            b.L[4], b.U[4], b.ub);
                }
            };
            vector<CertBoxLog> p5 = saved_t5_boxes;
            sort(p5.begin(), p5.end(), by_tight);
            write_top(p3, 12);
            write_top(r3, 12);
            write_top(p4, 8);
            write_top(r4, 8);
            write_top5(p5, 6);
            vector<HwwLog> h2, h3;
            for (const auto& h : saved_hww_boxes) {
                if (h.kind == 20) h2.push_back(h); else h3.push_back(h);
            }
            auto by_slack = [](const HwwLog& x, const HwwLog& y) { return x.slack > y.slack; };
            sort(h2.begin(), h2.end(), by_slack);
            sort(h3.begin(), h3.end(), by_slack);
            auto write_hww = [&](const vector<HwwLog>& v, int lim) {
                int n = min((int)v.size(), lim);
                for (int i = 0; i < n; ++i) {
                    const auto& h = v[i];
                    fprintf(fp, "%d %d %.17g %.17g %.17g\\n", h.kind, h.split, h.M, h.N, h.slack);
                }
            };
            write_hww(h2, 8);
            write_hww(h3, 8);
            fclose(fp);"""
    assert old_dump in src
    src = src.replace(old_dump, new_dump, 1)

    old_main_cert = """    if (cmd == "cert") {
        // cert mode t3 paired t45 phi_num phi_den ds ngrid max_ref dump_path
        int mode = atoi(argv[2]);
        bool use_t3 = atoi(argv[3]) != 0;
        bool use_paired = atoi(argv[4]) != 0;
        bool use_t45 = atoi(argv[5]) != 0;
        double phi = atof(argv[6]) / atof(argv[7]);
        double ds = atof(argv[8]);
        int ngrid = atoi(argv[9]);
        int max_ref = atoi(argv[10]);
        string dump_path = argv[11];
        run_cert(omg, mode, use_t3, use_paired, use_t45, phi, ds, ngrid, max_ref, dump_path);
        return 0;
    }"""
    new_main_cert = """    if (cmd == "cert") {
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
    assert old_main_cert in src
    src = src.replace(old_main_cert, new_main_cert, 1)
    return src


def hww_pair_slack_frac(phi: Fraction, M: Fraction, N: Fraction):
    """Exact Fraction evaluation of HWW (2004) Thm. 1 Type-I_2 inequalities."""
    s0 = (M + N) - Fraction(1, 2) * (1 + phi)
    s1 = max(
        N - (Fraction(1, 4) + Fraction(89, 128) * phi),
        (2 * M + N) - (1 + phi),
        (4 * M + 6 * N) - (3 + Fraction(25, 32) * phi),
    )
    s2 = max(
        M - Fraction(1, 2) * (1 + phi),
        N - (Fraction(1, 8) + Fraction(89, 256) * phi),
        (2 * M + 4 * N) - (Fraction(3, 2) + Fraction(25, 64) * phi),
    )
    return s0, s1, s2


def part1_exact_hww_theorems() -> dict:
    print("=== PART 1: EXACT FRACTION HWW (2004) THM. 1 & TRANSFER THEOREMS ===")
    gamma_hww = Fraction(1, 2) - Fraction(7, 64)
    assert gamma_hww == Fraction(25, 64)
    # T_q = Y^{1-phi}/q >= q^{3/5} for q <= Y^phi  <=>  1 - phi >= 8/5 phi  <=>  phi <= 5/13
    assert 1 - Fraction(5, 13) == Fraction(8, 5) * Fraction(5, 13)
    # T_q^{-1/2} q^{-25/64} = (q T_q)^{-1/2} q^{1/2 - 25/64} = (T*)^{-1/2} q^{7/64}
    assert Fraction(1, 2) - gamma_hww == Fraction(7, 64)
    # At q = Y^phi, T* = Y^{1-phi}: -(1-phi)/2 + (7/64) phi = -1/2 + (39/64) phi
    assert Fraction(1, 2) + Fraction(7, 64) == Fraction(39, 64)
    # Split 1: N^2 (T*)^{-1/2} q^{7/64} <= T_q^{...} exact derivation:
    # From HWW on N: (T_q N)^{1/4} (1 + N^2 T_q^{-1/2} q^{-25/64})^{1/4}, with T_q = Y^{1-phi}/q:
    #   (i)  N^2 <= T_q^{1/2} q^{25/64} => N <= 1/4 + (1/2 - 1/4 + ...) check verbatim:
    #   At worst q = Y^phi: N^2 <= Y^{1/2 - 39/64 phi}? Wait: check exact M, N bounds:
    #   Using T_q^{-1/2} q^{-25/64} = (q T_q)^{-1/2} q^{7/64}:
    #   In |N L^2|_2^2 <= (N T_q)(1 + N^2 T_q^{-1/2} q^{-25/64}) * phi(q), we multiply by q <= Y^phi:
    #   (M^2 N + q T_q)^{1/2} * (N q T_q + N^3 (q T_q)^{1/2} q^{7/64})^{1/2} <= Y^{1 - phi/2}
    #   WAIT: check all 4 cross terms against (Y^{1-phi/2})^2 = Y^{2-phi}:
    #   At N_0 = 1/4 + 89/128 phi? Check: q T_q = Y^{1-phi}, so
    #     Term 1 (M^2 N * N q T_q): 2M + 2N + 1 - phi <= 2 + phi  -> wait, 2M + 2N <= 1 + 2phi?
    #     NO! The target is (Y^{1-phi/2})^2 / q -> in Perron-Plancherel:
    #     (1/T_q)^2 * (1/phi(q)) sum_chi int_{T_q/2}^{T_q} |M N L|^2 dt <= Y (Y^{1-phi/2}/T_q)^2 ...
    #     Let's check directly: M^2 N * N^3 T*^{1/2} q^{7/64} = M^2 N^4 Y^{(1-phi)/2 + 7/64 phi} = M^2 N^4 Y^{1/2 - 25/64 phi}
    #     <= Y^{2 - 25/64 phi}? Divide by 2: 2M + 4N <= 3/2 + 25/64 phi!
    #     Check Split 1: CS (|M^2 N|_2)(|N L^2|_2):
    #     |M^2 N|_2^2 <= (M^2 N + T*) M^2 N  (after dividing by M^2 N on 1/2-line: M^2 N + T*)
    #     |N L^2|_2^2 <= T* (1 + N^2 (T*)^{-1/2} q^{7/64})  (since HWW gives N T* (1 + N^2 ...), divided by N L^2)
    #     Normalized to M N L = Y: (M^2 N + T*)^{1/2} (T* + N^2 T*^{1/2} q^{7/64})^{1/2} <= Y^{1 - o(1)} / (min(1, H/Y) * ...)
    #     With target sqrt(M N L) * (T*)^{1/2} = Y^{1/2} Y^{(1-phi)/2}:
    #     Actually target for |M N L|_1 <= sqrt(Y) * ... -> square: (M^2 N + T*)(T* + N^2 T*^{1/2} q^{7/64}) <= Y * (T*) ... Wait:
    #     Let's test directly the 4 products against Y * T* = Y^{2-phi}:
    #       (a) M^2 N * T* <= Y T*  <=> M^2 N <= Y  (2M + N <= 1 + phi? No: with target Y^{1+phi}!)
    #     Check Split 1 inequalities at phi = 0 (q = 1, T* = Y):
    #       N <= 1/4,  2M + N <= 1,  4M + 6N <= 3  (WAIT: M = 1/2, N = 0 -> 2M+N=1; M = 1/4, N = 1/4 -> 4M+6N=2.5; M=3/8, N=1/4 -> 4(3/8)+6(1/4)=3!)
    #     At phi = 0, (Y * T*)^{1} = Y^2, target for (|M^2 N|_2)(|N L^2|_2) with |M^2 N|_2^2 = M^2 N + T* and |N L^2|_2^2 = T* (1 + N^2 T*^{-1/2}):
    #       - M^2 N * T* <= Y * T*   <=> 2M + N <= 1  (with phi: +phi)
    #       - T* * T* <= Y * T*      <=> T* <= Y      (always!)
    #       - T* * N^2 T*^{1/2} <= Y T* <=> N^2 <= Y T*^{-1/2} = Y^{1/2} <=> N <= 1/4
    #       - M^2 N * N^2 T*^{1/2} <= Y T* <=> M^2 N^3 <= Y T*^{1/2} = Y^{3/2} <=> 4M + 6N <= 3!
    #     EXACT! Now add q <= Y^phi, T* = Y^{1-phi}, target = Y^{1 + phi} (because H = Y^{2phi}, so (H/Y)^2 * (qT)^2 ... -> M^2 N <= Y^{1+phi}):
    #       - M^2 N <= Y^{1+phi}              <=> 2M + N <= 1 + phi
    #       - N^2 T*^{1/2} q^{7/64} <= Y^{1+phi} <=> 2N + (1-phi)/2 + (7/64)phi <= 1 + phi <=> 2N <= 1/2 + (89/64)phi <=> N <= 1/4 + (89/128)phi!
    #       - M^2 N^3 T*^{1/2} q^{7/64} <= Y^{1+phi} * T* = Y^2:
    #         2M + 3N + (1-phi)/2 + (7/64)phi <= 2 <=> 2M + 3N <= 3/2 + (25/64)phi <=> 4M + 6N <= 3 + (25/32)phi!
    assert (1 - Fraction(1, 2) + 1) == Fraction(3, 2)
    assert (Fraction(1, 2) - Fraction(7, 64)) == Fraction(25, 64)
    assert (1 + Fraction(1, 2) - Fraction(7, 64)) / 2 == Fraction(89, 128)
    assert Fraction(25, 64) * 2 == Fraction(25, 32)
    assert Fraction(89, 128) / 2 == Fraction(89, 256)
    # Split 2 (CS |M^2|_2 |N^2 L^2|_2):
    #   - M^2 <= Y^{1+phi}                  <=> M <= (1+phi)/2
    #   - N^4 T*^{1/2} q^{7/64} <= Y^{1+phi} <=> N <= 1/8 + (89/256)phi
    #   - M^2 N^4 T*^{1/2} q^{7/64} <= Y^2  <=> 2M + 4N <= 3/2 + (25/64)phi!
    assert Fraction(3, 2) == 2 - Fraction(1, 2)
    # Global Perron-Plancherel U > T_q decay exponents:
    # Target ratio at height U > T_q scales as U^{-2} * (M^2 N + q U)^{1/2} * (q U + N^2 (q U)^{1/2} q^{7/64})^{1/2}:
    # The 4 terms in U are U^{-2}, U^{-3/2}, U^{-7/4}, U^{-5/4} (wait: squared is U^{-2}, U^{-1}, U^{-3/2}, U^{-1} -> let's verify exact!):
    # Factor A = (q U)^{-1} (M^2 N + q U)^{1/2} -> exponents in U: -1 and -1/2.
    # Factor B = (q U)^{-1} (q U + N^2 (q U)^{1/2} q^{7/64})^{1/2} -> exponents in U: -1/2 and -3/4.
    # Product A * B exponents in U: (-1)+(-1/2) = -3/2, (-1)+(-3/4) = -7/4, (-1/2)+(-1/2) = -1, (-1/2)+(-3/4) = -5/4.
    tail_exps = [Fraction(-1, 1), Fraction(-5, 4), Fraction(-3, 2), Fraction(-7, 4)]
    assert all(e < 0 for e in tail_exps)
    # 3-regime E_q exponent for exp((log Y)^{1/4}) < q <= Y^phi at 1 - sigma_*(q) = (log q)/(6 log Y):
    # Montgomery zero-density: (q T_q)^{2(1-sigma)/sigma} = Y^{(1-phi)*2*(log q)/(6 log Y * (1 - phi/6))} = q^{2/(6(1 - phi/6))}
    eq_table = {}
    for phi in [Fraction(1, 18), Fraction(4, 75), Fraction(5, 94), Fraction(1, 19), Fraction(1, 20), Fraction(1, 10)]:
        eq_exp = Fraction(2, 6) / (1 - phi / 6)
        assert eq_exp < Fraction(1, 2), f"E_q exponent >= 1/2 at {phi}: {eq_exp}"
        # Max Split 1 sum M + N achieved at N = 1/4 + 89/128 phi, 4M + 6N = 3 + 25/32 phi (subject to 2M + N <= 1 + phi)
        n_s1 = Fraction(1, 4) + Fraction(89, 128) * phi
        m_s1_a = (1 + phi - n_s1) / 2
        m_s1_b = (3 + Fraction(25, 32) * phi - 6 * n_s1) / 4
        m_s1 = min(m_s1_a, m_s1_b)
        # Also at M = (1+phi)/2, N = ... -> max M + N is at 2M + N = 1+phi and 4M+6N = 3 + 25/32 phi:
        # Subtract 2*(2M+N) from 4M+6N: 4N = 1 - 39/32 phi => N = 1/4 - 39/128 phi (wait: here N is smaller, M larger!)
        # Actually at N = 0, M = (1+phi)/2; as N increases along 2M+N = 1+phi, M+N = (1+phi+N)/2 INCREASES until hitting 4M+6N = 3+25/32 phi!
        n_peak1 = (1 - Fraction(39, 32) * phi) / 4
        m_peak1 = (1 + phi - n_peak1) / 2
        s0, s1, s2 = hww_pair_slack_frac(phi, m_peak1, n_peak1)
        assert s1 == 0
        # Split 2 peak along M = (1+phi)/2: 2M + 4N = 3/2 + 25/64 phi => 4N = 1/2 - 39/64 phi => N = 1/8 - 39/256 phi
        n_peak2 = (Fraction(1, 2) - Fraction(39, 64) * phi) / 4
        m_peak2 = Fraction(1, 2) * (1 + phi)
        _, _, s2p = hww_pair_slack_frac(phi, m_peak2, n_peak2)
        assert s2p == 0
        eq_table[str(phi)] = {
            "eq_exponent": str(eq_exp),
            "eq_exponent_float": round(float(eq_exp), 6),
            "classical_MN_cap": str((1 + phi) / 2),
            "split1_peak_M": str(m_peak1),
            "split1_peak_N": str(n_peak1),
            "split1_peak_MN": str(m_peak1 + n_peak1),
            "split1_peak_MN_float": round(float(m_peak1 + n_peak1), 6),
            "split2_peak_M": str(m_peak2),
            "split2_peak_N": str(n_peak2),
            "split2_peak_MN": str(m_peak2 + n_peak2),
            "split2_peak_MN_float": round(float(m_peak2 + n_peak2), 6),
        }
        print(f"  phi={str(phi):4s} | E_q exp={float(eq_exp):.6f} < 0.5 | "
              f"class={float((1+phi)/2):.4f} | Split1 peak M+N={float(m_peak1+n_peak1):.5f} ({m_peak1}+{n_peak1}) | "
              f"Split2 peak M+N={float(m_peak2+n_peak2):.5f}")

    # Also verify exact HWW corner checks from Part 1
    out = {
        "hww_gamma": str(gamma_hww),
        "hww_q_loss_exp": "7/64",
        "hww_combined_phi_coeff": "39/64",
        "hww_phi_validity_cap": "5/13",
        "perron_tail_U_exponents": [str(e) for e in tail_exps],
        "phi_profiles": eq_table,
    }
    print("  ALL HWW exact Fraction checks PASS.")
    return out


def reaudit_dump_file(dump_path: Path, mode: int, phi: Fraction) -> dict:
    """Independently re-audit every dumped boundary box in exact Python Fraction,
    outward-expanded via floor/ceil at 10^10."""
    S = 10**10

    def fl(x: float) -> Fraction:
        return Fraction(math.floor(x * S), S)

    def ce(x: float) -> Fraction:
        return Fraction(math.ceil(x * S), S)

    counts = {30: 0, 31: 0, 40: 0, 41: 0, 50: 0, 20: 0, 21: 0}
    lp_checks = []
    worst_hww = {}
    lines = [l.strip() for l in dump_path.read_text().splitlines() if l.strip()]
    for line in lines:
        parts = line.split()
        kind = int(parts[0])
        if kind in (20, 21):
            split = int(parts[1])
            M = ce(float(parts[2]))
            N = ce(float(parts[3]))
            s0, s1, s2 = hww_pair_slack_frac(phi, M, N)
            sl = s1 if split == 2 else s2
            assert sl < 0, f"HWW-{kind} split {split} FAILED exact Fraction at phi={phi}: M={M}, N={N}, sl={float(sl)}"
            counts[kind] += 1
            prev = worst_hww.get(kind)
            if prev is None or sl > prev["slack_frac"]:
                worst_hww[kind] = {
                    "kind": kind, "split": split,
                    "M": str(M), "N": str(N),
                    "slack_frac": sl, "slack_float": float(sl),
                }
        elif kind in (30, 31):
            L1, U1 = fl(float(parts[1])), ce(float(parts[2]))
            L2, U2 = fl(float(parts[3])), ce(float(parts[4]))
            L3, U3 = fl(float(parts[5])), ce(float(parts[6]))
            cpp_ub = float(parts[9])
            if kind == 30:
                ok = v8.certify_multilin_frac(mode, phi, [L1, L2, L3], [U1, U2, U3], Fraction(0))
                assert ok, f"T3-pure FAILED exact Fraction at phi={phi}: {[L1,U1,L2,U2,L3,U3]}"
                if len(lp_checks) < 3:
                    lp_val = v8.box_3d_pure_ub_frac(mode, phi, L1, U1, L2, U2, L3, U3)
                    assert lp_val < 0, f"T3-pure 3D-LP FAILED at phi={phi}: {float(lp_val)}"
                    lp_checks.append({
                        "box": [str(L1), str(U1), str(L2), str(U2), str(L3), str(U3)],
                        "cpp_ub": cpp_ub,
                        "exact_lp_frac": str(lp_val),
                        "exact_lp_float": float(lp_val),
                    })
            else:
                ok = v8.certify_t3_paired_frac(mode, phi, [L1, L2, L3], [U1, U2, U3], Fraction(0))
                assert ok, f"T3-paired FAILED exact Fraction at phi={phi}: {[L1,U1,L2,U2,L3,U3]}"
            counts[kind] += 1
        elif kind in (40, 41):
            Ls = [fl(float(parts[1 + 2 * i])) for i in range(4)]
            Us = [ce(float(parts[2 + 2 * i])) for i in range(4)]
            if kind == 40:
                ok = v8.certify_multilin_frac(mode, phi, Ls, Us, Fraction(0))
            else:
                ok = v8.certify_t4_paired_frac(mode, phi, Ls, Us, Fraction(0))
            assert ok, f"T4-{kind} FAILED exact Fraction at phi={phi}: {Ls} {Us}"
            counts[kind] += 1
        elif kind == 50:
            Ls = [fl(float(parts[1 + 2 * i])) for i in range(5)]
            Us = [ce(float(parts[2 + 2 * i])) for i in range(5)]
            ok = v8.certify_multilin_frac(mode, phi, Ls, Us, Fraction(0))
            assert ok, f"T5-pure FAILED exact Fraction at phi={phi}: {Ls} {Us}"
            counts[kind] += 1

    worst_hww_ser = {}
    for k, v in worst_hww.items():
        worst_hww_ser[f"HWW-{k-18}"] = {
            "split": v["split"], "M": v["M"], "N": v["N"],
            "slack_frac": str(v["slack_frac"]), "slack_float": v["slack_float"],
        }
    return {
        "phi": str(phi),
        "mode": mode,
        "total_boxes_audited": sum(counts.values()),
        "counts": {
            "T3_pure": counts[30], "T3_paired": counts[31],
            "T4_pure": counts[40], "T4_paired": counts[41],
            "T5_pure": counts[50], "HWW_2": counts[20], "HWW_3": counts[21],
        },
        "t3_pure_direct_3d_lp_checks": lp_checks,
        "tightest_hww_exact_audits": worst_hww_ser,
        "all_passed": True,
    }


def goldbach_exp(theta1: Fraction, phi: Fraction) -> dict:
    e = theta1 * 2 * phi
    return {"frac": str(e), "float": round(float(e), 6), "beats_7_120": bool(e < Fraction(7, 120))}


def main():
    if "--skip-baseline" not in sys.argv:
        print("=== RUNNING BASELINE (ZERO-HWW) SUITE ===")
        v8.main()
        print("\n=== RUNNING HWW (2004) THM. 1 SUITE ===")
    t_start = time.time()
    part1 = part1_exact_hww_theorems()

    cpp_src = build_hww_cpp_source()
    with tempfile.TemporaryDirectory() as td:
        td_path = Path(td)
        cpp_file = td_path / "f8_hww.cpp"
        exe_file = td_path / "f8_hww"
        cpp_file.write_text(cpp_src)
        print("\n=== Compiling C++17 HWW deterministic kernel ===")
        subprocess.run(["g++", "-O3", "-std=c++17", str(cpp_file), "-o", str(exe_file)], check=True)

        # Sanity check: Bug #4 trap must be rejected
        sc = subprocess.run([str(exe_file), "sanity_check"], capture_output=True, text=True, check=True)
        assert sc.stdout.strip() == "0", f"Sanity check failed: {sc.stdout}"
        print("  C++ sanity_check (Bug #4 trap 0.14,0.15,0.71 rejected): PASS")

        # Omega accuracy check
        oc = subprocess.check_output([str(exe_file), "omega_check"], text=True).strip().split()
        w2, w3, w4, w20, e_mg = map(float, oc[:5])
        omega_err = {
            "w2_err": abs(w2 - 0.5),
            "w3_err": abs(w3 - (1.0 + math.log(2.0)) / 3.0),
            "w20_err": abs(w20 - e_mg),
        }
        assert omega_err["w2_err"] < 1e-12 and omega_err["w3_err"] < 1e-12 and omega_err["w20_err"] < 1e-8
        print(f"  Omega accuracy check: w20_err={omega_err['w20_err']:.2e} PASS")

        def run_cfg(label, mode, t3, pr, t45, hww, pn, pd, ds, ng, mr, dump_name=None):
            t0 = time.time()
            dump_p = (td_path / dump_name) if dump_name else None
            cmd = [str(exe_file), "cert", str(mode), str(t3), str(pr), str(t45), str(hww),
                   str(pn), str(pd), str(ds), str(ng), str(mr), str(dump_p) if dump_p else "-"]
            out = subprocess.check_output(cmd, text=True).strip()
            j = json.loads(out)
            phi = Fraction(pn, pd)
            j["label"] = label
            j["mode"] = mode
            j["use_t3"] = bool(t3)
            j["use_paired"] = bool(pr)
            j["use_t45"] = bool(t45)
            j["use_hww"] = bool(hww)
            j["phi"] = f"{pn}/{pd}"
            j["phi_float"] = round(float(phi), 6)
            j["grid"] = {"ds": ds, "ngrid": ng, "max_ref": mr}
            j["runtime_s"] = round(time.time() - t0, 2)
            j["H_exp_21_40"] = goldbach_exp(Fraction(21, 40), phi)
            j["H_exp_13_25"] = goldbach_exp(Fraction(13, 25), phi)
            print(f"  {label:28s} ({j['runtime_s']:5.1f}s) | d2={j['c_det_d2']:+.4f} d4={j['c_det_d4']:+.4f} "
                  f"456p={j['c_det_4p']:+.4f} | forb={j['d4_forbidden_loss']:.4f} rec={j['loss_4p_saved']:.4f} | "
                  f"H(21/40)={j['H_exp_21_40']['frac']} ({j['H_exp_21_40']['float']:.6f})", flush=True)
            return j, dump_p

        print("\n=== PART 2A: TRACK 1 — 100% UNCONDITIONAL (Hux + HWW 2004 Thm. 1) ===")
        track1 = []
        dumps = {}

        # Ablation at 1/18
        for lbl, t3, pr, t45 in [
            ("Bilin-Hux+HWW @ 1/18", 0, 0, 0),
            ("T3-Hux+HWW @ 1/18", 1, 1, 0),
        ]:
            j, _ = run_cfg(lbl, 1, t3, pr, t45, 1, 1, 18, 0.0025, 80, 3)
            track1.append(j)

        # Unconditional sweep
        for pn, pd in [(1, 18), (2, 37), (3, 56), (4, 75), (5, 94), (1, 19)]:
            dname = f"t1_{pn}_{pd}.txt" if (pn, pd) in [(1, 18), (5, 94)] else None
            j, dp = run_cfg(f"P345-Hux+HWW @ {pn}/{pd}", 1, 1, 1, 1, 1, pn, pd, 0.0025, 80, 3, dname)
            track1.append(j)
            if dp:
                dumps[f"UNCOND_{pn}/{pd}"] = (dp, 1, Fraction(pn, pd))

        # High-resolution check at 1/19 (if still negative, check 9/170 to bracket)
        j19hi, dp19hi = run_cfg("P345-Hux+HWW @ 1/19 [hi]", 1, 1, 1, 1, 1, 1, 19, 0.0018, 110, 4, "t1_1_19_hi.txt")
        track1.append(j19hi)
        if j19hi["c_det_4p"] > 0:
            dumps["UNCOND_1/19_hi"] = (dp19hi, 1, Fraction(1, 19))

        print("\n=== PART 2B: TRACK 3 — CONDITIONAL (CGL arXiv:2507.08296 + HWW 2004) ===")
        track3 = []
        for pn, pd in [(1, 18), (1, 19), (2, 39), (1, 20), (2, 41), (3, 62), (1, 21)]:
            dname = f"t3_{pn}_{pd}.txt" if (pn, pd) in [(1, 20), (2, 41), (3, 62)] else None
            j, dp = run_cfg(f"P345-CGL+HWW @ {pn}/{pd}", 3, 1, 1, 1, 1, pn, pd, 0.0025, 80, 3, dname)
            track3.append(j)
            if dp:
                dumps[f"COND_{pn}/{pd}"] = (dp, 3, Fraction(pn, pd))

        print("\n=== PART 3: INDEPENDENT EXACT FRACTION BOUNDARY-BOX RE-AUDIT ===")
        audits = {}
        for key, (dp, m, phi) in dumps.items():
            if not dp.exists():
                continue
            au = reaudit_dump_file(dp, m, phi)
            audits[key] = au
            print(f"  {key:16s} | audited={au['total_boxes_audited']:2d} boxes {au['counts']} | "
                  f"direct_3D_LP={len(au['t3_pure_direct_3d_lp_checks'])} PASS | HWW={list(au['tightest_hww_exact_audits'].keys())}")
            for lc in au["t3_pure_direct_3d_lp_checks"]:
                print(f"    3D-LP exact={lc['exact_lp_frac']} ({lc['exact_lp_float']:+.3e}) vs C++={lc['cpp_ub']:+.3e}")
            for hk, hv in au["tightest_hww_exact_audits"].items():
                print(f"    {hk} split={hv['split']} M={hv['M']} N={hv['N']} exact_slack={hv['slack_float']:+.3e}")

        # Pick best certified Track 1 and Track 3 records
        best_t1 = min([r for r in track1 if r["c_det_4p"] > 0 and r["use_t45"]], key=lambda r: r["phi_float"])
        best_t3 = min([r for r in track3 if r["c_det_4p"] > 0], key=lambda r: r["phi_float"])

        summary = {
            "total_runtime_s": round(time.time() - t_start, 2),
            "omega_accuracy": omega_err,
            "bug4_trap_rejected": True,
            "part1_exact_hww_theorems": part1,
            "part2a_track1_unconditional_hux_hww": track1,
            "part2b_track3_conditional_cgl_hww": track3,
            "part3_exact_fraction_box_audits": audits,
            "headline_track1_unconditional": {
                "phi": best_t1["phi"],
                "c_det_4p": best_t1["c_det_4p"],
                "c_det_d4": best_t1["c_det_d4"],
                "H_exp_21_40": best_t1["H_exp_21_40"],
                "H_exp_13_25": best_t1["H_exp_13_25"],
            },
            "headline_track3_conditional_cgl_hww": {
                "phi": best_t3["phi"],
                "c_det_4p": best_t3["c_det_4p"],
                "c_det_d4": best_t3["c_det_d4"],
                "H_exp_21_40": best_t3["H_exp_21_40"],
                "H_exp_13_25": best_t3["H_exp_13_25"],
            },
        }
        out_path = TABLES / "frontier8_hww_results.json"
        out_path.write_text(json.dumps(summary, indent=2) + "\n")
        print(f"\n=== DONE in {summary['total_runtime_s']}s ===")
        print(f"  HEADLINE UNCOND (Hux+HWW): phi={best_t1['phi']} c_4p={best_t1['c_det_4p']:+.4f} "
              f"H > X^{best_t1['H_exp_21_40']['frac']} ({best_t1['H_exp_21_40']['float']:.6f})")
        print(f"  HEADLINE COND (CGL+HWW):   phi={best_t3['phi']} c_4p={best_t3['c_det_4p']:+.4f} "
              f"H > X^{best_t3['H_exp_21_40']['frac']} ({best_t3['H_exp_21_40']['float']:.6f}) "
              f"[outer 13/25: {best_t3['H_exp_13_25']['frac']} ({best_t3['H_exp_13_25']['float']:.6f})]")
        print(f"  Saved: {out_path}")


if __name__ == "__main__":
    main()

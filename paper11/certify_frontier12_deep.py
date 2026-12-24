#!/usr/bin/env python3
"""
Frontier 12 Deep Multi-Threaded OpenMP Certification Suite — Pushing 100%
Unconditional Short-Interval Binary Goldbach Well Below 3/76 (~0.039474):
  Builds read-only on explore_frontier12.py (which proved +0.2143 jump at 3/80
  to c_det_4p = +0.21038 and pure Depth-4 c_det_d4 = +0.08005 on [mega]) and
  adds four verified upgrades:
    1. Pre-validated, deduplicated, thread-local MM-T4-GM26 engine (G_MM4_EXP):
       precomputes Case-0 3-prime VK diagonal LP slack once at load time,
       deduplicates prime-column S_3 permutations, and uses thread-local MRU
       cyclic scan (zero approximation, 100% identical mathematical acceptance).
    2. Deterministic zero-race 16-thread OpenMP parallelization of run_cert:
       dynamic scheduling over flattened (i1, i2) cells with per-cell scalar
       reduction in exact sequential order (bit-identical between 1 and 16
       threads, verified by mandatory self-check before sweeping).
    3. Wires all three remaining 100% sound MM-T4-GM26 hooks:
       - calc_d4 Depth-4 (!g4): mm4_5factor_ok (all_prime=false)
       - calc_4p (!ok): all 4 arbitrary-slot placements of mm4_box_ok
       - r5 (!ok): mm4_5factor_ok (all_prime=true)
    4. Multi-phi OpenMP greedy set-cover mining across {3/80, 1/27, 1/28,
       1/29, 1/30, 1/31} seeded by the verified 34-tuple bank, followed by
       [hi] downward sweep, adaptive [mega] zero-crossing certification for
       BOTH full recovery and pure Depth-4, and independent exact Python
       Fraction (10^10 outward-expanded, 81-state dual == 5D primal) audits.

Author: Amir Hossein Vahedi (Independent Researcher)
ORCID:  0009-0006-4036-7052

Does NOT modify any earlier frontier, paper, or explore_frontier12 baseline files.
Dependencies: Python 3 stdlib + g++ (-O3 -fopenmp -std=c++17) only. ZERO Monte Carlo.
"""

import json
import math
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


def build_f12_deep_cpp_source(bank_305: list[list[list[int]]]) -> str:
    src = "#include <map>\n#include <set>\n#include <omp.h>\n" + cf11m.build_f11_mega_cpp_source(bank_305)

    # 1. Thread-safe MRU hint inside gm26_custom_bank_ok
    old_mru = "    static int last_hit_bi = 0;"
    assert src.count(old_mru) == 1, f"old_mru count={src.count(old_mru)}"
    src = src.replace(old_mru, "    static thread_local int last_hit_bi = 0;", 1)

    # 2. Inject pre-validated, deduplicated, thread-local MM-T4-GM26 engine
    mm4_core = r"""
// =============================================================================
// FRONTIER 12 DEEP: Pre-Validated, Deduplicated, Thread-Local MM-T4-GM26 Engine
// =============================================================================
static int G_USE_MM4 = 0;
struct MM4Exp {
    int m[4][4];
    double vk;
};
static vector<MM4Exp> G_MM4_EXP;
static long long G_MM4_HITS = 0;

struct MM4DumpEntry {
    double L[4], U[4];
    int mons[4][4];
    double worst, vk;
};
static vector<MM4DumpEntry> G_MM4_LOG_WORST;
static vector<MM4DumpEntry> G_MM4_LOG_VK;

static thread_local long long TL_MM4_HITS = 0;
static thread_local vector<MM4DumpEntry> TL_MM4_WORST;
static thread_local vector<MM4DumpEntry> TL_MM4_VK;
static thread_local int TL_LAST_MM4 = 0;

static void reset_mm4_logs() {
    G_MM4_HITS = 0;
    G_MM4_LOG_WORST.clear();
    G_MM4_LOG_VK.clear();
}

static void push_mm4_cap(vector<MM4DumpEntry>& vec, const MM4DumpEntry& x, bool by_vk, size_t cap) {
    double key = by_vk ? x.vk : x.worst;
    if (vec.size() < cap) {
        vec.push_back(x);
    } else {
        size_t min_i = 0;
        double min_v = by_vk ? vec[0].vk : vec[0].worst;
        for (size_t i = 1; i < vec.size(); ++i) {
            double v = by_vk ? vec[i].vk : vec[i].worst;
            if (v < min_v) { min_v = v; min_i = i; }
        }
        if (key > min_v) vec[min_i] = x;
    }
}

static void log_mm4_box(const double L[4], const double U[4], const int m[4][4], double wv, double vk) {
    ++TL_MM4_HITS;
    MM4DumpEntry e;
    for (int i = 0; i < 4; ++i) { e.L[i] = L[i]; e.U[i] = U[i]; }
    for (int j = 0; j < 4; ++j) for (int i = 0; i < 4; ++i) e.mons[j][i] = m[j][i];
    e.worst = wv; e.vk = vk;
    push_mm4_cap(TL_MM4_WORST, e, false, 16);
    push_mm4_cap(TL_MM4_VK, e, true, 8);
}

static void append_mm4_dumps(const string& dump_path) {
    if (dump_path.empty() || dump_path == "-") return;
    FILE* fp = fopen(dump_path.c_str(), "a");
    if (!fp) return;
    vector<MM4DumpEntry> all = G_MM4_LOG_WORST;
    for (const auto& e : G_MM4_LOG_VK) all.push_back(e);
    for (const auto& e : all) {
        fprintf(fp, "45 %.12f %.12f %.12f %.12f %.12f %.12f %.12f %.12f",
                e.L[0], e.U[0], e.L[1], e.U[1], e.L[2], e.U[2], e.L[3], e.U[3]);
        for (int j = 0; j < 4; ++j)
            for (int i = 0; i < 4; ++i)
                fprintf(fp, " %d", e.mons[j][i]);
        fprintf(fp, "\n");
    }
    fclose(fp);
}

static void load_mm4_bank_file(const string& path) {
    G_MM4_EXP.clear();
    if (path.empty() || path == "-") { G_USE_MM4 = 0; return; }
    FILE* fp = fopen(path.c_str(), "r");
    if (!fp) { fprintf(stderr, "Cannot open MM4 bank %s\n", path.c_str()); exit(3); }
    static const int PERMS[6][3] = {{0,1,2},{0,2,1},{1,0,2},{1,2,0},{2,0,1},{2,1,0}};
    set<array<int, 16>> seen;
    array<int, 16> a;
    while (true) {
        int rd = 0;
        for (int i = 0; i < 16; ++i) rd += (fscanf(fp, "%d", &a[i]) == 1);
        if (rd < 16) break;
        for (int pi = 0; pi < 6; ++pi) {
            int p0 = PERMS[pi][0], p1 = PERMS[pi][1], p2 = PERMS[pi][2];
            array<array<int, 4>, 4> rows;
            bool any_vk_lt3 = false;
            for (int j = 0; j < 4; ++j) {
                rows[j] = {a[4*j + p0], a[4*j + p1], a[4*j + p2], a[4*j + 3]};
                if (rows[j][0] + rows[j][1] + rows[j][2] < 3) any_vk_lt3 = true;
            }
            if (!any_vk_lt3) continue;
            sort(rows.begin(), rows.end());
            array<int, 16> key;
            for (int j = 0; j < 4; ++j) for (int i = 0; i < 4; ++i) key[4*j + i] = rows[j][i];
            if (!seen.insert(key).second) continue;

            double C0[4][4], d0[4];
            for (int j = 0; j < 4; ++j) {
                for (int i = 0; i < 4; ++i) C0[j][i] = (double)rows[j][i];
                d0[j] = (double)(rows[j][0] + rows[j][1] + rows[j][2] - 3);
            }
            double val0 = 1e9;
            if (!lp_min_d_4(4, C0, d0, &val0) || val0 > -1e-3) continue;
            MM4Exp ex;
            for (int j = 0; j < 4; ++j) for (int i = 0; i < 4; ++i) ex.m[j][i] = rows[j][i];
            ex.vk = val0;
            G_MM4_EXP.push_back(ex);
        }
    }
    fclose(fp);
    G_USE_MM4 = G_MM4_EXP.empty() ? 0 : 1;
}

// Fast 81-state dual-LP check using pre-validated Case-0 VK slack (ex.vk <= -1e-3).
static inline bool certify_4mon_box_gm26_fast_pre(
    double phi, const double L[4], const MM4Exp& ex,
    double tau = -1e-6, double* out_worst = nullptr
) {
    const double T = 1.0 - phi;
    const auto& mons = ex.m;
    double Lmin[4];
    for (int j = 0; j < 4; ++j) {
        Lmin[j] = mons[j][0]*L[0] + mons[j][1]*L[1] + mons[j][2]*L[2] + mons[j][3]*L[3];
        if (Lmin[j] < T && 2.0 * Lmin[j] <= T + 1e-6) return false;
        if (Lmin[j] > 2.2 * T) return false;
    }

    int opts[4][3], nopt[4];
    double d_hls[4], d_hux[4], d_s1[4], d_gm[4];
    bool use_gm[4];
    for (int j = 0; j < 4; ++j) {
        nopt[j] = 0;
        if (Lmin[j] < T - phi + 1e-12) opts[j][nopt[j]++] = 2;
        if (Lmin[j] < T + 1e-12) opts[j][nopt[j]++] = 1;
        opts[j][nopt[j]++] = 0;
        d_hls[j] = T - Lmin[j];
        d_hux[j] = T - 2.0 * Lmin[j];
        d_s1[j] = min(phi, d_hls[j]);
        d_gm[j] = max(phi - 0.4 * Lmin[j], T - 1.6 * Lmin[j]);
        use_gm[j] = (d_gm[j] < T - 1.5 * Lmin[j] - 1e-12);
    }

    double worst = -1e9;
    bool any_nonempty = false;
    auto eval_st = [&](int s0, int s1, int s2, int s3) -> bool {
        int s[4] = {s0, s1, s2, s3};
        any_nonempty = true;
        double C[12][4], d[12];
        int nc = 0;
        for (int j = 0; j < 4; ++j) {
            double e0 = mons[j][0], e1 = mons[j][1], e2 = mons[j][2], e3 = mons[j][3];
            if (s[j] == 0) {
                C[nc][0]=e0; C[nc][1]=e1; C[nc][2]=e2; C[nc][3]=e3; d[nc++]=0.0;
            } else if (s[j] == 1) {
                C[nc][0]=e0; C[nc][1]=e1; C[nc][2]=e2; C[nc][3]=e3; d[nc++]=d_s1[j];
                C[nc][0]=3*e0; C[nc][1]=3*e1; C[nc][2]=3*e2; C[nc][3]=3*e3; d[nc++]=d_hux[j];
            } else {
                C[nc][0]=e0; C[nc][1]=e1; C[nc][2]=e2; C[nc][3]=e3; d[nc++]=d_hls[j];
                C[nc][0]=3*e0; C[nc][1]=3*e1; C[nc][2]=3*e2; C[nc][3]=3*e3; d[nc++]=d_hux[j];
                if (use_gm[j]) {
                    C[nc][0]=2*e0; C[nc][1]=2*e1; C[nc][2]=2*e2; C[nc][3]=2*e3; d[nc++]=d_gm[j];
                }
            }
        }
        double val = 1e9;
        if (!lp_min_d_4(nc, C, d, &val) || val > tau) return false;
        if (val > worst) worst = val;
        return true;
    };

    // Pass 1: single-factor non-zero states (fast reject!)
    for (int i = 0; i < nopt[0]; ++i) if (opts[0][i] && !eval_st(opts[0][i], 0, 0, 0)) return false;
    for (int i = 0; i < nopt[1]; ++i) if (opts[1][i] && !eval_st(0, opts[1][i], 0, 0)) return false;
    for (int i = 0; i < nopt[2]; ++i) if (opts[2][i] && !eval_st(0, 0, opts[2][i], 0)) return false;
    for (int i = 0; i < nopt[3]; ++i) if (opts[3][i] && !eval_st(0, 0, 0, opts[3][i])) return false;

    // Pass 2: multi-factor non-zero states
    for (int i0 = 0; i0 < nopt[0]; ++i0)
      for (int i1 = 0; i1 < nopt[1]; ++i1)
        for (int i2 = 0; i2 < nopt[2]; ++i2)
          for (int i3 = 0; i3 < nopt[3]; ++i3) {
              int s0 = opts[0][i0], s1 = opts[1][i1], s2 = opts[2][i2], s3 = opts[3][i3];
              int nz = (s0 != 0) + (s1 != 0) + (s2 != 0) + (s3 != 0);
              if (nz < 2) continue;
              if (!eval_st(s0, s1, s2, s3)) return false;
          }
    if (!any_nonempty) worst = -1.0;
    if (out_worst) *out_worst = worst;
    return true;
}

// Standalone unexpanded certifier for mm4_mine_deep
static bool certify_4mon_box_gm26_fast(
    double phi, const double L[4], const int mons[4][4],
    double tau = -1e-6, double* out_worst = nullptr, double* out_vk = nullptr
) {
    bool any_vk_lt3 = false;
    for (int j = 0; j < 4; ++j)
        if (mons[j][0] + mons[j][1] + mons[j][2] < 3) any_vk_lt3 = true;
    if (!any_vk_lt3) return false;
    double C0[4][4], d0[4];
    for (int j = 0; j < 4; ++j) {
        for (int i = 0; i < 4; ++i) C0[j][i] = (double)mons[j][i];
        d0[j] = (double)(mons[j][0] + mons[j][1] + mons[j][2] - 3);
    }
    double val0 = 1e9;
    if (!lp_min_d_4(4, C0, d0, &val0) || val0 > -1e-3) return false;
    MM4Exp ex;
    for (int j = 0; j < 4; ++j) for (int i = 0; i < 4; ++i) ex.m[j][i] = mons[j][i];
    ex.vk = val0;
    if (out_vk) *out_vk = val0;
    return certify_4mon_box_gm26_fast_pre(phi, L, ex, tau, out_worst);
}

// Outward-safe 4-factor check with thread-local cyclic MRU start index
static inline bool mm4_box_ok(
    double phi,
    double L0, double U0, double L1, double U1, double L2, double U2, double L3, double U3,
    bool do_log = true
) {
    if (!G_USE_MM4 || G_MM4_EXP.empty()) return false;
    if (L0 <= phi + 1e-12 || L1 <= phi + 1e-12 || L2 <= phi + 1e-12 || L3 <= phi + 1e-12) return false;
    if (L0 + L1 + L2 + L3 > 1.0 + 1e-12 || U0 + U1 + U2 + U3 < 1.0 - 1e-12) return true;
    double Lp[3] = {L0, L1, L2}, Up[3] = {U0, U1, U2};
    if (Lp[0] < Lp[1]) swap(Lp[0], Lp[1]);
    if (Lp[1] < Lp[2]) swap(Lp[1], Lp[2]);
    if (Lp[0] < Lp[1]) swap(Lp[0], Lp[1]);
    if (Up[0] < Up[1]) swap(Up[0], Up[1]);
    if (Up[1] < Up[2]) swap(Up[1], Up[2]);
    if (Up[0] < Up[1]) swap(Up[0], Up[1]);
    double L[4] = {Lp[0], Lp[1], Lp[2], L3};
    double U[4] = {Up[0], Up[1], Up[2], U3};
    const double T = 1.0 - phi;
    const int NE = (int)G_MM4_EXP.size();
    int start = (TL_LAST_MM4 >= 0 && TL_LAST_MM4 < NE) ? TL_LAST_MM4 : 0;
    for (int off = 0; off < NE; ++off) {
        int ei = start + off;
        if (ei >= NE) ei -= NE;
        const auto& ex = G_MM4_EXP[ei];
        bool ok_len = true;
        for (int j = 0; j < 4; ++j) {
            double lm = ex.m[j][0]*L[0] + ex.m[j][1]*L[1] + ex.m[j][2]*L[2] + ex.m[j][3]*L[3];
            if ((lm < T && 2.0 * lm <= T + 1e-6) || lm > 2.2 * T) { ok_len = false; break; }
        }
        if (!ok_len) continue;
        double wv = 1e9;
        if (certify_4mon_box_gm26_fast_pre(phi, L, ex, -1e-6, &wv)) {
            TL_LAST_MM4 = ei;
            if (do_log) log_mm4_box(L, U, ex.m, wv, ex.vk);
            return true;
        }
    }
    return false;
}

// 5-factor 4-block partition check (S(5,4) = 10 pairs merged into 1 block, rest stay singleton)
static inline bool mm4_5factor_ok(double phi, const double L5[5], const double U5[5], bool all_prime, bool do_log = true) {
    if (!G_USE_MM4 || G_MM4_EXP.empty()) return false;
    for (int p = 0; p < 5; ++p) {
        for (int q = p + 1; q < 5; ++q) {
            double bL[4], bU[4];
            int idx = 0;
            if (!all_prime) {
                if (q == 4) {
                    for (int k = 0; k < 4; ++k) if (k != p) { bL[idx] = L5[k]; bU[idx++] = U5[k]; }
                    bL[3] = L5[p] + L5[4]; bU[3] = U5[p] + U5[4];
                } else {
                    bL[idx] = L5[p] + L5[q]; bU[idx++] = U5[p] + U5[q];
                    for (int k = 0; k < 4; ++k) if (k != p && k != q) { bL[idx] = L5[k]; bU[idx++] = U5[k]; }
                    bL[3] = L5[4]; bU[3] = U5[4];
                }
                if (mm4_box_ok(phi, bL[0], bU[0], bL[1], bU[1], bL[2], bU[2], bL[3], bU[3], do_log)) return true;
            } else {
                bL[0] = L5[p] + L5[q]; bU[0] = U5[p] + U5[q];
                idx = 1;
                for (int k = 0; k < 5; ++k) if (k != p && k != q) { bL[idx] = L5[k]; bU[idx++] = U5[k]; }
                for (int arb = 0; arb < 4; ++arb) {
                    double pL[3], pU[3]; int j = 0;
                    for (int t = 0; t < 4; ++t) if (t != arb) { pL[j] = bL[t]; pU[j++] = bU[t]; }
                    if (mm4_box_ok(phi, pL[0], pU[0], pL[1], pU[1], pL[2], pU[2], bL[arb], bU[arb], do_log)) return true;
                }
            }
        }
    }
    return false;
}
"""
    assert src.count("// Frontier 11 Mega Upgrades:") == 1
    src = src.replace("// Frontier 11 Mega Upgrades:", mm4_core + "\n// Frontier 11 Mega Upgrades:", 1)

    # 3. Wire ALL 7 MM-T4-GM26 hooks (strict count == 1 assertions!)
    # 3a. fast_5factor_mm_ok (U1-B rev4 & 5p)
    old_f5 = "    if (fast_egyptian_ok(phi, 5, L, U)) return true;\n    return false;"
    new_f5 = "    if (fast_egyptian_ok(phi, 5, L, U)) return true;\n    if (G_USE_MM4 && mm4_5factor_ok(phi, L, U, all_prime, true)) return true;\n    return false;"
    assert src.count(old_f5) == 1
    src = src.replace(old_f5, new_f5, 1)

    # 3b. calc_d4 Depth-3 check_only_valid
    old_g3_chk = "            if (!g3) return false;\n        }\n        if (check_only_valid) return true;"
    new_g3_chk = (
        "            if (!g3 && G_USE_MM4) g3 = mm4_box_ok(phi, a1, b1, a2, b2, a3, b3, r3_lo, r3_hi, !check_only_valid);\n"
        "            if (!g3) return false;\n"
        "        }\n"
        "        if (check_only_valid) return true;"
    )
    assert src.count(old_g3_chk) == 1
    src = src.replace(old_g3_chk, new_g3_chk, 1)

    # 3c. calc_d4 Depth-3 main loop
    old_g3_main = "                    if (k > 0) { g3 = true; log_t4(k, Ls, Us, ub, nt); }\n                }\n            }\n            if (g3) continue;"
    new_g3_main = (
        "                    if (k > 0) { g3 = true; log_t4(k, Ls, Us, ub, nt); }\n"
        "                }\n"
        "            }\n"
        "            if (!g3 && G_USE_MM4) g3 = mm4_box_ok(phi, a1, b1, a2, b2, a3, b3, r3_lo, r3_hi, true);\n"
        "            if (g3) continue;"
    )
    assert src.count(old_g3_main) == 1
    src = src.replace(old_g3_main, new_g3_main, 1)

    # 3d. FIXED calc_d4 Depth-4 (!g4) hook
    old_g4_tail = (
        "                            int k4 = certify_t4_paired_box(mode, phi, pL, pU, -1e-7, &ub4, &nt4);\n"
        "                            if (k4 > 0) { g4 = true; log_t4(k4, pL, pU, ub4, nt4); }\n"
        "                        }\n"
        "                    }\n"
        "                }\n"
        "                if (g4) continue;"
    )
    new_g4_tail = (
        "                            int k4 = certify_t4_paired_box(mode, phi, pL, pU, -1e-7, &ub4, &nt4);\n"
        "                            if (k4 > 0) { g4 = true; log_t4(k4, pL, pU, ub4, nt4); }\n"
        "                        }\n"
        "                    }\n"
        "                }\n"
        "                if (!g4 && G_USE_MM4) {\n"
        "                    double Ls5m[5] = {a1, a2, a3, a4, r4_lo}, Us5m[5] = {b1, b2, b3, b4, r4_hi};\n"
        "                    g4 = mm4_5factor_ok(phi, Ls5m, Us5m, false, true);\n"
        "                }\n"
        "                if (g4) continue;"
    )
    assert src.count(old_g4_tail) == 1
    src = src.replace(old_g4_tail, new_g4_tail, 1)

    # 3e. NEW calc_4p (!ok) hook
    old_c4p = (
        "                    if (k > 0) { ok = true; n_t4p_rec++; log_t4(k, Ls, Us, ub, nt); }\n"
        "                }\n"
        "            }\n"
        "            if (ok && p3_lo >= d4h + 1e-12) {"
    )
    new_c4p = (
        "                    if (k > 0) { ok = true; n_t4p_rec++; log_t4(k, Ls, Us, ub, nt); }\n"
        "                }\n"
        "            }\n"
        "            if (!ok && G_USE_MM4) {\n"
        "                ok = mm4_box_ok(phi, a1, b1, a2, b2, p3_lo, p3_hi, c4, d4h, true)\n"
        "                  || mm4_box_ok(phi, a1, b1, a2, b2, c4, d4h, p3_lo, p3_hi, true)\n"
        "                  || mm4_box_ok(phi, a1, b1, p3_lo, p3_hi, c4, d4h, a2, b2, true)\n"
        "                  || mm4_box_ok(phi, a2, b2, p3_lo, p3_hi, c4, d4h, a1, b1, true);\n"
        "            }\n"
        "            if (ok && p3_lo >= d4h + 1e-12) {"
    )
    assert src.count(old_c4p) == 1
    src = src.replace(old_c4p, new_c4p, 1)

    # 3f. NEW r5 (!ok) hook
    old_r5 = (
        "                                int k4m = certify_t4_paired_box(mode, phi, L4m, U4m, -1e-7, &ub4m, &nt4m);\n"
        "                                if (k4m > 0) { ok = true; n_t4p_rec++; log_t4(k4m, L4m, U4m, ub4m, nt4m); }\n"
        "                            }\n"
        "                        }\n"
        "                        if (ok) {"
    )
    new_r5 = (
        "                                int k4m = certify_t4_paired_box(mode, phi, L4m, U4m, -1e-7, &ub4m, &nt4m);\n"
        "                                if (k4m > 0) { ok = true; n_t4p_rec++; log_t4(k4m, L4m, U4m, ub4m, nt4m); }\n"
        "                            }\n"
        "                        }\n"
        "                        if (!ok && G_USE_MM4) ok = mm4_5factor_ok(phi, L5, U5, true, true);\n"
        "                        if (ok) {"
    )
    assert src.count(old_r5) == 1
    src = src.replace(old_r5, new_r5, 1)

    # 3g. U1-B rev3 & 4p hooks
    old_rv = "                    if (ok_rv) {"
    new_rv = (
        "                    if (!ok_rv && G_USE_MM4) ok_rv = mm4_box_ok(phi, a1, b1, a2, b2, c3, d3, r3_lo, r3_hi, true);\n"
        "                    if (ok_rv) {"
    )
    assert src.count(old_rv) == 1
    src = src.replace(old_rv, new_rv, 1)

    old_4p = "                    if (ok_4p) {"
    new_4p = (
        "                    if (!ok_4p && G_USE_MM4) {\n"
        "                        ok_4p = mm4_box_ok(phi, a1, b1, a2, b2, c3, d3, r3_lo, r3_hi, true)\n"
        "                             || mm4_box_ok(phi, a1, b1, a2, b2, r3_lo, r3_hi, c3, d3, true)\n"
        "                             || mm4_box_ok(phi, a1, b1, c3, d3, r3_lo, r3_hi, a2, b2, true)\n"
        "                             || mm4_box_ok(phi, a2, b2, c3, d3, r3_lo, r3_hi, a1, b1, true);\n"
        "                    }\n"
        "                    if (ok_4p) {"
    )
    assert src.count(old_4p) == 1
    src = src.replace(old_4p, new_4p, 1)

    # 4. Deterministic Zero-Race OpenMP Parallelization of run_cert
    old_vars = "    vector<CertBoxLog> saved_t4_boxes;"
    assert src.count(old_vars) == 1
    new_vars = r"""    vector<CertBoxLog> saved_t4_boxes;
    vector<CertBoxLog> saved_t5_boxes;
    vector<HwwLog> saved_hww_boxes;
    size_t n_hww4_cert = 0, n_hww4_empty = 0, n_hww4_fail = 0, n_t4p_rec = 0, n_hww4_partial = 0, n_hww5_sub = 0;
    vector<HwwLog> h2_log, h3_log, h4_log, h5_log;
    double tot_d2 = 0.0, tot_opt = 0.0, tot_4p = 0.0, tot_rev3_only = 0.0, tot_456p_only = 0.0;
    double loss_low = 0.0, loss_hard = 0.0, d4_saved = 0.0, forb_loss = 0.0;
    double hard_area = 0.0, hard_t3_area = 0.0;
    int boxes_d4_ok = 0, boxes_d4_forb = 0;

    struct CellRes {
        double tot_d2 = 0, tot_opt = 0, tot_4p = 0, tot_rev3_only = 0, tot_456p_only = 0;
        double loss_low = 0, loss_hard = 0, d4_saved = 0, forb_loss = 0;
        double hard_area = 0, hard_t3_area = 0;
        int boxes_d4_ok = 0, boxes_d4_forb = 0;
        size_t n_hww4_cert = 0, n_hww4_empty = 0, n_hww4_fail = 0, n_t4p_rec = 0, n_hww4_partial = 0, n_hww5_sub = 0;
    };
    vector<pair<int, int>> ij_pairs;
    ij_pairs.reserve((size_t)ngrid * (ngrid + 1) / 2);
    for (int i1 = 0; i1 < ngrid; ++i1)
        for (int i2 = 0; i2 <= i1; ++i2)
            ij_pairs.push_back({i1, i2});
    vector<CellRes> cell_res(ij_pairs.size());

    struct ThrLogs {
        vector<CertBoxLog> t4, t5;
        vector<HwwLog> h2, h3, h4, h5;
        vector<MM4DumpEntry> mm4_w, mm4_v;
        long long mm4_hits = 0;
    };
    int max_t = omp_get_max_threads();
    vector<ThrLogs> thr_logs(max_t);
    auto push_hww_top_outer = [](vector<HwwLog>& vec, HwwLog rec) {
        const size_t CAP = 32;
        if (vec.size() < CAP) { vec.push_back(rec); return; }
        size_t min_idx = 0;
        for (size_t i = 1; i < vec.size(); ++i) if (vec[i].slack < vec[min_idx].slack) min_idx = i;
        if (rec.slack > vec[min_idx].slack) vec[min_idx] = rec;
    };

    #pragma omp parallel
    {
    int tid = omp_get_thread_num();
    TL_MM4_HITS = 0;
    TL_MM4_WORST.clear();
    TL_MM4_VK.clear();
    TL_LAST_MM4 = 0;
    vector<CertBoxLog> saved_t4_boxes;"""
    src = src.replace(old_vars, new_vars, 1)

    old_loop = (
        "    for (int i1 = 0; i1 < ngrid; ++i1) {\n"
        "        double a1 = a_low + i1 * h, b1 = (i1 + 1 == ngrid) ? a_high : a1 + h;\n"
        "        for (int i2 = 0; i2 <= i1; ++i2) {\n"
        "            double a2 = a_low + i2 * h, b2 = (i2 + 1 == ngrid) ? a_high : a2 + h;\n"
        "            proc(proc, a1, b1, a2, b2, 0);\n"
        "        }\n"
        "    }"
    )
    assert src.count(old_loop) == 1
    new_loop = r"""    #pragma omp for schedule(dynamic, 4)
    for (size_t pi = 0; pi < ij_pairs.size(); ++pi) {
        int i1 = ij_pairs[pi].first, i2 = ij_pairs[pi].second;
        double a1 = a_low + i1 * h, b1 = (i1 + 1 == ngrid) ? a_high : a1 + h;
        double a2 = a_low + i2 * h, b2 = (i2 + 1 == ngrid) ? a_high : a2 + h;
        tot_d2 = tot_opt = tot_4p = tot_rev3_only = tot_456p_only = 0.0;
        loss_low = loss_hard = d4_saved = forb_loss = hard_area = hard_t3_area = 0.0;
        boxes_d4_ok = boxes_d4_forb = 0;
        n_hww4_cert = n_hww4_empty = n_hww4_fail = n_t4p_rec = n_hww4_partial = n_hww5_sub = 0;
        proc(proc, a1, b1, a2, b2, 0);
        CellRes& cr = cell_res[pi];
        cr.tot_d2 = tot_d2; cr.tot_opt = tot_opt; cr.tot_4p = tot_4p;
        cr.tot_rev3_only = tot_rev3_only; cr.tot_456p_only = tot_456p_only;
        cr.loss_low = loss_low; cr.loss_hard = loss_hard; cr.d4_saved = d4_saved; cr.forb_loss = forb_loss;
        cr.hard_area = hard_area; cr.hard_t3_area = hard_t3_area;
        cr.boxes_d4_ok = boxes_d4_ok; cr.boxes_d4_forb = boxes_d4_forb;
        cr.n_hww4_cert = n_hww4_cert; cr.n_hww4_empty = n_hww4_empty; cr.n_hww4_fail = n_hww4_fail;
        cr.n_t4p_rec = n_t4p_rec; cr.n_hww4_partial = n_hww4_partial; cr.n_hww5_sub = n_hww5_sub;
    }
    thr_logs[tid].t4 = std::move(saved_t4_boxes);
    thr_logs[tid].t5 = std::move(saved_t5_boxes);
    thr_logs[tid].h2 = std::move(h2_log);
    thr_logs[tid].h3 = std::move(h3_log);
    thr_logs[tid].h4 = std::move(h4_log);
    thr_logs[tid].h5 = std::move(h5_log);
    thr_logs[tid].mm4_w = std::move(TL_MM4_WORST);
    thr_logs[tid].mm4_v = std::move(TL_MM4_VK);
    thr_logs[tid].mm4_hits = TL_MM4_HITS;
    } // end #pragma omp parallel

    for (const auto& cr : cell_res) {
        tot_d2 += cr.tot_d2; tot_opt += cr.tot_opt; tot_4p += cr.tot_4p;
        tot_rev3_only += cr.tot_rev3_only; tot_456p_only += cr.tot_456p_only;
        loss_low += cr.loss_low; loss_hard += cr.loss_hard; d4_saved += cr.d4_saved; forb_loss += cr.forb_loss;
        hard_area += cr.hard_area; hard_t3_area += cr.hard_t3_area;
        boxes_d4_ok += cr.boxes_d4_ok; boxes_d4_forb += cr.boxes_d4_forb;
        n_hww4_cert += cr.n_hww4_cert; n_hww4_empty += cr.n_hww4_empty; n_hww4_fail += cr.n_hww4_fail;
        n_t4p_rec += cr.n_t4p_rec; n_hww4_partial += cr.n_hww4_partial; n_hww5_sub += cr.n_hww5_sub;
    }
    for (int t = 0; t < max_t; ++t) {
        for (const auto& b : thr_logs[t].t4) saved_t4_boxes.push_back(b);
        for (const auto& b : thr_logs[t].t5) saved_t5_boxes.push_back(b);
        for (const auto& r : thr_logs[t].h2) push_hww_top_outer(h2_log, r);
        for (const auto& r : thr_logs[t].h3) push_hww_top_outer(h3_log, r);
        for (const auto& r : thr_logs[t].h4) push_hww_top_outer(h4_log, r);
        for (const auto& r : thr_logs[t].h5) push_hww_top_outer(h5_log, r);
        for (const auto& e : thr_logs[t].mm4_w) push_mm4_cap(G_MM4_LOG_WORST, e, false, 16);
        for (const auto& e : thr_logs[t].mm4_v) push_mm4_cap(G_MM4_LOG_VK, e, true, 8);
        G_MM4_HITS += thr_logs[t].mm4_hits;
    }"""
    src = src.replace(old_loop, new_loop, 1)

    # 5. CLI commands `mm4_mine_deep` (seeded multi-phi OpenMP miner) and `f12_cert`
    mm4_cli = r"""
    if (cmd == "mm4_mine_deep") {
        // mm4_mine_deep <bank305_file> <seed_mm4_file> <out_mm4_bank_file> <step> <max_extra>
        string b305 = argv[2];
        string seed_file = argv[3];
        string out_mm4 = argv[4];
        double step = stod(argv[5]);
        size_t max_extra = (size_t)stoi(argv[6]);
        G_GM_MODE = 1;
        load_custom_bank_file(b305);

        // Load seed 4-tuples
        vector<array<int, 16>> seeds;
        set<array<int, 16>> seed_set;
        if (seed_file != "-") {
            FILE* sfp = fopen(seed_file.c_str(), "r");
            if (sfp) {
                array<int, 16> a;
                while (true) {
                    int rd = 0;
                    for (int i = 0; i < 16; ++i) rd += (fscanf(sfp, "%d", &a[i]) == 1);
                    if (rd < 16) break;
                    array<array<int, 4>, 4> rows;
                    for (int j = 0; j < 4; ++j) for (int i = 0; i < 4; ++i) rows[j][i] = a[4*j+i];
                    sort(rows.begin(), rows.end());
                    array<int, 16> key;
                    for (int j = 0; j < 4; ++j) for (int i = 0; i < 4; ++i) key[4*j+i] = rows[j][i];
                    if (seed_set.insert(key).second) seeds.push_back(key);
                }
                fclose(sfp);
            }
        }
        load_mm4_bank_file(seed_file);

        struct Pt4 { double phi; double L[4]; };
        vector<Pt4> uncov_all, uncov_rem;
        const double phis[6] = {3.0/80.0, 1.0/27.0, 1.0/28.0, 1.0/29.0, 1.0/30.0, 1.0/31.0};
        for (double phi : phis) {
            T3Grid tg;
            auto t2b = make_t2_bands(1, phi);
            tg.build(1, phi, 80, true, true, t2b);
            for (double L0 = phi + 0.01; L0 < 0.75; L0 += step) {
                for (double L1 = phi + 0.01; L1 <= L0 + 1e-12; L1 += step) {
                    for (double L2 = phi + 0.01; L2 <= L1 + 1e-12; L2 += step) {
                        double L3 = 1.0 - L0 - L1 - L2;
                        if (L3 <= phi + 0.01) continue;
                        double pL[4] = {L0, L1, L2, L3};
                        bool cov = false;
                        for (int mk = 1; mk < 15; ++mk) {
                            double s = 0.0;
                            for (int i = 0; i < 4; ++i) if (mk & (1 << i)) s += pL[i];
                            if (tg.in_t2(s, s)) { cov = true; break; }
                        }
                        if (cov) continue;
                        if (hww_3_ok(phi, L0, L1, L2)) continue;
                        if (fast_egyptian_ok(phi, 4, pL, pL)) continue;
                        if (tg.box3_mm_ok(L0+L1, L0+L1, L2, L2, L3, L3) ||
                            tg.box3_mm_ok(L0+L2, L0+L2, L1, L1, L3, L3) ||
                            tg.box3_mm_ok(L1+L2, L1+L2, L0, L0, L3, L3) ||
                            tg.box3_mm_ok(L1, L1, L2, L2, L0+L3, L0+L3) ||
                            tg.box3_mm_ok(L0, L0, L2, L2, L1+L3, L1+L3) ||
                            tg.box3_mm_ok(L0, L0, L1, L1, L2+L3, L2+L3)) continue;
                        if (certify_t4_paired_box(1, phi, pL, pL, -1e-7) > 0) continue;
                        Pt4 pt; pt.phi = phi;
                        for (int i = 0; i < 4; ++i) pt.L[i] = pL[i];
                        uncov_all.push_back(pt);
                        if (!mm4_box_ok(phi, L0, L0, L1, L1, L2, L2, L3, L3, false)) {
                            uncov_rem.push_back(pt);
                        }
                    }
                }
            }
        }
        int seed_cov = (int)(uncov_all.size() - uncov_rem.size());

        // Parallel candidate mining over remaining uncovered 4D simplex points
        int max_t = omp_get_max_threads();
        vector<map<array<int, 16>, int>> thr_hits(max_t);
        const size_t stride = max<size_t>(1, uncov_rem.size() / 900);
        vector<size_t> sample_idxs;
        for (size_t ui = 0; ui < uncov_rem.size(); ui += stride) sample_idxs.push_back(ui);

        #pragma omp parallel for schedule(dynamic, 4)
        for (size_t si = 0; si < sample_idxs.size(); ++si) {
            int tid = omp_get_thread_num();
            const auto& pt = uncov_rem[sample_idxs[si]];
            double T = 1.0 - pt.phi;
            vector<array<int, 4>> pool[4];
            auto lm_of = [&](const array<int, 4>& e) -> double {
                return e[0]*pt.L[0] + e[1]*pt.L[1] + e[2]*pt.L[2] + e[3]*pt.L[3];
            };
            auto add_m = [&](int slot, array<int, 4> e) {
                double lm = lm_of(e);
                if (lm > 0.501 * T && lm < 1.48 * T) pool[slot].push_back(e);
            };
            for (int i = 0; i < 4; ++i) {
                int kmin = max(1, (int)floor(0.51 * T / pt.L[i]));
                int kmax = min(18, (int)ceil(1.45 * T / pt.L[i]));
                for (int k = kmin; k <= kmax; ++k) {
                    array<int, 4> e = {0, 0, 0, 0}; e[i] = k;
                    add_m(i, e);
                }
            }
            for (int a = 1; a <= 4; ++a) {
                for (int b = 1; b <= 6; ++b) {
                    add_m(0, {a, 0, 0, b}); add_m(1, {0, a, 0, b}); add_m(2, {0, 0, a, b});
                    add_m(0, {a, b, 0, 0}); add_m(1, {0, a, b, 0}); add_m(2, {a, 0, b, 0});
                    add_m(3, {0, 0, a, b}); add_m(3, {0, a, 0, b}); add_m(3, {a, 0, 0, b});
                }
            }
            for (int a = 1; a <= 2; ++a) {
                add_m(0, {a, 1, 1, 0}); add_m(1, {1, a, 1, 0}); add_m(2, {1, 1, a, 0});
                add_m(3, {1, 1, 0, a}); add_m(3, {1, 0, 1, a}); add_m(3, {0, 1, 1, a});
                add_m(0, {a, 1, 0, 1}); add_m(1, {0, a, 1, 1}); add_m(2, {1, 0, a, 1});
            }
            for (int s = 0; s < 4; ++s) {
                sort(pool[s].begin(), pool[s].end());
                pool[s].erase(unique(pool[s].begin(), pool[s].end()), pool[s].end());
                auto score = [&](const array<int, 4>& e) -> double {
                    int nnz = (e[0]>0) + (e[1]>0) + (e[2]>0) + (e[3]>0);
                    double lm = lm_of(e);
                    double dist = min(fabs(lm - 1.02 * T), fabs(lm - 0.80 * T));
                    return (nnz == 1 ? 0.0 : 1.0) + dist;
                };
                sort(pool[s].begin(), pool[s].end(), [&](const auto& x, const auto& y){ return score(x) < score(y); });
                if (pool[s].size() > 10) pool[s].resize(10);
            }
            for (const auto& m0 : pool[0])
              for (const auto& m1 : pool[1])
                for (const auto& m2 : pool[2])
                  for (const auto& m3 : pool[3]) {
                      if ((m0[0]+m0[1]+m0[2] >= 3) && (m1[0]+m1[1]+m1[2] >= 3) &&
                          (m2[0]+m2[1]+m2[2] >= 3) && (m3[0]+m3[1]+m3[2] >= 3)) continue;
                      int ms[4][4];
                      for (int i = 0; i < 4; ++i) {
                          ms[0][i]=m0[i]; ms[1][i]=m1[i]; ms[2][i]=m2[i]; ms[3][i]=m3[i];
                      }
                      if (certify_4mon_box_gm26_fast(pt.phi, pt.L, ms)) {
                          array<array<int, 4>, 4> rows = {m0, m1, m2, m3};
                          sort(rows.begin(), rows.end());
                          array<int, 16> key;
                          for (int j = 0; j < 4; ++j) for (int i = 0; i < 4; ++i) key[4*j+i] = rows[j][i];
                          if (!seed_set.count(key)) thr_hits[tid][key]++;
                      }
                  }
        }
        map<array<int, 16>, int> cand_hits;
        for (int t = 0; t < max_t; ++t)
            for (const auto& kv : thr_hits[t]) cand_hits[kv.first] += kv.second;

        vector<pair<int, array<int, 16>>> ranked;
        for (const auto& kv : cand_hits) ranked.push_back({kv.second, kv.first});
        sort(ranked.begin(), ranked.end(), [](const auto& a, const auto& b){ return a.first > b.first; });
        if (ranked.size() > 320) ranked.resize(320);

        vector<vector<int>> cov_list(ranked.size());
        #pragma omp parallel for schedule(dynamic, 2)
        for (size_t ci = 0; ci < ranked.size(); ++ci) {
            const auto& a = ranked[ci].second;
            static const int PERMS[6][3] = {{0,1,2},{0,2,1},{1,0,2},{1,2,0},{2,0,1},{2,1,0}};
            int ms[6][4][4];
            for (int pi = 0; pi < 6; ++pi)
                for (int j = 0; j < 4; ++j) {
                    ms[pi][j][0] = a[4*j + PERMS[pi][0]];
                    ms[pi][j][1] = a[4*j + PERMS[pi][1]];
                    ms[pi][j][2] = a[4*j + PERMS[pi][2]];
                    ms[pi][j][3] = a[4*j + 3];
                }
            for (size_t ui = 0; ui < uncov_rem.size(); ++ui) {
                for (int pi = 0; pi < 6; ++pi) {
                    if (certify_4mon_box_gm26_fast(uncov_rem[ui].phi, uncov_rem[ui].L, ms[pi])) {
                        cov_list[ci].push_back((int)ui);
                        break;
                    }
                }
            }
        }
        vector<char> covered(uncov_rem.size(), 0);
        vector<array<int, 16>> extra_picked;
        int extra_cov = 0;
        while (extra_picked.size() < max_extra) {
            int best_ci = -1, best_gain = 0;
            for (size_t ci = 0; ci < ranked.size(); ++ci) {
                int g = 0;
                for (int ui : cov_list[ci]) if (!covered[ui]) ++g;
                if (g > best_gain) { best_gain = g; best_ci = (int)ci; }
            }
            if (best_ci == -1 || best_gain == 0) break;
            for (int ui : cov_list[best_ci]) covered[ui] = 1;
            extra_picked.push_back(ranked[best_ci].second);
            extra_cov += best_gain;
        }

        FILE* fp = fopen(out_mm4.c_str(), "w");
        for (const auto& s : seeds) {
            for (int i = 0; i < 16; ++i) fprintf(fp, "%s%d", i ? " " : "", s[i]);
            fprintf(fp, "\n");
        }
        for (const auto& pk : extra_picked) {
            for (int i = 0; i < 16; ++i) fprintf(fp, "%s%d", i ? " " : "", pk[i]);
            fprintf(fp, "\n");
        }
        fclose(fp);
        int tot_cov = seed_cov + extra_cov;
        printf("{\"uncovered_4d_pts\":%zu,\"seed_count\":%zu,\"seed_covered\":%d,\"active_new_candidates\":%zu,\"extra_picked\":%zu,\"extra_covered\":%d,\"total_tuples\":%zu,\"total_covered\":%d,\"pct_total_covered\":%.4f}\n",
               uncov_all.size(), seeds.size(), seed_cov, cand_hits.size(), extra_picked.size(), extra_cov,
               seeds.size() + extra_picked.size(), tot_cov,
               uncov_all.empty() ? 0.0 : (100.0 * tot_cov / uncov_all.size()));
        return 0;
    }
    if (cmd == "f12_cert") {
        // f12_cert <env_mode> <bank305_file> <mm4_bank_file_or_dash> <pn> <pd> <ds> <ngrid> <max_ref> <dump_path>
        int env_mode = stoi(argv[2]);
        G_GM_MODE = 1;
        G_PREFILT_RELAX = 0;
        load_custom_bank_file(argv[3]);
        load_mm4_bank_file(argv[4]);
        reset_mm4_logs();
        int pn = stoi(argv[5]), pd = stoi(argv[6]);
        double ds = stod(argv[7]);
        int ngrid = stoi(argv[8]);
        int max_ref = stoi(argv[9]);
        string dump_path = argv[10];
        double phi = (double)pn / (double)pd;
        run_cert(omg, env_mode, 1, 1, 1, 1, 1, phi, ds, ngrid, max_ref, dump_path);
        append_mm4_dumps(dump_path);
        fprintf(stderr, "F12_MM4_HITS=%lld F12_MM4_EXP=%zu\n", G_MM4_HITS, G_MM4_EXP.size());
        return 0;
    }
"""
    old_cli = '    if (cmd == "gm26_cert_m") {'
    assert src.count(old_cli) == 1
    src = src.replace(old_cli, mm4_cli + "\n" + old_cli, 1)
    return src


def pick_clean_rationals(lo: Fraction, hi: Fraction, max_den: int = 200) -> list[Fraction]:
    """Generate clean intermediate rationals in (lo, hi), preferring small denominator of
       both phi and H(21/40, phi) = 21*phi / (20*(1+phi))."""
    cands = set()
    for q in range(2, max_den + 1):
        p_min = int(math.floor(lo * q)) + 1
        p_max = int(math.ceil(hi * q)) - 1
        for p in range(p_min, p_max + 1):
            f = Fraction(p, q)
            if lo < f < hi:
                cands.add(f)

    def score(f: Fraction):
        H = Fraction(21, 20) * f / (1 + f)
        return (H.denominator + 2 * f.denominator, f.denominator, f.numerator)

    return sorted(cands, key=score)


def main():
    t0 = time.time()
    n_threads = os.cpu_count() or 16
    print(f"=== FRONTIER 12 DEEP: {n_threads}-THREAD OPENMP UNCONDITIONAL SWEEP ===", flush=True)

    bank_305, bank_stats = cf11m.load_bank_305()
    seed_json = TABLES / "mined_mm4_gm26_bank.json"
    seed_data = json.loads(seed_json.read_text())
    seed_tuples = seed_data["tuples"]

    out_p = TABLES / "frontier12_deep_mega.json"
    deep_bank_json = TABLES / "mined_mm4_gm26_deep_bank.json"

    summary = {
        "output_relpath": "tables/frontier12_deep_mega.json",
        "bank_relpath": "tables/mined_mm4_gm26_deep_bank.json",
        "omp_threads": n_threads,
        "bank_305_stats": bank_stats,
        "oracle_check": None,
        "thread_determinism_check": None,
        "mm4_deep_mining": None,
        "hi_sweep": [],
        "mega_runs": [],
        "exact_fraction_audits": {},
        "headlines": {},
    }

    def save_ckpt():
        summary["total_runtime_s"] = round(time.time() - t0, 2)
        out_p.write_text(json.dumps(summary, indent=2) + "\n")

    with tempfile.TemporaryDirectory() as td:
        td_p = Path(td)
        cpp_p = td_p / "f12_deep.cpp"
        bin_p = td_p / "f12_deep"
        bank_raw = td_p / "bank305.txt"
        bank_rk = td_p / "bank305_rk.txt"
        seed_txt = td_p / "mm4_seed.txt"
        deep_bank_txt = td_p / "mm4_deep_bank.txt"

        ef11.write_bank_txt(bank_305, bank_raw)
        with seed_txt.open("w") as fp:
            for t4 in seed_tuples:
                flat = [x for row in t4 for x in row]
                fp.write(" ".join(str(x) for x in flat) + "\n")

        cpp_p.write_text(build_f12_deep_cpp_source(bank_305))
        subprocess.run(
            ["g++", "-O3", "-fopenmp", "-std=c++17", "-o", str(bin_p), str(cpp_p)],
            check=True,
        )
        print("  Compiled f12_deep C++17+OpenMP kernel cleanly.", flush=True)

        # Gate 1: Mandatory all-true no-double-counting oracle
        orc = json.loads(subprocess.check_output([str(bin_p), "oracle_nodoublecount_check"], text=True).strip())
        assert orc["all_passed"] is True, f"Oracle failed: {orc}"
        summary["oracle_check"] = {"all_passed": True}
        print("  Oracle check: ALL PASSED.", flush=True)

        subprocess.check_output(
            [str(bin_p), "gm26_rank_bank", "1", "1", "26", "0.006", str(bank_raw), str(bank_rk)],
            text=True,
        )

        # Gate 2: Multi-phi OpenMP greedy set-cover mining seeded by 34 verified tuples
        print("\n--- STEP 1: Multi-phi OpenMP MM-T4-GM26 Mining ({3/80, 1/27..1/31}) ---", flush=True)
        tm = time.time()
        mine_env = os.environ.copy()
        mine_env["OMP_NUM_THREADS"] = str(n_threads)
        mine_out = subprocess.check_output(
            [str(bin_p), "mm4_mine_deep", str(bank_rk), str(seed_txt), str(deep_bank_txt), "0.017", "46"],
            text=True,
            env=mine_env,
        ).strip()
        mine_stats = json.loads(mine_out)
        mine_stats["runtime_s"] = round(time.time() - tm, 2)
        summary["mm4_deep_mining"] = mine_stats
        print(f"  Multi-phi mining ({mine_stats['runtime_s']}s): {mine_stats}", flush=True)

        deep_tuples = []
        for line in deep_bank_txt.read_text().splitlines():
            vals = [int(x) for x in line.split()]
            if len(vals) == 16:
                deep_tuples.append([vals[4*j:4*j+4] for j in range(4)])
        deep_bank_json.write_text(json.dumps({"count": len(deep_tuples), "tuples": deep_tuples}, indent=2) + "\n")
        save_ckpt()

        def run_cert_omp(label, pn, pd, ds, ngrid, max_ref, dump_name, threads=None):
            dp = td_p / dump_name
            env = os.environ.copy()
            env["OMP_NUM_THREADS"] = str(threads if threads is not None else n_threads)
            cmd = [
                str(bin_p), "f12_cert", "1", str(bank_rk), str(deep_bank_txt),
                str(pn), str(pd), str(ds), str(ngrid), str(max_ref), str(dp),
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
            j["label"] = label
            j["phi"] = f"{pn}/{pd}"
            j["phi_float"] = pn / pd
            j["threads"] = int(env["OMP_NUM_THREADS"])
            j["mm4_hits"] = mm4_hits
            j["mm4_expanded_entries"] = mm4_exp
            j["grid"] = {"ds": ds, "ngrid": ngrid, "max_ref": max_ref}
            j["runtime_s"] = round(time.time() - tc, 2)
            j["H_exp_21_40"] = cf11.goldbach_21_40(pn, pd)
            print(
                f"  {label:28s} ({j['runtime_s']:6.1f}s, {j['threads']:2d}T) | "
                f"d4={j['c_det_d4']:+.5f} 4p={j['c_det_4p']:+.5f} | "
                f"forb={j['d4_forbidden_loss']:.4f} mm4={mm4_hits:7d} | "
                f"H(21/40)={j['H_exp_21_40']['frac']} ({j['H_exp_21_40']['float']:.6f})",
                flush=True,
            )
            return j, dp

        # Gate 3: Mandatory 1-thread vs N-thread bit-exactness determinism gate
        print(f"\n--- STEP 2: 1-Thread vs {n_threads}-Thread Bit-Exactness Determinism Gate ---", flush=True)
        r1, _ = run_cert_omp("det-check 1T @ 3/80", 3, 80, 0.0030, 56, 2, "det_1t.txt", threads=1)
        rN, _ = run_cert_omp(f"det-check {n_threads}T @ 3/80", 3, 80, 0.0030, 56, 2, "det_Nt.txt", threads=n_threads)
        diff_d4 = abs(r1["c_det_d4"] - rN["c_det_d4"])
        diff_4p = abs(r1["c_det_4p"] - rN["c_det_4p"])
        speedup = round(r1["runtime_s"] / max(rN["runtime_s"], 0.01), 2)
        summary["thread_determinism_check"] = {
            "c_det_d4_1T": r1["c_det_d4"],
            "c_det_d4_NT": rN["c_det_d4"],
            "diff_d4": diff_d4,
            "c_det_4p_1T": r1["c_det_4p"],
            "c_det_4p_NT": rN["c_det_4p"],
            "diff_4p": diff_4p,
            "runtime_1T_s": r1["runtime_s"],
            "runtime_NT_s": rN["runtime_s"],
            "speedup": speedup,
            "passed": bool(diff_d4 < 1e-12 and diff_4p < 1e-12),
        }
        print(f"  Determinism gate: diff_d4={diff_d4:.3e}, diff_4p={diff_4p:.3e}, speedup={speedup}x", flush=True)
        assert diff_d4 < 1e-12 and diff_4p < 1e-12, f"Thread determinism mismatch: {summary['thread_determinism_check']}"
        save_ckpt()

        # Stage 1: 16-Thread [hi] Sweep
        print("\n--- STEP 3: 16-Thread [hi] Sweep (ds=0.0018, N=110, ref=4) ---", flush=True)
        hi_phis = [
            Fraction(3, 80),
            Fraction(1, 27),
            Fraction(1, 28),
            Fraction(1, 29),
            Fraction(1, 30),
            Fraction(1, 31),
            Fraction(1, 32),
            Fraction(1, 33),
            Fraction(1, 34),
            Fraction(1, 35),
            Fraction(1, 36),
        ]
        hi_by_phi = {}
        hi_dumps = {}
        for fphi in hi_phis:
            tag = f"{fphi.numerator}_{fphi.denominator}"
            j, dp = run_cert_omp(f"hi @ {fphi}", fphi.numerator, fphi.denominator, 0.0018, 110, 4, f"hi_{tag}.txt")
            summary["hi_sweep"].append(j)
            hi_by_phi[fphi] = j
            hi_dumps[fphi] = dp
            save_ckpt()
            if j["c_det_4p"] < -0.09:
                break

        # Audit sharpest positive [hi] full-recovery run right away
        pos_hi = [f for f, j in hi_by_phi.items() if j["c_det_4p"] > 0]
        if pos_hi:
            sharpest_hi = min(pos_hi)
            au_hi = ef12.reaudit_f12_dump(hi_dumps[sharpest_hi], sharpest_hi, env_mode=1)
            assert au_hi["all_passed"] is True
            summary["exact_fraction_audits"][f"HI_{sharpest_hi}"] = au_hi
            print(
                f"  AUDIT HI_{sharpest_hi} | total={au_hi['total_boxes_audited']} mm4={au_hi['counts']['MM_T4_GM26']} "
                f"PASS! tightest_mm4={au_hi['tightest_mm_t4_gm26_exact_audit']['slack_frac']}",
                flush=True,
            )
            save_ckpt()

        # Stage 2: 16-Thread [mega] Zero-Crossing Certification (ds=0.0010, N=176, ref=6)
        print("\n--- STEP 4: 16-Thread [mega] Zero-Crossing Certification (ds=0.0010, N=176, ref=6) ---", flush=True)
        mega_by_phi = {}
        mega_dumps = {}

        def ensure_mega(fphi: Fraction) -> dict:
            if fphi in mega_by_phi:
                return mega_by_phi[fphi]
            tag = f"{fphi.numerator}_{fphi.denominator}"
            j, dp = run_cert_omp(f"mega @ {fphi}", fphi.numerator, fphi.denominator, 0.0010, 176, 6, f"mega_{tag}.txt")
            summary["mega_runs"].append(j)
            mega_by_phi[fphi] = j
            mega_dumps[fphi] = dp
            if j["c_det_4p"] > 0 or j["c_det_d4"] > 0:
                au = ef12.reaudit_f12_dump(dp, fphi, env_mode=1)
                assert au["all_passed"] is True
                assert au["tightest_mm_t4_gm26_exact_audit"]["primal_dual_exact_match"] is True
                summary["exact_fraction_audits"][f"MEGA_{fphi}"] = au
                print(
                    f"  AUDIT MEGA_{fphi} | total={au['total_boxes_audited']} mm4={au['counts']['MM_T4_GM26']} "
                    f"PASS! tightest_mm4={au['tightest_mm_t4_gm26_exact_audit']['slack_frac']}",
                    flush=True,
                )
            save_ckpt()
            return j

        # Estimate deepest promising unit fraction 1/k for full recovery (expect ~+0.065 lift from [hi] -> [mega])
        cand_unit_ks = sorted(
            [f.denominator for f in hi_by_phi if f.numerator == 1 and hi_by_phi[f]["c_det_4p"] > -0.08]
        )
        start_k = max(cand_unit_ks) if cand_unit_ks else 28
        print(f"  Starting [mega] full-recovery unit-fraction bracket at 1/{start_k}", flush=True)
        j_cur = ensure_mega(Fraction(1, start_k))
        if j_cur["c_det_4p"] > 0:
            k_pos = start_k
            while True:
                k_next = k_pos + 1
                j_nxt = ensure_mega(Fraction(1, k_next))
                if j_nxt["c_det_4p"] > 0:
                    k_pos = k_next
                else:
                    k_neg = k_next
                    break
        else:
            k_neg = start_k
            k_pos = start_k - 1
            while k_pos >= 26:
                j_prev = ensure_mega(Fraction(1, k_pos))
                if j_prev["c_det_4p"] > 0:
                    break
                k_neg = k_pos
                k_pos -= 1

        phi_pos = Fraction(1, k_pos)
        phi_neg = Fraction(1, k_neg)
        print(f"  [mega] Full-recovery unit bracket: neg={phi_neg} ({mega_by_phi[phi_neg]['c_det_4p']:+.5f}) < pos={phi_pos} ({mega_by_phi[phi_pos]['c_det_4p']:+.5f})", flush=True)

        # Tighten full-recovery bracket with up to 3 clean intermediate rationals (width <= 5e-4)
        for _ in range(3):
            if float(phi_pos - phi_neg) <= 4.5e-4:
                break
            v_neg = mega_by_phi[phi_neg]["c_det_4p"]
            v_pos = mega_by_phi[phi_pos]["c_det_4p"]
            # Secant estimate for zero-crossing
            frac_t = max(0.20, min(0.80, (-v_neg) / max(v_pos - v_neg, 1e-9)))
            target = float(phi_neg) + frac_t * float(phi_pos - phi_neg)
            # Bias slightly toward positive side on first step to lock a clean positive rational
            clean_list = pick_clean_rationals(phi_neg, phi_pos, max_den=180)
            if not clean_list:
                break
            # Pick cleanest rational within window around secant target
            win = [f for f in clean_list if abs(float(f) - target) <= 0.30 * float(phi_pos - phi_neg)]
            f_mid = win[0] if win else min(clean_list, key=lambda f: abs(float(f) - target))
            j_mid = ensure_mega(f_mid)
            if j_mid["c_det_4p"] > 0:
                phi_pos = f_mid
            else:
                phi_neg = f_mid

        # Pure Depth-4 [mega] threshold check!
        print("\n--- STEP 5: 16-Thread [mega] Pure Depth-4 Zero-Crossing Check ---", flush=True)
        d4_unit_ks = sorted(
            [f.denominator for f in hi_by_phi if f.numerator == 1 and hi_by_phi[f]["c_det_d4"] > -0.085]
        )
        start_k_d4 = max(d4_unit_ks) if d4_unit_ks else 27
        j_d4 = ensure_mega(Fraction(1, start_k_d4))
        if j_d4["c_det_d4"] > 0:
            k_d4_pos = start_k_d4
            while True:
                kn = k_d4_pos + 1
                jn = ensure_mega(Fraction(1, kn))
                if jn["c_det_d4"] > 0:
                    k_d4_pos = kn
                else:
                    k_d4_neg = kn
                    break
        else:
            k_d4_neg = start_k_d4
            k_d4_pos = start_k_d4 - 1
            while k_d4_pos >= 26:
                jp = ensure_mega(Fraction(1, k_d4_pos))
                if jp["c_det_d4"] > 0:
                    break
                k_d4_neg = k_d4_pos
                k_d4_pos -= 1

        d4_pos = Fraction(1, k_d4_pos)
        d4_neg = Fraction(1, k_d4_neg)
        # 1 clean intermediate refinement for Pure Depth-4 if bracket > 5e-4
        if float(d4_pos - d4_neg) > 5e-4:
            v_neg = mega_by_phi[d4_neg]["c_det_d4"]
            v_pos = mega_by_phi[d4_pos]["c_det_d4"]
            frac_t = max(0.25, min(0.75, (-v_neg) / max(v_pos - v_neg, 1e-9)))
            target = float(d4_neg) + frac_t * float(d4_pos - d4_neg)
            clean_list = pick_clean_rationals(d4_neg, d4_pos, max_den=160)
            if clean_list:
                win = [f for f in clean_list if abs(float(f) - target) <= 0.30 * float(d4_pos - d4_neg)]
                fm = win[0] if win else min(clean_list, key=lambda f: abs(float(f) - target))
                jm = ensure_mega(fm)
                if jm["c_det_d4"] > 0:
                    d4_pos = fm
                else:
                    d4_neg = fm

        # Sort mega_runs descending by phi for clean reporting
        summary["mega_runs"].sort(key=lambda r: r["phi_float"], reverse=True)
        summary["headlines"] = {
            "full_recovery_pos_phi": str(phi_pos),
            "full_recovery_pos_H": cf11.goldbach_21_40(phi_pos.numerator, phi_pos.denominator),
            "full_recovery_pos_c4p": mega_by_phi[phi_pos]["c_det_4p"],
            "full_recovery_neg_phi": str(phi_neg),
            "full_recovery_neg_H": cf11.goldbach_21_40(phi_neg.numerator, phi_neg.denominator),
            "full_recovery_neg_c4p": mega_by_phi[phi_neg]["c_det_4p"],
            "pure_d4_pos_phi": str(d4_pos),
            "pure_d4_pos_H": cf11.goldbach_21_40(d4_pos.numerator, d4_pos.denominator),
            "pure_d4_pos_cd4": mega_by_phi[d4_pos]["c_det_d4"],
            "pure_d4_neg_phi": str(d4_neg),
            "pure_d4_neg_H": cf11.goldbach_21_40(d4_neg.numerator, d4_neg.denominator),
            "pure_d4_neg_cd4": mega_by_phi[d4_neg]["c_det_d4"],
            "total_boxes_audited": sum(a["total_boxes_audited"] for a in summary["exact_fraction_audits"].values()),
            "all_audits_passed": all(a["all_passed"] for a in summary["exact_fraction_audits"].values()),
        }
        save_ckpt()
        print("\n=== FRONTIER 12 DEEP HEADLINES ===", flush=True)
        print(json.dumps(summary["headlines"], indent=2), flush=True)
        print(f"=== DONE in {summary['total_runtime_s']}s | Saved: tables/frontier12_deep_mega.json ===", flush=True)


if __name__ == "__main__":
    main()

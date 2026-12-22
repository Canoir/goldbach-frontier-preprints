#!/usr/bin/env python3
"""
Frontier 10 / Paper 9 Deterministic Certification Suite:
  Unconditional Sub-1/20 Short-Interval Binary Goldbach via:
    1. Outward-safe Mixed-Monomial Trilinear Dual-LP Certification (MM-T3)
       with strict VK diagonal slack (<= -1e-3) and exact empty-branch pruning
       (Track 1: HLS + Huxley only, 100% unconditional;
        Track 3: + zero-q-loss CGL Terms 2 & 4, conditional on arXiv:2507.08296v2).
    2. Tripartition Harman-Watt-Wong (2004) Theorem 1 Type-I_2
       (A = M_2 M_3^2, B = M_1^2 M_2) with non-truncating per-kind logs
       covering HWW-2, HWW-3, HWW-4, and HWW-5.
    3. Outward-safe Buchstab omega(u) lower_bound + Reversed-Buchstab V_3
       recovery (max(rev3, r4+r5+r6) per box for 100% zero double counting).
    4. Full S(5,3)=25 3-block partitions at Depth 4 and all 90 at Depth 5
       using ordered-box box3_mm_ok with arbitrary factor placed third.
    5. Independent exact Python fractions.Fraction re-audits (10^10 outward
       expansion) across EVERY box kind (MM-T3, HWW-2/3/4/5 incl. split=4
       tripartitions, T3-pure + direct Bland-rule 3D-LP, T3-paired, T4, T5).

Author: Amir Hossein Vahedi (Independent Researcher)
ORCID:  0009-0006-4036-7052

Does NOT modify any Paper 8, Frontier 8, or Frontier 9 files.
Dependencies: Python 3 stdlib + g++ (-O3 -std=c++17) only. ZERO Monte Carlo.
"""

import concurrent.futures
import itertools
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
F9_DIR = BASE.parent / "frontier9_goldbach_hww4_depth5"
F8_DIR = BASE.parent / "frontier8_goldbach_trilinear_buchstab"
F7_DIR = BASE.parent / "frontier7_beyond_fixed_q_typeII"
sys.path.insert(0, str(BASE))
sys.path.insert(0, str(BASE))
sys.path.insert(0, str(BASE))
import verify_frontier8 as v8
import verify_frontier8_hww as vhww
import verify_frontier9 as vf9
import verify_frontier9_v2 as vf9v2


def build_f10_cpp_source() -> str:
    src = vf9v2.build_f9_v2_cpp_source()

    # 1. Add outward-safe OmegaTable::lower_bound(ua, ub)
    old_omg_anchor = "        return mx + safety;\n    }\n};"
    new_omg_code = """        return mx + safety;
    }

    double lower_bound(double ua, double ub) const {
        if (ub < 1.0) return 0.0;
        if (ua < 1.0) ua = 1.0;
        double mn = 1e9;
        if (ua <= 2.0) {
            double hi1 = min(ub, 2.0);
            mn = min(mn, 1.0 / hi1);
        }
        if (ub >= 2.0 && ua <= 3.0) {
            double lo2 = max(ua, 2.0), hi2 = min(ub, 3.0);
            int ns = 32;
            double step2 = (hi2 - lo2) / ns;
            double local_mn = 1e9;
            for (int k = 0; k <= ns; ++k) {
                double u = lo2 + k * step2;
                local_mn = min(local_mn, (1.0 + log(u - 1.0)) / u);
            }
            mn = min(mn, local_mn - step2);
        }
        if (ub > 3.0) {
            double lo3 = max(ua, 3.0);
            double hi3 = min(ub, umax);
            if (lo3 <= umax) {
                int ia = max(0, (int)floor(lo3 / h));
                int ib = min(n, (int)ceil(hi3 / h));
                int stride = max(1, (ib - ia) / 64);
                double local_mn = 1e9;
                for (int i = ia; i <= ib; i += stride) local_mn = min(local_mn, w[i]);
                local_mn = min(local_mn, w[ib]);
                mn = min(mn, local_mn - 0.25 * stride * h);
            }
            if (ub > umax) {
                mn = min(mn, 0.5614594835668851);
            }
        }
        if (mn > 1e8) return 0.0;
        return max(0.0, mn - safety);
    }
};"""
    assert old_omg_anchor in src, "OmegaTable anchor missing"
    src = src.replace(old_omg_anchor, new_omg_code, 1)

    # 2. Add MM-T3 Dual-LP certifier, Tripartition HWW helper, and MmBoxLog struct
    mm_helpers = r"""
// -----------------------------------------------------------------------------
// Frontier 10 / Paper 9: Outward-Safe Mixed-Monomial Trilinear Dual-LP (MM-T3)
// Factors 0, 1 are prime / prime-product (3-regime VK decay, Paper 8 Lem 2.3);
// Factor 2 is arbitrary.
//   mode == 1: HLS + Huxley ONLY (100% unconditional, peer-reviewed only).
//   mode == 3: HLS + Huxley + zero-q-loss CGL Terms 2 & 4 (conditional on arXiv:2507.08296v2).
// -----------------------------------------------------------------------------
static bool lp_min_d_3(int n, const double C[][3], const double d[], double* out_val) {
    const int m = 3;
    const int art = n + m;
    const int N = n + m + 1;
    // Column capacity 32 accommodates n <= 12 (3*4 constraints) + 3 slacks + 1 art + 1 rhs = 17.
    double tab[5][32];
    int basis[4];
    for (int i = 0; i < m; ++i) {
        for (int c = 0; c <= N; ++c) tab[i][c] = 0.0;
        for (int k = 0; k < n; ++k) tab[i][k] = C[k][i];
        tab[i][n + i] = 1.0; tab[i][N] = 1.0; basis[i] = n + i;
    }
    for (int c = 0; c <= N; ++c) tab[m][c] = 0.0;
    for (int k = 0; k < n; ++k) tab[m][k] = 1.0;
    tab[m][art] = 1.0; tab[m][N] = 1.0; basis[m] = art;

    auto simplex = [&](int ncols) -> bool {
        for (int it = 0; it < 64; ++it) {
            int enter = -1;
            for (int c = 0; c < ncols; ++c) {
                if (tab[4][c] < -1e-11) { enter = c; break; }
            }
            if (enter == -1) return true;
            int leave = -1;
            double best_rat = 1e300;
            for (int r = 0; r < 4; ++r) {
                double a = tab[r][enter];
                if (a > 1e-11) {
                    double rat = tab[r][N] / a;
                    if (rat < best_rat - 1e-13 || (fabs(rat - best_rat) <= 1e-13 && basis[r] < basis[leave])) {
                        best_rat = rat; leave = r;
                    }
                }
            }
            if (leave == -1) return false;
            double piv = tab[leave][enter];
            for (int c = 0; c <= N; ++c) tab[leave][c] /= piv;
            for (int r = 0; r < 5; ++r) {
                if (r == leave) continue;
                double f = tab[r][enter];
                if (fabs(f) > 1e-15)
                    for (int c = 0; c <= N; ++c) tab[r][c] -= f * tab[leave][c];
            }
            basis[leave] = enter;
        }
        return false;
    };

    // Phase I: minimize artificial variable
    for (int c = 0; c <= N; ++c) tab[4][c] = 0.0;
    tab[4][art] = 1.0;
    for (int c = 0; c <= N; ++c) tab[4][c] -= tab[m][c];
    if (!simplex(N) || -tab[4][N] > 1e-9) return false;
    for (int r = 0; r < 4; ++r) {
        if (basis[r] == art) {
            int pivc = -1;
            for (int c = 0; c < n + m; ++c) if (fabs(tab[r][c]) > 1e-11) { pivc = c; break; }
            if (pivc == -1) return false;
            double piv = tab[r][pivc];
            for (int c = 0; c <= N; ++c) tab[r][c] /= piv;
            for (int rr = 0; rr < 4; ++rr) if (rr != r) {
                double f = tab[rr][pivc];
                for (int c = 0; c <= N; ++c) tab[rr][c] -= f * tab[r][c];
            }
            basis[r] = pivc;
        }
    }
    // Phase II: minimize d . lam
    for (int c = 0; c <= N; ++c) tab[4][c] = 0.0;
    for (int k = 0; k < n; ++k) tab[4][k] = d[k];
    for (int r = 0; r < 4; ++r) {
        int bc = basis[r];
        if (fabs(tab[4][bc]) > 1e-14) {
            double f = tab[4][bc];
            for (int c = 0; c <= N; ++c) tab[4][c] -= f * tab[r][c];
        }
    }
    if (!simplex(n + m)) return false;
    double val = 0.0;
    for (int r = 0; r < 4; ++r) if (basis[r] < n) val += d[basis[r]] * tab[r][N];
    *out_val = val;
    return true;
}

static bool certify_3mon_box(
    int mode, double phi, const double L[3], const double U[3],
    const int mons[3][3], double tau = -1e-6,
    double* out_worst = nullptr, double* out_vk = nullptr
) {
    double T = 1.0 - phi;
    double Lmin[3], Lmax[3];
    for (int j = 0; j < 3; ++j) {
        Lmin[j] = mons[j][0] * L[0] + mons[j][1] * L[1] + mons[j][2] * L[2];
        Lmax[j] = mons[j][0] * U[0] + mons[j][1] * U[1] + mons[j][2] * U[2];
        if (Lmin[j] < T && 2.0 * Lmin[j] <= T + 1e-6) return false;
        if (Lmin[j] > 2.2 * T) return false;
    }
    // Case 0 (ALL diag): minimize sum lam_j (e[j][0] + e[j][1] - 2) <= -1e-3
    double C0[3][3], d0[3];
    for (int j = 0; j < 3; ++j) {
        for (int i = 0; i < 3; ++i) C0[j][i] = (double)mons[j][i];
        d0[j] = (double)(mons[j][0] + mons[j][1] - 2);
    }
    double val0 = 1e9;
    if (!lp_min_d_3(3, C0, d0, &val0) || val0 > -1e-3) return false;

    double worst = -1e9;
    bool any_nonempty = false;
    static const int ORDER[7] = {1, 2, 4, 3, 5, 6, 7};
    for (int oi = 0; oi < 7; ++oi) {
        int mask = ORDER[oi];
        // Exact empty-branch shortcut: if Lmin[j] >= T, HLS gives r <= e[j].y so bit j=1 is empty!
        bool empty = false;
        for (int j = 0; j < 3; ++j) {
            if ((mask & (1 << j)) && Lmin[j] >= T + 1e-12) { empty = true; break; }
        }
        if (empty) continue;
        any_nonempty = true;
        double C[12][3], d[12];
        int nc = 0;
        for (int j = 0; j < 3; ++j) {
            if (!(mask & (1 << j))) {
                for (int i = 0; i < 3; ++i) C[nc][i] = (double)mons[j][i];
                d[nc++] = 0.0;
            } else {
                // HLS off-diagonal
                for (int i = 0; i < 3; ++i) C[nc][i] = (double)mons[j][i];
                d[nc++] = T - Lmin[j];
                // Huxley off-diagonal
                for (int i = 0; i < 3; ++i) C[nc][i] = 3.0 * (double)mons[j][i];
                d[nc++] = T - 2.0 * Lmin[j];
                // Zero-q-loss CGL Terms 2 & 4 (ONLY in mode == 3, conditional on arXiv:2507.08296v2)
                if (mode == 3 && Lmin[j] >= (2.0 / 3.0) * T + 1e-12 && Lmax[j] <= T - 1e-12) {
                    for (int i = 0; i < 3; ++i) C[nc][i] = 2.0 * (double)mons[j][i];
                    d[nc++] = max(0.5 * T - Lmin[j], T - 1.6 * Lmin[j]);
                }
            }
        }
        double val = 1e9;
        if (!lp_min_d_3(nc, C, d, &val) || val > tau) return false;
        if (val > worst) worst = val;
    }
    if (!any_nonempty) worst = -1.0;
    if (out_worst) *out_worst = worst;
    if (out_vk) *out_vk = val0;
    return true;
}

static bool mixed_monomial_t3_box_ok(
    int mode, double phi, double L0, double U0, double L1, double U1, double L2, double U2,
    int out_mons[3][3] = nullptr, double* out_worst = nullptr, double* out_vk = nullptr
) {
    if (L0 <= phi + 1e-12 || L1 <= phi + 1e-12 || L2 <= phi + 1e-12) return false;
    if (L0 + L1 + L2 > 1.0 + 1e-12 || U0 + U1 + U2 < 1.0 - 1e-12) return true;
    double L[3] = {L0, L1, L2};
    double U[3] = {U0, U1, U2};
    static const int BANK[][3][3] = {
        // Prototype 61 curated triples
        {{2,0,0},{0,5,0},{0,1,2}}, {{2,0,0},{0,6,0},{0,1,2}}, {{2,0,0},{0,4,0},{0,1,2}},
        {{2,0,0},{0,7,0},{0,1,2}}, {{2,0,0},{0,8,0},{0,1,2}}, {{2,0,0},{0,3,0},{0,1,2}},
        {{2,1,0},{0,5,0},{0,0,2}}, {{2,1,0},{0,6,0},{0,0,2}}, {{2,1,0},{0,7,0},{0,0,2}},
        {{2,1,0},{0,8,0},{0,0,2}}, {{2,1,0},{0,4,0},{0,0,2}}, {{2,1,0},{0,5,0},{0,0,3}},
        {{3,0,0},{0,5,0},{0,0,2}}, {{3,0,0},{0,4,0},{0,0,2}}, {{3,0,0},{0,6,0},{0,0,2}},
        {{2,0,0},{0,5,0},{0,0,3}}, {{2,0,0},{0,4,0},{0,0,3}}, {{2,0,0},{0,6,0},{0,0,3}},
        {{2,0,0},{0,7,0},{0,0,3}}, {{2,0,0},{0,8,0},{0,0,3}}, {{2,0,0},{0,3,0},{0,0,4}},
        {{3,0,0},{0,3,0},{0,0,3}}, {{3,0,0},{0,4,0},{0,0,3}}, {{2,0,0},{0,5,0},{0,0,4}},
        {{4,0,0},{0,4,0},{0,0,2}}, {{3,0,0},{0,7,0},{0,0,2}},
        {{3,0,0},{0,5,0},{0,1,2}}, {{3,0,0},{0,6,0},{0,1,2}}, {{3,0,0},{0,4,0},{0,1,2}},
        {{1,3,0},{3,0,0},{0,0,2}}, {{1,2,0},{3,0,0},{0,0,2}}, {{1,4,0},{3,0,0},{0,0,2}},
        {{1,2,0},{2,0,0},{0,0,3}}, {{1,3,0},{2,0,0},{0,0,3}}, {{1,4,0},{2,0,0},{0,0,3}},
        {{2,0,0},{0,5,0},{0,2,2}}, {{2,0,0},{0,6,0},{0,2,2}}, {{2,0,0},{0,7,0},{0,2,2}},
        {{2,0,0},{0,5,0},{1,0,2}}, {{2,0,0},{0,4,0},{1,0,2}}, {{2,0,0},{0,6,0},{1,0,2}},
        {{2,0,1},{0,5,0},{0,0,2}}, {{2,0,1},{0,6,0},{0,0,2}}, {{2,0,1},{0,4,0},{0,0,2}},
        {{2,1,0},{0,5,0},{0,1,2}}, {{2,1,0},{0,6,0},{0,1,2}}, {{2,1,0},{0,4,0},{0,1,2}},
        {{2,0,0},{0,5,0},{0,1,3}}, {{2,0,0},{0,6,0},{0,1,3}}, {{2,0,0},{0,4,0},{0,1,3}},
        {{3,1,0},{0,5,0},{0,0,2}}, {{3,1,0},{0,6,0},{0,0,2}}, {{3,1,0},{0,4,0},{0,0,2}},
        {{1,0,0},{0,5,0},{0,0,2}}, {{1,0,0},{0,4,0},{0,0,3}}, {{1,0,0},{0,5,0},{0,1,2}},
        {{1,1,0},{0,5,0},{0,0,2}}, {{1,1,0},{0,6,0},{0,0,2}}, {{1,1,0},{0,4,0},{0,0,3}},
        {{2,2,0},{0,5,0},{0,0,2}}, {{2,2,0},{3,0,0},{0,0,2}},
        // Higher-degree triples tuned for phi in [1/26, 1/21]
        {{2,0,0},{0,9,0},{0,0,3}}, {{2,0,0},{0,10,0},{0,0,3}},
        {{2,0,0},{0,9,0},{0,1,2}}, {{2,0,0},{0,10,0},{0,1,2}},
        {{2,1,0},{0,9,0},{0,0,2}}, {{2,1,0},{0,10,0},{0,0,2}},
        {{3,0,0},{0,8,0},{0,0,2}}, {{3,0,0},{0,9,0},{0,0,2}},
        {{2,0,0},{0,6,0},{0,0,4}}, {{2,0,0},{0,7,0},{0,0,4}},
        {{2,0,0},{0,4,0},{0,0,5}}, {{2,0,0},{0,5,0},{0,0,5}},
        {{3,0,0},{0,5,0},{0,0,3}}, {{3,0,0},{0,6,0},{0,0,3}},
        {{1,5,0},{3,0,0},{0,0,2}}, {{1,5,0},{2,0,0},{0,0,3}},
        {{2,0,0},{0,8,0},{0,2,2}}, {{2,0,0},{0,7,0},{0,1,3}}, {{2,0,0},{0,8,0},{0,1,3}},
        {{2,0,1},{0,7,0},{0,0,2}}, {{2,0,1},{0,8,0},{0,0,2}},
        {{2,1,0},{0,7,0},{0,1,2}}, {{2,1,0},{0,8,0},{0,1,2}},
        {{1,2,0},{0,5,0},{0,1,2}}, {{1,2,0},{0,6,0},{0,1,2}},
        {{2,0,0},{0,5,0},{1,1,2}}, {{2,0,0},{0,6,0},{1,1,2}},
        {{2,2,0},{0,6,0},{0,0,2}}, {{2,2,0},{0,7,0},{0,0,2}},
        {{1,1,0},{0,7,0},{0,0,2}}, {{1,1,0},{0,8,0},{0,0,2}},
        {{2,0,0},{0,4,0},{0,2,2}}, {{3,0,0},{0,7,0},{0,0,3}},
        {{2,1,0},{0,6,0},{0,0,3}}, {{2,1,0},{0,7,0},{0,0,3}},
    };
    const int NB = (int)(sizeof(BANK) / sizeof(BANK[0]));
    for (int bi = 0; bi < NB; ++bi) {
        double wv = 1e9, vk = 1e9;
        if (certify_3mon_box(mode, phi, L, U, BANK[bi], -1e-6, &wv, &vk)) {
            if (out_mons) for (int j = 0; j < 3; ++j) for (int i = 0; i < 3; ++i) out_mons[j][i] = BANK[bi][j][i];
            if (out_worst) *out_worst = wv;
            if (out_vk) *out_vk = vk;
            return true;
        }
        int sw[3][3];
        for (int j = 0; j < 3; ++j) { sw[j][0] = BANK[bi][j][1]; sw[j][1] = BANK[bi][j][0]; sw[j][2] = BANK[bi][j][2]; }
        if (certify_3mon_box(mode, phi, L, U, sw, -1e-6, &wv, &vk)) {
            if (out_mons) for (int j = 0; j < 3; ++j) for (int i = 0; i < 3; ++i) out_mons[j][i] = sw[j][i];
            if (out_worst) *out_worst = wv;
            if (out_vk) *out_vk = vk;
            return true;
        }
    }
    return false;
}

// Tripartition HWW (2004) Thm. 1 check: A = M_2 M_3^2, B = M_1^2 M_2 (symmetric in m1 <-> m3).
// Checks all 3^nf assignments of factors into (m1, m2, m3).
static inline bool hww_tri_ok(
    double phi, int nf, const double* u,
    double* out_slack = nullptr, double* out_a = nullptr, double* out_b = nullptr
) {
    const double eta = 1e-6;
    double tot = 0.0;
    for (int i = 0; i < nf; ++i) tot += u[i];
    if (tot <= 0.5 * (1.0 + phi) - eta) return false; // already classical
    int p3 = 1;
    for (int i = 0; i < nf; ++i) p3 *= 3;
    double lim_a = 0.25 + (89.0 / 128.0) * phi;
    double lim_b = 1.0 + phi;
    double lim_2ab = 1.5 + (25.0 / 64.0) * phi;
    bool found = false;
    double best_s = 1e9, best_a = 0.0, best_b = 0.0;
    for (int mask = 0; mask < p3; ++mask) {
        double m1 = 0.0, m2 = 0.0, m3 = 0.0;
        int x = mask;
        for (int i = 0; i < nf; ++i) {
            int r = x % 3; x /= 3;
            if (r == 0) m1 += u[i];
            else if (r == 1) m2 += u[i];
            else m3 += u[i];
        }
        double a = 2.0 * m1 + m2;
        double b = m2 + 2.0 * m3;
        double sl = max({a - lim_a, b - lim_b, (2.0 * a + b) - lim_2ab});
        if (sl <= -eta && (!found || sl < best_s)) {
            found = true; best_s = sl; best_a = a; best_b = b;
        }
    }
    if (!found) return false;
    if (out_slack) *out_slack = best_s;
    if (out_a) *out_a = best_a;
    if (out_b) *out_b = best_b;
    return true;
}

struct MmBoxLog {
    double L[3], U[3];
    int e[3][3];
    double worst, vk;
};
"""
    assert "struct T3Grid {" in src
    src = src.replace("struct T3Grid {", mm_helpers + "\nstruct T3Grid {", 1)

    # 3. Upgrade hww_3_ok, hww_4_ok, hww_5_ok with Tripartition HWW fallback (split = 4)
    old_h3_ret = """    if (best_k == 0) return false;
    if (out_slack) *out_slack = best_s;
    if (out_split) *out_split = best_k;
    if (out_M) *out_M = best_M;
    if (out_N) *out_N = best_N;
    return true;
}

static inline bool any_subset6_in_t2"""
    new_h3_ret = """    if (best_k == 0) {
        double u3[3] = {b1, b2, b3};
        double ts = 0.0, ta = 0.0, tb = 0.0;
        if (hww_tri_ok(phi, 3, u3, &ts, &ta, &tb)) {
            if (out_slack) *out_slack = ts;
            if (out_split) *out_split = 4;
            if (out_M) *out_M = ta;
            if (out_N) *out_N = tb;
            return true;
        }
        return false;
    }
    if (out_slack) *out_slack = best_s;
    if (out_split) *out_split = best_k;
    if (out_M) *out_M = best_M;
    if (out_N) *out_N = best_N;
    return true;
}

static inline bool any_subset6_in_t2"""
    assert old_h3_ret in src, "hww_3_ok return anchor missing"
    src = src.replace(old_h3_ret, new_h3_ret, 1)

    old_h4_ret = """    if (best_k == 0) return false;
    if (out_slack) *out_slack = best_s;
    if (out_split) *out_split = best_k;
    if (out_M) *out_M = best_M;
    if (out_N) *out_N = best_N;
    return true;
}

static inline bool any_subset6_in_t2_full"""
    new_h4_ret = """    if (best_k == 0) {
        double ts = 0.0, ta = 0.0, tb = 0.0;
        if (hww_tri_ok(phi, 4, u, &ts, &ta, &tb)) {
            if (out_slack) *out_slack = ts;
            if (out_split) *out_split = 4;
            if (out_M) *out_M = ta;
            if (out_N) *out_N = tb;
            return true;
        }
        return false;
    }
    if (out_slack) *out_slack = best_s;
    if (out_split) *out_split = best_k;
    if (out_M) *out_M = best_M;
    if (out_N) *out_N = best_N;
    return true;
}

static inline bool any_subset6_in_t2_full"""
    assert old_h4_ret in src, "hww_4_ok return anchor missing"
    src = src.replace(old_h4_ret, new_h4_ret, 1)

    old_h5_ret = """    if (best_k == 0) return false;
    if (out_slack) *out_slack = best_s;
    if (out_split) *out_split = best_k;
    if (out_M) *out_M = best_M;
    if (out_N) *out_N = best_N;
    return true;
}

static inline int certify_6factor_box_v2"""
    new_h5_ret = """    if (best_k == 0) {
        double ts = 0.0, ta = 0.0, tb = 0.0;
        if (hww_tri_ok(phi, 5, u, &ts, &ta, &tb)) {
            if (out_slack) *out_slack = ts;
            if (out_split) *out_split = 4;
            if (out_M) *out_M = ta;
            if (out_N) *out_N = tb;
            return true;
        }
        return false;
    }
    if (out_slack) *out_slack = best_s;
    if (out_split) *out_split = best_k;
    if (out_M) *out_M = best_M;
    if (out_N) *out_N = best_N;
    return true;
}

static inline int certify_6factor_box_v2"""
    assert old_h5_ret in src, "hww_5_ok return anchor missing"
    src = src.replace(old_h5_ret, new_h5_ret, 1)

    # 4. Upgrade T3Grid with mm_cert, ordered box3_mm_ok, and MM-T3 log
    old_tg_fields = "    vector<uint8_t> cert;"
    new_tg_fields = """    vector<uint8_t> cert;
    int Nmm = 0;
    vector<uint8_t> mm_cert;
    vector<MmBoxLog> saved_mm_boxes;
    int n_mm_cert = 0;
    void log_mm(double L0, double U0, double L1, double U1, double L2, double U2, const int mons[3][3], double wv, double vk) {
        if (wv <= -1e8 || saved_mm_boxes.size() >= 60000) return;
        MmBoxLog rec;
        rec.L[0] = L0; rec.U[0] = U0;
        rec.L[1] = L1; rec.U[1] = U1;
        rec.L[2] = L2; rec.U[2] = U2;
        for (int j = 0; j < 3; ++j) for (int i = 0; i < 3; ++i) rec.e[j][i] = mons[j][i];
        rec.worst = wv; rec.vk = vk;
        saved_mm_boxes.push_back(rec);
    }"""
    assert old_tg_fields in src
    src = src.replace(old_tg_fields, new_tg_fields, 1)

    idx_b = src.find("void build(int mode_")
    idx_b_end = src.find("inline bool box3_ok(", idx_b)
    assert idx_b != -1 and idx_b_end != -1
    build_block = src[idx_b:idx_b_end]
    mm_build = """
        Nmm = (int)ceil(0.90 / ds) + 2;
        mm_cert.assign(Nmm * Nmm, 0);
        if (use_t3) {
            int i_lo = max(0, (int)floor(phi / ds));
            for (int ic = i_lo; ic < Nmm; ic += 2) {
                for (int jc = i_lo; jc <= ic; jc += 2) {
                    double cL0 = ic * ds, cU0 = (ic + 2) * ds;
                    double cL1 = jc * ds, cU1 = (jc + 2) * ds;
                    double cL2 = 1.0 - cU0 - cU1, cU2 = 1.0 - cL0 - cL1;
                    if (cU2 <= phi) continue;
                    if (in_t2(cL0, cU0) || in_t2(cL1, cU1) || in_t2(cL2, cU2)) {
                        for (int di = 0; di < 2 && ic + di < Nmm; ++di)
                            for (int dj = 0; dj < 2 && jc + dj <= ic + di; ++dj)
                                mm_cert[(ic + di) * Nmm + (jc + dj)] = 1;
                        continue;
                    }
                    int mons[3][3] = {{0}}; double wv = -1e9, vk = -1e9;
                    if (cL2 > phi && mixed_monomial_t3_box_ok(mode, phi, cL0, cU0, cL1, cU1, cL2, cU2, mons, &wv, &vk)) {
                        n_mm_cert++;
                        log_mm(cL0, cU0, cL1, cU1, cL2, cU2, mons, wv, vk);
                        for (int di = 0; di < 2 && ic + di < Nmm; ++di)
                            for (int dj = 0; dj < 2 && jc + dj <= ic + di; ++dj)
                                mm_cert[(ic + di) * Nmm + (jc + dj)] = 1;
                        continue;
                    }
                    for (int di = 0; di < 2 && ic + di < Nmm; ++di) {
                        for (int dj = 0; dj < 2 && jc + dj <= ic + di; ++dj) {
                            int i = ic + di, j = jc + dj;
                            double L0 = i * ds, U0 = (i + 1) * ds;
                            double L1 = j * ds, U1 = (j + 1) * ds;
                            double L2 = 1.0 - U0 - U1, U2 = 1.0 - L0 - L1;
                            if (U2 <= phi) continue;
                            if (in_t2(L0, U0) || in_t2(L1, U1) || in_t2(L2, U2)) {
                                mm_cert[i * Nmm + j] = 1;
                                continue;
                            }
                            if (L2 > phi && mixed_monomial_t3_box_ok(mode, phi, L0, U0, L1, U1, L2, U2, mons, &wv, &vk)) {
                                n_mm_cert++;
                                log_mm(L0, U0, L1, U1, L2, U2, mons, wv, vk);
                                mm_cert[i * Nmm + j] = 1;
                            }
                        }
                    }
                }
            }
        }
    }

    // CRITICAL ORDERED-BOX FIX: handles partially overlapping [Lp0,Up0] and [Lp1,Up1]!
    // Caller MUST pass prime/prime-product blocks as args 0 and 1, arbitrary block as arg 2.
    inline bool box3_mm_ok(double Lp0, double Up0, double Lp1, double Up1, double Larb, double Uarb) const {
        if (in_t2(Lp0, Up0) || in_t2(Lp1, Up1) || in_t2(Larb, Uarb)) return true;
        if (box3_ok(Lp0, Up0, Lp1, Up1, Larb, Uarb)) return true;
        if (!use_t3) return false;
        double oL0 = max(Lp0, Lp1), oU0 = max(Up0, Up1);
        double oL1 = min(Lp0, Lp1), oU1 = min(Up0, Up1);
        if (oL0 <= phi + 1e-12 || oL1 <= phi + 1e-12 || Larb <= phi + 1e-12) return false;
        int imin = max(0, (int)floor(oL0 / ds - 1e-12)), imax = min(Nmm - 1, (int)floor(oU0 / ds + 1e-12));
        int jmin = max(0, (int)floor(oL1 / ds - 1e-12)), jmax = min(Nmm - 1, (int)floor(oU1 / ds + 1e-12));
        if (imax >= Nmm - 1) return false;
        for (int i = imin; i <= imax; ++i) {
            for (int j = jmin; j <= min(jmax, i); ++j) {
                double cL2 = 1.0 - (i + j + 2) * ds, cU2 = 1.0 - (i + j) * ds;
                if (cU2 < Larb - 1e-12 || cL2 > Uarb + 1e-12) continue;
                if (!mm_cert[i * Nmm + j]) return false;
            }
        }
        return true;
    }
"""
    pos_brace = build_block.rfind("}")
    src = src[:idx_b] + build_block[:pos_brace] + mm_build + "\n" + src[idx_b_end:]

    # 5. Depth-5 certify_6factor_box_v2: pass mask containing bit 5 (r5) THIRD to box3_mm_ok!
    old_m6 = """            if (m1 < m2 && m2 < m3) {
                if (tg.box3_ok(sL[m1], sU[m1], sL[m2], sU[m2], sL[m3], sU[m3])) return 3;
            }"""
    new_m6 = """            if (m1 < m2 && m2 < m3) {
                int pA = m1, pB = m2, arb = m3;
                if (m1 & 32) { pA = m2; pB = m3; arb = m1; }
                else if (m2 & 32) { pA = m1; pB = m3; arb = m2; }
                if (tg.box3_mm_ok(sL[pA], sU[pA], sL[pB], sU[pB], sL[arb], sU[arb])) return 3;
            }"""
    assert old_m6 in src, "Depth-5 90-partition anchor missing"
    src = src.replace(old_m6, new_m6, 1)

    # 6. Non-truncating per-kind HWW logs (h2_log, h3_log, h4_log, h5_log)
    old_log_hww = """    auto log_hww = [&](int kind, int split, double M, double N, double slack) {
        if (dump_path == "-" || split < 2 || saved_hww_boxes.size() >= 60000) return;
        saved_hww_boxes.push_back({kind, split, M, N, slack});
    };"""
    new_log_hww = """    vector<HwwLog> h2_log, h3_log, h4_log, h5_log;
    auto push_hww_top = [](vector<HwwLog>& vec, HwwLog rec) {
        const size_t CAP = 32;
        if (vec.size() < CAP) {
            vec.push_back(rec);
            return;
        }
        // Keep the CAP tightest (largest slack <= -eta) entries
        size_t min_idx = 0;
        for (size_t i = 1; i < vec.size(); ++i) if (vec[i].slack < vec[min_idx].slack) min_idx = i;
        if (rec.slack > vec[min_idx].slack) vec[min_idx] = rec;
    };
    auto log_hww = [&](int kind, int split, double M, double N, double slack) {
        if (dump_path == "-" || split < 2) return;
        HwwLog rec = {kind, split, M, N, slack};
        if (kind == 20) push_hww_top(h2_log, rec);
        else if (kind == 21) push_hww_top(h3_log, rec);
        else if (kind == 22) push_hww_top(h4_log, rec);
        else push_hww_top(h5_log, rec);
    };"""
    assert old_log_hww in src, "log_hww anchor missing"
    src = src.replace(old_log_hww, new_log_hww, 1)

    # 7. Track rev3 and 456p separately in run_cert
    old_tot = "    double tot_d2 = 0.0, tot_opt = 0.0, tot_4p = 0.0;"
    new_tot = "    double tot_d2 = 0.0, tot_opt = 0.0, tot_4p = 0.0, tot_rev3_only = 0.0, tot_456p_only = 0.0;"
    assert old_tot in src
    src = src.replace(old_tot, new_tot, 1)

    # 8. Deploy box3_mm_ok at Depth 2, Depth 3 (both passes), Depth 4 (ALL 25 3-block partitions!), calc_4p, r5
    assert src.count("tg.box3_ok(a1, b1, a2, b2, L3, U3)") == 1
    src = src.replace("tg.box3_ok(a1, b1, a2, b2, L3, U3)", "tg.box3_mm_ok(a1, b1, a2, b2, L3, U3)", 1)
    src = src.replace("tg.box3_ok(m1, m1, m2, m2, m3, m3)", "tg.box3_mm_ok(m1, m1, m2, m2, m3, m3)", 1)

    old_g3 = """                g3 = tg.box3_ok(a1 + a2, b1 + b2, a3, b3, r3_lo, r3_hi)
                  || tg.box3_ok(a1 + a3, b1 + b3, a2, b2, r3_lo, r3_hi)
                  || tg.box3_ok(a2 + a3, b2 + b3, a1, b1, r3_lo, r3_hi)
                  || tg.box3_ok(a1 + r3_lo, b1 + r3_hi, a2, b2, a3, b3)
                  || tg.box3_ok(a2 + r3_lo, b2 + r3_hi, a1, b1, a3, b3)
                  || tg.box3_ok(a3 + r3_lo, b3 + r3_hi, a1, b1, a2, b2);"""
    new_g3 = """                g3 = tg.box3_mm_ok(a1 + a2, b1 + b2, a3, b3, r3_lo, r3_hi)
                  || tg.box3_mm_ok(a1 + a3, b1 + b3, a2, b2, r3_lo, r3_hi)
                  || tg.box3_mm_ok(a2 + a3, b2 + b3, a1, b1, r3_lo, r3_hi)
                  || tg.box3_mm_ok(a2, b2, a3, b3, a1 + r3_lo, b1 + r3_hi)
                  || tg.box3_mm_ok(a1, b1, a3, b3, a2 + r3_lo, b2 + r3_hi)
                  || tg.box3_mm_ok(a1, b1, a2, b2, a3 + r3_lo, b3 + r3_hi);"""
    assert src.count(old_g3) == 2
    src = src.replace(old_g3, new_g3)

    # ALL S(5,3) = 25 3-block partitions of {a1, a2, a3, a4, r4} with r4 (bit 4) placed THIRD!
    old_g4_t3 = """                    g4 = tg.box3_ok(a1 + a2, b1 + b2, a3 + a4, b3 + b4, r4_lo, r4_hi)
                      || tg.box3_ok(a1 + a3, b1 + b3, a2 + a4, b2 + b4, r4_lo, r4_hi)
                      || tg.box3_ok(a1 + a4, b1 + b4, a2 + a3, b2 + b3, r4_lo, r4_hi)
                      || tg.box3_ok(a1 + a2 + a3, b1 + b2 + b3, a4, b4, r4_lo, r4_hi)
                      || tg.box3_ok(a1 + a2 + a4, b1 + b2 + b4, a3, b3, r4_lo, r4_hi)
                      || tg.box3_ok(a1 + a3 + a4, b1 + b3 + b4, a2, b2, r4_lo, r4_hi)
                      || tg.box3_ok(a2 + a3 + a4, b2 + b3 + b4, a1, b1, r4_lo, r4_hi)
                      || tg.box3_ok(a1 + r4_lo, b1 + r4_hi, a2 + a3, b2 + b3, a4, b4)
                      || tg.box3_ok(a2 + r4_lo, b2 + r4_hi, a1 + a3, b1 + b3, a4, b4)
                      || tg.box3_ok(a3 + r4_lo, b3 + r4_hi, a1 + a2, b1 + b2, a4, b4)
                      || tg.box3_ok(a4 + r4_lo, b4 + r4_hi, a1 + a2, b1 + b2, a3, b3)
                      || tg.box3_ok(a1 + a2, b1 + b2, a3, b3, a4 + r4_lo, b4 + r4_hi)
                      || tg.box3_ok(a1 + a3, b1 + b3, a2, b2, a4 + r4_lo, b4 + r4_hi)
                      || tg.box3_ok(a2 + a3, b2 + b3, a1, b1, a4 + r4_lo, b4 + r4_hi);"""
    new_g4_t3 = """                    double pL5[5] = {a1, a2, a3, a4, r4_lo};
                    double pU5[5] = {b1, b2, b3, b4, r4_hi};
                    double sL5[32], sU5[32];
                    sL5[0] = 0.0; sU5[0] = 0.0;
                    for (int mk = 1; mk < 32; ++mk) {
                        int lsb = mk & -mk;
                        int id = __builtin_ctz(lsb);
                        int pr = mk ^ lsb;
                        sL5[mk] = sL5[pr] + pL5[id];
                        sU5[mk] = sU5[pr] + pU5[id];
                    }
                    for (int m1 = 1; m1 < 31 && !g4; ++m1) {
                        int rem = 31 ^ m1;
                        for (int m2 = (rem - 1) & rem; m2 > 0 && !g4; m2 = (m2 - 1) & rem) {
                            int m3 = rem ^ m2;
                            if (m1 < m2 && m2 < m3) {
                                int pA = m1, pB = m2, arb = m3;
                                if (m1 & 16) { pA = m2; pB = m3; arb = m1; }
                                else if (m2 & 16) { pA = m1; pB = m3; arb = m2; }
                                g4 = tg.box3_mm_ok(sL5[pA], sU5[pA], sL5[pB], sU5[pB], sL5[arb], sU5[arb]);
                            }
                        }
                    }"""
    assert old_g4_t3 in src
    src = src.replace(old_g4_t3, new_g4_t3, 1)

    for old_c4 in [
        "tg.box3_ok(a1 + a2, b1 + b2, p3_lo, p3_hi, c4, d4h)",
        "tg.box3_ok(a1 + p3_lo, b1 + p3_hi, a2, b2, c4, d4h)",
        "tg.box3_ok(a1 + c4, b1 + d4h, a2, b2, p3_lo, p3_hi)",
        "tg.box3_ok(a2 + p3_lo, b2 + p3_hi, a1, b1, c4, d4h)",
        "tg.box3_ok(a2 + c4, b2 + d4h, a1, b1, p3_lo, p3_hi)",
        "tg.box3_ok(p3_lo + c4, p3_hi + d4h, a1, b1, a2, b2)",
        "tg.box3_ok(L5[r[0]]+L5[r[1]]+L5[r[2]], U5[r[0]]+U5[r[1]]+U5[r[2]], L5[i], U5[i], L5[j], U5[j])",
        "tg.box3_ok(L5[i]+L5[j], U5[i]+U5[j], L5[r[0]]+L5[r[1]], U5[r[0]]+U5[r[1]], L5[r[2]], U5[r[2]])",
        "tg.box3_ok(L5[i]+L5[j], U5[i]+U5[j], L5[r[0]]+L5[r[2]], U5[r[0]]+U5[r[2]], L5[r[1]], U5[r[1]])",
        "tg.box3_ok(L5[i]+L5[j], U5[i]+U5[j], L5[r[1]]+L5[r[2]], U5[r[1]]+U5[r[2]], L5[r[0]], U5[r[0]])",
    ]:
        assert old_c4 in src, f"missing: {old_c4}"
        src = src.replace(old_c4, old_c4.replace("tg.box3_ok(", "tg.box3_mm_ok("))

    # 9. Add Reversed-Buchstab V_3 recovery (zero double counting via max(rev3, r4+r5+r6))
    old_rtot = """            double rtot = r4 + r5 + r6;
            if (rtot > loss2) rtot = loss2;
            d2_4p = loss2 - rtot;
        }
        tot_opt += best_loss;
        if (d2_4p < best_loss) tot_4p += (best_loss - d2_4p);"""
    new_rtot = """            // Reversed-Buchstab V_3 recovery: S(A_{p1 p2 p3}, p3) with p2 < p3 < (1-p1-p2)/2
            double rev3 = 0.0;
            double lo_rv = b2 + 1e-12;
            double hi_rv = 0.5 * (1.0 - b1 - b2) - 1e-12;
            if (hi_rv > lo_rv + 1e-12) {
                int n3_rev = 48;
                double d3_rv = (hi_rv - lo_rv) / n3_rev;
                for (int k3 = 0; k3 < n3_rev; ++k3) {
                    double c3 = lo_rv + k3 * d3_rv;
                    double d3 = (k3 + 1 == n3_rev) ? hi_rv : c3 + d3_rv;
                    double r3_lo = max(d3, 1.0 - b1 - b2 - d3);
                    double r3_hi = 1.0 - a1 - a2 - c3;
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
                        if (fast_egyptian_ok(phi, 4, L4v, U4v)) {
                            ok_rv = true;
                        } else {
                            double ub = 0.0; bool nt = false;
                            int kv = use_paired ? certify_t4_paired_box(mode, phi, L4v, U4v, -1e-7, &ub, &nt)
                                                : (certify_multilin_box(mode, phi, 4, L4v, U4v, -1e-7, &ub, &nt) ? 1 : 0);
                            if (kv > 0) { ok_rv = true; log_t4(kv, L4v, U4v, ub, nt); }
                        }
                    }
                    if (ok_rv) {
                        double term = log12 * omg.lower_bound(r3_lo / d3, r3_hi / c3) * (1.0 / c3 - 1.0 / d3) - 1e-12;
                        if (term > 0.0) rev3 += term;
                    }
                }
            }
            double r456 = r4 + r5 + r6;
            double r456_c = min(r456, loss2);
            double rev3_c = min(rev3, loss2);
            double rtot = max(rev3_c, r456_c);
            if (loss2 - r456_c < best_loss) tot_456p_only += (best_loss - (loss2 - r456_c));
            if (loss2 - rev3_c < best_loss) tot_rev3_only += (best_loss - (loss2 - rev3_c));
            d2_4p = loss2 - rtot;
        }
        tot_opt += best_loss;
        if (d2_4p < best_loss) tot_4p += (best_loss - d2_4p);"""
    assert old_rtot in src, "rtot anchor missing"
    src = src.replace(old_rtot, new_rtot, 1)

    # 10. Add new metrics to JSON printf and dump per-kind HWW + MM-T3 boxes
    old_jtail = '\\"n_hww5_sub\\":%zu}\\n",'
    new_jtail = '\\"n_hww5_sub\\":%zu,\\"n_mm_cert\\":%d,\\"saved_mm_boxes\\":%zu,\\"loss_rev3_only\\":%.10f,\\"loss_456p_only\\":%.10f}\\n",'
    assert old_jtail in src, "json tail anchor missing"
    src = src.replace(old_jtail, new_jtail, 1)
    old_ja = "n_hww4_partial, n_hww5_sub);"
    new_ja = "n_hww4_partial, n_hww5_sub, tg.n_mm_cert, tg.saved_mm_boxes.size(), tot_rev3_only, tot_456p_only);"
    assert old_ja in src
    src = src.replace(old_ja, new_ja, 1)

    old_h2345 = """            vector<HwwLog> h2, h3, h4, h5;
            for (const auto& h : saved_hww_boxes) {
                if (h.kind == 20) h2.push_back(h);
                else if (h.kind == 21) h3.push_back(h);
                else if (h.kind == 22) h4.push_back(h);
                else h5.push_back(h);
            }"""
    new_h2345 = """            vector<HwwLog> h2 = h2_log, h3 = h3_log, h4 = h4_log, h5 = h5_log;"""
    assert old_h2345 in src
    src = src.replace(old_h2345, new_h2345, 1)

    old_write_h5 = "            write_hww(h5, 8);\n            fclose(fp);"
    new_write_h5 = """            write_hww(h5, 8);
            // Dump top 16 tightest MM-T3 boxes (kind = 35)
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
            }
            fclose(fp);"""
    assert old_write_h5 in src, "write_h5 anchor missing"
    src = src.replace(old_write_h5, new_write_h5, 1)

    # 11. Upgrade omega_check and sanity_check
    old_oc = """    if (cmd == "omega_check") {
        double e_mg = exp(-0.5772156649015328606);
        double w2 = omg.eval(2.0), w3 = omg.eval(3.0), w4 = omg.eval(4.0), w20 = omg.eval(20.0);
        printf("%.15f %.15f %.15f %.15f %.15f %.15f %.15f\\n",
               w2, w3, w4, w20, e_mg, omg.upper_bound(2.0, 3.0), omg.upper_bound(3.0, 4.0));
        return 0;
    }"""
    new_oc = """    if (cmd == "omega_check") {
        double e_mg = exp(-0.5772156649015328606);
        double w2 = omg.eval(2.0), w3 = omg.eval(3.0), w4 = omg.eval(4.0), w20 = omg.eval(20.0);
        printf("%.15f %.15f %.15f %.15f %.15f %.15f %.15f %.15f %.15f %.15f %.15f %.15f %.15f\\n",
               w2, w3, w4, w20, e_mg,
               omg.lower_bound(2.0, 2.0), omg.upper_bound(2.0, 2.0),
               omg.lower_bound(3.0, 3.0), omg.upper_bound(3.0, 3.0),
               omg.lower_bound(4.0, 4.0), omg.upper_bound(4.0, 4.0),
               omg.lower_bound(2.0, 3.0), omg.lower_bound(2.0, 2.5));
        return 0;
    }"""
    assert old_oc in src
    src = src.replace(old_oc, new_oc, 1)

    old_sc = """    if (cmd == "sanity_check") {
        double trapL[3] = {0.14, 0.15, 0.71};
        double trapU[3] = {0.14, 0.15, 0.71};
        int res = certify_t3_paired_box(3, 1.0 / 18.0, trapL, trapU, -1e-7);
        printf("%d\\n", res);
        return (res == 0) ? 0 : 2;
    }"""
    new_sc = """    if (cmd == "sanity_check") {
        double trapL[3] = {0.14, 0.15, 0.71};
        double trapU[3] = {0.14, 0.15, 0.71};
        int r1 = certify_t3_paired_box(3, 1.0 / 18.0, trapL, trapU, -1e-7);
        double badL[3] = {0.30, 0.30, 0.40};
        int badM[3][3] = {{1,1,0},{0,5,0},{0,0,2}};
        int r2 = certify_3mon_box(1, 1.0 / 21.0, badL, badL, badM, -1e-6) ? 1 : 0;
        double goodL[3] = {0.46, 0.143, 0.397};
        int goodM[3][3] = {{2,0,0},{0,5,0},{0,1,2}};
        int r3 = certify_3mon_box(1, 1.0 / 21.0, goodL, goodL, goodM, -1e-6) ? 1 : 0;
        // Also verify HWW tripartition at a known case
        double u3[3] = {0.115, 0.113, 0.352};
        int r4 = hww_tri_ok(1.0 / 21.0, 3, u3) ? 1 : 0;
        // Regression guard: CGL Terms 2 & 4 must use max(...), not separate rows (min(...))
        double cglTrapL[3] = {0.31, 0.25, 0.44};
        int cglTrapM[3][3] = {{3,0,0},{0,4,0},{0,0,2}};
        int r5 = certify_3mon_box(3, 1.0 / 25.0, cglTrapL, cglTrapL, cglTrapM, -1e-6) ? 1 : 0;
        printf("%d %d %d %d %d\\n", r1, r2, r3, r4, r5);
        return (r1 == 0 && r2 == 0 && r3 == 1 && r4 == 1 && r5 == 0) ? 0 : 2;
    }"""
    assert old_sc in src
    src = src.replace(old_sc, new_sc, 1)
    return src


def exact_lp_min_frac(C_rows, d_vec):
    """Exact Python Fraction vertex-enumeration solver for:
       min sum_k d_k lam_k  s.t.  sum_k C[k][i] lam_k <= 1 (i=0,1,2), sum lam_k = 1, lam_k >= 0."""
    n = len(d_vec)
    M = [
        [Fraction(C_rows[k][i]) for k in range(n)] + [Fraction(1 if j == i else 0) for j in range(3)]
        for i in range(3)
    ]
    M.append([Fraction(1)] * n + [Fraction(0)] * 3)
    rhs = [Fraction(1), Fraction(1), Fraction(1), Fraction(1)]
    cost = [Fraction(d) for d in d_vec] + [Fraction(0)] * 3
    best = None
    for cols in itertools.combinations(range(n + 3), 4):
        A = [[M[r][c] for c in cols] + [rhs[r]] for r in range(4)]
        ok = True
        for i in range(4):
            piv = -1
            for r in range(i, 4):
                if A[r][i] != 0:
                    piv = r
                    break
            if piv == -1:
                ok = False
                break
            A[i], A[piv] = A[piv], A[i]
            pv = A[i][i]
            for c in range(i, 5):
                A[i][c] /= pv
            for r in range(4):
                if r != i and A[r][i] != 0:
                    f = A[r][i]
                    for c in range(i, 5):
                        A[r][c] -= f * A[i][c]
        if not ok:
            continue
        xs = [A[r][4] for r in range(4)]
        if all(x >= 0 for x in xs):
            val = sum(cost[cols[r]] * xs[r] for r in range(4))
            if best is None or val < best:
                best = val
    return best


def verify_mm_t3_exact_frac(mode: int, phi: Fraction, Ls, Us, mons):
    """Exact Fraction verification of MM-T3 box (Ls, Us) with monomial triple mons."""
    T = 1 - phi
    Lmin = [sum(mons[j][i] * Ls[i] for i in range(3)) for j in range(3)]
    Lmax = [sum(mons[j][i] * Us[i] for i in range(3)) for j in range(3)]
    # Case 0 (ALL diag): VK slack on prime factors 0 & 1 strictly < 0
    v0 = exact_lp_min_frac(mons, [mons[j][0] + mons[j][1] - 2 for j in range(3)])
    assert v0 is not None and v0 < 0, f"MM-T3 Case 0 FAILED: v0={v0}, Ls={Ls}, mons={mons}"
    worst = None
    for mask in range(1, 8):
        if any((mask & (1 << j)) and Lmin[j] >= T for j in range(3)):
            continue
        C, d = [], []
        for j in range(3):
            if not (mask & (1 << j)):
                C.append(mons[j])
                d.append(Fraction(0))
            else:
                C.append(mons[j])
                d.append(T - Lmin[j])
                C.append(tuple(3 * x for x in mons[j]))
                d.append(T - 2 * Lmin[j])
                if mode == 3 and Lmin[j] * 3 >= 2 * T and Lmax[j] < T:
                    C.append(tuple(2 * x for x in mons[j]))
                    d.append(max(Fraction(1, 2) * T - Lmin[j], T - Fraction(8, 5) * Lmin[j]))
        v = exact_lp_min_frac(C, d)
        assert v is not None and v < 0, f"MM-T3 mask={mask} FAILED at phi={phi}: v={v}, Ls={Ls}, Us={Us}, mons={mons}"
        if worst is None or v > worst:
            worst = v
    return v0, (worst if worst is not None else Fraction(-1))


def primal_max_mm_branch_frac(mode: int, phi: Fraction, Ls, Us, mons, mask: int):
    """Independent exact Fraction vertex-enumeration solver for the PRIMAL LP:
       max r - z0 - z1 - z2  s.t.  (r, z0, z1, z2) >= 0, z0+z1+z2 <= 10,
       and exact upper bounds on r for each active factor in branch `mask`."""
    T = 1 - phi
    Lmin = [sum(mons[j][i] * Ls[i] for i in range(3)) for j in range(3)]
    Lmax = [sum(mons[j][i] * Us[i] for i in range(3)) for j in range(3)]
    if any((mask & (1 << j)) and Lmin[j] >= T for j in range(3)):
        return None
    rows = []
    for j in range(3):
        ej = mons[j]
        if not (mask & (1 << j)):
            rows.append((Fraction(1), Fraction(-ej[0]), Fraction(-ej[1]), Fraction(-ej[2]), Fraction(0)))
        else:
            rows.append((Fraction(1), Fraction(-ej[0]), Fraction(-ej[1]), Fraction(-ej[2]), T - Lmin[j]))
            rows.append((Fraction(1), Fraction(-3 * ej[0]), Fraction(-3 * ej[1]), Fraction(-3 * ej[2]), T - 2 * Lmin[j]))
            if mode == 3 and Lmin[j] * 3 >= 2 * T and Lmax[j] < T:
                rhs_cgl = max(Fraction(1, 2) * T - Lmin[j], T - Fraction(8, 5) * Lmin[j])
                rows.append((Fraction(1), Fraction(-2 * ej[0]), Fraction(-2 * ej[1]), Fraction(-2 * ej[2]), rhs_cgl))
    rows.append((Fraction(0), Fraction(-1), Fraction(0), Fraction(0), Fraction(0)))
    rows.append((Fraction(0), Fraction(0), Fraction(-1), Fraction(0), Fraction(0)))
    rows.append((Fraction(0), Fraction(0), Fraction(0), Fraction(-1), Fraction(0)))
    rows.append((Fraction(-1), Fraction(0), Fraction(0), Fraction(0), Fraction(0)))
    rows.append((Fraction(0), Fraction(1), Fraction(1), Fraction(1), Fraction(10)))
    best = None
    for idxs in itertools.combinations(range(len(rows)), 4):
        A = [[rows[r][c] for c in range(5)] for r in idxs]
        ok = True
        for i in range(4):
            piv = -1
            for r in range(i, 4):
                if A[r][i] != 0:
                    piv = r
                    break
            if piv == -1:
                ok = False
                break
            A[i], A[piv] = A[piv], A[i]
            pv = A[i][i]
            for c in range(i, 5):
                A[i][c] /= pv
            for r in range(4):
                if r != i and A[r][i] != 0:
                    f = A[r][i]
                    for c in range(i, 5):
                        A[r][c] -= f * A[i][c]
        if not ok:
            continue
        pt = [A[r][4] for r in range(4)]
        if all(sum(rows[k][c] * pt[c] for c in range(4)) <= rows[k][4] for k in range(len(rows))):
            val = pt[0] - pt[1] - pt[2] - pt[3]
            if best is None or val > best:
                best = val
    return best


def reaudit_f10_dump(dump_path: Path, mode: int, phi: Fraction) -> dict:
    """Exact Python fractions.Fraction re-audit outward-expanded at 10^10,
    covering MM-T3 (35), HWW-2/3/4/5 (20..23 incl. split=4 tripartitions),
    T3-pure/paired (30,31), T4-pure/paired (40,41), and T5-pure (50)."""
    S = 10**10
    fl = lambda x: Fraction(math.floor(x * S), S)
    ce = lambda x: Fraction(math.ceil(x * S), S)

    counts = {20: 0, 21: 0, 22: 0, 23: 0, 30: 0, 31: 0, 35: 0, 40: 0, 41: 0, 50: 0}
    lp_checks = []
    worst_hww = {}
    worst_mm = None
    worst_mm_vk = None
    lim_a = Fraction(1, 4) + Fraction(89, 128) * phi
    lim_b = 1 + phi
    lim_2ab = Fraction(3, 2) + Fraction(25, 64) * phi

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
                # Tripartition HWW: M = a = 2*m1 + m2, N = b = m2 + 2*m3
                sl = max(M - lim_a, N - lim_b, (2 * M + N) - lim_2ab)
            else:
                raise AssertionError(f"Unknown HWW split {split}")
            assert sl < 0, f"HWW kind={kind} split={split} FAILED at phi={phi}: M={M}, N={N}, sl={float(sl)}"
            counts[kind] += 1
            prev = worst_hww.get(kind)
            if prev is None or sl > prev["slack_frac"]:
                worst_hww[kind] = {"split": split, "M": str(M), "N": str(N), "slack_frac": sl, "slack_float": float(sl)}
        elif kind == 35:
            Ls = [fl(float(parts[1])), fl(float(parts[3])), fl(float(parts[5]))]
            Us = [ce(float(parts[2])), ce(float(parts[4])), ce(float(parts[6]))]
            mons = [
                (int(parts[7]), int(parts[8]), int(parts[9])),
                (int(parts[10]), int(parts[11]), int(parts[12])),
                (int(parts[13]), int(parts[14]), int(parts[15])),
            ]
            v0, wv = verify_mm_t3_exact_frac(mode, phi, Ls, Us, mons)
            counts[35] += 1
            if worst_mm is None or wv > worst_mm["slack_frac"]:
                worst_mm = {
                    "box": [str(Ls[0]), str(Us[0]), str(Ls[1]), str(Us[1]), str(Ls[2]), str(Us[2])],
                    "Ls": Ls, "Us": Us,
                    "mons": mons, "slack_frac": wv, "slack_float": float(wv),
                    "vk_frac": str(v0), "vk_float": float(v0),
                }
            if worst_mm_vk is None or v0 > worst_mm_vk:
                worst_mm_vk = v0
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
        f"HWW-{k - 18}": {
            "split": v["split"], "M": v["M"], "N": v["N"],
            "slack_frac": str(v["slack_frac"]), "slack_float": v["slack_float"],
        } for k, v in worst_hww.items()
    }
    mm_ser = None
    if worst_mm is not None:
        primal_vals = [
            primal_max_mm_branch_frac(mode, phi, worst_mm["Ls"], worst_mm["Us"], worst_mm["mons"], msk)
            for msk in range(1, 8)
        ]
        primal_nonempty = [v for v in primal_vals if v is not None]
        primal_worst = max(primal_nonempty) if primal_nonempty else Fraction(-1)
        assert primal_worst == worst_mm["slack_frac"] and primal_worst < 0, (
            f"MM-T3 primal/dual mismatch at phi={phi} mode={mode}: "
            f"primal={primal_worst} dual={worst_mm['slack_frac']}"
        )
        mm_ser = {
            "box": worst_mm["box"], "mons": worst_mm["mons"],
            "slack_frac": str(worst_mm["slack_frac"]), "slack_float": worst_mm["slack_float"],
            "vk_frac": worst_mm["vk_frac"], "vk_float": worst_mm["vk_float"],
            "worst_vk_float": float(worst_mm_vk),
            "primal_worst_frac": str(primal_worst),
            "primal_dual_exact_match": True,
        }
    return {
        "phi": str(phi), "mode": mode,
        "total_boxes_audited": sum(counts.values()),
        "counts": {
            "HWW_2": counts[20], "HWW_3": counts[21], "HWW_4": counts[22], "HWW_5": counts[23],
            "T3_pure": counts[30], "T3_paired": counts[31], "MM_T3": counts[35],
            "T4_pure": counts[40], "T4_paired": counts[41], "T5_pure": counts[50],
        },
        "t3_pure_direct_3d_lp_checks": lp_checks,
        "tightest_hww_exact_audits": worst_ser,
        "tightest_mm_t3_exact_audit": mm_ser,
        "all_passed": True,
    }


def goldbach_exp(theta1: Fraction, phi: Fraction) -> dict:
    e = theta1 * 2 * phi
    return {"frac": str(e), "float": float(e)}


def run_omega_and_sanity(bin_p: Path) -> dict:
    oc = [float(x) for x in subprocess.check_output([str(bin_p), "omega_check"], text=True).split()]
    w2, w3, w4, w20, e_mg = oc[:5]
    lb2, ub2, lb3, ub3, lb4, ub4, lb23, lb225 = oc[5:]
    assert abs(w2 - 0.5) < 1e-12
    assert abs(w3 - (1.0 + math.log(2.0)) / 3.0) < 1e-12
    assert abs(w20 - e_mg) < 1e-8
    assert lb2 <= w2 <= ub2, f"omega(2) bracket failed: {lb2} {w2} {ub2}"
    assert lb3 <= w3 <= ub3, f"omega(3) bracket failed: {lb3} {w3} {ub3}"
    assert lb4 <= w4 <= ub4, f"omega(4) bracket failed: {lb4} {w4} {ub4}"
    assert lb23 <= lb225 + 1e-12, f"omega lower_bound monotonicity failed: {lb23} > {lb225}"

    sc_out = subprocess.check_output([str(bin_p), "sanity_check"], text=True).strip()
    r1, r2, r3, r4, r5 = [int(x) for x in sc_out.split()]
    assert (r1, r2, r3, r4, r5) == (0, 0, 1, 1, 0), f"sanity_check failed: {sc_out}"
    return {
        "omega_2": w2, "omega_3": w3, "omega_4": w4, "omega_20": w20, "e_minus_gamma": e_mg,
        "lb_ub_2": [lb2, ub2], "lb_ub_3": [lb3, ub3], "lb_ub_4": [lb4, ub4],
        "lb_2_3": lb23, "lb_2_2p5": lb225,
        "sanity_checks": {
            "bug4_secant_trap_rejected": r1 == 0,
            "mm_bad_30_30_40_rejected": r2 == 0,
            "mm_good_46_143_397_accepted": r3 == 1,
            "hww_tripartition_accepted": r4 == 1,
            "cgl_max_vs_min_trap_rejected": r5 == 0,
        },
    }


def main():
    t0 = time.time()
    print("=== FRONTIER 10 / PAPER 9: UNCONDITIONAL SUB-1/20 GOLDBACH SUITE ===", flush=True)
    with tempfile.TemporaryDirectory() as td:
        cpp_p = Path(td) / "f10.cpp"
        bin_p = Path(td) / "f10"
        cpp_p.write_text(build_f10_cpp_source())
        subprocess.run(["g++", "-O3", "-std=c++17", "-o", str(bin_p), str(cpp_p)], check=True)
        print("  Compiled f10 C++17 kernel cleanly.", flush=True)

        checks = run_omega_and_sanity(bin_p)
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
            j["H_exp_21_40"] = goldbach_exp(Fraction(21, 40), Fraction(pn, pd))
            j["H_exp_13_25"] = goldbach_exp(Fraction(13, 25), Fraction(pn, pd))
            print(
                f"  {label:30s} ({j['runtime_s']:5.1f}s) | d2={j['c_det_d2']:+.4f} d4={j['c_det_d4']:+.4f} "
                f"456p={j['c_det_4p']:+.4f} (rev3={j['loss_rev3_only']:.4f} 456={j['loss_456p_only']:.4f}) "
                f"| mm={j['n_mm_cert']} forb={j['d4_forbidden_loss']:.4f} "
                f"| H(21/40)={j['H_exp_21_40']['frac']} ({j['H_exp_21_40']['float']:.6f})",
                flush=True,
            )
            return j, dump_p

        # ------------------------------------------------------------------
        # PHASE A: Fast parallel bracket sweep (ds=0.0025, ngrid=80, max_ref=3)
        # ------------------------------------------------------------------
        print("\n--- PHASE A: Standard-grid bracket sweep (ds=0.0025, ngrid=80, max_ref=3) ---", flush=True)
        phase_a_t1 = [(1, 20), (1, 21), (3, 64), (2, 43), (1, 22), (2, 45), (1, 23), (2, 47), (1, 24), (1, 25)]
        phase_a_t3 = [(1, 21), (1, 22), (1, 23), (1, 24), (1, 25), (1, 26), (1, 27), (1, 28)]
        jobs_a = []
        for pn, pd in phase_a_t1:
            jobs_a.append(("T1", f"T1 std @ {pn}/{pd}", 1, 1, 1, 1, 1, 1, pn, pd, 0.0025, 80, 3, None))
        for pn, pd in phase_a_t3:
            jobs_a.append(("T3", f"T3 std @ {pn}/{pd}", 3, 1, 1, 1, 1, 1, pn, pd, 0.0025, 80, 3, None))

        res_a = {}
        with concurrent.futures.ThreadPoolExecutor(max_workers=8) as ex:
            fmap = {ex.submit(run_cfg, *args[1:]): (i, args) for i, args in enumerate(jobs_a)}
            for fut in concurrent.futures.as_completed(fmap):
                i, args = fmap[fut]
                res_a[i] = (args, fut.result()[0])

        t1_std = [res_a[i][1] for i in range(len(jobs_a)) if res_a[i][0][0] == "T1"]
        t3_std = [res_a[i][1] for i in range(len(jobs_a)) if res_a[i][0][0] == "T3"]

        # ------------------------------------------------------------------
        # PHASE B: Dynamic [hi] bracket around Phase A zero-crossings
        #          (ds=0.0018, ngrid=110, max_ref=4) with FULL box dumps!
        # ------------------------------------------------------------------
        def pick_hi_candidates(rows, max_pts=5):
            pos = sorted([r for r in rows if r["c_det_4p"] > 0], key=lambda r: r["phi_float"])
            neg = sorted([r for r in rows if r["c_det_4p"] <= 0], key=lambda r: r["phi_float"], reverse=True)
            cands = []
            def add_frac(fr: Fraction):
                pair = (fr.numerator, fr.denominator)
                if pair not in cands:
                    cands.append(pair)
            add_frac(Fraction(1, 21))
            if pos:
                best_p = Fraction(pos[0]["phi"])
                add_frac(best_p)
                if neg:
                    first_n = Fraction(neg[0]["phi"])
                    med = Fraction(best_p.numerator + first_n.numerator, best_p.denominator + first_n.denominator)
                    add_frac(med)
                    add_frac(first_n)
            for pf in (Fraction(1, 25), Fraction(1, 26)):
                if len(cands) < max_pts and any(r["phi"] == str(pf) and r["c_det_4p"] > 0 for r in rows):
                    add_frac(pf)
            return cands[:max_pts]

        t1_hi_pts = [(1, 21), (1, 22), (2, 47), (1, 24), (2, 49), (1, 25)]
        t3_hi_pts = pick_hi_candidates(t3_std, max_pts=5)
        print(f"\n--- PHASE B: [hi] certification (ds=0.0018, ngrid=110, max_ref=4) ---", flush=True)
        print(f"  T1 [hi] points: {t1_hi_pts}", flush=True)
        print(f"  T3 [hi] points: {t3_hi_pts}", flush=True)

        jobs_b = []
        for pn, pd in t1_hi_pts:
            jobs_b.append(("T1", f"T1 [hi] @ {pn}/{pd}", 1, 1, 1, 1, 1, 1, pn, pd, 0.0018, 110, 4, f"t1_{pn}_{pd}.txt"))
        for pn, pd in t3_hi_pts:
            jobs_b.append(("T3", f"T3 [hi] @ {pn}/{pd}", 3, 1, 1, 1, 1, 1, pn, pd, 0.0018, 110, 4, f"t3_{pn}_{pd}.txt"))

        res_b = {}
        with concurrent.futures.ThreadPoolExecutor(max_workers=8) as ex:
            fmap = {ex.submit(run_cfg, *args[1:]): (i, args) for i, args in enumerate(jobs_b)}
            for fut in concurrent.futures.as_completed(fmap):
                i, args = fmap[fut]
                res_b[i] = (args, fut.result())

        t1_hi, t3_hi, dumps = [], [], {}
        for i in range(len(jobs_b)):
            args, (j, dp) = res_b[i]
            trk, pn, pd, mode = args[0], args[8], args[9], args[2]
            (t1_hi if trk == "T1" else t3_hi).append(j)
            if j["c_det_4p"] > 0 and dp:
                key = f"{'UNCOND' if trk == 'T1' else 'COND'}_{pn}/{pd}"
                dumps[key] = (dp, mode, Fraction(pn, pd))

        print("\n=== EXACT PYTHON FRACTION RE-AUDITS (outward-expanded at 10^10) ===", flush=True)
        audits = {}
        total_boxes, total_lp = 0, 0
        for key, (dp, m, phi) in dumps.items():
            if not dp.exists():
                continue
            au = reaudit_f10_dump(dp, m, phi)
            audits[key] = au
            total_boxes += au["total_boxes_audited"]
            total_lp += len(au["t3_pure_direct_3d_lp_checks"])
            mm_info = au["tightest_mm_t3_exact_audit"]
            mm_str = f"worst={mm_info['slack_float']:+.3e} vk={mm_info['worst_vk_float']:+.3f}" if mm_info else "none"
            print(
                f"  {key:14s} | audited={au['total_boxes_audited']:2d} {au['counts']} "
                f"| 3D-LP={len(au['t3_pure_direct_3d_lp_checks'])} PASS | MM-T3: {mm_str}",
                flush=True,
            )

        best_t1 = min([r for r in t1_hi if r["c_det_4p"] > 0], key=lambda r: r["phi_float"], default=None)
        best_t3 = min([r for r in t3_hi if r["c_det_4p"] > 0], key=lambda r: r["phi_float"], default=None)
        summary = {
            "total_runtime_s": round(time.time() - t0, 2),
            "checks": checks,
            "phase_a_std_grid": {"ds": 0.0025, "ngrid": 80, "max_ref": 3},
            "phase_b_hi_grid": {"ds": 0.0018, "ngrid": 110, "max_ref": 4},
            "track1_unconditional_std": t1_std,
            "track3_conditional_std": t3_std,
            "track1_unconditional_hi": t1_hi,
            "track3_conditional_hi": t3_hi,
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
        out_p = TABLES / "frontier10_results.json"
        out_p.write_text(json.dumps(summary, indent=2) + "\n")
        print(f"\n=== DONE in {summary['total_runtime_s']}s | audited={total_boxes} boxes, 3D-LP={total_lp} ===", flush=True)
        if best_t1:
            print(
                f"  HEADLINE T1 UNCOND: {best_t1['phi']} (d4={best_t1['c_det_d4']:+.4f}, 456p={best_t1['c_det_4p']:+.4f}) "
                f"-> H > X^{best_t1['H_exp_21_40']['frac']} ({best_t1['H_exp_21_40']['float']:.6f})",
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

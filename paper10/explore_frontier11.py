#!/usr/bin/env python3
"""
Frontier 11 Exploration & Verification Suite:
  Unconditional Sub-0.040 Short-Interval Binary Goldbach via Fixed-Modulus
  Guth-Maynard (Annals of Mathematics, Vol. 203, No. 2, 2026, Thm. 1.1)
  3-State Branching inside Mixed-Monomial Trilinear Dual-LP (MM-T3-GM26).

Strict Epistemic Purity:
  Track 1 uses 100% peer-reviewed unconditional theorems ONLY:
    - Montgomery (1971) hybrid large sieve (HLS)
    - Huxley (1975) large values theorem
    - Guth-Maynard (Annals of Math. 2026, Thm. 1.1) per-character large values
      summed over phi(q) <= q <= Y^phi (3-state branching, 3^3 = 27 states)
    - Harman-Watt-Wong (2004) Theorem 1 Type-I_2
    - Khale (2024) explicit VK zero-free region / Paper 8 Lemma 2.3 diagonal decay
    - Baker-Harman-Pintz (2001) outer exponent theta_1 = 21/40
    - Grimmelt (2022) nonnegative model

Author: Amir Hossein Vahedi (Independent Researcher)
ORCID:  0009-0006-4036-7052

Does NOT modify any earlier frontier or paper files.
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


# =============================================================================
# 1. Exact Python Fraction 3-State GM-2026 Dual + Primal Verifier
# =============================================================================

def exact_lp_min_frac_k(k: int, C_rows, d_vec):
    """Exact Python Fraction vertex-enumeration solver for:
       min sum_r d_r lam_r  s.t.  sum_r C[r][i] lam_r <= 1 (i=0..k-1),
       sum_r lam_r = 1, lam_r >= 0."""
    n = len(d_vec)
    m = k
    M = [
        [Fraction(C_rows[r][i]) for r in range(n)] + [Fraction(1 if j == i else 0) for j in range(m)]
        for i in range(m)
    ]
    M.append([Fraction(1)] * n + [Fraction(0)] * m)
    rhs = [Fraction(1)] * (m + 1)
    cost = [Fraction(d) for d in d_vec] + [Fraction(0)] * m
    dim = m + 1
    best = None
    for cols in itertools.combinations(range(n + m), dim):
        A = [[M[r][c] for c in cols] + [rhs[r]] for r in range(dim)]
        ok = True
        for i in range(dim):
            piv = -1
            for r in range(i, dim):
                if A[r][i] != 0:
                    piv = r
                    break
            if piv == -1:
                ok = False
                break
            A[i], A[piv] = A[piv], A[i]
            pv = A[i][i]
            for c in range(i, dim + 1):
                A[i][c] /= pv
            for r in range(dim):
                if r != i and A[r][i] != 0:
                    f = A[r][i]
                    for c in range(i, dim + 1):
                        A[r][c] -= f * A[i][c]
        if not ok:
            continue
        xs = [A[r][dim] for r in range(dim)]
        if all(x >= 0 for x in xs):
            val = sum(cost[cols[r]] * xs[r] for r in range(dim))
            if best is None or val < best:
                best = val
    return best


def verify_mm_t3_gm26_exact_frac(phi: Fraction, Ls, Us, mons, drop_state1: bool = False, check_assert: bool = True):
    """Exact Fraction verification of MM-T3-GM26 box (Ls, Us) with monomial triple mons.
       3^3 = 27 states (s0, s1, s2) in {0, 1, 2}^3:
         s_j = 0: r <= e_j . z
         s_j = 1: e_j . z < r <= e_j . z + phi   (empty if Lmin[j] >= T)
                  rows: (e_j, min(phi, T - Lmin[j])) and (3*e_j, T - 2*Lmin[j])
         s_j = 2: r > e_j . z + phi               (empty if Lmin[j] >= T - phi)
                  rows: (e_j, T - Lmin[j]), (3*e_j, T - 2*Lmin[j]),
                        (2*e_j, max(phi - 2/5 * Lmin[j], T - 8/5 * Lmin[j]))
       Returns (ok, v0, worst, worst_state)."""
    T = 1 - phi
    Lmin = [sum(mons[j][i] * Ls[i] for i in range(3)) for j in range(3)]
    v0 = exact_lp_min_frac_k(3, mons, [mons[j][0] + mons[j][1] - 2 for j in range(3)])
    if v0 is None or v0 >= 0:
        if check_assert:
            raise AssertionError(f"MM-T3-GM26 Case 0 FAILED: v0={v0}, Ls={Ls}, mons={mons}")
        return False, v0, None, (0, 0, 0)

    worst = None
    worst_state = None
    for s0, s1, s2 in itertools.product((0, 2) if drop_state1 else (0, 1, 2), repeat=3):
        st = (s0, s1, s2)
        if st == (0, 0, 0):
            continue
        empty = False
        for j in range(3):
            if st[j] == 1 and Lmin[j] >= T:
                empty = True
                break
            if st[j] == 2 and Lmin[j] >= T - phi:
                empty = True
                break
        if empty:
            continue
        C, d = [], []
        for j in range(3):
            ej = mons[j]
            if st[j] == 0:
                C.append(ej)
                d.append(Fraction(0))
            elif st[j] == 1:
                C.append(ej)
                d.append(min(phi, T - Lmin[j]))
                C.append(tuple(3 * x for x in ej))
                d.append(T - 2 * Lmin[j])
            else:
                C.append(ej)
                d.append(T - Lmin[j])
                C.append(tuple(3 * x for x in ej))
                d.append(T - 2 * Lmin[j])
                C.append(tuple(2 * x for x in ej))
                d.append(max(phi - Fraction(2, 5) * Lmin[j], T - Fraction(8, 5) * Lmin[j]))
        v = exact_lp_min_frac_k(3, C, d)
        if v is None or v >= 0:
            if check_assert:
                raise AssertionError(f"MM-T3-GM26 state={st} FAILED at phi={phi}: v={v}, Ls={Ls}, mons={mons}")
            return False, v0, v, st
        if worst is None or v > worst:
            worst = v
            worst_state = st
    return True, v0, (worst if worst is not None else Fraction(-1)), worst_state


def primal_max_mm_gm26_state_frac(phi: Fraction, Ls, mons, st):
    """Independent exact Fraction vertex-enumeration solver for the PRIMAL LP of state `st`:
       max r - z0 - z1 - z2  s.t.  (r, z0, z1, z2) >= 0, z0+z1+z2 <= 10,
       and exact upper bounds on r for each factor in state st[j] in {0, 1, 2}.
       Returns (best_val, best_point) or (None, None) if empty/infeasible."""
    T = 1 - phi
    Lmin = [sum(mons[j][i] * Ls[i] for i in range(3)) for j in range(3)]
    for j in range(3):
        if st[j] == 1 and Lmin[j] >= T:
            return None, None
        if st[j] == 2 and Lmin[j] >= T - phi:
            return None, None
    rows = []
    for j in range(3):
        ej = mons[j]
        if st[j] == 0:
            rows.append((Fraction(1), Fraction(-ej[0]), Fraction(-ej[1]), Fraction(-ej[2]), Fraction(0)))
        elif st[j] == 1:
            rows.append((Fraction(1), Fraction(-ej[0]), Fraction(-ej[1]), Fraction(-ej[2]), min(phi, T - Lmin[j])))
            rows.append((Fraction(1), Fraction(-3 * ej[0]), Fraction(-3 * ej[1]), Fraction(-3 * ej[2]), T - 2 * Lmin[j]))
        else:
            rows.append((Fraction(1), Fraction(-ej[0]), Fraction(-ej[1]), Fraction(-ej[2]), T - Lmin[j]))
            rows.append((Fraction(1), Fraction(-3 * ej[0]), Fraction(-3 * ej[1]), Fraction(-3 * ej[2]), T - 2 * Lmin[j]))
            rhs_gm = max(phi - Fraction(2, 5) * Lmin[j], T - Fraction(8, 5) * Lmin[j])
            rows.append((Fraction(1), Fraction(-2 * ej[0]), Fraction(-2 * ej[1]), Fraction(-2 * ej[2]), rhs_gm))
    rows.append((Fraction(0), Fraction(-1), Fraction(0), Fraction(0), Fraction(0)))
    rows.append((Fraction(0), Fraction(0), Fraction(-1), Fraction(0), Fraction(0)))
    rows.append((Fraction(0), Fraction(0), Fraction(0), Fraction(-1), Fraction(0)))
    rows.append((Fraction(-1), Fraction(0), Fraction(0), Fraction(0), Fraction(0)))
    rows.append((Fraction(0), Fraction(1), Fraction(1), Fraction(1), Fraction(10)))
    best = None
    best_pt = None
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
                best_pt = pt
    return best, best_pt


def find_state1_trap_witness():
    """Find an exact rational witness (phi, Ls, mons) where:
       - Case (0,0,0) passes VK slack (< -1e-3),
       - Naive 2-state branching (s_j in {0, 2}, dropping State 1!) ACCEPTS (< -1e-6),
       - Full 3-state GM-2026 branching REJECTS (dual >= 0),
       - Explicit primal point exists in the failing State 1 branch with r - sum z >= 0."""
    phi = Fraction(1, 26)
    candidates = [
        ((Fraction(45, 100), Fraction(30, 100), Fraction(25, 100)), ((2, 0, 0), (0, 3, 0), (0, 0, 3))),
        ((Fraction(40, 100), Fraction(35, 100), Fraction(25, 100)), ((2, 0, 0), (0, 3, 0), (0, 0, 3))),
        ((Fraction(40, 100), Fraction(35, 100), Fraction(25, 100)), ((2, 0, 0), (0, 2, 0), (0, 0, 3))),
        ((Fraction(38, 100), Fraction(36, 100), Fraction(26, 100)), ((2, 0, 0), (0, 2, 0), (0, 0, 3))),
        ((Fraction(42, 100), Fraction(30, 100), Fraction(28, 100)), ((2, 0, 0), (0, 3, 0), (0, 0, 3))),
        ((Fraction(48, 100), Fraction(28, 100), Fraction(24, 100)), ((2, 0, 0), (0, 3, 0), (0, 0, 3))),
        ((Fraction(46, 100), Fraction(32, 100), Fraction(22, 100)), ((2, 0, 0), (0, 2, 0), (0, 0, 4))),
        ((Fraction(35, 100), Fraction(33, 100), Fraction(32, 100)), ((2, 0, 0), (0, 2, 0), (0, 0, 2))),
        ((Fraction(44, 100), Fraction(34, 100), Fraction(22, 100)), ((2, 0, 0), (0, 2, 0), (0, 0, 3))),
        ((Fraction(39, 100), Fraction(31, 100), Fraction(30, 100)), ((2, 0, 0), (0, 2, 0), (0, 0, 2))),
    ]
    # Also scan small structured boxes/triples deterministically if needed
    for L0_p in range(34, 52, 2):
        for L1_p in range(20, min(L0_p, 100 - L0_p - 5), 2):
            L2_p = 100 - L0_p - L1_p
            if L2_p < 5 or L2_p > L1_p:
                continue
            Ls = (Fraction(L0_p, 100), Fraction(L1_p, 100), Fraction(L2_p, 100))
            for mons in (
                ((2, 0, 0), (0, 3, 0), (0, 0, 3)),
                ((2, 0, 0), (0, 2, 0), (0, 0, 3)),
                ((2, 0, 0), (0, 3, 0), (0, 0, 4)),
                ((1, 1, 0), (0, 3, 0), (0, 0, 3)),
                ((2, 0, 0), (0, 2, 1), (0, 0, 4)),
                ((2, 0, 0), (0, 3, 0), (0, 1, 2)),
            ):
                candidates.append((Ls, mons))
    for Ls, mons in candidates:
        ok2, v0, w2, _ = verify_mm_t3_gm26_exact_frac(phi, Ls, Ls, mons, drop_state1=True, check_assert=False)
        if not ok2 or v0 is None or v0 > Fraction(-1, 1000) or w2 is None or w2 > Fraction(-1, 1000000):
            continue
        ok3, _, w3, st3 = verify_mm_t3_gm26_exact_frac(phi, Ls, Ls, mons, drop_state1=False, check_assert=False)
        if not ok3 and (w3 is not None and w3 >= 0) and (1 in st3):
            pval, ppt = primal_max_mm_gm26_state_frac(phi, Ls, mons, st3)
            if pval is not None and pval >= 0:
                return {
                    "phi": str(phi),
                    "Ls": [str(x) for x in Ls],
                    "Ls_float": [float(x) for x in Ls],
                    "mons": [list(r) for r in mons],
                    "vk_slack_float": float(v0),
                    "naive_2state_worst_float": float(w2),
                    "full_3state_worst_float": float(w3),
                    "failing_state1": list(st3),
                    "primal_val_frac": str(pval),
                    "primal_pt_frac": [str(x) for x in ppt],
                }
    raise RuntimeError("Could not locate a GM-2026 State-1 trap witness!")


# =============================================================================
# 2. C++17 Kernel Extension for MM-T3-GM26, Miner, Coverage, and MM-T4 Probe
# =============================================================================

def build_f11_cpp_source(initial_bank: list[list[list[int]]]) -> str:
    src = "#include <array>\n" + vf10u.build_f10_ultra_cpp_source(initial_bank)

    # Inject global runtime controls + MM-T3-GM26 3-state certifier + MM-T4
    f11_core = r"""
// =============================================================================
// FRONTIER 11: Unconditional Fixed-Modulus Guth-Maynard (Annals of Math. 2026)
// 3-State Branching inside MM-T3 (MM-T3-GM26) + Miner + MM-T4 Prototype
// =============================================================================
static int G_GM_MODE = 0;        // 0 = P9 baseline, 1 = GM26 (2*Lmin > T), 2 = GM26 (Lmin >= 0.35*T)
static int G_PREFILT_RELAX = 0;  // 0 = 2*Lmin > T + 1e-6, 1 = Lmin >= 0.35*T
static vector<array<int, 9>> G_CUSTOM_BANK;
static int G_USE_CUSTOM_BANK = 0;
static string G_FORB_DUMP = "";
static int G_FORB_DUMP_COUNT = 0;
static const int G_FORB_DUMP_CAP = 6000;

static void load_custom_bank_file(const string& path) {
    G_CUSTOM_BANK.clear();
    FILE* fp = fopen(path.c_str(), "r");
    if (!fp) { fprintf(stderr, "Cannot open bank file %s\n", path.c_str()); exit(3); }
    array<int, 9> t;
    while (fscanf(fp, "%d %d %d %d %d %d %d %d %d",
                  &t[0], &t[1], &t[2], &t[3], &t[4], &t[5], &t[6], &t[7], &t[8]) == 9) {
        G_CUSTOM_BANK.push_back(t);
    }
    fclose(fp);
    G_USE_CUSTOM_BANK = 1;
}

static bool certify_3mon_box_gm26(
    double phi, const double L[3], const double U[3],
    const int mons[3][3], int prefilt_relax = 0, int drop_state1 = 0,
    double tau = -1e-6, double* out_worst = nullptr, double* out_vk = nullptr
) {
    const double T = 1.0 - phi;
    double Lmin[3];
    for (int j = 0; j < 3; ++j) {
        Lmin[j] = mons[j][0] * L[0] + mons[j][1] * L[1] + mons[j][2] * L[2];
        if (!prefilt_relax) {
            if (Lmin[j] < T && 2.0 * Lmin[j] <= T + 1e-6) return false;
        } else {
            if (Lmin[j] < 0.35 * T) return false;
        }
        if (Lmin[j] > 2.2 * T) return false;
    }
    // Quick necessary VK check before calling LP: at least one monomial must have e0+e1 < 2
    if ((mons[0][0] + mons[0][1] >= 2) && (mons[1][0] + mons[1][1] >= 2) && (mons[2][0] + mons[2][1] >= 2))
        return false;
    // Case (0, 0, 0): exact VK diagonal slack on prime factors 0, 1
    double C0[3][3], d0[3];
    for (int j = 0; j < 3; ++j) {
        for (int i = 0; i < 3; ++i) C0[j][i] = (double)mons[j][i];
        d0[j] = (double)(mons[j][0] + mons[j][1] - 2);
    }
    double val0 = 1e9;
    if (!lp_min_d_3(3, C0, d0, &val0) || val0 > -1e-3) return false;

    // Build exact non-empty state options per factor (highest non-empty state first for fast fail)
    int opts[3][3], nopt[3];
    double d_hls[3], d_hux[3], d_s1[3], d_gm[3];
    bool use_gm[3];
    for (int j = 0; j < 3; ++j) {
        nopt[j] = 0;
        if (Lmin[j] < T - phi + 1e-12) opts[j][nopt[j]++] = 2;
        if (!drop_state1 && Lmin[j] < T + 1e-12) opts[j][nopt[j]++] = 1;
        opts[j][nopt[j]++] = 0;
        d_hls[j] = T - Lmin[j];
        d_hux[j] = T - 2.0 * Lmin[j];
        d_s1[j] = min(phi, d_hls[j]);
        d_gm[j] = max(phi - 0.4 * Lmin[j], T - 1.6 * Lmin[j]);
        // Exact dominance check: GM26 row (2*e_j, d_gm) is redundant iff d_gm >= 0.5*(d_hls + d_hux)
        use_gm[j] = (d_gm[j] < T - 1.5 * Lmin[j] - 1e-12);
    }

    // Fast-fail order: test all single-factor non-zero states first, then rest
    double worst = -1e9;
    bool any_nonempty = false;
    auto eval_state = [&](int s0, int s1, int s2) -> bool {
        int s[3] = {s0, s1, s2};
        any_nonempty = true;
        double C[12][3], d[12];
        int nc = 0;
        for (int j = 0; j < 3; ++j) {
            double e0 = (double)mons[j][0], e1 = (double)mons[j][1], e2 = (double)mons[j][2];
            if (s[j] == 0) {
                C[nc][0] = e0; C[nc][1] = e1; C[nc][2] = e2; d[nc++] = 0.0;
            } else if (s[j] == 1) {
                C[nc][0] = e0; C[nc][1] = e1; C[nc][2] = e2; d[nc++] = d_s1[j];
                C[nc][0] = 3.0*e0; C[nc][1] = 3.0*e1; C[nc][2] = 3.0*e2; d[nc++] = d_hux[j];
            } else {
                C[nc][0] = e0; C[nc][1] = e1; C[nc][2] = e2; d[nc++] = d_hls[j];
                C[nc][0] = 3.0*e0; C[nc][1] = 3.0*e1; C[nc][2] = 3.0*e2; d[nc++] = d_hux[j];
                if (use_gm[j]) {
                    C[nc][0] = 2.0*e0; C[nc][1] = 2.0*e1; C[nc][2] = 2.0*e2; d[nc++] = d_gm[j];
                }
            }
        }
        double val = 1e9;
        if (!lp_min_d_3(nc, C, d, &val) || val > tau) return false;
        if (val > worst) worst = val;
        return true;
    };

    // Pass 1: single-factor non-zero states (fast reject!)
    for (int i0 = 0; i0 < nopt[0]; ++i0) {
        int s0 = opts[0][i0];
        if (s0 != 0 && !eval_state(s0, 0, 0)) return false;
    }
    for (int i1 = 0; i1 < nopt[1]; ++i1) {
        int s1 = opts[1][i1];
        if (s1 != 0 && !eval_state(0, s1, 0)) return false;
    }
    for (int i2 = 0; i2 < nopt[2]; ++i2) {
        int s2 = opts[2][i2];
        if (s2 != 0 && !eval_state(0, 0, s2)) return false;
    }
    // Pass 2: multi-factor non-zero states
    for (int i0 = 0; i0 < nopt[0]; ++i0) {
        int s0 = opts[0][i0];
        for (int i1 = 0; i1 < nopt[1]; ++i1) {
            int s1 = opts[1][i1];
            for (int i2 = 0; i2 < nopt[2]; ++i2) {
                int s2 = opts[2][i2];
                int nz = (s0 != 0) + (s1 != 0) + (s2 != 0);
                if (nz < 2) continue;
                if (!eval_state(s0, s1, s2)) return false;
            }
        }
    }
    if (!any_nonempty) worst = -1.0;
    if (out_worst) *out_worst = worst;
    if (out_vk) *out_vk = val0;
    return true;
}

static bool gm26_custom_bank_ok(
    int gm_mode, double phi, double L0, double U0, double L1, double U1, double L2, double U2,
    int out_mons[3][3] = nullptr, double* out_worst = nullptr, double* out_vk = nullptr
) {
    if (L0 <= phi + 1e-12 || L1 <= phi + 1e-12 || L2 <= phi + 1e-12) return false;
    if (L0 + L1 + L2 > 1.0 + 1e-12 || U0 + U1 + U2 < 1.0 - 1e-12) return true;
    const double L[3] = {L0, L1, L2};
    const double U[3] = {U0, U1, U2};
    const double T = 1.0 - phi;
    const int relax = (gm_mode == 2) ? 1 : 0;
    auto fast_len_ok = [&](const int m[3][3]) -> bool {
        for (int j = 0; j < 3; ++j) {
            double lm = m[j][0] * L[0] + m[j][1] * L[1] + m[j][2] * L[2];
            if (!relax) {
                if ((lm < T && 2.0 * lm <= T + 1e-6) || lm > 2.2 * T) return false;
            } else {
                if (lm < 0.35 * T || lm > 2.2 * T) return false;
            }
        }
        return true;
    };
    const int NB = (int)G_CUSTOM_BANK.size();
    for (int bi = 0; bi < NB; ++bi) {
        const auto& a = G_CUSTOM_BANK[bi];
        int m[3][3] = {{a[0],a[1],a[2]},{a[3],a[4],a[5]},{a[6],a[7],a[8]}};
        double wv = 1e9, vk = 1e9;
        if (fast_len_ok(m)) {
            bool ok = (gm_mode == 0)
                ? certify_3mon_box(1, phi, L, U, m, -1e-6, &wv, &vk)
                : certify_3mon_box_gm26(phi, L, U, m, relax, 0, -1e-6, &wv, &vk);
            if (ok) {
                if (out_mons) for (int j = 0; j < 3; ++j) for (int i = 0; i < 3; ++i) out_mons[j][i] = m[j][i];
                if (out_worst) *out_worst = wv;
                if (out_vk) *out_vk = vk;
                return true;
            }
        }
        int sw[3][3];
        for (int j = 0; j < 3; ++j) { sw[j][0] = m[j][1]; sw[j][1] = m[j][0]; sw[j][2] = m[j][2]; }
        if (fast_len_ok(sw)) {
            bool ok = (gm_mode == 0)
                ? certify_3mon_box(1, phi, L, U, sw, -1e-6, &wv, &vk)
                : certify_3mon_box_gm26(phi, L, U, sw, relax, 0, -1e-6, &wv, &vk);
            if (ok) {
                if (out_mons) for (int j = 0; j < 3; ++j) for (int i = 0; i < 3; ++i) out_mons[j][i] = sw[j][i];
                if (out_worst) *out_worst = wv;
                if (out_vk) *out_vk = vk;
                return true;
            }
        }
    }
    return false;
}

// 4D Bland-rule simplex for MM-T4 prototype:
//   min d . lam  s.t.  sum_k C[k][i] lam_k <= 1 (i=0..3), sum_k lam_k = 1, lam_k >= 0.
static bool lp_min_d_4(int n, const double C[][4], const double d[], double* out_val) {
    const int m = 4;
    const int art = n + m;
    const int N = n + m + 1;
    // n <= 12 (4*3 rows), m=4, N=17 <= 28
    double tab[6][28];
    int basis[5];
    for (int i = 0; i < m; ++i) {
        for (int c = 0; c <= N; ++c) tab[i][c] = 0.0;
        for (int k = 0; k < n; ++k) tab[i][k] = C[k][i];
        tab[i][n + i] = 1.0; tab[i][N] = 1.0; basis[i] = n + i;
    }
    for (int c = 0; c <= N; ++c) tab[m][c] = 0.0;
    for (int k = 0; k < n; ++k) tab[m][k] = 1.0;
    tab[m][art] = 1.0; tab[m][N] = 1.0; basis[m] = art;

    auto simplex = [&](int ncols) -> bool {
        for (int it = 0; it < 96; ++it) {
            int enter = -1;
            for (int c = 0; c < ncols; ++c) {
                if (tab[5][c] < -1e-11) { enter = c; break; }
            }
            if (enter == -1) return true;
            int leave = -1;
            double best_rat = 1e300;
            for (int r = 0; r < 5; ++r) {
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
            for (int r = 0; r < 6; ++r) {
                if (r == leave) continue;
                double f = tab[r][enter];
                if (fabs(f) > 1e-15)
                    for (int c = 0; c <= N; ++c) tab[r][c] -= f * tab[leave][c];
            }
            basis[leave] = enter;
        }
        return false;
    };

    for (int c = 0; c <= N; ++c) tab[5][c] = 0.0;
    tab[5][art] = 1.0;
    for (int c = 0; c <= N; ++c) tab[5][c] -= tab[m][c];
    if (!simplex(N) || -tab[5][N] > 1e-9) return false;
    for (int r = 0; r < 5; ++r) {
        if (basis[r] == art) {
            int pivc = -1;
            for (int c = 0; c < n + m; ++c) if (fabs(tab[r][c]) > 1e-11) { pivc = c; break; }
            if (pivc == -1) return false;
            double piv = tab[r][pivc];
            for (int c = 0; c <= N; ++c) tab[r][c] /= piv;
            for (int rr = 0; rr < 5; ++rr) if (rr != r) {
                double f = tab[rr][pivc];
                for (int c = 0; c <= N; ++c) tab[rr][c] -= f * tab[r][c];
            }
            basis[r] = pivc;
        }
    }
    for (int c = 0; c <= N; ++c) tab[5][c] = 0.0;
    for (int k = 0; k < n; ++k) tab[5][k] = d[k];
    for (int r = 0; r < 5; ++r) {
        int bc = basis[r];
        if (fabs(tab[5][bc]) > 1e-14) {
            double f = tab[5][bc];
            for (int c = 0; c <= N; ++c) tab[5][c] -= f * tab[r][c];
        }
    }
    if (!simplex(n + m)) return false;
    double val = 0.0;
    for (int r = 0; r < 5; ++r) if (basis[r] < n) val += d[basis[r]] * tab[r][N];
    *out_val = val;
    return true;
}

// Factors 0, 1, 2 are prime; factor 3 is arbitrary (e.g., r4).
static bool certify_4mon_box_gm26(
    double phi, const double L[4], const int mons[4][4],
    double tau = -1e-6, double* out_worst = nullptr, double* out_vk = nullptr
) {
    const double T = 1.0 - phi;
    double Lmin[4];
    for (int j = 0; j < 4; ++j) {
        Lmin[j] = mons[j][0]*L[0] + mons[j][1]*L[1] + mons[j][2]*L[2] + mons[j][3]*L[3];
        if (Lmin[j] < 0.35 * T || Lmin[j] > 2.2 * T) return false;
    }
    double C0[4][4], d0[4];
    for (int j = 0; j < 4; ++j) {
        for (int i = 0; i < 4; ++i) C0[j][i] = (double)mons[j][i];
        d0[j] = (double)(mons[j][0] + mons[j][1] + mons[j][2] - 3);
    }
    double val0 = 1e9;
    if (!lp_min_d_4(4, C0, d0, &val0) || val0 > -1e-3) return false;

    double worst = -1e9;
    static const int P3[4] = {1, 3, 9, 27};
    for (int st = 1; st < 81; ++st) {
        int s[4] = { (st/P3[0])%3, (st/P3[1])%3, (st/P3[2])%3, (st/P3[3])%3 };
        bool empty = false;
        for (int j = 0; j < 4; ++j) {
            if (s[j] == 1 && Lmin[j] >= T + 1e-12) { empty = true; break; }
            if (s[j] == 2 && Lmin[j] >= T - phi + 1e-12) { empty = true; break; }
        }
        if (empty) continue;
        double C[12][4], d[12];
        int nc = 0;
        for (int j = 0; j < 4; ++j) {
            if (s[j] == 0) {
                for (int i = 0; i < 4; ++i) C[nc][i] = (double)mons[j][i];
                d[nc++] = 0.0;
            } else if (s[j] == 1) {
                for (int i = 0; i < 4; ++i) C[nc][i] = (double)mons[j][i];
                d[nc++] = min(phi, T - Lmin[j]);
                for (int i = 0; i < 4; ++i) C[nc][i] = 3.0 * (double)mons[j][i];
                d[nc++] = T - 2.0 * Lmin[j];
            } else {
                for (int i = 0; i < 4; ++i) C[nc][i] = (double)mons[j][i];
                d[nc++] = T - Lmin[j];
                for (int i = 0; i < 4; ++i) C[nc][i] = 3.0 * (double)mons[j][i];
                d[nc++] = T - 2.0 * Lmin[j];
                for (int i = 0; i < 4; ++i) C[nc][i] = 2.0 * (double)mons[j][i];
                d[nc++] = max(phi - 0.4 * Lmin[j], T - 1.6 * Lmin[j]);
            }
        }
        double val = 1e9;
        if (!lp_min_d_4(nc, C, d, &val) || val > tau) return false;
        if (val > worst) worst = val;
    }
    if (out_worst) *out_worst = worst;
    if (out_vk) *out_vk = val0;
    return true;
}

static void run_gm26_cov(double phi, double step, int gm_mode);
"""
    f11_cov_mine = r"""
static vector<pair<double, double>> make_t2_bands(int mode, double phi) {
    double a_high = 0.5 * (1.0 - phi);
    vector<pair<double, double>> t2b;
    t2b.push_back({a_high, 0.5 * (1.0 + phi)});
    double step_scan = 0.0005;
    double cur = 1.25 * phi, band_lo = phi, band_hi = 1.25 * phi;
    while (cur + step_scan <= a_high) {
        double Ls[2] = {cur, 1.0 - (cur + step_scan)}, Us[2] = {cur + step_scan, 1.0 - cur};
        if (certify_multilin_box(mode, phi, 2, Ls, Us, -1e-7)) {
            if (band_lo < 0.0) band_lo = cur;
            band_hi = cur + step_scan;
        } else if (band_lo > 0.0) {
            t2b.push_back({band_lo, band_hi});
            t2b.push_back({1.0 - band_hi, 1.0 - band_lo});
            band_lo = -1.0;
        }
        cur += step_scan;
    }
    if (band_lo > 0.0) {
        t2b.push_back({band_lo, band_hi});
        t2b.push_back({1.0 - band_hi, 1.0 - band_lo});
    }
    return t2b;
}

static void run_gm26_cov(double phi, double step, int gm_mode) {
    // Ordered interior hard points (L0 >= L1 >= L2 > phi, L0+L1+L2 = 1, none in T2)
    T3Grid tg; tg.build(1, false, false, phi, step, make_t2_bands(1, phi));
    int total = 0, covered = 0;
    for (double L0 = phi + step; L0 < 1.0 - 2.0 * phi; L0 += step) {
        for (double L1 = phi + 0.5 * step; L1 <= L0 + 1e-12; L1 += step) {
            double L2 = 1.0 - L0 - L1;
            if (L2 <= phi + 1e-12 || L2 > L1 + 1e-12) continue;
            if (tg.in_t2(L0, L0) || tg.in_t2(L1, L1) || tg.in_t2(L2, L2)) continue;
            total++;
            if (gm26_custom_bank_ok(gm_mode, phi, L0, L0, L1, L1, L2, L2)) covered++;
        }
    }
    printf("{\"phi\":%.10f,\"gm_mode\":%d,\"step\":%.5f,\"total\":%d,\"covered\":%d,\"pct\":%.4f}\n",
           phi, gm_mode, step, total, covered, total > 0 ? 100.0 * covered / total : 0.0);
}

static void run_gm26_mine(int gm_mode, double step, int max_new, const string& out_path) {
    const int relax = (gm_mode == 2) ? 1 : 0;
    const vector<double> phis = {1.0/26.0, 1.0/27.0, 1.0/28.0, 1.0/29.0};
    struct HardPt { int pi; double phi; double L[3]; };
    vector<HardPt> uncov;
    for (int pi = 0; pi < (int)phis.size(); ++pi) {
        double phi = phis[pi];
        T3Grid tg; tg.build(1, false, false, phi, step, make_t2_bands(1, phi));
        for (double L0 = phi + step; L0 < 1.0 - 2.0 * phi; L0 += step) {
            for (double L1 = phi + 0.5 * step; L1 <= L0 + 1e-12; L1 += step) {
                double L2 = 1.0 - L0 - L1;
                if (L2 <= phi + 1e-12 || L2 > L1 + 1e-12) continue;
                if (tg.in_t2(L0, L0) || tg.in_t2(L1, L1) || tg.in_t2(L2, L2)) continue;
                if (!gm26_custom_bank_ok(gm_mode, phi, L0, L0, L1, L1, L2, L2)) {
                    uncov.push_back({pi, phi, {L0, L1, L2}});
                }
            }
        }
    }
    fprintf(stderr, "  [mine gm_mode=%d] uncovered hard points across {1/26..1/29}: %zu\n", gm_mode, uncov.size());

    // Build candidate monomial atoms matching Paper 9 winning families + high-degree GM26 combos
    vector<array<int, 3>> pure0, pure1, pure2, mix01, mix02, mix12;
    for (int k = 1; k <= 7; ++k) pure0.push_back({k, 0, 0});
    for (int k = 1; k <= 14; ++k) pure1.push_back({0, k, 0});
    for (int k = 1; k <= 14; ++k) pure2.push_back({0, 0, k});
    for (int a = 1; a <= 4; ++a) for (int b = 1; b <= 5; ++b) if (a + b <= 6) mix01.push_back({a, b, 0});
    for (int a = 1; a <= 3; ++a) for (int b = 1; b <= 5; ++b) if (a + b <= 6) mix02.push_back({a, 0, b});
    for (int a = 1; a <= 5; ++a) for (int b = 1; b <= 7; ++b) if (a + b <= 9) mix12.push_back({0, a, b});

    vector<array<int, 9>> cands;
    auto push_tri = [&](const array<int, 3>& a, const array<int, 3>& b, const array<int, 3>& c) {
        if ((a[0] + b[0] + c[0] == 0) || (a[1] + b[1] + c[1] == 0) || (a[2] + b[2] + c[2] == 0)) return;
        if ((a[0] + a[1] >= 2) && (b[0] + b[1] >= 2) && (c[0] + c[1] >= 2)) return;
        if (a == b || b == c || a == c) return;
        // Canonical sort of the 3 monomials so we deduplicate permutations
        array<array<int, 3>, 3> s = {a, b, c};
        sort(s.begin(), s.end());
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
    // Exact winning Paper 9 + GM-2026 triple templates
    cross3(pure2, mix12, pure0, 18);   // [0,0,5],[0,2,1],[2,0,0] family
    cross3(pure2, mix02, mix01, 16);   // [0,0,5],[1,0,1],[1,2,0] family
    cross3(pure1, mix02, pure0, 16);   // [0,3,0],[1,0,2],[2,0,0] family
    cross3(pure1, mix02, mix01, 16);   // [0,4,0],[1,0,2],[1,1,0] family
    cross3(mix12, mix02, pure0, 16);   // [0,2,1],[1,0,1],[5,0,0] family
    cross3(mix12, mix02, mix01, 16);   // [0,3,6],[1,0,2],[1,1,0] family
    cross3(pure2, pure1, mix02, 18);   // [0,0,1],[0,10,0],[1,0,1] family
    cross3(pure2, pure1, mix01, 18);
    cross3(pure2, pure1, pure0, 18);
    cross3(pure2, mix12, mix01, 18);
    cross3(mix02, pure1, mix12, 18);
    cross3(pure1, mix12, pure0, 18);
    sort(cands.begin(), cands.end());
    cands.erase(unique(cands.begin(), cands.end()), cands.end());
    fprintf(stderr, "  [mine] candidate pool size: %zu\n", cands.size());

    // Sample uncovered points densely enough to find real GM26 gainers fast
    vector<uint8_t> covered(uncov.size(), 0);
    struct HitCand { array<int, 9> t; vector<int> hits; };
    vector<HitCand> active;
    active.reserve(2000);
    const size_t n_unc = uncov.size();
    const size_t stride = max((size_t)1, n_unc / 600);
    for (size_t ci = 0; ci < cands.size(); ++ci) {
        const auto& a = cands[ci];
        int m[3][3] = {{a[0],a[1],a[2]},{a[3],a[4],a[5]},{a[6],a[7],a[8]}};
        bool useful = false;
        for (size_t ui = 0; ui < n_unc; ui += stride) {
            const auto& pt = uncov[ui];
            if (certify_3mon_box_gm26(pt.phi, pt.L, pt.L, m, relax, 0, -1e-6)) {
                useful = true; break;
            }
        }
        if (!useful) continue;
        vector<int> hits;
        for (size_t ui = 0; ui < n_unc; ++ui) {
            const auto& pt = uncov[ui];
            if (certify_3mon_box_gm26(pt.phi, pt.L, pt.L, m, relax, 0, -1e-6)) {
                hits.push_back((int)ui);
            }
        }
        if (!hits.empty()) active.push_back({a, std::move(hits)});
        if (active.size() >= 1500) break;
    }
    fprintf(stderr, "  [mine] active useful triples: %zu\n", active.size());

    // Greedy set cover
    vector<pair<int, array<int, 9>>> picked;
    vector<uint8_t> used(active.size(), 0);
    int total_new_cov = 0;
    for (int step_k = 0; step_k < max_new; ++step_k) {
        int best_i = -1, best_gain = 0;
        for (size_t i = 0; i < active.size(); ++i) {
            if (used[i]) continue;
            int gain = 0;
            for (int ui : active[i].hits) if (!covered[ui]) gain++;
            if (gain > best_gain) { best_gain = gain; best_i = (int)i; }
        }
        if (best_i == -1 || best_gain == 0) break;
        used[best_i] = 1;
        for (int ui : active[best_i].hits) if (!covered[ui]) { covered[ui] = 1; total_new_cov++; }
        picked.push_back({(int)active[best_i].hits.size(), active[best_i].t});
    }
    FILE* fp = fopen(out_path.c_str(), "w");
    fprintf(fp, "[\n");
    for (size_t i = 0; i < picked.size(); ++i) {
        const auto& t = picked[i].second;
        fprintf(fp, "  {\"hits\": %d, \"mons\": [[%d,%d,%d],[%d,%d,%d],[%d,%d,%d]]}%s\n",
                picked[i].first, t[0],t[1],t[2], t[3],t[4],t[5], t[6],t[7],t[8],
                (i + 1 < picked.size()) ? "," : "");
    }
    fprintf(fp, "]\n");
    fclose(fp);
    printf("{\"gm_mode\":%d,\"uncovered_before\":%zu,\"active_triples\":%zu,\"picked\":%zu,\"newly_covered\":%d,\"uncovered_after\":%zu}\n",
           gm_mode, n_unc, active.size(), picked.size(), total_new_cov, n_unc - total_new_cov);
}
"""
    assert "static bool mixed_monomial_t3_box_ok(" in src
    src = src.replace("static bool mixed_monomial_t3_box_ok(", f11_core + "\nstatic bool mixed_monomial_t3_box_ok(", 1)
    assert "static void run_cert(" in src
    src = src.replace("static void run_cert(", f11_cov_mine + "\nstatic void run_cert(", 1)

    # Hook mixed_monomial_t3_box_ok to use G_CUSTOM_BANK + G_GM_MODE when active
    old_mm_entry = """static bool mixed_monomial_t3_box_ok(
    int mode, double phi, double L0, double U0, double L1, double U1, double L2, double U2,
    int out_mons[3][3] = nullptr, double* out_worst = nullptr, double* out_vk = nullptr
) {"""
    new_mm_entry = """static bool mixed_monomial_t3_box_ok(
    int mode, double phi, double L0, double U0, double L1, double U1, double L2, double U2,
    int out_mons[3][3] = nullptr, double* out_worst = nullptr, double* out_vk = nullptr
) {
    if (G_USE_CUSTOM_BANK && mode == 1) {
        return gm26_custom_bank_ok(G_GM_MODE, phi, L0, U0, L1, U1, L2, U2, out_mons, out_worst, out_vk);
    }"""
    assert old_mm_entry in src, "mixed_monomial_t3_box_ok entry anchor missing"
    src = src.replace(old_mm_entry, new_mm_entry, 1)

    # Hook Depth-4 forbidden box logging into calc_d4 failure (captures failing 4-factor (a1,a2,a3,r3) boxes!)
    old_d4_fail_chk = """                if (!g4) continue;"""  # fallback check
    # Log the Depth-2 forbidden box AND sample its uncertified Depth-4 sub-boxes
    old_forb_line = "else if (fully_in && can_t1_2 && !d4_ok) { forb_loss += loss2; boxes_d4_forb++; }"
    new_forb_line = """else if (fully_in && can_t1_2 && !d4_ok) {
            forb_loss += loss2; boxes_d4_forb++;
            if (!G_FORB_DUMP.empty() && G_FORB_DUMP_COUNT < G_FORB_DUMP_CAP) {
                FILE* ffp = fopen(G_FORB_DUMP.c_str(), "a");
                if (ffp) {
                    fprintf(ffp, "2 %.17g %.17g %.17g %.17g %.17g\\n", a1, b1, a2, b2, loss2);
                    fclose(ffp);
                    G_FORB_DUMP_COUNT++;
                }
            }
        }"""
    assert old_forb_line in src, "forb_loss line anchor missing"
    src = src.replace(old_forb_line, new_forb_line, 1)

    # Add subcommands before `if (cmd == "cert") {`
    old_cmd_cert = '    if (cmd == "cert") {'
    new_cmds = r"""    if (cmd == "gm26_sanity") {
        if (argc < 11) return 2;
        double phi = stod(argv[2]);
        double Ls[3] = {stod(argv[3]), stod(argv[4]), stod(argv[5])};
        int m[3][3] = {
            {stoi(argv[6]), stoi(argv[7]), stoi(argv[8])},
            {stoi(argv[9]), stoi(argv[10]), stoi(argv[11])},
            {stoi(argv[12]), stoi(argv[13]), stoi(argv[14])}
        };
        double w2 = 1e9, vk2 = 1e9, w3 = 1e9, vk3 = 1e9;
        int ok2 = certify_3mon_box_gm26(phi, Ls, Ls, m, 0, 1, -1e-6, &w2, &vk2) ? 1 : 0;
        int ok3 = certify_3mon_box_gm26(phi, Ls, Ls, m, 0, 0, -1e-6, &w3, &vk3) ? 1 : 0;
        printf("%d %d %.10f %.10f\n", ok2, ok3, w2, vk3);
        return (ok2 == 1 && ok3 == 0) ? 0 : 2;
    }
    if (cmd == "gm26_cov") {
        int pn = stoi(argv[2]), pd = stoi(argv[3]);
        double step = stod(argv[4]);
        int gm_mode = stoi(argv[5]);
        string bank_file = argv[6];
        load_custom_bank_file(bank_file);
        run_gm26_cov((double)pn / (double)pd, step, gm_mode);
        return 0;
    }
    if (cmd == "gm26_mine") {
        int gm_mode = stoi(argv[2]);
        double step = stod(argv[3]);
        int max_new = stoi(argv[4]);
        string base_bank = argv[5];
        string out_json = argv[6];
        load_custom_bank_file(base_bank);
        run_gm26_mine(gm_mode, step, max_new, out_json);
        return 0;
    }
    if (cmd == "gm26_forb_eval") {
        int pn = stoi(argv[2]), pd = stoi(argv[3]);
        string forb_file = argv[4];
        double phi = (double)pn / (double)pd;
        // Read failing Depth-2 boxes (a1, b1, a2, b2, loss2), construct sample 4-factor (a1,a2,a3,r3) sub-boxes
        // failing MM-T3-GM26, and test whether MM-T4-GM26 certifies them!
        FILE* fp = fopen(forb_file.c_str(), "r");
        if (!fp) return 3;
        struct FB { double a1, b1, a2, b2, loss; };
        vector<FB> fbs;
        int knd; double a1, b1, a2, b2, ls;
        while (fscanf(fp, "%d %lf %lf %lf %lf %lf", &knd, &a1, &b1, &a2, &b2, &ls) == 6) {
            fbs.push_back({a1, b1, a2, b2, ls});
        }
        fclose(fp);
        // Smart MM-T4 monomial bank: factors 0,1,2 prime, factor 3 arbitrary
        static const int T4_BANK[][4][4] = {
            {{2,0,0,0},{0,3,0,0},{0,0,4,0},{0,0,0,2}},
            {{1,1,0,0},{0,2,0,0},{0,0,4,0},{0,0,0,2}},
            {{2,0,0,0},{0,2,0,0},{0,0,3,0},{0,0,0,3}},
            {{1,0,1,0},{0,3,0,0},{0,0,2,0},{0,0,0,3}},
            {{1,0,0,0},{0,3,0,0},{0,0,3,0},{0,0,0,2}},
            {{2,0,0,0},{0,1,1,0},{0,0,4,0},{0,0,0,2}},
            {{1,1,0,0},{0,1,2,0},{0,0,0,3},{2,0,0,0}},
            {{2,0,0,0},{0,3,0,0},{0,0,5,0},{0,0,0,2}},
            {{2,0,0,0},{0,4,0,0},{0,0,4,0},{0,0,0,2}},
            {{1,0,0,0},{0,2,0,0},{0,0,4,0},{0,0,0,2}},
            {{1,1,0,0},{0,3,0,0},{0,0,3,0},{0,0,0,2}},
            {{2,0,0,0},{0,2,0,0},{0,0,5,0},{0,0,0,2}},
            {{2,0,0,0},{0,2,1,0},{0,0,0,3},{0,3,0,0}},
            {{1,0,0,0},{0,2,1,0},{0,0,3,0},{0,0,0,2}},
            {{1,0,0,1},{0,3,0,0},{0,0,3,0},{0,0,0,2}},
            {{2,0,0,0},{0,0,3,0},{0,2,0,0},{0,1,0,2}},
            {{1,0,0,0},{0,1,0,0},{0,0,4,0},{0,0,0,2}},
            {{1,1,0,0},{0,0,3,0},{0,3,0,0},{0,0,0,2}},
            {{2,0,0,0},{0,3,0,0},{0,0,3,0},{0,1,0,2}},
            {{2,0,0,0},{0,3,0,0},{0,0,3,0},{0,0,1,2}},
            {{1,0,0,0},{0,2,0,0},{0,0,3,0},{0,0,0,3}},
            {{1,0,1,0},{0,2,0,0},{0,0,3,0},{0,0,0,2}},
            {{2,0,0,0},{0,2,0,0},{0,1,3,0},{0,0,0,2}},
            {{2,0,0,0},{0,2,0,1},{0,0,3,0},{0,0,0,2}},
            {{1,1,0,0},{0,2,0,0},{0,0,2,0},{0,0,0,3}},
            {{1,0,0,0},{0,3,0,0},{0,0,4,0},{0,0,0,2}},
        };
        const int NT4 = (int)(sizeof(T4_BANK) / sizeof(T4_BANK[0]));
        double tot_loss = 0.0, mm4_loss = 0.0;
        int n_d3_tested = 0, n_d3_mm4_hit = 0, n_fb_sampled = 0;
        // Sort by loss descending and sample top 120 failing Depth-2 boxes
        sort(fbs.begin(), fbs.end(), [](const FB& x, const FB& y){ return x.loss > y.loss; });
        int lim = min((int)fbs.size(), 120);
        for (int bi = 0; bi < lim; ++bi) {
            const auto& b = fbs[bi];
            n_fb_sampled++;
            double p1 = 0.5 * (b.a1 + b.b1), p2 = 0.5 * (b.a2 + b.b2);
            double lo3 = phi + 0.002, hi3 = min(p2, 0.5 * (1.0 - p1 - p2) - 0.002);
            if (hi3 <= lo3) continue;
            int nsub = 8;
            double d3 = (hi3 - lo3) / nsub;
            int sub_tot = 0, sub_hit = 0;
            for (int k = 0; k < nsub; ++k) {
                double p3 = lo3 + (k + 0.5) * d3;
                double r3 = 1.0 - p1 - p2 - p3;
                if (r3 < p3 || r3 <= phi) continue;
                sub_tot++;
                n_d3_tested++;
                double L4[4] = {p1, p2, p3, r3};
                bool hit = false;
                for (int ti = 0; ti < NT4 && !hit; ++ti) {
                    if (certify_4mon_box_gm26(phi, L4, T4_BANK[ti], -1e-6)) {
                        hit = true;
                    }
                }
                if (hit) { sub_hit++; n_d3_mm4_hit++; }
            }
            tot_loss += b.loss;
            if (sub_tot > 0) mm4_loss += b.loss * ((double)sub_hit / (double)sub_tot);
        }
        printf("{\"phi\":%.10f,\"forb_d2_total\":%zu,\"forb_d2_sampled\":%d,\"d3_pts_tested\":%d,\"d3_pts_mm4_hit\":%d,\"d3_hit_pct\":%.2f,\"sampled_loss\":%.6f,\"estimated_mm4_loss_gain\":%.6f}\n",
               phi, fbs.size(), n_fb_sampled, n_d3_tested, n_d3_mm4_hit,
               n_d3_tested > 0 ? 100.0 * n_d3_mm4_hit / n_d3_tested : 0.0,
               tot_loss, mm4_loss);
        return 0;
    }
    if (cmd == "gm26_cert") {
        // gm26_cert <gm_mode> <bank_file> <pn> <pd> <ds> <ngrid> <max_ref> <dump_path> <forb_dump_path>
        G_GM_MODE = stoi(argv[2]);
        G_PREFILT_RELAX = (G_GM_MODE == 2) ? 1 : 0;
        string bank_file = argv[3];
        load_custom_bank_file(bank_file);
        int pn = stoi(argv[4]), pd = stoi(argv[5]);
        double ds = stod(argv[6]);
        int ngrid = stoi(argv[7]);
        int max_ref = stoi(argv[8]);
        string dump_path = argv[9];
        G_FORB_DUMP = (argc >= 11 && string(argv[10]) != "-") ? string(argv[10]) : "";
        G_FORB_DUMP_COUNT = 0;
        if (!G_FORB_DUMP.empty()) { FILE* fp = fopen(G_FORB_DUMP.c_str(), "w"); if (fp) fclose(fp); }
        double phi = (double)pn / (double)pd;
        run_cert(omg, 1, 1, 1, 1, 1, 1, phi, ds, ngrid, max_ref, dump_path);
        return 0;
    }
    if (cmd == "cert") {"""
    assert old_cmd_cert in src, "cmd == cert anchor missing"
    src = src.replace(old_cmd_cert, new_cmds, 1)
    return src


# =============================================================================
# 3. Exact Python Fraction Re-Audit for Frontier 11 Dump (MM-T3-GM26 + all)
# =============================================================================

def reaudit_f11_dump(dump_path: Path, phi: Fraction) -> dict:
    """Exact Python fractions.Fraction re-audit outward-expanded at 10^10:
       kind 35 -> 3-state MM-T3-GM26 dual + primal vertex-enumeration exact match;
       all other kinds (HWW-2/3/4/5, T3-pure/paired, T4-pure/paired, T5-pure) -> mode=1 unconditional."""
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
    mm_details = []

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
        elif kind == 35:
            Ls = [fl(float(parts[1])), fl(float(parts[3])), fl(float(parts[5]))]
            Us = [ce(float(parts[2])), ce(float(parts[4])), ce(float(parts[6]))]
            mons = [
                (int(parts[7]), int(parts[8]), int(parts[9])),
                (int(parts[10]), int(parts[11]), int(parts[12])),
                (int(parts[13]), int(parts[14]), int(parts[15])),
            ]
            ok, v0, wv, wst = verify_mm_t3_gm26_exact_frac(phi, Ls, Us, mons, drop_state1=False, check_assert=True)
            assert ok and wv < 0 and v0 < 0
            counts[35] += 1
            if worst_mm is None or wv > worst_mm["slack_frac"]:
                worst_mm = {
                    "Ls": Ls, "Us": Us, "mons": mons,
                    "slack_frac": wv, "vk_frac": v0, "worst_state": wst,
                }
            if worst_vk is None or v0 > worst_vk:
                worst_vk = v0
            mm_details.append({"slack_float": float(wv), "vk_float": float(v0), "worst_state": list(wst) if wst else None})
        elif kind in (30, 31):
            L1, U1 = fl(float(parts[1])), ce(float(parts[2]))
            L2, U2 = fl(float(parts[3])), ce(float(parts[4]))
            L3, U3 = fl(float(parts[5])), ce(float(parts[6]))
            if kind == 30:
                assert v8.certify_multilin_frac(1, phi, [L1, L2, L3], [U1, U2, U3], Fraction(0))
                if len(lp_checks) < 3:
                    lv = v8.box_3d_pure_ub_frac(1, phi, L1, U1, L2, U2, L3, U3)
                    assert lv < 0
                    lp_checks.append(float(lv))
            else:
                assert v8.certify_t3_paired_frac(1, phi, [L1, L2, L3], [U1, U2, U3], Fraction(0))
            counts[kind] += 1
        elif kind in (40, 41):
            Ls = [fl(float(parts[1 + 2 * i])) for i in range(4)]
            Us = [ce(float(parts[2 + 2 * i])) for i in range(4)]
            ok = (v8.certify_multilin_frac(1, phi, Ls, Us, Fraction(0))
                  if kind == 40 else v8.certify_t4_paired_frac(1, phi, Ls, Us, Fraction(0)))
            assert ok
            counts[kind] += 1
        elif kind == 50:
            Ls = [fl(float(parts[1 + 2 * i])) for i in range(5)]
            Us = [ce(float(parts[2 + 2 * i])) for i in range(5)]
            assert v8.certify_multilin_frac(1, phi, Ls, Us, Fraction(0))
            counts[kind] += 1

    mm_ser = None
    if worst_mm is not None:
        # Check exact primal == dual across ALL 26 non-(0,0,0) states on the tightest box!
        primal_nonempty = []
        primal_worst_st = None
        for st in itertools.product((0, 1, 2), repeat=3):
            if st == (0, 0, 0):
                continue
            pv, _ = primal_max_mm_gm26_state_frac(phi, worst_mm["Ls"], worst_mm["mons"], st)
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
        "total_boxes_audited": sum(counts.values()),
        "counts": {
            "HWW_2": counts[20], "HWW_3": counts[21], "HWW_4": counts[22], "HWW_5": counts[23],
            "T3_pure": counts[30], "T3_paired": counts[31], "MM_T3_GM26": counts[35],
            "T4_pure": counts[40], "T4_paired": counts[41], "T5_pure": counts[50],
        },
        "t3_pure_direct_3d_lp_checks": lp_checks,
        "tightest_mm_t3_gm26_exact_audit": mm_ser,
        "all_passed": True,
    }


def write_bank_txt(bank: list[list[list[int]]], path: Path):
    lines = [" ".join(str(x) for row in t for x in row) for t in bank]
    path.write_text("\n".join(lines) + "\n")


def main():
    t0 = time.time()
    print("=== FRONTIER 11: UNCONDITIONAL GM-2026 3-STATE MM-T3 EXPLORATION ===", flush=True)

    # Load Paper 9 303-triple bank read-only
    bank_303, bank_303_stats = vf10u.load_expanded_bank()
    print(f"  Loaded Paper 9 baseline bank: {bank_303_stats}", flush=True)

    # Find and verify exact State-1 soundness trap witness in Python Fraction
    trap = find_state1_trap_witness()
    print(
        f"  [PASS] Exact Python Fraction State-1 trap witness found: phi={trap['phi']} "
        f"Ls={trap['Ls_float']} mons={trap['mons']} | naive_2state={trap['naive_2state_worst_float']:+.5f} "
        f"vs full_3state={trap['full_3state_worst_float']:+.5f} at state={trap['failing_state1']} "
        f"(primal={trap['primal_val_frac']})",
        flush=True,
    )

    out_p = TABLES / "frontier11_explore.json"
    summary = {
        "baseline_bank_stats": bank_303_stats,
        "gm26_state1_trap_witness": trap,
        "phase1_coverage_before_mining": {},
        "phase1_mining": {},
        "phase1_coverage_after_mining": {},
        "phase2_std_grid": {"ds": 0.0025, "ngrid": 80, "max_ref": 3},
        "phase2_unconditional_std_sweep": [],
        "phase2_baseline_1_26": None,
        "phase3_mm_t4_diagnostic": None,
        "phase4_exact_fraction_audits": {},
        "total_boxes_audited": 0,
    }

    def save_ckpt():
        summary["total_runtime_s"] = round(time.time() - t0, 2)
        out_p.write_text(json.dumps(summary, indent=2) + "\n")

    with tempfile.TemporaryDirectory() as td:
        td_p = Path(td)
        cpp_p = td_p / "f11.cpp"
        bin_p = td_p / "f11"
        bank_303_txt = td_p / "bank303.txt"
        write_bank_txt(bank_303, bank_303_txt)

        cpp_p.write_text(build_f11_cpp_source(bank_303))
        subprocess.run(["g++", "-O3", "-std=c++17", "-o", str(bin_p), str(cpp_p)], check=True)
        print("  Compiled f11 C++17 kernel cleanly.", flush=True)

        # Phase 0: omega_check, baseline sanity_check, and C++ gm26_state1_trap_rejected
        checks = vf10.run_omega_and_sanity(bin_p)
        trap_phi = Fraction(trap["phi"])
        trap_Ls = [str(float(Fraction(x))) for x in trap["Ls"]]
        trap_ms = [str(x) for row in trap["mons"] for x in row]
        sc_gm = subprocess.check_output(
            [str(bin_p), "gm26_sanity", str(float(trap_phi))] + trap_Ls + trap_ms, text=True
        ).strip()
        ok2, ok3, w2_cpp, vk3_cpp = sc_gm.split()
        assert int(ok2) == 1 and int(ok3) == 0, f"C++ gm26_sanity FAILED: {sc_gm}"
        checks["sanity_checks"]["gm26_state1_trap_rejected"] = True
        summary["checks"] = checks
        print(f"  [PASS] All sanity checks incl. gm26_state1_trap_rejected: {sc_gm}", flush=True)

        # ------------------------------------------------------------------
        # PHASE 1: Coverage Benchmark + Greedy Set-Cover Triple Miner
        # ------------------------------------------------------------------
        cov_phis = [(1, 25), (1, 26), (1, 27), (1, 28), (1, 29), (1, 30)]
        print("\n--- PHASE 1A: Interior simplex coverage (303-triple bank, step=0.004) ---", flush=True)
        def run_cov(gm_mode, pn, pd, bank_file):
            out = subprocess.check_output(
                [str(bin_p), "gm26_cov", str(pn), str(pd), "0.004", str(gm_mode), str(bank_file)],
                text=True,
            ).strip()
            j = json.loads(out)
            j["phi_str"] = f"{pn}/{pd}"
            return j

        cov_before = {"gm0_baseline": [], "gm1_2LgtT": [], "gm2_Lge035T": []}
        with concurrent.futures.ThreadPoolExecutor(max_workers=8) as ex:
            futs = {}
            for gm_m, key in [(0, "gm0_baseline"), (1, "gm1_2LgtT"), (2, "gm2_Lge035T")]:
                for pn, pd in cov_phis:
                    futs[ex.submit(run_cov, gm_m, pn, pd, bank_303_txt)] = key
            for fut, key in futs.items():
                cov_before[key].append(fut.result())
        for key in cov_before:
            cov_before[key].sort(key=lambda r: -r["phi"])
            line = " | ".join(f"{r['phi_str']}:{r['pct']:.1f}%" for r in cov_before[key])
            print(f"  {key:14s}: {line}", flush=True)
        summary["phase1_coverage_before_mining"] = cov_before
        save_ckpt()

        # Mine new triples for gm_mode=2 (Lmin >= 0.35*T) and gm_mode=1 (2*Lmin > T)
        print("\n--- PHASE 1B: Greedy set-cover triple miner (degree <= 14) ---", flush=True)
        mined_1_p = td_p / "mined_gm1.json"
        mined_2_p = td_p / "mined_gm2.json"
        m1_out = subprocess.check_output(
            [str(bin_p), "gm26_mine", "1", "0.005", "200", str(bank_303_txt), str(mined_1_p)], text=True
        ).strip()
        m1 = json.loads(m1_out)
        print(f"  GM-26 (gm_mode=1, 2*Lmin>T):    {m1}", flush=True)
        m2_out = subprocess.check_output(
            [str(bin_p), "gm26_mine", "2", "0.005", "200", str(bank_303_txt), str(mined_2_p)], text=True
        ).strip()
        m2 = json.loads(m2_out)
        print(f"  GM-26 (gm_mode=2, Lmin>=0.35T): {m2}", flush=True)

        # Merge unique mined triples (gm2 + gm1) with original 303 bank
        seen = set()
        merged_bank = []
        mined_save = []
        def add_t(t, hits=0, save_mined=False):
            key = tuple(tuple(r) for r in t)
            if key not in seen:
                seen.add(key)
                merged_bank.append(t)
                if save_mined:
                    mined_save.append({"hits": hits, "mons": t})
        # High-hit mined first, then existing 303
        raw_m2 = json.loads(mined_2_p.read_text())
        raw_m1 = json.loads(mined_1_p.read_text())
        for rec in sorted(raw_m2, key=lambda x: -x["hits"]):
            add_t(rec["mons"], rec["hits"], save_mined=True)
        for rec in sorted(raw_m1, key=lambda x: -x["hits"]):
            add_t(rec["mons"], rec["hits"], save_mined=True)
        existing_keys = set(tuple(tuple(r) for r in t) for t in bank_303)
        mined_save = [r for r in mined_save if tuple(tuple(x) for x in r["mons"]) not in existing_keys]
        for t in bank_303:
            add_t(t)
        # Re-order: keep 303 order first? Actually putting high-hit mined gm26 first speeds early exit!
        mined_bank_path = TABLES / "mined_gm26_bank.json"
        mined_bank_path.write_text(json.dumps(mined_save, indent=2) + "\n")
        bank_exp_txt = td_p / "bank_exp.txt"
        write_bank_txt(merged_bank, bank_exp_txt)
        summary["phase1_mining"] = {
            "gm1_stats": m1,
            "gm2_stats": m2,
            "new_unique_mined": len(mined_save),
            "merged_bank_size": len(merged_bank),
            "saved_path": str(mined_bank_path),
        }
        print(f"  Merged bank size: {len(merged_bank)} ({len(mined_save)} newly mined) -> {mined_bank_path}", flush=True)

        # Post-mining coverage comparison
        cov_after = {"gm1_2LgtT_exp": [], "gm2_Lge035T_exp": []}
        with concurrent.futures.ThreadPoolExecutor(max_workers=8) as ex:
            futs = {}
            for gm_m, key in [(1, "gm1_2LgtT_exp"), (2, "gm2_Lge035T_exp")]:
                for pn, pd in cov_phis:
                    futs[ex.submit(run_cov, gm_m, pn, pd, bank_exp_txt)] = key
            for fut, key in futs.items():
                cov_after[key].append(fut.result())
        for key in cov_after:
            cov_after[key].sort(key=lambda r: -r["phi"])
            line = " | ".join(f"{r['phi_str']}:{r['pct']:.1f}%" for r in cov_after[key])
            print(f"  {key:14s}: {line}", flush=True)
        summary["phase1_coverage_after_mining"] = cov_after
        save_ckpt()

        # Choose better pre-filter mode (gm2 if strictly better coverage at 1/27..1/29, else gm1)
        sum1 = sum(r["pct"] for r in cov_after["gm1_2LgtT_exp"])
        sum2 = sum(r["pct"] for r in cov_after["gm2_Lge035T_exp"])
        best_gm_mode = 2 if sum2 > sum1 + 0.01 else 1
        summary["selected_gm_mode"] = best_gm_mode
        print(f"  Selected gm_mode={best_gm_mode} (cov sum gm1={sum1:.2f} vs gm2={sum2:.2f})", flush=True)

        # ------------------------------------------------------------------
        # PHASE 2: Fast [std] Unconditional Track 1 Sweep (ds=0.003, ngrid=64, max_ref=3)
        # ------------------------------------------------------------------
        print("\n--- PHASE 2: [std] Unconditional Track 1 Sweep (MM-T3-GM26, ds=0.0025, ngrid=80, max_ref=3) ---", flush=True)
        def run_cert_cfg(label, gm_mode, bank_file, pn, pd, ds, ngrid, max_ref, dump_name=None, forb_name=None):
            dp = td_p / dump_name if dump_name else None
            fp = td_p / forb_name if forb_name else None
            cmd = [
                str(bin_p), "gm26_cert", str(gm_mode), str(bank_file),
                str(pn), str(pd), str(ds), str(ngrid), str(max_ref),
                str(dp) if dp else "-", str(fp) if fp else "-",
            ]
            tc = time.time()
            out = subprocess.check_output(cmd, text=True).strip()
            j = json.loads(out)
            j["label"] = label
            j["gm_mode"] = gm_mode
            j["phi"] = f"{pn}/{pd}"
            j["phi_float"] = pn / pd
            j["grid"] = {"ds": ds, "ngrid": ngrid, "max_ref": max_ref}
            j["runtime_s"] = round(time.time() - tc, 2)
            j["H_exp_21_40"] = vf10.goldbach_exp(Fraction(21, 40), Fraction(pn, pd))
            j["H_exp_13_25"] = vf10.goldbach_exp(Fraction(13, 25), Fraction(pn, pd))
            print(
                f"  {label:28s} ({j['runtime_s']:5.1f}s) | d2={j['c_det_d2']:+.4f} d4={j['c_det_d4']:+.4f} "
                f"4p={j['c_det_4p']:+.4f} | forb={j['d4_forbidden_loss']:.4f} hard_t3={j['hard_t3_area_pct']:5.2f}% "
                f"mm={j['n_mm_cert']} | H(21/40)={j['H_exp_21_40']['frac']} ({j['H_exp_21_40']['float']:.6f})",
                flush=True,
            )
            return j, dp, fp

        sweep_pts = [(2, 51), (1, 26), (2, 53), (1, 27), (2, 55), (1, 28), (2, 57), (1, 29)]
        jobs = [
            (f"GM26[{best_gm_mode}] std @ {pn}/{pd}", best_gm_mode, bank_exp_txt, pn, pd, 0.0025, 80, 3, f"d_{pn}_{pd}.txt", f"f_{pn}_{pd}.txt")
            for pn, pd in sweep_pts
        ]
        # Add apples-to-apples Paper 9 baseline at 2/51 and 1/26
        jobs.append(("P9 base std @ 2/51", 0, bank_303_txt, 2, 51, 0.0025, 80, 3, None, None))
        jobs.append(("P9 base std @ 1/26", 0, bank_303_txt, 1, 26, 0.0025, 80, 3, None, None))

        res_p2 = {}
        with concurrent.futures.ThreadPoolExecutor(max_workers=10) as ex:
            fmap = {ex.submit(run_cert_cfg, *args): i for i, args in enumerate(jobs)}
            for fut in concurrent.futures.as_completed(fmap):
                i = fmap[fut]
                res_p2[i] = fut.result()

        sweep_rows = []
        dumps_map = {}
        forb_map = {}
        for i, args in enumerate(jobs[:-2]):
            j, dp, fp = res_p2[i]
            sweep_rows.append(j)
            pn, pd = args[3], args[4]
            dumps_map[f"{pn}/{pd}"] = (dp, Fraction(pn, pd))
            forb_map[f"{pn}/{pd}"] = (fp, pn, pd)
        base_2_51, _, _ = res_p2[len(jobs) - 2]
        base_j, _, _ = res_p2[len(jobs) - 1]
        summary["phase2_baseline_2_51"] = base_2_51
        summary["phase2_baseline_1_26"] = base_j

        # Auto-extend downward if 1/29 is still positive!
        if sweep_rows[-1]["c_det_4p"] > 0:
            print("\n--- PHASE 2 (ext): 1/29 is POSITIVE! Probing 2/59, 1/30, 1/31 ---", flush=True)
            ext_pts = [(2, 59), (1, 30), (1, 31)]
            ext_jobs = [
                (f"GM26[{best_gm_mode}] std @ {pn}/{pd}", best_gm_mode, bank_exp_txt, pn, pd, 0.0025, 80, 3, f"d_{pn}_{pd}.txt", f"f_{pn}_{pd}.txt")
                for pn, pd in ext_pts
            ]
            with concurrent.futures.ThreadPoolExecutor(max_workers=3) as ex:
                fmap = {ex.submit(run_cert_cfg, *args): args for args in ext_jobs}
                for fut in concurrent.futures.as_completed(fmap):
                    args = fmap[fut]
                    j, dp, fp = fut.result()
                    sweep_rows.append(j)
                    pn, pd = args[3], args[4]
                    dumps_map[f"{pn}/{pd}"] = (dp, Fraction(pn, pd))
                    forb_map[f"{pn}/{pd}"] = (fp, pn, pd)

        sweep_rows.sort(key=lambda r: -r["phi_float"])
        summary["phase2_unconditional_std_sweep"] = sweep_rows
        save_ckpt()

        # ------------------------------------------------------------------
        # PHASE 3: Residual Depth-4 Forbidden Box Diagnostic + MM-T4 Uplift
        # ------------------------------------------------------------------
        neg_rows = sorted([r for r in sweep_rows if r["c_det_4p"] <= 0], key=lambda r: -r["phi_float"])
        diag_row = neg_row = neg_rows[0] if neg_rows else sweep_rows[-1]
        diag_phi = diag_row["phi"]
        fp_diag, dpn, dpd = forb_map[diag_phi]
        print(f"\n--- PHASE 3: Residual Depth-4 Forbidden Diagnostic + MM-T4 Uplift at phi={diag_phi} ---", flush=True)
        if fp_diag and fp_diag.exists() and fp_diag.stat().st_size > 0:
            fe_out = subprocess.check_output(
                [str(bin_p), "gm26_forb_eval", str(dpn), str(dpd), str(fp_diag)], text=True
            ).strip()
            fe = json.loads(fe_out)
            fe["phi_str"] = diag_phi
            summary["phase3_mm_t4_diagnostic"] = fe
            print(f"  MM-T4 probe @ {diag_phi}: {fe}", flush=True)
        else:
            print(f"  No forbidden boxes dumped at {diag_phi}.", flush=True)
        save_ckpt()

        # ------------------------------------------------------------------
        # PHASE 4: Exact Python Fraction Dual + Primal Audits on best new points
        # ------------------------------------------------------------------
        pos_rows = sorted([r for r in sweep_rows if r["c_det_4p"] > 0], key=lambda r: r["phi_float"])
        # Audit the best (deepest) positive point + up to 2 others (including sub-0.040 points)
        audit_targets = pos_rows[:3] if pos_rows else []
        print(f"\n--- PHASE 4: Exact Python Fraction Dual+Primal Audits ({len(audit_targets)} points) ---", flush=True)
        for r in audit_targets:
            phi_s = r["phi"]
            dp, phi_f = dumps_map[phi_s]
            if not dp or not dp.exists():
                continue
            au = reaudit_f11_dump(dp, phi_f)
            summary["phase4_exact_fraction_audits"][phi_s] = au
            summary["total_boxes_audited"] += au["total_boxes_audited"]
            mm_info = au["tightest_mm_t3_gm26_exact_audit"]
            mm_str = (
                f"worst={mm_info['slack_float']:+.3e} st={mm_info['worst_state']} "
                f"vk={mm_info['worst_vk_float']:+.3f} pd={mm_info['primal_dual_exact_match']}"
                if mm_info else "none"
            )
            print(
                f"  AUDIT {phi_s:6s} | boxes={au['total_boxes_audited']:3d} {au['counts']} "
                f"| 3D-LP={len(au['t3_pure_direct_3d_lp_checks'])} PASS | MM-T3-GM26: {mm_str}",
                flush=True,
            )

        best_pos = pos_rows[0] if pos_rows else None
        summary["headline_std_unconditional"] = {
            "phi": best_pos["phi"],
            "c_det_d4": best_pos["c_det_d4"],
            "c_det_4p": best_pos["c_det_4p"],
            "H_exp_21_40": best_pos["H_exp_21_40"],
            "H_exp_13_25": best_pos["H_exp_13_25"],
        } if best_pos else None
        save_ckpt()

        print(f"\n=== DONE in {summary['total_runtime_s']}s | audited={summary['total_boxes_audited']} boxes ===", flush=True)
        if best_pos:
            print(
                f"  BEST [std] UNCONDITIONAL: phi={best_pos['phi']} (d4={best_pos['c_det_d4']:+.4f}, "
                f"4p={best_pos['c_det_4p']:+.4f}) -> H > X^{best_pos['H_exp_21_40']['frac']} "
                f"({best_pos['H_exp_21_40']['float']:.6f})",
                flush=True,
            )
        print(f"  Saved: {out_p}", flush=True)


if __name__ == "__main__":
    main()

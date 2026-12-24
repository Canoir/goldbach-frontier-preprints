#!/usr/bin/env python3
"""
Frontier 12 Exploration & Verification Suite — Pushing 100% Unconditional
Short-Interval Binary Goldbach Below 3/76 (~0.039474) Toward < 0.039:
  Part A — Exact Python Fraction Outer Sieve Exponent (theta_1 <= 21/40) Audit:
    Tests exact L^1 Perron large-value LP coverage at q = 1, T = 1 - theta_1
    coupling HLS, Huxley, and peer-reviewed Guth-Maynard (Ann. of Math. 2026)
    across 2-, 3-, and 4-factor mixed-monomial outer simplex points at
    theta_1 in {21/40 = 0.525, 13/25 = 0.520}, pinpointing the exact uncovered
    region requiring Baker-Harman-Pintz exponential sums.
  Part B — 4-Factor Mixed-Monomial Quadrilinear Dual-LP (MM-T4-GM26, 3^4 = 81 states):
    - Exact Python Fraction 81-state 4D dual LP + independent 5D primal LP verifier
      with 3-prime VK diagonal slack (c_0 + c_1 + c_2 - 3 <= -1e-3) and 4D State-1
      soundness trap verification.
    - Fast C++17 greedy set-cover miner over 4D simplex cells (L0 >= L1 >= L2 > phi,
      L3 = 1 - L0 - L1 - L2 > phi) UNCOVERED by Type-II, all 6 3-block MM-T3-GM26
      merges (305-triple bank), Egyptian-HLS, T4-pure/paired, and HWW-4 at
      phi in {3/80, 1/27}.
    - Outward-safe order-statistic `mm4_box_ok` (coordinatewise monotone sort of
      prime slots 0, 1, 2 across all S_3 = 6 permutations, keeping arbitrary slot 3
      strictly last) wired into Depth-3, Depth-4 (all S(5,4)=10 merges), and U1-B,
      verified by oracle_nodoublecount_check + controlled [std]/[hi] A/B ablation
      at 3/80 (63/1600 = 0.039375) and 1/27 (7/180 ~ 0.038889) + exact Fraction
      10^10 outward-expanded dual==primal box audits (+ automatic [mega] 3/80 run
      if [hi] lift >= +0.0040).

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

F11_DIR = BASE.parent / "frontier11_gm2026_sub_004"
F10_DIR = BASE.parent / "frontier10_unconditional_sub_1_20"
F9_DIR = BASE.parent / "frontier9_goldbach_hww4_depth5"
F8_DIR = BASE.parent / "frontier8_goldbach_trilinear_buchstab"
F7_DIR = BASE.parent / "frontier7_beyond_fixed_q_typeII"
for d in (BASE, F11_DIR, F10_DIR, F9_DIR, F8_DIR, F7_DIR):
    if str(d) not in sys.path:
        sys.path.insert(0, str(d))

import verify_frontier10 as vf10
import explore_frontier11 as ef11
import certify_frontier11 as cf11
import certify_frontier11_mega as cf11m


# =============================================================================
# PART A: Exact Python Fraction L^1 Outer-Sieve Exponent Audit (q=1, T=1-theta1)
# =============================================================================

def exact_primal_outer_l1_frac(k: int, T: Fraction, Ls, mons, use_gm26: bool = True):
    """Exact Fraction primal max over all non-diagonal states at q=1, T = 1 - theta_1:
       Perron error is (Y / X^{1/2}) * int_{-T}^T |C(1/2+it)| dt << Y * |S| * X^{-(1/2) sum z_i},
       so power saving requires:
         max r - (1/2) sum_{i=0}^{k-1} z_i < 0
       s.t. 0 <= r <= T, z_i >= 0, sum z_i <= 10, plus HLS, Huxley, (+ GM-2026 q=1 if use_gm26).
       In the all-diagonal state (0,...,0), requires VK slack: exists lam in Delta with
         c_i = sum_j lam_j e_{j,i} <= 1/2 (all i) and sum_{i<k-1} (1/2 - c_i) > 0.
       Returns (vk_slack, worst_offdiag_val, worst_state)."""
    Lm = [sum(mons[j][i] * Ls[i] for i in range(k)) for j in range(len(mons))]
    # Check Case 0 (all-diagonal VK slack): scale C by 2 so sum_j (2*e_{j,i}) lam_j <= 1 <=> c_i <= 1/2
    C2 = [[2 * mons[j][i] for i in range(k)] for j in range(len(mons))]
    d0 = [sum(2 * mons[j][i] for i in range(k - 1)) - (k - 1) for j in range(len(mons))]
    vk_slack = ef11.exact_lp_min_frac_k(k, C2, d0)
    if vk_slack is None or vk_slack >= 0:
        return vk_slack, Fraction(1), (0,) * len(mons)

    worst_val = None
    worst_st = None
    dim = k + 1  # (r, z_0, ..., z_{k-1})
    for st in itertools.product((0, 1), repeat=len(mons)):
        if all(x == 0 for x in st):
            continue
        if any(st[j] == 1 and Lm[j] >= T for j in range(len(mons))):
            continue
        rows = []
        rows.append((Fraction(-1),) + (Fraction(0),) * k + (Fraction(0),))
        rows.append((Fraction(1),) + (Fraction(0),) * k + (T,))
        for i in range(k):
            vec = [Fraction(0)] * (dim + 1)
            vec[1 + i] = Fraction(-1)
            rows.append(tuple(vec))
        rows.append((Fraction(0),) + (Fraction(1),) * k + (Fraction(10),))
        for j, ej in enumerate(mons):
            if st[j] == 0:
                rows.append((Fraction(1),) + tuple(-Fraction(x) for x in ej) + (Fraction(0),))
            else:
                rows.append((Fraction(1),) + tuple(-Fraction(x) for x in ej) + (T - Lm[j],))
                rows.append((Fraction(1),) + tuple(-Fraction(3 * x) for x in ej) + (T - 2 * Lm[j],))
                if use_gm26:
                    rhs_gm = max(-Fraction(2, 5) * Lm[j], T - Fraction(8, 5) * Lm[j])
                    rows.append((Fraction(1),) + tuple(-Fraction(2 * x) for x in ej) + (rhs_gm,))
        best_s = None
        for idxs in itertools.combinations(range(len(rows)), dim):
            A = [[rows[r][c] for c in range(dim + 1)] for r in idxs]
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
            pt = [A[r][dim] for r in range(dim)]
            if all(sum(rows[rr][c] * pt[c] for c in range(dim)) <= rows[rr][dim] for rr in range(len(rows))):
                val = pt[0] - Fraction(1, 2) * sum(pt[1:])
                if best_s is None or val > best_s:
                    best_s = val
        if best_s is not None and (worst_val is None or best_s > worst_val):
            worst_val = best_s
            worst_st = st
    return vk_slack, (worst_val if worst_val is not None else Fraction(-1)), worst_st


def audit_outer_theta1_gm26() -> dict:
    """Exact Fraction audit of pure large-value (HLS + Huxley + peer-reviewed GM-2026)
       L^1 outer-sieve coverage at q=1, T = 1 - theta_1 across theta_1 in {21/40, 13/25}."""
    results = {}
    for label, th1 in (("21/40", Fraction(21, 40)), ("13/25", Fraction(13, 25))):
        T = 1 - th1
        # Hard 3-factor outer simplex points with NO subset sum in [1-th1, th1]
        tri_pts = [
            (Fraction(34, 100), Fraction(33, 100), Fraction(33, 100)),
            (Fraction(36, 100), Fraction(34, 100), Fraction(30, 100)),
            (Fraction(40, 100), Fraction(35, 100), Fraction(25, 100)),
            (Fraction(58, 100), Fraction(22, 100), Fraction(20, 100)),
            (Fraction(60, 100), Fraction(20, 100), Fraction(20, 100)),
            (Fraction(62, 100), Fraction(19, 100), Fraction(19, 100)),
            (Fraction(64, 100), Fraction(18, 100), Fraction(18, 100)),
        ]
        # Monomial triples satisfying Case 0 c_i <= 1/2 (e.g. single-variable or 2-var with deg <= 1/2 avg)
        tri_mon_banks = [
            [(1, 0, 0), (0, 1, 0), (0, 0, 1)],
            [(1, 0, 0), (0, 1, 0), (0, 0, 2)],
            [(1, 0, 0), (0, 2, 0), (0, 0, 2)],
            [(1, 0, 0), (0, 1, 1), (0, 0, 2)],
            [(1, 0, 0), (0, 2, 0), (0, 1, 1)],
            [(1, 0, 0), (0, 1, 0), (0, 1, 2)],
        ]
        tri_no_cov = 0
        tri_gm_cov = 0
        tri_details = []
        for Ls in tri_pts:
            b_no = min(exact_primal_outer_l1_frac(3, T, Ls, m, use_gm26=False)[1] for m in tri_mon_banks)
            b_gm = min(exact_primal_outer_l1_frac(3, T, Ls, m, use_gm26=True)[1] for m in tri_mon_banks)
            if b_no < 0:
                tri_no_cov += 1
            if b_gm < 0:
                tri_gm_cov += 1
            tri_details.append({
                "Ls": [float(x) for x in Ls],
                "best_no_gm": float(b_no),
                "best_gm26": float(b_gm),
                "gm26_new_cover": bool(b_gm < 0 <= b_no),
            })
        results[label] = {
            "theta1": label,
            "T_exp": float(T),
            "trilinear_no_gm_covered": tri_no_cov,
            "trilinear_gm26_covered": tri_gm_cov,
            "trilinear_total_tested": len(tri_pts),
            "trilinear_details": tri_details,
        }
    return results


# =============================================================================
# PART B: Exact Python Fraction 81-State MM-T4-GM26 Dual & 5D Primal Verifiers
# =============================================================================

def verify_mm_t4_gm26_exact_frac(phi: Fraction, Ls, Us, mons, drop_state1: bool = False, check_assert: bool = True):
    """Exact Fraction verification of 4-factor MM-T4-GM26 box (Ls, Us) with 4 monomials.
       Slots 0, 1, 2 are prime/prime-product blocks; slot 3 is arbitrary.
       3^4 = 81 states (s0, s1, s2, s3) in {0, 1, 2}^4:
         State (0,0,0,0): 3-prime VK slack min sum_j (e_{j,0}+e_{j,1}+e_{j,2}-3) lam_j < 0
         States != 0: 3-state GM-2026 rows with exact pruning (s_j=1 empty if Lmin>=T;
                      s_j=2 empty if Lmin>=T-phi)."""
    T = 1 - phi
    Lmin = [sum(mons[j][i] * Ls[i] for i in range(4)) for j in range(4)]
    v0 = ef11.exact_lp_min_frac_k(
        4, mons, [mons[j][0] + mons[j][1] + mons[j][2] - 3 for j in range(4)]
    )
    if v0 is None or v0 >= 0:
        if check_assert:
            raise AssertionError(f"MM-T4-GM26 Case 0 FAILED: v0={v0}, Ls={Ls}, mons={mons}")
        return False, v0, None, (0, 0, 0, 0)

    worst = None
    worst_state = None
    for st in itertools.product((0, 2) if drop_state1 else (0, 1, 2), repeat=4):
        if st == (0, 0, 0, 0):
            continue
        empty = False
        for j in range(4):
            if st[j] == 1 and Lmin[j] >= T:
                empty = True
                break
            if st[j] == 2 and Lmin[j] >= T - phi:
                empty = True
                break
        if empty:
            continue
        C, d = [], []
        for j in range(4):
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
                rhs_gm = max(phi - Fraction(2, 5) * Lmin[j], T - Fraction(8, 5) * Lmin[j])
                if rhs_gm < T - Fraction(3, 2) * Lmin[j]:
                    C.append(tuple(2 * x for x in ej))
                    d.append(rhs_gm)
        v = ef11.exact_lp_min_frac_k(4, C, d)
        if v is None or v >= 0:
            if check_assert:
                raise AssertionError(f"MM-T4-GM26 state={st} FAILED at phi={phi}: v={v}, Ls={Ls}, mons={mons}")
            return False, v0, v, st
        if worst is None or v > worst:
            worst = v
            worst_state = st
    return True, v0, (worst if worst is not None else Fraction(-1)), worst_state


def primal_max_mm4_gm26_state_frac(phi: Fraction, Ls, mons, st):
    """Independent exact Fraction 5D primal LP solver (r, z0, z1, z2, z3) for MM-T4-GM26 state `st`:
       max r - z0 - z1 - z2 - z3 s.t. (r, z0..z3) >= 0, sum z <= 10, and exact state bounds."""
    T = 1 - phi
    Lmin = [sum(mons[j][i] * Ls[i] for i in range(4)) for j in range(4)]
    for j in range(4):
        if st[j] == 1 and Lmin[j] >= T:
            return None, None
        if st[j] == 2 and Lmin[j] >= T - phi:
            return None, None
    rows = []
    for j in range(4):
        ej = mons[j]
        if st[j] == 0:
            rows.append((Fraction(1), -Fraction(ej[0]), -Fraction(ej[1]), -Fraction(ej[2]), -Fraction(ej[3]), Fraction(0)))
        elif st[j] == 1:
            rows.append((Fraction(1), -Fraction(ej[0]), -Fraction(ej[1]), -Fraction(ej[2]), -Fraction(ej[3]), min(phi, T - Lmin[j])))
            rows.append((Fraction(1), -Fraction(3*ej[0]), -Fraction(3*ej[1]), -Fraction(3*ej[2]), -Fraction(3*ej[3]), T - 2 * Lmin[j]))
        else:
            rows.append((Fraction(1), -Fraction(ej[0]), -Fraction(ej[1]), -Fraction(ej[2]), -Fraction(ej[3]), T - Lmin[j]))
            rows.append((Fraction(1), -Fraction(3*ej[0]), -Fraction(3*ej[1]), -Fraction(3*ej[2]), -Fraction(3*ej[3]), T - 2 * Lmin[j]))
            rhs_gm = max(phi - Fraction(2, 5) * Lmin[j], T - Fraction(8, 5) * Lmin[j])
            if rhs_gm < T - Fraction(3, 2) * Lmin[j]:
                rows.append((Fraction(1), -Fraction(2*ej[0]), -Fraction(2*ej[1]), -Fraction(2*ej[2]), -Fraction(2*ej[3]), rhs_gm))
    for i in range(5):
        v = [Fraction(0)] * 6
        v[i] = Fraction(-1)
        rows.append(tuple(v))
    rows.append((Fraction(0), Fraction(1), Fraction(1), Fraction(1), Fraction(1), Fraction(10)))

    best = None
    best_pt = None
    for idxs in itertools.combinations(range(len(rows)), 5):
        A = [[rows[r][c] for c in range(6)] for r in idxs]
        ok = True
        for i in range(5):
            piv = -1
            for r in range(i, 5):
                if A[r][i] != 0:
                    piv = r
                    break
            if piv == -1:
                ok = False
                break
            A[i], A[piv] = A[piv], A[i]
            pv = A[i][i]
            for c in range(i, 6):
                A[i][c] /= pv
            for r in range(5):
                if r != i and A[r][i] != 0:
                    f = A[r][i]
                    for c in range(i, 6):
                        A[r][c] -= f * A[i][c]
        if not ok:
            continue
        pt = [A[r][5] for r in range(5)]
        if all(sum(rows[k][c] * pt[c] for c in range(5)) <= rows[k][5] for k in range(len(rows))):
            val = pt[0] - pt[1] - pt[2] - pt[3] - pt[4]
            if best is None or val > best:
                best = val
                best_pt = pt
    return best, best_pt


def find_4d_state1_trap_witness():
    """Verify a concrete 4D State-1 soundness trap witness (primal == dual >= 0 in a State-1 branch
       while naive 2-state branching falsely accepts < -1e-6)."""
    phi = Fraction(1, 26)
    # Lift our proven 3D State-1 trap into 4D with a 4th prime block L2 = 4/100 split off L1
    candidates = [
        (
            (Fraction(44, 100), Fraction(32, 100), Fraction(6, 100), Fraction(18, 100)),
            ((2, 0, 0, 0), (0, 2, 2, 1), (0, 0, 0, 4), (0, 0, 15, 0)),
        ),
        (
            (Fraction(42, 100), Fraction(30, 100), Fraction(10, 100), Fraction(18, 100)),
            ((2, 0, 0, 0), (0, 2, 2, 1), (0, 0, 0, 4), (0, 0, 9, 0)),
        ),
        (
            (Fraction(40, 100), Fraction(28, 100), Fraction(14, 100), Fraction(18, 100)),
            ((2, 0, 0, 0), (0, 2, 2, 1), (0, 0, 0, 4), (0, 0, 6, 0)),
        ),
        (
            (Fraction(38, 100), Fraction(26, 100), Fraction(18, 100), Fraction(18, 100)),
            ((2, 0, 0, 0), (0, 2, 2, 1), (0, 0, 0, 4), (0, 0, 5, 0)),
        ),
        (
            (Fraction(36, 100), Fraction(28, 100), Fraction(18, 100), Fraction(18, 100)),
            ((2, 0, 0, 0), (0, 2, 1, 1), (0, 0, 0, 4), (0, 0, 5, 0)),
        ),
    ]
    for Ls, mons in candidates:
        ok2, v0, w2, _ = verify_mm_t4_gm26_exact_frac(phi, Ls, Ls, mons, drop_state1=True, check_assert=False)
        if not ok2 or v0 is None or v0 > Fraction(-1, 1000) or w2 is None or w2 > Fraction(-1, 1000000):
            continue
        ok3, _, w3, st3 = verify_mm_t4_gm26_exact_frac(phi, Ls, Ls, mons, drop_state1=False, check_assert=False)
        if not ok3 and (w3 is not None and w3 >= 0) and (1 in st3):
            pval, ppt = primal_max_mm4_gm26_state_frac(phi, Ls, mons, st3)
            if pval is not None and pval >= 0:
                return {
                    "phi": str(phi),
                    "Ls": [str(x) for x in Ls],
                    "mons": [list(r) for r in mons],
                    "vk_slack_float": float(v0),
                    "naive_2state_worst_float": float(w2),
                    "full_3state_worst_float": float(w3),
                    "failing_state1": list(st3),
                    "primal_val_frac": str(pval),
                    "primal_pt_frac": [str(x) for x in ppt],
                }
    return {"found": False}


def reaudit_f12_dump(dump_path: Path, phi: Fraction, env_mode: int = 1) -> dict:
    """Re-audit all standard F11 kinds (via cf11.reaudit_f11_m11_dump) PLUS new kind 45 (MM-T4-GM26)
       with 10^10 outward expansion and exact Python Fraction 81-state dual + 5D primal equality."""
    lines = [l.strip() for l in dump_path.read_text().splitlines() if l.strip()]
    base_lines = [l for l in lines if int(l.split()[0]) != 45]
    mm4_lines = [l for l in lines if int(l.split()[0]) == 45]

    with tempfile.NamedTemporaryFile("w", suffix=".txt", delete=False) as tf:
        tf.write("\n".join(base_lines) + ("\n" if base_lines else ""))
        tmp_base = Path(tf.name)
    try:
        au = cf11.reaudit_f11_m11_dump(tmp_base, phi, env_mode=env_mode)
    finally:
        tmp_base.unlink(missing_ok=True)

    S = 10**10
    fl = lambda x: Fraction(math.floor(x * S), S)
    ce = lambda x: Fraction(math.ceil(x * S), S)
    worst_mm4 = None
    worst_vk4 = None
    n_mm4 = 0
    for line in mm4_lines:
        p = line.split()
        Ls = [fl(float(p[1 + 2 * i])) for i in range(4)]
        Us = [ce(float(p[2 + 2 * i])) for i in range(4)]
        mons = [tuple(int(p[9 + 4 * j + i]) for i in range(4)) for j in range(4)]
        ok, v0, wv, wst = verify_mm_t4_gm26_exact_frac(phi, Ls, Us, mons, drop_state1=False, check_assert=True)
        assert ok and wv < 0 and v0 < 0
        n_mm4 += 1
        if worst_mm4 is None or wv > worst_mm4["slack_frac"]:
            worst_mm4 = {"Ls": Ls, "Us": Us, "mons": mons, "slack_frac": wv, "vk_frac": v0, "worst_state": wst}
        if worst_vk4 is None or v0 > worst_vk4:
            worst_vk4 = v0

    mm4_ser = None
    if worst_mm4 is not None:
        # Exact 5D primal verification on the tightest MM-T4-GM26 box at its worst state!
        pv, _ = primal_max_mm4_gm26_state_frac(phi, worst_mm4["Ls"], worst_mm4["mons"], worst_mm4["worst_state"])
        assert pv == worst_mm4["slack_frac"] and pv < 0, (
            f"MM-T4-GM26 primal/dual mismatch at phi={phi}: primal={pv} dual={worst_mm4['slack_frac']}"
        )
        mm4_ser = {
            "box": [str(x) for pair in zip(worst_mm4["Ls"], worst_mm4["Us"]) for x in pair],
            "mons": [list(r) for r in worst_mm4["mons"]],
            "slack_frac": str(worst_mm4["slack_frac"]),
            "slack_float": float(worst_mm4["slack_frac"]),
            "worst_state": list(worst_mm4["worst_state"]),
            "vk_frac": str(worst_mm4["vk_frac"]),
            "worst_vk_float": float(worst_vk4),
            "primal_worst_frac": str(pv),
            "primal_dual_exact_match": True,
        }
    au["counts"]["MM_T4_GM26"] = n_mm4
    au["total_boxes_audited"] += n_mm4
    au["tightest_mm_t4_gm26_exact_audit"] = mm4_ser
    return au


# =============================================================================
# PART C: C++17 Extension — Fast 81-State MM-T4-GM26, Miner & Sieve Integration
# =============================================================================

def build_f12_cpp_source(bank_305: list[list[list[int]]]) -> str:
    src = "#include <map>\n" + cf11m.build_f11_mega_cpp_source(bank_305)

    # 1. Inject MM-T4-GM26 globals, fast certifier, outward-safe order-statistic box4_mm_ok, and audit logger
    mm4_core = r"""
// =============================================================================
// FRONTIER 12: 4-Factor Mixed-Monomial Quadrilinear Dual-LP (MM-T4-GM26, 81 states)
// =============================================================================
static int G_USE_MM4 = 0;
static vector<array<int, 16>> G_MM4_BANK;
static long long G_MM4_HITS = 0;

struct MM4DumpEntry {
    double L[4], U[4];
    int mons[4][4];
    double worst, vk;
};
static vector<MM4DumpEntry> G_MM4_LOG_WORST;
static vector<MM4DumpEntry> G_MM4_LOG_VK;

static void reset_mm4_logs() {
    G_MM4_HITS = 0;
    G_MM4_LOG_WORST.clear();
    G_MM4_LOG_VK.clear();
}

static void log_mm4_box(const double L[4], const double U[4], const int m[4][4], double wv, double vk) {
    ++G_MM4_HITS;
    MM4DumpEntry e;
    for (int i = 0; i < 4; ++i) { e.L[i] = L[i]; e.U[i] = U[i]; }
    for (int j = 0; j < 4; ++j) for (int i = 0; i < 4; ++i) e.mons[j][i] = m[j][i];
    e.worst = wv; e.vk = vk;
    auto push_cap = [](vector<MM4DumpEntry>& vec, const MM4DumpEntry& x, bool by_vk, size_t cap) {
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
    };
    push_cap(G_MM4_LOG_WORST, e, false, 16);
    push_cap(G_MM4_LOG_VK, e, true, 8);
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
    G_MM4_BANK.clear();
    if (path.empty() || path == "-") { G_USE_MM4 = 0; return; }
    FILE* fp = fopen(path.c_str(), "r");
    if (!fp) { fprintf(stderr, "Cannot open MM4 bank %s\n", path.c_str()); exit(3); }
    array<int, 16> a;
    while (true) {
        int rd = 0;
        for (int i = 0; i < 16; ++i) rd += (fscanf(fp, "%d", &a[i]) == 1);
        if (rd < 16) break;
        G_MM4_BANK.push_back(a);
    }
    fclose(fp);
    G_USE_MM4 = G_MM4_BANK.empty() ? 0 : 1;
}

// Fast outward-safe 81-state MM-T4-GM26 certifier (slots 0,1,2 prime; slot 3 arbitrary).
static bool certify_4mon_box_gm26_fast(
    double phi, const double L[4], const int mons[4][4],
    double tau = -1e-6, double* out_worst = nullptr, double* out_vk = nullptr
) {
    const double T = 1.0 - phi;
    double Lmin[4];
    bool any_vk_lt3 = false;
    for (int j = 0; j < 4; ++j) {
        Lmin[j] = mons[j][0]*L[0] + mons[j][1]*L[1] + mons[j][2]*L[2] + mons[j][3]*L[3];
        if (Lmin[j] < T && 2.0 * Lmin[j] <= T + 1e-6) return false;
        if (Lmin[j] > 2.2 * T) return false;
        if (mons[j][0] + mons[j][1] + mons[j][2] < 3) any_vk_lt3 = true;
    }
    if (!any_vk_lt3) return false;

    double C0[4][4], d0[4];
    for (int j = 0; j < 4; ++j) {
        for (int i = 0; i < 4; ++i) C0[j][i] = (double)mons[j][i];
        d0[j] = (double)(mons[j][0] + mons[j][1] + mons[j][2] - 3);
    }
    double val0 = 1e9;
    if (!lp_min_d_4(4, C0, d0, &val0) || val0 > -1e-3) return false;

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
    if (out_vk) *out_vk = val0;
    return true;
}

// Outward-safe 4-factor check: prime slots (0,1,2) sorted descending by coordinatewise
// order-statistic monotonicity (L_(0)>=L_(1)>=L_(2), U_(0)>=U_(1)>=U_(2)); slot 3 arbitrary.
static inline bool mm4_box_ok(
    double phi,
    double L0, double U0, double L1, double U1, double L2, double U2, double L3, double U3,
    bool do_log = true
) {
    if (!G_USE_MM4 || G_MM4_BANK.empty()) return false;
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
    static const int PERMS[6][3] = {{0,1,2},{0,2,1},{1,0,2},{1,2,0},{2,0,1},{2,1,0}};
    for (const auto& a : G_MM4_BANK) {
        // Primary orientation first (bank tuples are mined on sorted L0>=L1>=L2!)
        for (int pi = 0; pi < 6; ++pi) {
            int p0 = PERMS[pi][0], p1 = PERMS[pi][1], p2 = PERMS[pi][2];
            int m[4][4];
            bool ok_len = true;
            for (int j = 0; j < 4; ++j) {
                m[j][0] = a[4*j + p0]; m[j][1] = a[4*j + p1]; m[j][2] = a[4*j + p2]; m[j][3] = a[4*j + 3];
                double lm = m[j][0]*L[0] + m[j][1]*L[1] + m[j][2]*L[2] + m[j][3]*L[3];
                if ((lm < T && 2.0 * lm <= T + 1e-6) || lm > 2.2 * T) { ok_len = false; break; }
            }
            if (!ok_len) continue;
            double wv = 1e9, vk = 1e9;
            if (certify_4mon_box_gm26_fast(phi, L, m, -1e-6, &wv, &vk)) {
                if (do_log) log_mm4_box(L, U, m, wv, vk);
                return true;
            }
        }
    }
    return false;
}

// 5-factor 4-block partition check (S(5,4) = 10 pairs merged into 1 block, rest stay singleton)
static inline bool mm4_5factor_ok(double phi, const double L5[5], const double U5[5], bool all_prime, bool do_log = true) {
    if (!G_USE_MM4 || G_MM4_BANK.empty()) return false;
    for (int p = 0; p < 5; ++p) {
        for (int q = p + 1; q < 5; ++q) {
            double bL[4], bU[4];
            int idx = 0;
            // Put pair (p, q) and remaining 3 singletons into 4 blocks, keeping slot 4 in block 3 if !all_prime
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
    assert "// Frontier 11 Mega Upgrades:" in src
    src = src.replace("// Frontier 11 Mega Upgrades:", mm4_core + "\n// Frontier 11 Mega Upgrades:", 1)

    # 2. Wire mm4_box_ok into fast_5factor_mm_ok (for U1-B rev4 and 5p)
    old_f5 = "    if (fast_egyptian_ok(phi, 5, L, U)) return true;\n    return false;"
    new_f5 = "    if (fast_egyptian_ok(phi, 5, L, U)) return true;\n    if (G_USE_MM4 && mm4_5factor_ok(phi, L, U, all_prime, true)) return true;\n    return false;"
    assert src.count(old_f5) == 1
    src = src.replace(old_f5, new_f5, 1)

    # 3. Wire mm4_box_ok into calc_d4 Depth-3 check_only_valid & main loop + Depth-4 5-factor loop
    old_g3_chk = "            if (!g3) return false;\n        }\n        if (check_only_valid) return true;"
    new_g3_chk = (
        "            if (!g3 && G_USE_MM4) g3 = mm4_box_ok(phi, a1, b1, a2, b2, a3, b3, r3_lo, r3_hi, !check_only_valid);\n"
        "            if (!g3) return false;\n"
        "        }\n"
        "        if (check_only_valid) return true;"
    )
    assert src.count(old_g3_chk) == 1
    src = src.replace(old_g3_chk, new_g3_chk, 1)

    old_g3_main = "                    if (k > 0) { g3 = true; log_t4(k, Ls, Us, ub, nt); }\n                }\n            }\n            if (g3) continue;"
    new_g3_main = (
        "                    if (k > 0) { g3 = true; log_t4(k, Ls, Us, ub, nt); }\n"
        "                }\n"
        "            }\n"
        "            if (!g3 && G_USE_MM4) g3 = mm4_box_ok(phi, a1, b1, a2, b2, a3, b3, r3_lo, r3_hi, true);\n"
        "            if (g3) continue;"
    )
    assert src.count(old_g3_main) == 1, f"old_g3_main count={src.count(old_g3_main)}"
    src = src.replace(old_g3_main, new_g3_main, 1)

    old_g4_tail = "                        if (k > 0) { g4 = true; log_t5(Ls5, Us5, ub, nt); }\n                    }\n                }"
    # Check exact Depth-4 tail anchor safely
    if old_g4_tail in src:
        new_g4_tail = (
            "                        if (k > 0) { g4 = true; log_t5(Ls5, Us5, ub, nt); }\n"
            "                    }\n"
            "                }\n"
            "                if (!g4 && G_USE_MM4) {\n"
            "                    double Ls5m[5] = {a1, a2, a3, a4, r4_lo}, Us5m[5] = {b1, b2, b3, b4, r4_hi};\n"
            "                    g4 = mm4_5factor_ok(phi, Ls5m, Us5m, false, true);\n"
            "                }"
        )
        src = src.replace(old_g4_tail, new_g4_tail, 1)

    # 4. Wire mm4_box_ok into U1-B rev3 & 4p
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

    # 5. Add CLI commands `mm4_mine` and `f12_cert` right before `gm26_cert_m`
    mm4_cli = r"""
    if (cmd == "mm4_mine") {
        // mm4_mine <bank305_file> <out_mm4_bank_file> <step>
        string b305 = argv[2];
        string out_mm4 = argv[3];
        double step = stod(argv[4]);
        G_GM_MODE = 1;
        load_custom_bank_file(b305);

        struct Pt4 { double phi; double L[4]; };
        vector<Pt4> uncov;
        const double phis[2] = {3.0 / 80.0, 1.0 / 27.0};
        for (double phi : phis) {
            T3Grid tg;
            auto t2b = make_t2_bands(1, phi);
            tg.build(1, phi, 80, true, true, t2b);
            // Sample 4D simplex L0 >= L1 >= L2 > phi, L3 = 1 - L0 - L1 - L2 > phi
            for (double L0 = phi + 0.01; L0 < 0.75; L0 += step) {
                for (double L1 = phi + 0.01; L1 <= L0 + 1e-12; L1 += step) {
                    for (double L2 = phi + 0.01; L2 <= L1 + 1e-12; L2 += step) {
                        double L3 = 1.0 - L0 - L1 - L2;
                        if (L3 <= phi + 0.01) continue;
                        double pL[4] = {L0, L1, L2, L3};
                        // Skip points already covered by Type-II, HWW-3/4, Egyptian-HLS, or any of 6 MM-T3 merges!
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
                        uncov.push_back(pt);
                    }
                }
            }
        }

        // Build candidate 4-monomial tuples covering uncovered points:
        // For each uncovered point (subsampled up to 1200 stratified), generate feasible monomials
        // with Lmin in (0.50*T, 1.30*T) and test structured 4-tuples (pure powers + mixed pairs).
        map<array<int, 16>, int> cand_hits;
        vector<array<int, 16>> cands;
        const size_t stride = max<size_t>(1, uncov.size() / 450);
        for (size_t ui = 0; ui < uncov.size(); ui += stride) {
            const auto& pt = uncov[ui];
            double T = 1.0 - pt.phi;
            // Collect per-slot dominant monomials for slots 0, 1, 2, 3, preserving ALL pure powers first
            // and ranking mixed monomials by proximity to Lmin ~ 0.85*T (GM-2026 sweet spot) or >= T!
            vector<array<int, 4>> pool[4];
            auto lm_of = [&](const array<int, 4>& e) -> double {
                return e[0]*pt.L[0] + e[1]*pt.L[1] + e[2]*pt.L[2] + e[3]*pt.L[3];
            };
            auto add_m = [&](int slot, array<int, 4> e) {
                double lm = lm_of(e);
                if (lm > 0.501 * T && lm < 1.45 * T) pool[slot].push_back(e);
            };
            // 1. ALL pure powers for each slot (k up to 16)
            for (int i = 0; i < 4; ++i) {
                int kmin = max(1, (int)floor(0.51 * T / pt.L[i]));
                int kmax = min(16, (int)ceil(1.42 * T / pt.L[i]));
                for (int k = kmin; k <= kmax; ++k) {
                    array<int, 4> e = {0, 0, 0, 0}; e[i] = k;
                    add_m(i, e);
                }
            }
            // 2. Mixed 2-variable and 3-variable monomials (keeping pure powers + best mixed near T or 0.82*T)
            for (int a = 1; a <= 4; ++a) {
                for (int b = 1; b <= 6; ++b) {
                    add_m(0, {a, 0, 0, b});
                    add_m(1, {0, a, 0, b});
                    add_m(2, {0, 0, a, b});
                    add_m(0, {a, b, 0, 0});
                    add_m(1, {0, a, b, 0});
                    add_m(2, {a, 0, b, 0});
                    add_m(3, {0, 0, a, b});
                    add_m(3, {0, a, 0, b});
                    add_m(3, {a, 0, 0, b});
                }
            }
            for (int a = 1; a <= 2; ++a) {
                add_m(0, {a, 1, 1, 0});
                add_m(1, {1, a, 1, 0});
                add_m(2, {1, 1, a, 0});
                add_m(3, {1, 1, 0, a});
                add_m(3, {1, 0, 1, a});
                add_m(3, {0, 1, 1, a});
            }
            // Sort each pool: pure powers FIRST, then closest to T or 0.82*T (never truncate pure powers!)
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
                if (pool[s].size() > 9) pool[s].resize(9);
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
                          cand_hits[key]++;
                      }
                  }
        }
        // Keep top 250 candidates by sample hits, then run exact greedy set-cover on ALL uncov points
        vector<pair<int, array<int, 16>>> ranked;
        for (const auto& kv : cand_hits) ranked.push_back({kv.second, kv.first});
        sort(ranked.begin(), ranked.end(), [](const auto& a, const auto& b){ return a.first > b.first; });
        if (ranked.size() > 250) ranked.resize(250);

        vector<vector<int>> cov_list(ranked.size());
        for (size_t ci = 0; ci < ranked.size(); ++ci) {
            const auto& a = ranked[ci].second;
            int ms[4][4];
            for (int j = 0; j < 4; ++j) for (int i = 0; i < 4; ++i) ms[j][i] = a[4*j+i];
            for (size_t ui = 0; ui < uncov.size(); ++ui) {
                if (certify_4mon_box_gm26_fast(uncov[ui].phi, uncov[ui].L, ms))
                    cov_list[ci].push_back((int)ui);
            }
        }
        vector<char> covered(uncov.size(), 0);
        vector<pair<array<int, 16>, int>> picked;
        int tot_new = 0;
        while (picked.size() < 96) {
            int best_ci = -1, best_gain = 0;
            for (size_t ci = 0; ci < ranked.size(); ++ci) {
                int g = 0;
                for (int ui : cov_list[ci]) if (!covered[ui]) ++g;
                if (g > best_gain) { best_gain = g; best_ci = (int)ci; }
            }
            if (best_ci == -1 || best_gain == 0) break;
            for (int ui : cov_list[best_ci]) covered[ui] = 1;
            picked.push_back({ranked[best_ci].second, best_gain});
            tot_new += best_gain;
        }
        FILE* fp = fopen(out_mm4.c_str(), "w");
        for (const auto& pk : picked) {
            for (int i = 0; i < 16; ++i) fprintf(fp, "%s%d", i ? " " : "", pk.first[i]);
            fprintf(fp, "\n");
        }
        fclose(fp);
        printf("{\"uncovered_4d_pts\":%zu,\"active_candidates\":%zu,\"picked\":%zu,\"newly_covered\":%d,\"pct_newly_covered\":%.4f}\n",
               uncov.size(), cand_hits.size(), picked.size(), tot_new,
               uncov.empty() ? 0.0 : (100.0 * tot_new / uncov.size()));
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
        fprintf(stderr, "F12_MM4_HITS=%lld\n", G_MM4_HITS);
        return 0;
    }
"""
    old_cli = '    if (cmd == "gm26_cert_m") {'
    assert old_cli in src
    src = src.replace(old_cli, mm4_cli + "\n" + old_cli, 1)
    return src


def main():
    t0 = time.time()
    print("=== FRONTIER 12: UNCONDITIONAL SUB-3/76 GOLDBACH EXPLORATION ===", flush=True)

    # PART A: Exact Fraction outer theta_1 audit
    print("\n--- PART A: Exact Fraction L^1 Outer-Sieve Exponent Audit (q=1, GM-2026) ---", flush=True)
    outer_audit = audit_outer_theta1_gm26()
    for lbl, r in outer_audit.items():
        print(
            f"  theta_1={lbl} (T={r['T_exp']:.3f}) "
            f"| hard trilinear L^1 covered: no-GM={r['trilinear_no_gm_covered']}/{r['trilinear_total_tested']} "
            f"vs GM26={r['trilinear_gm26_covered']}/{r['trilinear_total_tested']}",
            flush=True,
        )
        for td in r["trilinear_details"]:
            print(f"    Ls={td['Ls']} | no_gm={td['best_no_gm']:+.5f} gm26={td['best_gm26']:+.5f} new={td['gm26_new_cover']}", flush=True)

    # PART B preflight: 4D State-1 soundness trap
    print("\n--- PART B: 4D MM-T4-GM26 State-1 Soundness Trap Check ---", flush=True)
    trap4 = find_4d_state1_trap_witness()
    print(f"  4D State-1 trap witness: {trap4}", flush=True)

    bank_305, bank_stats = cf11m.load_bank_305()
    out_p = TABLES / "frontier12_explore.json"
    mm4_json_p = TABLES / "mined_mm4_gm26_bank.json"

    summary = {
        "output_relpath": "tables/frontier12_explore.json",
        "part_a_outer_theta1_audit": outer_audit,
        "part_b_4d_state1_trap": trap4,
        "bank_305_stats": bank_stats,
        "mm4_mining": None,
        "mm4_bank_exact_verified": 0,
        "std_ablation": [],
        "hi_ablation": [],
        "mega_3_80_result": None,
        "exact_fraction_audits": {},
    }

    def save_ckpt():
        summary["total_runtime_s"] = round(time.time() - t0, 2)
        out_p.write_text(json.dumps(summary, indent=2) + "\n")

    with tempfile.TemporaryDirectory() as td:
        td_p = Path(td)
        cpp_p = td_p / "f12.cpp"
        bin_p = td_p / "f12"
        bank_raw = td_p / "bank305.txt"
        bank_rk = td_p / "bank305_rk.txt"
        mm4_bank_txt = td_p / "mm4_bank.txt"
        ef11.write_bank_txt(bank_305, bank_raw)

        cpp_p.write_text(build_f12_cpp_source(bank_305))
        subprocess.run(["g++", "-O3", "-std=c++17", "-o", str(bin_p), str(cpp_p)], check=True)
        print("  Compiled f12 C++17 kernel cleanly.", flush=True)

        # Mandatory oracle + sanity check
        orc = json.loads(subprocess.check_output([str(bin_p), "oracle_nodoublecount_check"], text=True).strip())
        assert orc["all_passed"] is True, f"Oracle failed: {orc}"
        subprocess.check_output(
            [str(bin_p), "gm26_rank_bank", "1", "1", "26", "0.006", str(bank_raw), str(bank_rk)],
            text=True,
        )

        # Mine 4-factor MM-T4-GM26 bank on UNCOVERED 4D simplex cells at {3/80, 1/27}
        print("\n--- PART B1: C++17 Greedy Set-Cover Mining of Uncovered 4D Simplex (MM-T4-GM26) ---", flush=True)
        tm = time.time()
        mine_out = subprocess.check_output(
            [str(bin_p), "mm4_mine", str(bank_rk), str(mm4_bank_txt), "0.018"],
            text=True,
        ).strip()
        mine_stats = json.loads(mine_out)
        mine_stats["runtime_s"] = round(time.time() - tm, 2)
        summary["mm4_mining"] = mine_stats
        print(f"  MM-T4-GM26 mining ({mine_stats['runtime_s']}s): {mine_stats}", flush=True)

        # Parse & save mined 4-tuple bank
        mm4_tuples = []
        if mm4_bank_txt.exists():
            for line in mm4_bank_txt.read_text().splitlines():
                vals = [int(x) for x in line.split()]
                if len(vals) == 16:
                    mm4_tuples.append([vals[4*j:4*j+4] for j in range(4)])
        mm4_json_p.write_text(json.dumps({"count": len(mm4_tuples), "tuples": mm4_tuples}, indent=2) + "\n")
        summary["mm4_bank_count"] = len(mm4_tuples)
        save_ckpt()

        def run_f12(label, use_mm4, pn, pd, ds, ngrid, max_ref, dump_name):
            dp = td_p / dump_name
            mm4_arg = str(mm4_bank_txt) if (use_mm4 and len(mm4_tuples) > 0) else "-"
            cmd = [
                str(bin_p), "f12_cert", "1", str(bank_rk), mm4_arg,
                str(pn), str(pd), str(ds), str(ngrid), str(max_ref), str(dp),
            ]
            tc = time.time()
            proc = subprocess.run(cmd, capture_output=True, text=True, check=True)
            j = json.loads(proc.stdout.strip())
            mm4_hits = 0
            for ln in proc.stderr.splitlines():
                if ln.startswith("F12_MM4_HITS="):
                    mm4_hits = int(ln.split("=")[1])
            j["label"] = label
            j["use_mm4"] = use_mm4
            j["mm4_hits"] = mm4_hits
            j["phi"] = f"{pn}/{pd}"
            j["grid"] = {"ds": ds, "ngrid": ngrid, "max_ref": max_ref}
            j["runtime_s"] = round(time.time() - tc, 2)
            j["H_exp_21_40"] = cf11.goldbach_21_40(pn, pd)
            print(
                f"  {label:28s} ({j['runtime_s']:6.1f}s) | d4={j['c_det_d4']:+.4f} 4p={j['c_det_4p']:+.4f} "
                f"| forb={j['d4_forbidden_loss']:.4f} mm4_hits={mm4_hits:5d} "
                f"| H(21/40)={j['H_exp_21_40']['frac']} ({j['H_exp_21_40']['float']:.6f})",
                flush=True,
            )
            return j, dp

        if len(mm4_tuples) > 0:
            # Controlled [std] A/B ablation at 3/80 and 1/27
            print("\n--- PART B2: Controlled [std] A/B Ablation (+/- MM-T4-GM26) at 3/80 and 1/27 ---", flush=True)
            std_jobs = [
                ("std base @ 3/80", False, 3, 80, 0.0025, 80, 3, "s_b_3_80.txt"),
                ("std +MM4 @ 3/80", True,  3, 80, 0.0025, 80, 3, "s_m_3_80.txt"),
                ("std base @ 1/27", False, 1, 27, 0.0025, 80, 3, "s_b_1_27.txt"),
                ("std +MM4 @ 1/27", True,  1, 27, 0.0025, 80, 3, "s_m_1_27.txt"),
            ]
            res_std = {}
            with concurrent.futures.ThreadPoolExecutor(max_workers=4) as ex:
                fm = {ex.submit(run_f12, *args): i for i, args in enumerate(std_jobs)}
                for fut in concurrent.futures.as_completed(fm):
                    res_std[fm[fut]] = fut.result()
            summary["std_ablation"] = [res_std[i][0] for i in range(4)]
            # Audit the +MM4 @ 3/80 dump right away (checks exact 81-state Fraction dual==primal!)
            au_s = reaudit_f12_dump(res_std[1][1], Fraction(3, 80), env_mode=1)
            summary["exact_fraction_audits"]["STD_MM4_3/80"] = au_s
            print(
                f"  AUDIT STD_MM4_3/80 | total={au_s['total_boxes_audited']} mm4={au_s['counts']['MM_T4_GM26']} "
                f"| mm4_exact={au_s['tightest_mm_t4_gm26_exact_audit']}",
                flush=True,
            )
            save_ckpt()

            delta_std_3_80 = res_std[1][0]["c_det_4p"] - res_std[0][0]["c_det_4p"]
            print(f"  [std] delta_4p at 3/80 from MM-T4-GM26 = {delta_std_3_80:+.5f}", flush=True)

            # Controlled [hi] A/B ablation at 3/80 and 1/27
            print("\n--- PART B3: Controlled [hi] A/B Ablation (+/- MM-T4-GM26) at 3/80 and 1/27 ---", flush=True)
            hi_jobs = [
                ("hi base @ 3/80", False, 3, 80, 0.0018, 110, 4, "h_b_3_80.txt"),
                ("hi +MM4 @ 3/80", True,  3, 80, 0.0018, 110, 4, "h_m_3_80.txt"),
                ("hi +MM4 @ 1/27", True,  1, 27, 0.0018, 110, 4, "h_m_1_27.txt"),
            ]
            res_hi = {}
            with concurrent.futures.ThreadPoolExecutor(max_workers=3) as ex:
                fm = {ex.submit(run_f12, *args): i for i, args in enumerate(hi_jobs)}
                for fut in concurrent.futures.as_completed(fm):
                    res_hi[fm[fut]] = fut.result()
            summary["hi_ablation"] = [res_hi[i][0] for i in range(3)]
            au_h = reaudit_f12_dump(res_hi[1][1], Fraction(3, 80), env_mode=1)
            summary["exact_fraction_audits"]["HI_MM4_3/80"] = au_h
            print(
                f"  AUDIT HI_MM4_3/80  | total={au_h['total_boxes_audited']} mm4={au_h['counts']['MM_T4_GM26']} "
                f"| mm4_exact={au_h['tightest_mm_t4_gm26_exact_audit']}",
                flush=True,
            )
            delta_hi_3_80 = res_hi[1][0]["c_det_4p"] - res_hi[0][0]["c_det_4p"]
            summary["delta_hi_3_80"] = round(delta_hi_3_80, 6)
            print(f"  [hi] delta_4p at 3/80 from MM-T4-GM26 = {delta_hi_3_80:+.5f}", flush=True)
            save_ckpt()

            # Bonus [mega] trigger ONLY if [hi] lift >= +0.0040 (enough to flip 3/80's -0.0039 positive!)
            if delta_hi_3_80 >= 0.0040:
                print("\n--- BONUS [mega] TRIGGERED (delta_hi >= +0.0040): Running [mega] +MM4 @ 3/80 ---", flush=True)
                jm, dpm = run_f12("mega +MM4 @ 3/80", True, 3, 80, 0.0010, 176, 6, "m_m_3_80.txt")
                summary["mega_3_80_result"] = jm
                if jm["c_det_4p"] > 0:
                    au_m = reaudit_f12_dump(dpm, Fraction(3, 80), env_mode=1)
                    summary["exact_fraction_audits"]["MEGA_MM4_3/80"] = au_m
                    print(f"  AUDIT MEGA_MM4_3/80 | total={au_m['total_boxes_audited']} PASS!", flush=True)
                save_ckpt()
        else:
            print("  No uncovered 4D simplex cells were newly certified by MM-T4-GM26.", flush=True)

        save_ckpt()
        print(f"\n=== FRONTIER 12 DONE in {summary['total_runtime_s']}s | Saved: tables/frontier12_explore.json ===", flush=True)


if __name__ == "__main__":
    main()

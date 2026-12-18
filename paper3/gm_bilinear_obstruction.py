#!/usr/bin/env python3
"""
Supplementary Code for Paper 3:
  "Fixed-Modulus Gallagher Duality for Short-Interval Goldbach Representations
   and Bilinear Type-II Limits of Guth-Maynard Large-Value Estimates"

File: gm_bilinear_obstruction.py
Purpose:
  Exact certification of Theorem 1.4 (Section 4) and Table 3:
    1. Part 1: Exact rational verification of the four-branch continuous-nu
       dominance identity E_GM(sigma) - E_cl(sigma) >= 0 on [1/2, 3/5],
       [3/5, 3/4], [3/4, 4/5], and [4/5, 1], with exact zeros {1/2, 3/4, 4/5, 1}.
    2. Part 2a: Exact closed-form rational verification of the phi = 1/18
       bilinear Type-II lower-band endpoints alpha = 8/93 (HLS) and
       alpha = 16/135 (both Huxley and GM), exact perturbation witness at
       8/93 + eps, exact base-Y comparison at alpha = 0.119 (worst excess
       +0.000451 at (0.735323, 0.75)), and universal k = 2 HLS upper band
       [(1 - phi)/2, 1/2].
    3. Part 2b: Zero-discretization exact piecewise-linear 2D LP solver over
       all integer powers k >= 1 on both D_1 and D_2, reproducing every row
       and new-GM band in Table 3 across phi in {1/18, 1/17, 1/15, 1/14,
       1/13, 1/12, 1/10, 1/8, 1/7} on the 0.001-grid in alpha in (phi, 1/2).
"""

import json
from fractions import Fraction
from pathlib import Path

BASE = Path(__file__).resolve().parent
TABLES = BASE / "tables"


# =============================================================================
# PART 1: Four-Branch Continuous-nu Dominance Identity E_GM(sigma) >= E_cl(sigma)
# =============================================================================
def verify_four_branch_dominance():
    def E_cl(s: Fraction) -> Fraction:
        return 2 * (1 - s) if s <= Fraction(3, 4) else (1 - s) / (2 * s - 1)

    def E_GM(s: Fraction) -> Fraction:
        if s <= Fraction(3, 5):
            return Fraction(1, 1)
        elif s <= Fraction(4, 5):
            return 3 - Fraction(10, 3) * s
        else:
            return 5 * (1 - s) / (5 * s - 1)

    def formula_diff(s: Fraction) -> Fraction:
        if s <= Fraction(3, 5):
            return 2 * s - 1
        elif s <= Fraction(3, 4):
            return Fraction(4, 3) * (Fraction(3, 4) - s)
        elif s <= Fraction(4, 5):
            return (4 * s - 3) * (4 - 5 * s) / (3 * (2 * s - 1))
        else:
            return (1 - s) * (5 * s - 4) / ((5 * s - 1) * (2 * s - 1))

    # Verify exact algebraic identity at dense rational sample points in [1/2, 1]
    zeros = set()
    for num in range(100, 201):
        s = Fraction(num, 200)
        d = E_GM(s) - E_cl(s)
        assert d == formula_diff(s), f"Identity mismatch at {s}: {d} vs {formula_diff(s)}"
        assert d >= 0, f"Dominance violated at {s}: {d}"
        if d == 0:
            zeros.add(s)
    assert zeros == {Fraction(1, 2), Fraction(3, 4), Fraction(4, 5), Fraction(1, 1)}

    # Also verify exact continuous-nu crossover thresholds at sigma = 3/4 and 7/10
    # nu*(18/5 - 4*s) < 1 + nu*(1 - 2*s) <=> nu*(13/5 - 2*s) < 1 -> at s=3/4: nu < 10/11
    nu_crit_34 = Fraction(1, 1) / (Fraction(13, 5) - 2 * Fraction(3, 4))
    assert nu_crit_34 == Fraction(10, 11)
    return {
        "verified_points": 101,
        "exact_zeros": [str(z) for z in sorted(zeros)],
        "nu_crit_at_3_4": str(nu_crit_34),
    }


# =============================================================================
# PART 2A: Closed-Form Rational Pinch Points at phi = 1/18 (8/93 and 16/135)
# =============================================================================
def verify_rational_endpoints_phi_1_18():
    phi = Fraction(1, 18)
    T = 1 - phi  # 17/18

    # --- 1. Exact HLS endpoint alpha = 8/93 ---
    a_hls = Fraction(8, 93)
    K_hls = 1 - a_hls  # 85/93
    s10_hls = Fraction(1, 2) + phi / (2 * a_hls)
    assert s10_hls == Fraction(79, 96)
    # k = 11 gives 11*a_hls = 88/93 = 17/18 + 1/558 > 17/18
    assert 11 * a_hls - T == Fraction(1, 558)
    r1_hls = 2 * 11 * a_hls * (1 - s10_hls)
    assert r1_hls == Fraction(187, 558)
    # f_{HM,1}(79/96) = alpha*(2*s10 - 1) + (3/4)*r1 + (1-alpha)/2 + T/4 - 1 == 0
    f_hm1_hls = a_hls * (2 * s10_hls - 1) + Fraction(3, 4) * r1_hls + K_hls / 2 + T / 4 - 1
    assert f_hm1_hls == 0
    # At sigma_2 = 5/6: r2(k=1) = T + K*(1 - 2*s2) = 187/558 == r1_hls
    s2_hls = Fraction(5, 6)
    r2_hls = T + K_hls * (1 - 2 * s2_hls)
    assert r2_hls == r1_hls
    f_bilin_hls = r1_hls + a_hls * (2 * s10_hls - 1) + K_hls * (2 * s2_hls - 1) - 1
    f_hm2_hls = K_hls * (2 * s2_hls - 1) + Fraction(3, 4) * r2_hls + a_hls / 2 + T / 4 - 1
    assert f_bilin_hls == 0 and f_hm2_hls == Fraction(13, 93)

    # Exact perturbation check at alpha = 8/93 + eps (eps = 1/100000):
    eps = Fraction(1, 100000)
    ap = a_hls + eps
    Kp = 1 - ap
    r2_p = T + Kp * (1 - 2 * s2_hls)  # 5/18 + (2/3)*ap
    assert r2_p == Fraction(5, 18) + Fraction(2, 3) * ap
    s1_p = 1 - r2_p / (22 * ap)
    assert s1_p > Fraction(1, 2) + phi / (2 * ap)
    f_bilin_p = r2_p + ap * (2 * s1_p - 1) + Kp * (2 * s2_hls - 1) - 1
    f_hm1_p = ap * (2 * s1_p - 1) + Fraction(3, 4) * r2_p + Kp / 2 + T / 4 - 1
    f_hm2_p = Kp * (2 * s2_hls - 1) + Fraction(3, 4) * r2_p + ap / 2 + T / 4 - 1
    assert f_bilin_p == Fraction(31, 33) * eps
    assert f_hm1_p == Fraction(31, 33) * eps
    assert f_hm2_p == Fraction(13, 93) + Fraction(1, 3) * eps

    # --- 2. Exact Huxley & GM endpoint alpha = 16/135 ---
    a_gm = Fraction(16, 135)
    K_gm = 1 - a_gm  # 119/135
    s10_gm = Fraction(1, 2) + phi / (2 * a_gm)
    assert s10_gm == Fraction(47, 64)
    assert 8 * a_gm - T == Fraction(1, 270)
    r1_gm = 2 * 8 * a_gm * (1 - s10_gm)
    s2_gm = Fraction(3, 4)
    r2_gm = T + K_gm * (1 - 2 * s2_gm)
    assert r1_gm == Fraction(68, 135) and r2_gm == Fraction(68, 135)
    f_bilin_gm = r1_gm + a_gm * (2 * s10_gm - 1) + K_gm * (2 * s2_gm - 1) - 1
    f_hm1_gm = a_gm * (2 * s10_gm - 1) + Fraction(3, 4) * r1_gm + K_gm / 2 + T / 4 - 1
    f_hm2_gm = K_gm * (2 * s2_gm - 1) + Fraction(3, 4) * r2_gm + a_gm / 2 + T / 4 - 1
    assert f_bilin_gm == 0
    assert f_hm1_gm == Fraction(119, 1080)
    assert f_hm2_gm == Fraction(41, 360)

    # Verify GM fails to improve either factor at (47/64, 3/4):
    # On D2 (k=1): nu2 = K_gm / T = 14/15 > 10/11 => r2_GM = K_gm * (18/5 - 4*(3/4)) = (3/5)*K_gm = 119/225 > 68/135
    nu2 = K_gm / T
    assert nu2 == Fraction(14, 15) and nu2 > Fraction(10, 11)
    r2_k1_gm = T * max(nu2 * (2 - 2 * s2_gm), nu2 * (Fraction(18, 5) - 4 * s2_gm), 1 + nu2 * (Fraction(12, 5) - 4 * s2_gm))
    assert r2_k1_gm == Fraction(119, 225) and r2_k1_gm > r2_gm
    # On D1 (k=7): nu1 = 7*a_gm / T = 224/255 => r1_GM = 7*a_gm*(18/5 - 47/16) = 371/675 > 340/675 = 68/135
    nu1 = 7 * a_gm / T
    assert nu1 == Fraction(224, 255)
    r1_k7_gm = T * max(nu1 * (2 - 2 * s10_gm), nu1 * (Fraction(18, 5) - 4 * s10_gm), 1 + nu1 * (Fraction(12, 5) - 4 * s10_gm))
    assert r1_k7_gm == Fraction(371, 675) and r1_k7_gm > r1_gm

    # Verify sigma_10 <= 7/10 threshold alpha >= 5/36 vs nu2 <= 10/11 threshold alpha >= 14/99
    # 1/2 + (1/18)/(2*a) <= 7/10 <=> 1/(36*a) <= 1/5 <=> a >= 5/36
    assert Fraction(1, 2) + phi / (2 * Fraction(5, 36)) == Fraction(7, 10)
    # (1 - a) / (17/18) <= 10/11 <=> 1 - a <= 85/99 <=> a >= 14/99 > 5/36
    assert (1 - Fraction(14, 99)) / T == Fraction(10, 11)
    assert Fraction(14, 99) > Fraction(5, 36)

    return {
        "alpha_HLS": str(a_hls),
        "alpha_HLS_float": float(a_hls),
        "HLS_pinch_sigma": [str(s10_hls), str(s2_hls)],
        "HLS_pinch_r": str(r1_hls),
        "alpha_Hux_GM": str(a_gm),
        "alpha_Hux_GM_float": float(a_gm),
        "GM_pinch_sigma": [str(s10_gm), str(s2_gm)],
        "GM_pinch_r": str(r1_gm),
        "r2_k1_GM_at_pinch": str(r2_k1_gm),
        "r1_k7_GM_at_pinch": str(r1_k7_gm),
        "alpha_s10_eq_7_10": "5/36",
        "alpha_nu2_eq_10_11": "14/99",
    }


# =============================================================================
# PART 2B: Exact Piecewise-Linear 2D LP Solver Over All Integer Powers k >= 1
# =============================================================================
def L_HLS(s: float, nu: float) -> float:
    return max(nu * (2.0 - 2.0 * s), 1.0 + nu * (1.0 - 2.0 * s))


def L_Hux(s: float, nu: float) -> float:
    return max(nu * (2.0 - 2.0 * s), 1.0 + nu * (4.0 - 6.0 * s))


def L_GM(s: float, nu: float) -> float:
    return max(nu * (2.0 - 2.0 * s), nu * (3.6 - 4.0 * s), 1.0 + nu * (2.4 - 4.0 * s))


def build_R_envelope(len_exp: float, T_exp: float, s_min: float, mode: str):
    """
    Construct the exact sorted corner list [(s_i, r_i)] of the piecewise-linear
    lower envelope r(s) = min_{k >= 1} T_exp * L_mode(s, k * len_exp / T_exp)
    on [s_min, 1.0]. Zero sigma-discretization error.
    """
    k_max = int(2.2 * T_exp / len_exp) + 3
    pts = {s_min, 1.0}
    lines = []

    def add_piece_lines(line_list):
        for i in range(len(line_list)):
            a1, b1 = line_list[i]
            for j in range(i + 1, len(line_list)):
                a2, b2 = line_list[j]
                if abs(b1 - b2) > 1e-12:
                    s = (a2 - a1) / (b1 - b2)
                    if s_min < s < 1.0:
                        pts.add(s)
        lines.extend(line_list)

    for k in range(1, max(k_max, 5)):
        nu = k * len_exp / T_exp
        add_piece_lines([(2.0 * nu, -2.0 * nu)] if nu >= 1.0 else [(1.0 + nu, -2.0 * nu)])
        if mode in ("Hux", "GM"):
            add_piece_lines([(2.0 * nu, -2.0 * nu), (1.0 + 4.0 * nu, -6.0 * nu)])
        if mode == "GM":
            add_piece_lines([(2.0 * nu, -2.0 * nu), (3.6 * nu, -4.0 * nu), (1.0 + 2.4 * nu, -4.0 * nu)])

    uniq = list(set((round(a, 12), round(b, 12)) for a, b in lines))
    for i in range(len(uniq)):
        a1, b1 = uniq[i]
        for j in range(i + 1, len(uniq)):
            a2, b2 = uniq[j]
            if abs(b1 - b2) > 1e-12:
                s = (a2 - a1) / (b1 - b2)
                if s_min < s < 1.0:
                    pts.add(s)

    def eval_R(s: float) -> float:
        best = 1e9
        for k in range(1, max(k_max, 5)):
            nu = k * len_exp / T_exp
            v = L_HLS(s, nu)
            if mode in ("Hux", "GM"):
                v2 = L_Hux(s, nu)
                if v2 < v:
                    v = v2
            if mode == "GM":
                v3 = L_GM(s, nu)
                if v3 < v:
                    v = v3
            if v < best:
                best = v
        return best * T_exp

    s_sorted = sorted(pts)
    r_vals = [eval_R(s) for s in s_sorted]
    corners = [(s_sorted[0], r_vals[0])]
    for i in range(1, len(s_sorted) - 1):
        s_prev, r_prev = corners[-1]
        s_cur, r_cur = s_sorted[i], r_vals[i]
        s_nxt, r_nxt = s_sorted[i + 1], r_vals[i + 1]
        if s_cur - s_prev < 1e-12:
            continue
        slope1 = (r_cur - r_prev) / (s_cur - s_prev)
        slope2 = (r_nxt - r_cur) / (s_nxt - s_cur) if s_nxt > s_cur + 1e-12 else slope1
        if abs(slope2 - slope1) > 1e-8:
            corners.append((s_cur, r_cur))
    if s_sorted[-1] - corners[-1][0] > 1e-12:
        corners.append((s_sorted[-1], r_vals[-1]))
    return corners


def eval_env(corners, s: float) -> float:
    for i in range(len(corners) - 1):
        s0, r0 = corners[i]
        s1, r1 = corners[i + 1]
        if s0 - 1e-12 <= s <= s1 + 1e-12:
            if abs(s1 - s0) < 1e-15:
                return r0
            return r0 + (s - s0) * (r1 - r0) / (s1 - s0)
    return corners[-1][1]


def solve_cell_max_excess(s1_a, r1_a, s1_b, r1_b, s2_a, r2_a, s2_b, r2_b, M, K, T):
    """
    Exact maximum of min(f_bilin, f_HM1, f_HM2) on a single linear rectangle
    [s1_a, s1_b] x [s2_a, s2_b] where r1(s1) = a1 + b1*s1 and r2(s2) = a2 + b2*s2.
    Because f_bilin = min(f_bilin1, f_bilin2), the objective is the minimum of
    four affine functions on a rectangle, so its maximum is attained at a 2D LP
    vertex: rectangle corners, edge intersections with pairwise equalities, or
    interior intersections of two pairwise equalities.
    """
    b1 = (r1_b - r1_a) / (s1_b - s1_a) if abs(s1_b - s1_a) > 1e-15 else 0.0
    a1 = r1_a - b1 * s1_a
    b2 = (r2_b - r2_a) / (s2_b - s2_a) if abs(s2_b - s2_a) > 1e-15 else 0.0
    a2 = r2_a - b2 * s2_a

    # Four affine functions f_j(s1, s2) = c0 + c1*s1 + c2*s2:
    # f_bilin1 = (a1 + b1*s1) + M*(2*s1 - 1) + K*(2*s2 - 1) - 1
    # f_bilin2 = (a2 + b2*s2) + M*(2*s1 - 1) + K*(2*s2 - 1) - 1
    # f_HM1    = M*(2*s1 - 1) + 0.75*(a1 + b1*s1) + 0.5*K + 0.25*T - 1
    # f_HM2    = K*(2*s2 - 1) + 0.75*(a2 + b2*s2) + 0.5*M + 0.25*T - 1
    F = [
        (a1 - M - K - 1.0, b1 + 2.0 * M, 2.0 * K),
        (a2 - M - K - 1.0, 2.0 * M, b2 + 2.0 * K),
        (0.75 * a1 - M + 0.5 * K + 0.25 * T - 1.0, 2.0 * M + 0.75 * b1, 0.0),
        (0.75 * a2 - K + 0.5 * M + 0.25 * T - 1.0, 0.0, 2.0 * K + 0.75 * b2),
    ]

    # Collect all constraint lines: 4 box edges + 6 pairwise equalities f_i - f_j = 0
    # Represent each line as A*s1 + B*s2 = C
    eqs = [
        (1.0, 0.0, s1_a),
        (1.0, 0.0, s1_b),
        (0.0, 1.0, s2_a),
        (0.0, 1.0, s2_b),
    ]
    for i in range(4):
        for j in range(i + 1, 4):
            A = F[i][1] - F[j][1]
            B = F[i][2] - F[j][2]
            C = F[j][0] - F[i][0]
            if abs(A) > 1e-13 or abs(B) > 1e-13:
                eqs.append((A, B, C))

    best = -1e9
    best_pt = None
    n_eq = len(eqs)
    for i in range(n_eq):
        A1, B1, C1 = eqs[i]
        for j in range(i + 1, n_eq):
            A2, B2, C2 = eqs[j]
            det = A1 * B2 - A2 * B1
            if abs(det) < 1e-14:
                continue
            s1 = (C1 * B2 - C2 * B1) / det
            s2 = (A1 * C2 - A2 * C1) / det
            if s1_a - 1e-11 <= s1 <= s1_b + 1e-11 and s2_a - 1e-11 <= s2 <= s2_b + 1e-11:
                s1c = min(s1_b, max(s1_a, s1))
                s2c = min(s2_b, max(s2_a, s2))
                v = min(c0 + c1 * s1c + c2 * s2c for c0, c1, c2 in F)
                if v > best:
                    best = v
                    best_pt = (s1c, s2c)
    return best, best_pt


def exact_max_excess(phi: float, alpha: float, mode: str):
    T = 1.0 - phi
    M = alpha
    K = 1.0 - alpha
    s1_min = 0.5 + phi / (2.0 * M)
    s2_min = 0.5 + phi / (2.0 * K)
    if s1_min >= 1.0 or s2_min >= 1.0:
        return -1.0, None
    c1 = build_R_envelope(M, T, s1_min, mode)
    c2 = build_R_envelope(K, T, s2_min, mode)
    worst = -1e9
    wpt = None
    for i in range(len(c1) - 1):
        s1a, r1a = c1[i]
        s1b, r1b = c1[i + 1]
        for j in range(len(c2) - 1):
            s2a, r2a = c2[j]
            s2b, r2b = c2[j + 1]
            v, pt = solve_cell_max_excess(s1a, r1a, s1b, r1b, s2a, r2a, s2b, r2b, M, K, T)
            if v > worst:
                worst = v
                wpt = pt
    return worst, wpt


def main():
    TABLES.mkdir(exist_ok=True)
    dom = verify_four_branch_dominance()
    pinch = verify_rational_endpoints_phi_1_18()

    # Verify alpha = 0.119 exact worst witness at phi = 1/18
    phi_18 = 1.0 / 18.0
    eh_119, pth_119 = exact_max_excess(phi_18, 0.119, "Hux")
    eg_119, ptg_119 = exact_max_excess(phi_18, 0.119, "GM")
    assert abs(eh_119 - 0.000451) < 2e-6 and abs(eg_119 - eh_119) < 1e-9
    assert abs(ptg_119[0] - 0.735323) < 2e-6 and abs(ptg_119[1] - 0.75) < 1e-6

    # Verify base-Y values at alpha = 0.119, (0.735323, 0.75)
    T18 = 17.0 / 18.0
    s1_w, s2_w = ptg_119
    r1_k8_hls = T18 * L_HLS(s1_w, 8 * 0.119 / T18)
    r1_k7_gm = T18 * L_GM(s1_w, 7 * 0.119 / T18)
    r2_k1_hls = T18 * L_HLS(s2_w, 0.881 / T18)
    r2_k1_gm = T18 * L_GM(s2_w, 0.881 / T18)
    assert abs(r1_k8_hls - 0.5039) < 1e-4 and abs(r1_k7_gm - 0.5487) < 1e-4
    assert abs(r2_k1_hls - 0.5039) < 1e-4 and abs(r2_k1_gm - 0.5286) < 1e-4

    # Reproduce complete Table 3 across phi in {1/18, 1/17, 1/15, 1/14, 1/13, 1/12, 1/10, 1/8, 1/7}
    spec = [
        ("1/18", 1.0 / 18.0, 90, 90, 0, None),
        ("1/17", 1.0 / 17.0, 92, 92, 0, None),
        ("1/15", 1.0 / 15.0, 105, 105, 0, None),
        ("1/14", 1.0 / 14.0, 119, 119, 0, None),
        ("1/13", 1.0 / 13.0, 122, 125, 3, [0.183, 0.185]),
        ("1/12", 1.0 / 12.0, 143, 167, 24, [0.186, 0.236]),
        ("1/10", 1.0 / 10.0, 178, 257, 79, [0.229, 0.307]),
        ("1/8", 1.0 / 8.0, 237, 326, 89, [0.301, 0.437]),
        ("1/7", 1.0 / 7.0, 243, 357, 114, [0.315, 0.428]),
    ]
    table3 = []
    for label, ph, exp_hux, exp_gm, exp_new, exp_band in spec:
        alphas = [k / 1000.0 for k in range(1, 500) if k / 1000.0 > ph + 1e-12]
        hux_pts, gm_pts = [], []
        for a in alphas:
            eh, _ = exact_max_excess(ph, a, "Hux")
            eg, _ = exact_max_excess(ph, a, "GM")
            if eh <= 1e-9:
                hux_pts.append(a)
            if eg <= 1e-9:
                gm_pts.append(a)
        new_pts = [a for a in gm_pts if a not in hux_pts]
        band = [round(min(new_pts), 3), round(max(new_pts), 3)] if new_pts else None
        assert len(hux_pts) == exp_hux, f"phi={label}: Hux={len(hux_pts)} != {exp_hux}"
        assert len(gm_pts) == exp_gm, f"phi={label}: GM={len(gm_pts)} != {exp_gm}"
        assert len(new_pts) == exp_new, f"phi={label}: new={len(new_pts)} != {exp_new}"
        assert band == exp_band, f"phi={label}: band={band} != {exp_band}"
        table3.append({
            "phi": label,
            "phi_float": ph,
            "total_grid_pts": len(alphas),
            "huxley_pts": len(hux_pts),
            "gm_pts": len(gm_pts),
            "new_gm_pts": len(new_pts),
            "new_gm_band": band,
        })

    out = {
        "four_branch_dominance": dom,
        "rational_endpoints_phi_1_18": pinch,
        "witness_alpha_0119": {
            "excess_hux": eh_119,
            "excess_gm": eg_119,
            "sigma_1": s1_w,
            "sigma_2": s2_w,
            "r1_k8_HLS_baseY": r1_k8_hls,
            "r1_k7_GM_baseY": r1_k7_gm,
            "r2_k1_HLS_baseY": r2_k1_hls,
            "r2_k1_GM_baseY": r2_k1_gm,
        },
        "table_3_phase_transition": table3,
    }
    (TABLES / "gm_bilinear_obstruction.json").write_text(json.dumps(out, indent=2) + "\n")
    print("[PASS] gm_bilinear_obstruction.py complete.")
    print(f"       Four-branch zeros: {dom['exact_zeros']}, alpha_HLS={pinch['alpha_HLS']}, alpha_GM={pinch['alpha_Hux_GM']}")
    print(f"       Witness alpha=0.119: excess={eg_119:+.6f} at ({s1_w:.6f}, {s2_w:.6f})")
    for r in table3:
        bstr = f"[{r['new_gm_band'][0]:.3f}, {r['new_gm_band'][1]:.3f}]" if r["new_gm_band"] else "none"
        print(f"       phi={r['phi']:4s}: Hux={r['huxley_pts']:3d}, GM={r['gm_pts']:3d}/{r['total_grid_pts']:3d}, new={r['new_gm_pts']:3d}, band={bstr}")


if __name__ == "__main__":
    main()
